/* dpll_core.h - learning-free DPLL step machine, one source for C (dpllg.c, the reference) and
 * Metal (gpu.m prepends `#define GPU_MSL` and compiles this text at runtime).
 *
 * Same algorithm as dpll.c (static decision order, false first, chronological backtracking, no
 * learning) but with read-only clause data, so many independent searches (one per cube) can
 * share one copy of the CNF: propagation visits every clause containing the falsified literal
 * (occurrence lists) instead of moving watches.  All per-search state lives in strided arrays
 * X[i * NT + tid], so one GPU thread = one search and the state survives between launches
 * (each launch runs at most `budget` decisions per search, to stay under the GPU watchdog).
 */
#ifdef GPU_MSL
#define DV device
#define CN device const
typedef int i32;
typedef uint u32;
typedef ulong u64;
typedef char i8;
#else
#include <stdint.h>
#define DV
#define CN const
typedef int32_t i32;
typedef uint32_t u32;
typedef uint64_t u64;
typedef int8_t i8;
#endif

/* status codes */
#define ST_INIT 0
#define ST_RUN 1
#define ST_UNSAT 2
#define ST_SAT 3

typedef struct {
    i32 nv, nc, nord, nunits, ncube, NT;
} Hdr;

/* Per-search scalars (array of structs indexed by tid). */
typedef struct {
    i32 status, ntrail, depth, pos;
    u64 decisions, conflicts, props, rounds, visits;
} Sc;

#define VAL(v) val[(u64)(v) * NT + tid]
#define TRAIL(i) trail[(u64)(i) * NT + tid]
#define DPOS(d) dpos[(u64)(d) * NT + tid]
#define DTR(d) dtr[(u64)(d) * NT + tid]
#define DPOL(d) dpol[(u64)(d) * NT + tid]

static inline i32 lit_idx(i32 l) { return l > 0 ? 2 * l : -2 * l + 1; }

/* returns 1 if no conflict.  q: first trail index to process. */
static inline int dp_propagate(i32 q, DV Sc *sc, u32 tid, i32 NT,
                               CN i32 *lits, CN u32 *cstart, CN u32 *ostart, CN i32 *occ,
                               DV i8 *val, DV i32 *trail) {
    i32 nt = sc->ntrail;
    u64 props = 0, rounds = 0, visits = 0;
    int ok = 1;
    i32 gen_end = q;                                    /* BFS generation boundary */
    while (q < nt && ok) {
        if (q == gen_end) { rounds++; gen_end = nt; }
        i32 tl = TRAIL(q); q++;
        i32 fl = -tl;                                   /* became false */
        i32 li = lit_idx(fl);
        for (u32 o = ostart[li]; o < ostart[li + 1]; o++) {
            i32 c = occ[o];
            i32 unk = 0, sat = 0;
            visits++;
            for (u32 m = cstart[c]; m < cstart[c + 1]; m++) {
                i32 l = lits[m];
                i32 v = (i32)VAL(l > 0 ? l : -l);
                if (l < 0) v = -v;
                if (v == 1) { sat = 1; break; }
                if (v == 0) { if (unk == 0) unk = l; else { unk = 0x7fffffff; } }
            }
            if (sat || unk == 0x7fffffff) continue;
            if (unk == 0) { ok = 0; break; }             /* conflict */
            VAL(unk > 0 ? unk : -unk) = (i8)(unk > 0 ? 1 : -1);
            TRAIL(nt) = unk; nt++;
            props++;
        }
    }
    sc->ntrail = nt;
    sc->props += props;
    sc->rounds += rounds;
    sc->visits += visits;
    return ok;
}

static inline void dp_assign(i32 l, DV Sc *sc, u32 tid, i32 NT, DV i8 *val, DV i32 *trail) {
    VAL(l > 0 ? l : -l) = (i8)(l > 0 ? 1 : -1);
    TRAIL(sc->ntrail) = l;
    sc->ntrail++;
}

/* Run up to `budget` decisions of search tid. */
static inline void dp_run(u32 tid, u64 budget, CN Hdr *h,
                          CN i32 *lits, CN u32 *cstart, CN u32 *ostart, CN i32 *occ,
                          CN i32 *ord, CN i32 *units, CN i32 *cubes,
                          DV Sc *scs, DV i8 *val, DV i32 *trail,
                          DV i32 *dpos, DV i32 *dtr, DV i8 *dpol) {
    i32 NT = h->NT;
    DV Sc *sc = scs + tid;
    if (sc->status == ST_UNSAT || sc->status == ST_SAT) return;
    if (sc->status == ST_INIT) {
        for (i32 v = 1; v <= h->nv; v++) VAL(v) = 0;
        sc->ntrail = 0; sc->depth = 0; sc->pos = 0;
        sc->decisions = 0; sc->conflicts = 0; sc->props = 0; sc->rounds = 0; sc->visits = 0;
        int ok = 1;
        for (i32 i = 0; i < h->nunits + h->ncube && ok; i++) {
            i32 l = i < h->nunits ? units[i] : cubes[(u64)tid * h->ncube + (i - h->nunits)];
            i32 v = (i32)VAL(l > 0 ? l : -l);
            if (l < 0) v = -v;
            if (v == -1) ok = 0;
            else if (v == 0) dp_assign(l, sc, tid, NT, val, trail);
        }
        if (ok) ok = dp_propagate(0, sc, tid, NT, lits, cstart, ostart, occ, val, trail);
        sc->status = ok ? ST_RUN : ST_UNSAT;
        if (!ok) return;
    }
    u64 d0 = sc->decisions;
    while (sc->decisions - d0 < budget) {
        i32 pos = sc->pos;
        while (pos < h->nord && VAL(ord[pos]) != 0) pos++;
        if (pos == h->nord) { sc->status = ST_SAT; return; }
        i32 depth = sc->depth;
        DPOS(depth) = pos; DTR(depth) = sc->ntrail; DPOL(depth) = -1;
        sc->depth = depth + 1;
        sc->decisions++;
        i32 q = sc->ntrail;
        dp_assign(-ord[pos], sc, tid, NT, val, trail);
        while (!dp_propagate(q, sc, tid, NT, lits, cstart, ostart, occ, val, trail)) {
            sc->conflicts++;
            while (sc->depth > 0 && DPOL(sc->depth - 1) == 1) sc->depth--;
            if (sc->depth == 0) { sc->status = ST_UNSAT; return; }
            i32 d = sc->depth - 1;
            i32 keep = DTR(d);
            for (i32 i = sc->ntrail - 1; i >= keep; i--) {
                i32 l = TRAIL(i);
                VAL(l > 0 ? l : -l) = 0;
            }
            sc->ntrail = keep;
            DPOL(d) = 1;
            pos = DPOS(d);
            q = sc->ntrail;
            dp_assign(ord[pos], sc, tid, NT, val, trail);
        }
        sc->pos = pos;
    }
}
