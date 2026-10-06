/* dfs.h - exhaustive search for x-sorted signotopes avoiding a k-gon, an a-cap and a b-cup.
 *
 * One source, two compilers: plain C (cpu.c, the reference) and Metal Shading Language (gpu.m
 * prepends the #defines and compiles this text at runtime).  Instance constants: N, K, A, B
 * (A = B = K = 0 means "no forbidden patterns": plain signotope enumeration, used as a control
 * against OEIS A006245).
 *
 * Model (docs/GPU.md §2).  Points 0..N-1 sorted by x.  For a new point c, the triples o(x,y,c),
 * x<y<c, are a transitive tournament: x "precedes" y iff slope(x,c) < slope(y,c), and
 * o(x,y,c) = 1 (cup triple) iff x precedes y.  So point c is added by inserting y = 0,1,...,c-1
 * one at a time into the slope order of c ("local sequence"); a search level is a pair (c,y)
 * and its branches are the insertion positions p = 0..y.  T[P(y,c)] is the bitmask
 * {x < y : o(x,y,c) = 1}, i.e. the prefix of the order in front of y.
 *
 * Signotope axiom for a<b<y<c, sequence (o(a,b,y), o(a,b,c), o(a,y,c), o(b,y,c)) = (x1,x2,x3,x4)
 * has at most one sign change.  (x2,x3,x4) comes from a linear order so it is never 010/101;
 * the remaining violations are exactly x2 != x4 and x1 != x2.  Every quadruple is checked
 * exactly once, when its third point is inserted into its fourth point's order.
 *
 * Chains.  S_t(y,c) = set of starts s of t-point cup (cap) chains ending ...,y,c.
 * S_2(y,c) = {y}, S_3(y,c) = T (cups) or ~T (caps), S_t(y,c) = U_{x: o(x,y,c)=sign} S_{t-1}(x,y).
 * Caps/cups are hereditary in signotopes (a sub-sequence of a cap is a cap), so "an alpha-cap
 * from s to e and a beta-cup from s to e with alpha+beta = K+2" is exactly "a convex K-gon with
 * leftmost s, rightmost e" (PLAN §1), and only the types 3 <= alpha <= A-1, 3 <= beta <= B-1
 * need checking once A-caps and B-cups are pruned.
 */
#ifdef __METAL_VERSION__
#define TH thread
#define DV device
typedef uint u32;
typedef ulong u64;
typedef uchar u8;
#define POPC(x) metal::popcount(x)
#define CTZ(x) metal::ctz(x)
#else
#include <stdint.h>
#define TH
#define DV
typedef uint32_t u32;
typedef uint64_t u64;
typedef uint8_t u8;
#define POPC(x) __builtin_popcount(x)
#define CTZ(x) __builtin_ctz(x)
#endif

#if N > 33
#error "N <= 33 (masks are 32-bit; starts are < c <= 32)"
#endif

#define NP ((N) * ((N) - 1) / 2)
#define PI(y, c) ((c) * ((c) - 1) / 2 + (y))

#if A >= 4
#define CAPW (A - 3)            /* stored cap chain lengths t = 3..A-1 */
#else
#define CAPW 1
#endif
#if B >= 4
#define CUPW (B - 3)
#else
#define CUPW 1
#endif
#ifndef ON_POINT
#define ON_POINT(c) /* hook: point c just completed */
#endif
#define CONSTRAINED (A >= 4 && B >= 4 && K >= 4)
#define MAXTY 4

typedef struct {
    u32 T[NP];
    u32 cap[NP * CAPW];         /* cap[P*CAPW + t-3] = S_t^cap(y,c) */
    u32 cup[NP * CUPW];
    u8 ord[N * N];              /* ord[c*N + i]: i-th point of c's slope order (for y inserted so far) */
    u8 np[NP];                  /* next insertion position to try at level P(y,c) */
    u32 acc[N * 2 * MAXTY];     /* acc[(y*2+0)*MAXTY+j]: OR of S_alpha_j^cap(y',c) over y'<y; +1: cups */
    int nty;
    int al[MAXTY], be[MAXTY];
} St;

static inline void st_types(TH St *s) {
    s->nty = 0;
#if CONSTRAINED
    for (int al = 3; al <= A - 1; al++) {
        int be = K + 2 - al;
        if (be >= 3 && be <= B - 1 && s->nty < MAXTY) {
            s->al[s->nty] = al;
            s->be[s->nty] = be;
            s->nty++;
        }
    }
#endif
}

/* S_t^cap(y,c) (t >= 3) from the stored words; t=2 is never needed for types (alpha >= 3). */
static inline u32 capw(TH St *s, int P, int t) { return s->cap[P * CAPW + t - 3]; }
static inline u32 cupw(TH St *s, int P, int t) { return s->cup[P * CUPW + t - 3]; }

/* Try inserting y at the position whose prefix set is Am into c's order.  On success fill
 * ncap/ncup (t = 3..A-1 / 3..B-1) and return 1. */
static inline int st_check(TH St *s, int c, int y, u32 Am, TH u32 *ncap, TH u32 *ncup) {
    /* signotope axioms for all a<b<y<c */
    for (int b = 1; b < y; b++) {
        u32 m = (1u << b) - 1u;
        u32 x2 = s->T[PI(b, c)];
        u32 x1 = s->T[PI(b, y)];
        u32 X4 = ((Am >> b) & 1u) ? m : 0u;
        if ((x2 ^ X4) & (x1 ^ x2) & m) return 0;
    }
#if CONSTRAINED
    u32 my = (y >= 32) ? 0xffffffffu : ((1u << y) - 1u);
    u32 cupset = Am, capset = (~Am) & my;
    u32 cu[8], ca[8];
    for (int t = 0; t < 8; t++) { cu[t] = 0u; ca[t] = 0u; }
    cu[3] = cupset;
    ca[3] = capset;
    for (u32 r = cupset; r; r &= r - 1u) {
        int x = CTZ(r);
        int P = PI(x, y);
        for (int t = 4; t <= B; t++) cu[t] |= cupw(s, P, t - 1);
    }
    if (B >= 4 && cu[B] != 0u) return 0;   /* B-cup */
    if (B == 3 && cu[3] != 0u) return 0;
    for (u32 r = capset; r; r &= r - 1u) {
        int x = CTZ(r);
        int P = PI(x, y);
        for (int t = 4; t <= A; t++) ca[t] |= capw(s, P, t - 1);
    }
    if (A >= 4 && ca[A] != 0u) return 0;   /* A-cap */
    /* K-gons with rightmost point c */
    TH u32 *ac = s->acc + (y * 2) * MAXTY;
    for (int j = 0; j < s->nty; j++) {
        u32 nc = ca[s->al[j]], nu = cu[s->be[j]];
        u32 oc = ac[j], ou = ac[MAXTY + j];
        if ((nc & (ou | nu)) | (oc & nu)) return 0;
    }
    for (int t = 3; t <= A - 1; t++) ncap[t - 3] = ca[t];
    for (int t = 3; t <= B - 1; t++) ncup[t - 3] = cu[t];
#endif
    return 1;
}

static inline void st_commit(TH St *s, int c, int y, int p, u32 Am, TH u32 *ncap, TH u32 *ncup) {
    int P = PI(y, c);
    s->T[P] = Am;
#if CONSTRAINED
    for (int t = 0; t < CAPW; t++) s->cap[P * CAPW + t] = ncap[t];
    for (int t = 0; t < CUPW; t++) s->cup[P * CUPW + t] = ncup[t];
#endif
    TH u8 *o = s->ord + c * N;
    for (int i = y; i > p; i--) o[i] = o[i - 1];
    o[p] = (u8)y;
}

static inline void st_uncommit(TH St *s, int c, int y, int p) {
    TH u8 *o = s->ord + c * N;
    for (int i = p; i < y; i++) o[i] = o[i + 1];
}

/* acc row for level (c,y) from acc row y-1 plus the committed (y-1,c) */
static inline void st_acc_step(TH St *s, int c, int y) {
#if CONSTRAINED
    TH u32 *dst = s->acc + (y * 2) * MAXTY;
    if (y == 0) {
        for (int j = 0; j < 2 * MAXTY; j++) dst[j] = 0u;
        return;
    }
    TH u32 *src = s->acc + ((y - 1) * 2) * MAXTY;
    int P = PI(y - 1, c);
    for (int j = 0; j < s->nty; j++) {
        dst[j] = src[j] | capw(s, P, s->al[j]);
        dst[MAXTY + j] = src[MAXTY + j] | cupw(s, P, s->be[j]);
    }
#endif
}

static inline void st_acc_rebuild(TH St *s, int c, int y) {
    for (int yy = 0; yy <= y; yy++) st_acc_step(s, c, yy);
}

/* Prefix mask of the first p entries of c's order (y entries present). */
static inline u32 st_prefix(TH St *s, int c, int p) {
    u32 m = 0u;
    TH u8 *o = s->ord + c * N;
    for (int i = 0; i < p; i++) m |= 1u << o[i];
    return m;
}

/* Rebuild chain words and orders for all pairs (y,c) with c <= c0 from T (frontier start). */
static inline void st_rebuild(TH St *s, int c0) {
    st_types(s);
    for (int c = 2; c <= c0; c++) {
        for (int y = 0; y < c; y++) {
            u32 Am = s->T[PI(y, c)];
            u32 ncap[CAPW], ncup[CUPW];
#if CONSTRAINED
            u32 my = (1u << y) - 1u;
            u32 cu[8], ca[8];
            for (int t = 0; t < 8; t++) { cu[t] = 0u; ca[t] = 0u; }
            cu[3] = Am;
            ca[3] = (~Am) & my;
            for (u32 r = Am; r; r &= r - 1u) {
                int P = PI(CTZ(r), y);
                for (int t = 4; t <= B - 1; t++) cu[t] |= cupw(s, P, t - 1);
            }
            for (u32 r = (~Am) & my; r; r &= r - 1u) {
                int P = PI(CTZ(r), y);
                for (int t = 4; t <= A - 1; t++) ca[t] |= capw(s, P, t - 1);
            }
            for (int t = 3; t <= A - 1; t++) ncap[t - 3] = ca[t];
            for (int t = 3; t <= B - 1; t++) ncup[t - 3] = cu[t];
#endif
            /* position of y in c's order = number of predecessors among 0..y-1 = popcount(Am) */
            st_commit(s, c, y, POPC(Am), Am, ncap, ncup);
        }
    }
}

/* Counters returned by a run. */
typedef struct {
    u64 nodes;      /* successful insertions (search-tree nodes below the start) */
    u64 tries;      /* insertion positions tested */
    u64 sols;       /* complete leaves (point cend finished) */
    u64 done;       /* 1 if the subtree is exhausted */
} Ctr;

/* Resumable DFS cursor, kept beside the state. */
typedef struct {
    int c0, cend, c, y;
} Cur;

/* Start the subtree below "points 0..c0 complete" (c0 >= 1); leaves are "point cend complete". */
static inline void st_begin(TH St *s, TH Cur *k, int c0, int cend) {
    k->c0 = c0; k->cend = cend; k->c = c0 + 1; k->y = 0;
    s->np[PI(0, k->c)] = 0;
    st_acc_step(s, k->c, 0);
}

/* Run until the subtree is exhausted, `budget` nodes were added (0 = unlimited), or (if
 * stop_at_sol) a leaf is reached; then s->T holds the leaf's triples.  Resumable: call again with
 * the same cursor.  Counters accumulate into *r. */
static inline void st_run(TH St *s, TH Cur *k, TH Ctr *r, u64 budget, int stop_at_sol) {
    int c = k->c, y = k->y, c0 = k->c0, cend = k->cend;
    u64 n0 = r->nodes;
    if (r->done) return;
    for (;;) {
        int L = PI(y, c);
        int p = s->np[L];
        u32 Am = st_prefix(s, c, p);
        u32 ncap[CAPW], ncup[CUPW];
        int ok = 0;
        while (p <= y) {
            r->tries++;
            if (st_check(s, c, y, Am, ncap, ncup)) { ok = 1; break; }
            if (p < y) Am |= 1u << s->ord[c * N + p];
            p++;
        }
        if (ok) {
            s->np[L] = (u8)(p + 1);
            st_commit(s, c, y, p, Am, ncap, ncup);
            r->nodes++;
            int leaf = 0;
            if (y + 1 < c) {
                y++;
                st_acc_step(s, c, y);
                s->np[PI(y, c)] = 0;
            } else if (c < cend) {
                ON_POINT(c);
                c++;
                y = 0;
                st_acc_step(s, c, 0);
                s->np[PI(0, c)] = 0;
            } else {
                leaf = 1;
                ON_POINT(c);
                r->sols++;
                st_uncommit(s, c, y, p);   /* stay on this level; T keeps the leaf */
            }
            if ((leaf && stop_at_sol) || (budget && r->nodes - n0 >= budget)) {
                k->c = c; k->y = y;
                return;
            }
            continue;
        }
        /* level exhausted: backtrack */
        if (y > 0) {
            y--;
        } else {
            if (c == c0 + 1) { r->done = 1; k->c = c; k->y = y; return; }
            c--;
            y = c - 1;
            st_acc_rebuild(s, c, y);
        }
        st_uncommit(s, c, y, s->np[PI(y, c)] - 1);
    }
}
