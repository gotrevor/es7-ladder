/* dpll.c - learning-free DPLL with unit propagation, the most GPU-shaped complete solver.
 *
 * It is the algorithm a lockstep GPU thread could run (fixed decision order, chronological
 * backtracking, 2-watched-literal propagation, no clause learning, no restarts).  It runs on the
 * CPU here because the question it answers is algorithmic: how many decisions does the
 * learning-free search need, compared with cadical's wall time on the same CNF?
 *
 *   dpll CNF ORDER TIMEOUT_S [N_O_VARS]
 *     ORDER = lex   decide o-variables 1..N_O_VARS in index order (the encoder's lex triple order)
 *           = point decide triples (a,b,c) by c, then b, then a (point-by-point, like enum)
 *           = file:PATH  whitespace-separated variable indices
 *   Polarity: false first (cadical's --phase=false).  Once every decision variable is set without
 *   conflict, the remaining (auxiliary, one-way-defined) variables are completed by propagation
 *   plus "unforced = false", which satisfies every clause of the es7 encoding; this is re-checked.
 *   Prints one JSON line: result SAT/UNSAT/TIMEOUT, decisions, conflicts, propagations, seconds.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int nv, nc;
static int *cls_start, *cls_len, *lits;     /* clause literal storage */
static int **wl, *wn, *wcap;                /* watch lists, index lit2idx */
static signed char *val;                    /* var -> -1 false, 0 unassigned, 1 true */
static int *trail, ntrail, *qhead_at;
static long long props, conflicts, decisions;

static inline int L2I(int l) { return l > 0 ? 2 * l : -2 * l + 1; }
static inline int lval(int l) { int v = val[abs(l)]; return l > 0 ? v : -v; }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }

static void watch(int l, int c) {
    int i = L2I(l);
    if (wn[i] == wcap[i]) { wcap[i] = wcap[i] ? 2 * wcap[i] : 4; wl[i] = realloc(wl[i], wcap[i] * sizeof(int)); }
    wl[i][wn[i]++] = c;
}

static void assign(int l) { val[abs(l)] = l > 0 ? 1 : -1; trail[ntrail++] = l; }

/* propagate from trail position q; returns 0 on conflict */
static int propagate(int q) {
    while (q < ntrail) {
        int fl = -trail[q++];                 /* this literal became false */
        int i = L2I(fl);
        int *ws = wl[i], n = wn[i], j = 0, k;
        for (k = 0; k < n; k++) {
            int c = ws[k];
            int *cl = lits + cls_start[c];
            if (cl[0] == fl) { cl[0] = cl[1]; cl[1] = fl; }
            if (lval(cl[0]) == 1) { ws[j++] = c; continue; }
            int found = 0;
            for (int m = 2; m < cls_len[c]; m++)
                if (lval(cl[m]) != -1) {
                    cl[1] = cl[m]; cl[m] = fl; watch(cl[1], c); found = 1; break;
                }
            if (found) continue;
            ws[j++] = c;
            if (lval(cl[0]) == -1) {          /* conflict */
                for (k++; k < n; k++) ws[j++] = ws[k];
                wn[i] = j;
                return 0;
            }
            if (lval(cl[0]) == 0) { assign(cl[0]); props++; }
        }
        wn[i] = j;
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: dpll CNF ORDER TIMEOUT_S [N_O_VARS]\n"); return 2; }
    FILE *f = fopen(argv[1], "r");
    char line[1 << 16];
    int cap = 1 << 20, nl = 0, ci = 0;
    while (fgets(line, sizeof line, f)) {
        if (line[0] == 'p') { sscanf(line, "p cnf %d %d", &nv, &nc); break; }
    }
    cls_start = malloc(nc * sizeof(int)); cls_len = malloc(nc * sizeof(int));
    lits = malloc(cap * sizeof(int));
    int x, cur = 0;
    cls_start[0] = 0;
    while (fscanf(f, "%d", &x) == 1) {
        if (nl == cap) { cap *= 2; lits = realloc(lits, cap * sizeof(int)); }
        if (x == 0) { cls_len[ci] = cur; ci++; if (ci < nc) cls_start[ci] = nl; cur = 0; }
        else { lits[nl++] = x; cur++; }
    }
    fclose(f);
    val = calloc(nv + 1, 1); trail = malloc((nv + 1) * sizeof(int));
    wl = calloc(2 * nv + 2, sizeof(int *)); wn = calloc(2 * nv + 2, sizeof(int)); wcap = calloc(2 * nv + 2, sizeof(int));
    double timeout = atof(argv[3]);
    int no = argc > 4 ? atoi(argv[4]) : 0;
    /* units and watches */
    int ok = 1;
    for (int c = 0; c < nc; c++) {
        if (cls_len[c] == 1) {
            int l = lits[cls_start[c]];
            if (lval(l) == -1) ok = 0; else if (lval(l) == 0) assign(l);
        } else { watch(lits[cls_start[c]], c); watch(lits[cls_start[c] + 1], c); }
    }
    /* decision order */
    int *ord = malloc((nv + 1) * sizeof(int)), nord = 0;
    if (!strcmp(argv[2], "lex")) { for (int v = 1; v <= no; v++) ord[nord++] = v; }
    else if (!strcmp(argv[2], "point") || !strcmp(argv[2], "span")) {
        int n = 3; while (n * (n - 1) * (n - 2) / 6 < no) n++;
        /* lex index of (a,b,c), 1-based points: count combos */
        int *idx = malloc((n + 1) * (n + 1) * (n + 1) * sizeof(int)), id = 1;
        for (int a = 1; a <= n; a++) for (int b = a + 1; b <= n; b++) for (int c = b + 1; c <= n; c++) idx[(a * (n + 1) + b) * (n + 1) + c] = id++;
        if (argv[2][0] == 'p') {
            for (int c = 3; c <= n; c++) for (int b = 1; b < c; b++) for (int a = b - 1; a >= 1; a--) ord[nord++] = idx[(a * (n + 1) + b) * (n + 1) + c];
        } else {   /* the encoder's consecutive_middle_out: span c-a ascending, centre middle-out, then a */
            for (int sp = 2; sp < n; sp++) {
                int tmp[4096], nt = 0;
                for (int a = 1; a + sp <= n; a++) tmp[nt++] = a;
                /* sort a by (|a + sp/2 - mid|, a), mid = (1+n)/2; compare doubled values */
                for (int i = 0; i < nt; i++) for (int j = i + 1; j < nt; j++) {
                    int di = abs(2 * tmp[i] + sp - (1 + n)), dj = abs(2 * tmp[j] + sp - (1 + n));
                    if (dj < di || (dj == di && tmp[j] < tmp[i])) { int t = tmp[i]; tmp[i] = tmp[j]; tmp[j] = t; }
                }
                for (int i = 0; i < nt; i++) { int a = tmp[i], c = a + sp; for (int b = a + 1; b < c; b++) ord[nord++] = idx[(a * (n + 1) + b) * (n + 1) + c]; }
            }
        }
    } else if (!strncmp(argv[2], "file:", 5)) {
        FILE *g = fopen(argv[2] + 5, "r");
        while (fscanf(g, "%d", &x) == 1) ord[nord++] = x;
        fclose(g);
    }
    double t0 = now();
    const char *res = "UNSAT";
    /* chronological DPLL: stack of (decision position in ord, trail size, polarity tried) */
    int *dpos = malloc((nord + 1) * sizeof(int)), *dtr = malloc((nord + 1) * sizeof(int));
    signed char *dpol = malloc(nord + 1);
    int depth = 0, pos = 0;
    if (ok) ok = propagate(0);
    if (!ok) goto done;
    for (;;) {
        if ((decisions & 4095) == 0 && now() - t0 > timeout) { res = "TIMEOUT"; break; }
        while (pos < nord && val[ord[pos]]) pos++;
        if (pos == nord) {
            /* complete: unforced aux = false, then verify every clause */
            for (int v = 1; v <= nv; v++) if (!val[v]) val[v] = -1;
            int good = 1;
            for (int c = 0; c < nc && good; c++) {
                int s = 0;
                for (int m = 0; m < cls_len[c]; m++) if (lval(lits[cls_start[c] + m]) == 1) { s = 1; break; }
                good = s;
            }
            res = good ? "SAT" : "BADMODEL";
            break;
        }
        dpos[depth] = pos; dtr[depth] = ntrail; dpol[depth] = -1; depth++;
        decisions++;
        int q = ntrail;
        assign(-ord[pos]);
        while (!propagate(q)) {
            conflicts++;
            /* backtrack to the deepest decision with an untried polarity */
            while (depth > 0 && dpol[depth - 1] == 1) depth--;
            if (depth == 0) goto done;
            int d = depth - 1;
            while (ntrail > dtr[d]) val[abs(trail[--ntrail])] = 0;
            dpol[d] = 1;
            pos = dpos[d];
            q = ntrail;
            assign(ord[pos]);
        }
    }
done:
    printf("{\"result\": \"%s\", \"decisions\": %lld, \"conflicts\": %lld, \"propagations\": %lld, "
           "\"seconds\": %.3f, \"order\": \"%s\"}\n", res, decisions, conflicts, props, now() - t0, argv[2]);
    return 0;
}
