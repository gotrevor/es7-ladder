/* host_cnf.h - host-side loading for dpll_core.h: DIMACS -> flat clause arrays + occurrence
 * lists, cube file -> fixed-width unit blocks, decision order.  Shared by dpllg.c (CPU) and
 * gpu.m (Metal host).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct {
    int nv, nc, nunits, nord, ncubes, ncube, npts;   /* ncube = literals per cube (max; padded) */
    int32_t *lits; uint32_t *cstart, *ostart; int32_t *occ;
    int32_t *units, *ord, *cubes;
} Cnf;

static double hc_now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }

static int hc_lit_idx(int l) { return l > 0 ? 2 * l : -2 * l + 1; }

/* order: "lex" | "point" | "span" (es7's consecutive_middle_out) over the C(n,3) o-variables */
static void hc_order(Cnf *f, const char *mode) {
    /* the o-variables are 1..C(n,3); n must be passed via f->npts */
    int n = f->npts, no;
    if (n <= 0) { n = 3; while ((n + 1) * n * (n - 1) / 6 <= f->nv) n++; }
    no = n * (n - 1) * (n - 2) / 6;
    int *idx = malloc(sizeof(int) * (n + 1) * (n + 1) * (n + 1)), id = 1;
    for (int a = 1; a <= n; a++) for (int b = a + 1; b <= n; b++) for (int c = b + 1; c <= n; c++) idx[(a * (n + 1) + b) * (n + 1) + c] = id++;
    f->ord = malloc(sizeof(int32_t) * no);
    f->nord = 0;
    if (!strcmp(mode, "lex")) {
        for (int v = 1; v <= no; v++) f->ord[f->nord++] = v;
    } else if (!strcmp(mode, "point")) {
        for (int c = 3; c <= n; c++) for (int b = 1; b < c; b++) for (int a = b - 1; a >= 1; a--) f->ord[f->nord++] = idx[(a * (n + 1) + b) * (n + 1) + c];
    } else {
        for (int sp = 2; sp < n; sp++) {
            int tmp[64], nt = 0;
            for (int a = 1; a + sp <= n; a++) tmp[nt++] = a;
            for (int i = 0; i < nt; i++) for (int j = i + 1; j < nt; j++) {
                int di = abs(2 * tmp[i] + sp - (1 + n)), dj = abs(2 * tmp[j] + sp - (1 + n));
                if (dj < di || (dj == di && tmp[j] < tmp[i])) { int t = tmp[i]; tmp[i] = tmp[j]; tmp[j] = t; }
            }
            for (int i = 0; i < nt; i++) { int a = tmp[i], c = a + sp; for (int b = a + 1; b < c; b++) f->ord[f->nord++] = idx[(a * (n + 1) + b) * (n + 1) + c]; }
        }
    }
    free(idx);
}

/* `n_o` is unknown to DIMACS; hc_order assumes the encoder numbers the o-variables first. */
static int hc_load(Cnf *f, const char *cnf, const char *cubefile, const char *order) {
    FILE *fp = fopen(cnf, "r");
    if (!fp) return 0;
    char line[1 << 16];
    while (fgets(line, sizeof line, fp)) if (line[0] == 'p') { sscanf(line, "p cnf %d %d", &f->nv, &f->nc); break; }
    int cap = 1 << 20, nl = 0, ci = 0, x, cur = 0;
    int32_t *L = malloc(cap * sizeof(int32_t));
    uint32_t *cs = malloc((f->nc + 1) * sizeof(uint32_t));
    f->units = malloc(sizeof(int32_t) * (f->nv + 1));
    f->nunits = 0;
    int keep = 0;
    cs[0] = 0;
    while (fscanf(fp, "%d", &x) == 1) {
        if (nl + 2 >= cap) { cap *= 2; L = realloc(L, cap * sizeof(int32_t)); }
        if (x == 0) {
            if (cur == 1) { f->units[f->nunits++] = L[nl - 1]; nl--; }   /* units go to the unit list */
            else { keep++; cs[keep] = nl; }
            cur = 0; ci++;
        } else { L[nl++] = x; cur++; }
    }
    fclose(fp);
    f->nc = keep;
    f->lits = L; f->cstart = cs;
    /* occurrence lists by literal index */
    int nli = 2 * f->nv + 2;
    f->ostart = calloc(nli + 1, sizeof(uint32_t));
    for (int c = 0; c < f->nc; c++) for (uint32_t m = cs[c]; m < cs[c + 1]; m++) f->ostart[hc_lit_idx(L[m]) + 1]++;
    for (int i = 0; i < nli; i++) f->ostart[i + 1] += f->ostart[i];
    f->occ = malloc(sizeof(int32_t) * (f->ostart[nli] + 1));
    uint32_t *fill = malloc(sizeof(uint32_t) * nli);
    memcpy(fill, f->ostart, sizeof(uint32_t) * nli);
    for (int c = 0; c < f->nc; c++) for (uint32_t m = cs[c]; m < cs[c + 1]; m++) f->occ[fill[hc_lit_idx(L[m])]++] = c;
    free(fill);
    /* cubes: one line each; padded by repeating the first literal */
    f->ncubes = 0; f->ncube = 0;
    int ccap = 1024;
    f->cubes = NULL;
    int32_t *rows = malloc(sizeof(int32_t) * ccap * 64);
    int *rl = malloc(sizeof(int) * ccap);
    FILE *cf = cubefile && strcmp(cubefile, "-") ? fopen(cubefile, "r") : NULL;
    if (cf) {
        while (fgets(line, sizeof line, cf)) {
            if (line[0] == '{' || line[0] == '\n') continue;
            if (f->ncubes == ccap) { ccap *= 2; rows = realloc(rows, sizeof(int32_t) * ccap * 64); rl = realloc(rl, sizeof(int) * ccap); }
            int k = 0, off = 0, used;
            while (k < 64 && sscanf(line + off, "%d%n", &x, &used) == 1) { if (x) rows[f->ncubes * 64 + k++] = x; off += used; }
            rl[f->ncubes] = k;
            if (k > f->ncube) f->ncube = k;
            f->ncubes++;
        }
        fclose(cf);
    }
    if (f->ncubes == 0) { rl[0] = 0; f->ncubes = 1; }
    f->cubes = malloc(sizeof(int32_t) * (f->ncubes * f->ncube + 1));
    for (int i = 0; i < f->ncubes; i++)
        for (int k = 0; k < f->ncube; k++)
            f->cubes[i * f->ncube + k] = rows[i * 64 + (k < rl[i] ? k : 0)];   /* pad: repeat a literal */
    free(rows); free(rl);
    hc_order(f, order);
    return 1;
}
