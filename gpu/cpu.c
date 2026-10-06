/* cpu.c - CPU reference for dfs.h (single thread).  Build: see gpu/build.sh (one binary per
 * instance, -DN -DK -DA -DB).
 *
 *   enum-<tag> count [c0]          exhaust the tree; print JSON with per-point counts, nodes, rate
 *   enum-<tag> solve               first full solution, as an es7 witness JSON (es7 check format)
 *   enum-<tag> frontier c0 FILE    write every partial solution "points 0..c0 complete" (T words)
 *   enum-<tag> knuth PROBES SEED   Knuth random-probe estimate of the tree size
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <math.h>
static unsigned long long g_lc[64];
#define ON_POINT(c) (g_lc[(c)]++)
#include "dfs.h"

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}

static St S;

static void print_counts(void) {
    printf("\"points\": [");
    for (int c = 2; c < N; c++) printf("%s%llu", c > 2 ? ", " : "", g_lc[c]);
    printf("]");
}

static void signs(void) {
    for (int a = 0; a < N; a++)
        for (int b = a + 1; b < N; b++)
            for (int c = b + 1; c < N; c++) putchar((S.T[PI(b, c)] >> a) & 1u ? '+' : '-');
}
static void witness(void) {
    printf("{\"k\": %d, \"a\": %d, \"b\": %d, \"n\": %d, \"witness\": \"", K, A, B, N);
    signs();
    printf("\"}\n");
}

/* Knuth estimator: walk a random root-to-leaf path, multiplying branching factors. */
static unsigned long long rng;
static unsigned long long rnd(void) {
    rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
    return rng;
}
static void knuth(long probes, unsigned long long seed) {
    rng = seed * 2654435761ULL + 88172645463325252ULL;
    double sum = 0, sum2 = 0, tsum = 0, maxw = 0;
    double lvl[64] = {0};
    int leaves = 0;
    for (long pr = 0; pr < probes; pr++) {
        memset(&S, 0, sizeof S);
        st_types(&S);
        double w = 1, est = 0, test = 0;
        int c = 2, y = 0;
        st_acc_step(&S, c, 0);
        for (;;) {
            u32 Am = 0, ncap[CAPW], ncup[CUPW];
            int okp[34], nok = 0;
            for (int p = 0; p <= y; p++) {
                if (st_check(&S, c, y, Am, ncap, ncup)) okp[nok++] = p;
                if (p < y) Am |= 1u << S.ord[c * N + p];
            }
            test += w * (y + 1);
            if (!nok) break;
            int p = okp[rnd() % nok];
            Am = st_prefix(&S, c, p);
            st_check(&S, c, y, Am, ncap, ncup);
            st_commit(&S, c, y, p, Am, ncap, ncup);
            w *= nok;
            est += w;
            if (y + 1 < c) { y++; st_acc_step(&S, c, y); }
            else { lvl[c] += w; if (c + 1 < N) { c++; y = 0; st_acc_step(&S, c, 0); } else { leaves++; break; } }
        }
        sum += est; sum2 += est * est; tsum += test;
        if (est > maxw) maxw = est;
    }
    double m = sum / probes, sd = sqrt(sum2 / probes - m * m);
    printf("{\"N\": %d, \"K\": %d, \"A\": %d, \"B\": %d, \"probes\": %ld, \"seed\": %llu, "
           "\"nodes_est\": %.6e, \"nodes_se\": %.6e, \"tries_est\": %.6e, \"max_probe\": %.6e, "
           "\"full_leaves_hit\": %d, \"points_est\": [",
           N, K, A, B, probes, seed, m, sd / sqrt((double)probes), tsum / probes, maxw, leaves);
    for (int c = 2; c < N; c++) printf("%s%.4e", c > 2 ? ", " : "", lvl[c] / probes);
    printf("]}\n");
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: see header\n"); return 2; }
    memset(&S, 0, sizeof S);
    st_types(&S);
    Cur k;
    Ctr r = {0, 0, 0, 0};
    if (!strcmp(argv[1], "count")) {
        int c0 = 1;
        st_begin(&S, &k, c0, N - 1);
        double t0 = now();
        st_run(&S, &k, &r, 0, 0);
        double dt = now() - t0;
        printf("{\"N\": %d, \"K\": %d, \"A\": %d, \"B\": %d, \"result\": \"%s\", \"sols\": %llu, "
               "\"nodes\": %llu, \"tries\": %llu, \"seconds\": %.3f, \"nodes_per_s\": %.4e, ",
               N, K, A, B, r.sols ? "SAT" : "UNSAT", (unsigned long long)r.sols,
               (unsigned long long)r.nodes, (unsigned long long)r.tries, dt, r.nodes / (dt > 0 ? dt : 1e-9));
        print_counts();
        printf("}\n");
        return 0;
    }
    if (!strcmp(argv[1], "solve")) {
        st_begin(&S, &k, 1, N - 1);
        st_run(&S, &k, &r, 0, 1);
        if (!r.sols) { printf("{\"result\": \"UNSAT\"}\n"); return 0; }
        witness();
        return 0;
    }
    if (!strcmp(argv[1], "dump")) {   /* every full solution, one sign string per line */
        st_begin(&S, &k, 1, N - 1);
        for (;;) {
            st_run(&S, &k, &r, 0, 1);
            if (r.done) break;
            signs();
            putchar('\n');
        }
        return 0;
    }
    if (!strcmp(argv[1], "frontier")) {
        int c0 = atoi(argv[2]);
        FILE *f = fopen(argv[3], "wb");
        int np0 = (c0 + 1) * c0 / 2;
        st_begin(&S, &k, 1, c0);
        double t0 = now();
        long cnt = 0;
        for (;;) {
            st_run(&S, &k, &r, 0, 1);
            if (r.done) break;
            fwrite(S.T, sizeof(u32), np0, f);
            cnt++;
        }
        fclose(f);
        printf("{\"c0\": %d, \"frontier\": %ld, \"words\": %d, \"nodes\": %llu, \"seconds\": %.3f}\n",
               c0, cnt, np0, (unsigned long long)r.nodes, now() - t0);
        return 0;
    }
    if (!strcmp(argv[1], "knuth")) {
        knuth(atol(argv[2]), strtoull(argv[3], 0, 10));
        return 0;
    }
    if (!strcmp(argv[1], "sub")) {   /* exhaust each frontier state on CPU (reference for gpu) */
        int c0 = atoi(argv[2]);
        FILE *f = fopen(argv[3], "rb");
        int np0 = (c0 + 1) * c0 / 2;
        static u32 buf[NP];
        double t0 = now();
        long cnt = 0;
        while (fread(buf, sizeof(u32), np0, f) == (size_t)np0) {
            memset(&S, 0, sizeof S);
            memcpy(S.T, buf, np0 * sizeof(u32));
            st_rebuild(&S, c0);
            Cur kk;
            st_begin(&S, &kk, c0, N - 1);
            st_run(&S, &kk, &r, 0, 0);
            r.done = 0;
            cnt++;
        }
        double dt = now() - t0;
        printf("{\"N\": %d, \"subtrees\": %ld, \"sols\": %llu, \"nodes\": %llu, \"tries\": %llu, "
               "\"seconds\": %.3f, \"nodes_per_s\": %.4e}\n", N, cnt, (unsigned long long)r.sols,
               (unsigned long long)r.nodes, (unsigned long long)r.tries, dt, r.nodes / (dt > 0 ? dt : 1e-9));
        return 0;
    }
    return 2;
}
