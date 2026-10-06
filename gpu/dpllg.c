/* dpllg.c - CPU reference driver for dpll_core.h (the code the GPU kernel runs).
 *   dpllg CNF NPTS CUBES|- ORDER TIMEOUT_S
 * Runs one learning-free DPLL search per cube, round-robin in 4096-decision slices, single
 * thread.  Prints one JSON line: verdict (UNSAT iff every cube UNSAT, SAT if any cube SAT),
 * counts, decisions/propagations per second. */
#include "dpll_core.h"
#include "host_cnf.h"

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage: dpllg CNF NPTS CUBES|- ORDER TIMEOUT_S\n"); return 2; }
    Cnf f; memset(&f, 0, sizeof f);
    f.npts = atoi(argv[2]);
    if (!hc_load(&f, argv[1], argv[3], argv[4])) { fprintf(stderr, "cannot read %s\n", argv[1]); return 2; }
    double timeout = atof(argv[5]);
    int NT = f.ncubes;
    Hdr h = {f.nv, f.nc, f.nord, f.nunits, f.ncube, NT};
    Sc *sc = calloc(NT, sizeof(Sc));
    i8 *val = calloc((size_t)(f.nv + 1) * NT, 1);
    i32 *trail = calloc((size_t)(f.nv + 1) * NT, sizeof(i32));
    i32 *dpos = calloc((size_t)(f.nord + 1) * NT, sizeof(i32));
    i32 *dtr = calloc((size_t)(f.nord + 1) * NT, sizeof(i32));
    i8 *dpol = calloc((size_t)(f.nord + 1) * NT, 1);
    double t0 = hc_now();
    int left = NT, timedout = 0;
    while (left) {
        left = 0;
        for (int t = 0; t < NT; t++) {
            dp_run(t, 4096, &h, f.lits, f.cstart, f.ostart, f.occ, f.ord, f.units, f.cubes, sc, val, trail, dpos, dtr, dpol);
            if (sc[t].status == ST_RUN || sc[t].status == ST_INIT) left++;
        }
        if (left && hc_now() - t0 > timeout) { timedout = 1; break; }
    }
    double dt = hc_now() - t0;
    unsigned long long dec = 0, con = 0, pr = 0, rd = 0, vi = 0; int nsat = 0, nunsat = 0;
    for (int t = 0; t < NT; t++) { dec += sc[t].decisions; con += sc[t].conflicts; pr += sc[t].props; rd += sc[t].rounds; vi += sc[t].visits; nsat += sc[t].status == ST_SAT; nunsat += sc[t].status == ST_UNSAT; }
    printf("{\"engine\": \"cpu\", \"result\": \"%s\", \"cubes\": %d, \"unsat_cubes\": %d, \"sat_cubes\": %d, "
           "\"decisions\": %llu, \"conflicts\": %llu, \"propagations\": %llu, \"seconds\": %.3f, "
           "\"decisions_per_s\": %.4e, \"props_per_s\": %.4e, \"rounds\": %llu, \"clause_visits\": %llu, \"clauses\": %d}\n",
           nsat ? "SAT" : (timedout ? "TIMEOUT" : "UNSAT"), NT, nunsat, nsat, dec, con, pr, dt, dec / dt, pr / dt, rd, vi, f.nc);
    return 0;
}
