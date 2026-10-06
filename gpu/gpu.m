/* gpu.m - Metal host for the learning-free DPLL of dpll_core.h: one GPU thread per cube.
 *   gpu CNF NPTS CUBES|- ORDER TIMEOUT_S [BUDGET]
 * Compiles dpll_core.h at runtime (no offline Metal toolchain needed), keeps every search's state
 * in shared (unified) memory, and relaunches the kernel with BUDGET decisions per search per launch
 * (default 64) so no single command buffer runs long enough to trip the GPU watchdog.  Same JSON
 * line as dpllg, with "engine": "gpu". */
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include "dpll_core.h"
#include "host_cnf.h"

static NSString *kernelSource(const char *dir) {
    NSString *path = [NSString stringWithFormat:@"%s/dpll_core.h", dir];
    NSString *core = [NSString stringWithContentsOfFile:path encoding:NSUTF8StringEncoding error:nil];
    if (!core) { fprintf(stderr, "cannot read %s\n", path.UTF8String); exit(2); }
    return [NSString stringWithFormat:@"#include <metal_stdlib>\n#define GPU_MSL 1\n%@\n"
        "kernel void dpll_k(device const Hdr *h [[buffer(0)]], device const i32 *lits [[buffer(1)]],"
        " device const u32 *cstart [[buffer(2)]], device const u32 *ostart [[buffer(3)]],"
        " device const i32 *occ [[buffer(4)]], device const i32 *ord [[buffer(5)]],"
        " device const i32 *units [[buffer(6)]], device const i32 *cubes [[buffer(7)]],"
        " device Sc *sc [[buffer(8)]], device i8 *val [[buffer(9)]], device i32 *trail [[buffer(10)]],"
        " device i32 *dpos [[buffer(11)]], device i32 *dtr [[buffer(12)]], device i8 *dpol [[buffer(13)]],"
        " constant ulong &budget [[buffer(14)]], uint tid [[thread_position_in_grid]]) {\n"
        "  if ((int)tid < h->NT) dp_run(tid, budget, h, lits, cstart, ostart, occ, ord, units, cubes, sc, val, trail, dpos, dtr, dpol);\n"
        "}\n", core];
}

int main(int argc, char **argv) {
    @autoreleasepool {
        if (argc < 6) { fprintf(stderr, "usage: gpu CNF NPTS CUBES|- ORDER TIMEOUT_S [BUDGET]\n"); return 2; }
        Cnf f; memset(&f, 0, sizeof f);
        f.npts = atoi(argv[2]);
        if (!hc_load(&f, argv[1], argv[3], argv[4])) { fprintf(stderr, "cannot read %s\n", argv[1]); return 2; }
        double timeout = atof(argv[5]);
        uint64_t budget = argc > 6 ? strtoull(argv[6], 0, 10) : 64;
        char dir[4096]; strncpy(dir, argv[0], sizeof dir - 1); dir[sizeof dir - 1] = 0;
        char *sl = strrchr(dir, '/'); if (sl) *sl = 0; else strcpy(dir, ".");
        strncat(dir, "/..", sizeof dir - strlen(dir) - 1);   /* binary lives in gpu/bin */

        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        NSError *err = nil;
        MTLCompileOptions *opt = [MTLCompileOptions new];
        id<MTLLibrary> lib = [dev newLibraryWithSource:kernelSource(dir) options:opt error:&err];
        if (!lib) { fprintf(stderr, "metal compile: %s\n", err.localizedDescription.UTF8String); return 2; }
        id<MTLComputePipelineState> ps = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"dpll_k"] error:&err];
        if (!ps) { fprintf(stderr, "pipeline: %s\n", err.localizedDescription.UTF8String); return 2; }
        id<MTLCommandQueue> q = [dev newCommandQueue];

        int NT = f.ncubes;
        Hdr h = {f.nv, f.nc, f.nord, f.nunits, f.ncube, NT};
        MTLResourceOptions sh = MTLResourceStorageModeShared;
#define BUF(ptr, bytes) [dev newBufferWithBytes:(ptr) length:((bytes) ? (bytes) : 4) options:sh]
#define ZBUF(bytes) [dev newBufferWithLength:(bytes) options:sh]
        id<MTLBuffer> bh = BUF(&h, sizeof h);
        id<MTLBuffer> bl = BUF(f.lits, sizeof(i32) * f.cstart[f.nc]);
        id<MTLBuffer> bcs = BUF(f.cstart, sizeof(u32) * (f.nc + 1));
        id<MTLBuffer> bos = BUF(f.ostart, sizeof(u32) * (2 * f.nv + 3));
        id<MTLBuffer> boc = BUF(f.occ, sizeof(i32) * (f.ostart[2 * f.nv + 2] + 1));
        id<MTLBuffer> bord = BUF(f.ord, sizeof(i32) * f.nord);
        id<MTLBuffer> bun = BUF(f.units, sizeof(i32) * (f.nunits + 1));
        id<MTLBuffer> bcu = BUF(f.cubes, sizeof(i32) * (f.ncubes * f.ncube + 1));
        id<MTLBuffer> bsc = ZBUF(sizeof(Sc) * NT);
        id<MTLBuffer> bval = ZBUF((size_t)(f.nv + 1) * NT);
        id<MTLBuffer> btr = ZBUF((size_t)(f.nv + 1) * NT * 4);
        id<MTLBuffer> bdp = ZBUF((size_t)(f.nord + 1) * NT * 4);
        id<MTLBuffer> bdt = ZBUF((size_t)(f.nord + 1) * NT * 4);
        id<MTLBuffer> bdl = ZBUF((size_t)(f.nord + 1) * NT);
        Sc *sc = (Sc *)bsc.contents;
        NSUInteger tg = ps.maxTotalThreadsPerThreadgroup; if (tg > 64) tg = 64;
        double t0 = hc_now();
        int left = NT, timedout = 0, launches = 0;
        double gpu_s = 0;
        while (left) {
            id<MTLCommandBuffer> cb = [q commandBuffer];
            id<MTLComputeCommandEncoder> e = [cb computeCommandEncoder];
            [e setComputePipelineState:ps];
            id<MTLBuffer> bs[] = {bh, bl, bcs, bos, boc, bord, bun, bcu, bsc, bval, btr, bdp, bdt, bdl};
            for (int i = 0; i < 14; i++) [e setBuffer:bs[i] offset:0 atIndex:i];
            [e setBytes:&budget length:sizeof budget atIndex:14];
            [e dispatchThreads:MTLSizeMake(NT, 1, 1) threadsPerThreadgroup:MTLSizeMake(tg, 1, 1)];
            [e endEncoding];
            [cb commit];
            [cb waitUntilCompleted];
            if (cb.error) { fprintf(stderr, "gpu error: %s\n", cb.error.localizedDescription.UTF8String); return 3; }
            gpu_s += cb.GPUEndTime - cb.GPUStartTime;
            launches++;
            left = 0;
            for (int t = 0; t < NT; t++) if (sc[t].status == ST_RUN || sc[t].status == ST_INIT) left++;
            if (left && hc_now() - t0 > timeout) { timedout = 1; break; }
        }
        double dt = hc_now() - t0;
        unsigned long long dec = 0, con = 0, pr = 0, rd = 0, vi = 0; int nsat = 0, nunsat = 0;
        for (int t = 0; t < NT; t++) { dec += sc[t].decisions; con += sc[t].conflicts; pr += sc[t].props; rd += sc[t].rounds; vi += sc[t].visits; nsat += sc[t].status == ST_SAT; nunsat += sc[t].status == ST_UNSAT; }
        printf("{\"engine\": \"gpu\", \"result\": \"%s\", \"cubes\": %d, \"unsat_cubes\": %d, \"sat_cubes\": %d, "
               "\"decisions\": %llu, \"conflicts\": %llu, \"propagations\": %llu, \"seconds\": %.3f, \"gpu_seconds\": %.3f, "
               "\"launches\": %d, \"decisions_per_s\": %.4e, \"props_per_s\": %.4e, \"unfinished\": %d, \"rounds\": %llu, \"clause_visits\": %llu, \"sc_bytes\": %d}\n",
               nsat ? "SAT" : (timedout ? "TIMEOUT" : "UNSAT"), NT, nunsat, nsat, dec, con, pr, dt, gpu_s, launches,
               dec / dt, pr / dt, left, rd, vi, (int)sizeof(Sc));
    }
    return 0;
}
