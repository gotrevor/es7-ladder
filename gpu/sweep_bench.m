/* sweep_bench.m - ceiling for a dense, bit-sliced, lockstep propagator (docs/GPU.md §4b).
 *   sweep_bench CNF BUNDLES SWEEPS
 * Each bundle holds 32 independent searches as bitplanes (Tm[v], Fm[v]: lanes where v is
 * true/false), here filled with a random ~50% partial assignment.  One sweep evaluates every
 * clause for all 32 lanes (unit / conflict masks) and ORs implied literals into the planes with
 * atomics, one GPU thread per (bundle, clause).  Prints clause-lane-word evaluations per second,
 * i.e. the throughput a dense GPU unit-propagation round could reach on this CNF. */
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <stdint.h>
#include "host_cnf.h"

static const char *SRC =
"#include <metal_stdlib>\n using namespace metal;\n"
"kernel void sweep(device const int *lits [[buffer(0)]], device const uint *cs [[buffer(1)]],"
" device atomic_uint *T [[buffer(2)]], device atomic_uint *F [[buffer(3)]], device atomic_uint *confl [[buffer(4)]],"
" constant uint &nc [[buffer(5)]], constant uint &nv1 [[buffer(6)]], uint2 g [[thread_position_in_grid]]) {\n"
"  uint c = g.x, b = g.y; if (c >= nc) return;\n"
"  device atomic_uint *Tb = T + b * nv1; device atomic_uint *Fb = F + b * nv1;\n"
"  uint s = cs[c], e = cs[c + 1];\n"
"  uint sat = 0, allf = 0xffffffffu, one = 0; uint tl[8], fl[8]; int k = 0;\n"
"  for (uint m = s; m < e && k < 8; m++, k++) { int l = lits[m]; uint v = (uint)abs(l);\n"
"    uint t = atomic_load_explicit(Tb + v, memory_order_relaxed), f = atomic_load_explicit(Fb + v, memory_order_relaxed);\n"
"    tl[k] = l > 0 ? t : f; fl[k] = l > 0 ? f : t; sat |= tl[k]; }\n"
"  uint live = ~sat;\n"
"  uint pre = 0xffffffffu;\n"
"  for (int i = 0; i < k; i++) { allf &= fl[i]; }\n"
"  if (allf & live) atomic_fetch_or_explicit(confl, allf & live, memory_order_relaxed);\n"
"  for (int i = 0; i < k; i++) { uint others = 0xffffffffu;\n"
"    for (int j = 0; j < k; j++) if (j != i) others &= fl[j];\n"
"    uint unit = others & ~(tl[i] | fl[i]) & live;\n"
"    if (unit) { int l = lits[s + i]; uint v = (uint)abs(l); atomic_fetch_or_explicit(l > 0 ? Tb + v : Fb + v, unit, memory_order_relaxed); one++; } }\n"
"}\n";

int main(int argc, char **argv) {
    @autoreleasepool {
        Cnf f; memset(&f, 0, sizeof f);
        if (argc < 4 || !hc_load(&f, argv[1], "-", "lex")) { fprintf(stderr, "usage: sweep_bench CNF BUNDLES SWEEPS\n"); return 2; }
        uint32_t B = atoi(argv[2]), sweeps = atoi(argv[3]), nc = f.nc, nv1 = f.nv + 1;
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        NSError *err = nil;
        id<MTLLibrary> lib = [dev newLibraryWithSource:@(SRC) options:[MTLCompileOptions new] error:&err];
        if (!lib) { fprintf(stderr, "%s\n", err.localizedDescription.UTF8String); return 2; }
        id<MTLComputePipelineState> ps = [dev newComputePipelineStateWithFunction:[lib newFunctionWithName:@"sweep"] error:&err];
        MTLResourceOptions sh = MTLResourceStorageModeShared;
        id<MTLBuffer> bl = [dev newBufferWithBytes:f.lits length:4 * f.cstart[f.nc] options:sh];
        id<MTLBuffer> bc = [dev newBufferWithBytes:f.cstart length:4 * (f.nc + 1) options:sh];
        id<MTLBuffer> bT = [dev newBufferWithLength:4ull * nv1 * B options:sh];
        id<MTLBuffer> bF = [dev newBufferWithLength:4ull * nv1 * B options:sh];
        id<MTLBuffer> bx = [dev newBufferWithLength:4 options:sh];
        uint32_t *T = bT.contents, *F = bF.contents; uint64_t r = 88172645463325252ULL;
        for (uint64_t i = 0; i < (uint64_t)nv1 * B; i++) {
            r ^= r << 13; r ^= r >> 7; r ^= r << 17; uint32_t a = (uint32_t)r, m = (uint32_t)(r >> 32);
            T[i] = a & m; F[i] = ~a & m;             /* ~50% assigned, consistent */
        }
        id<MTLCommandQueue> q = [dev newCommandQueue];
        double gpu = 0;
        for (uint32_t s = 0; s < sweeps; s++) {
            id<MTLCommandBuffer> cb = [q commandBuffer];
            id<MTLComputeCommandEncoder> e = [cb computeCommandEncoder];
            [e setComputePipelineState:ps];
            [e setBuffer:bl offset:0 atIndex:0]; [e setBuffer:bc offset:0 atIndex:1];
            [e setBuffer:bT offset:0 atIndex:2]; [e setBuffer:bF offset:0 atIndex:3]; [e setBuffer:bx offset:0 atIndex:4];
            [e setBytes:&nc length:4 atIndex:5]; [e setBytes:&nv1 length:4 atIndex:6];
            [e dispatchThreads:MTLSizeMake(nc, B, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
            [e endEncoding]; [cb commit]; [cb waitUntilCompleted];
            gpu += cb.GPUEndTime - cb.GPUStartTime;
        }
        double evals = (double)nc * B * sweeps;
        printf("{\"clauses\": %u, \"bundles\": %u, \"lanes\": %u, \"sweeps\": %u, \"gpu_seconds\": %.4f, "
               "\"clause_word_evals_per_s\": %.4e, \"clause_lane_evals_per_s\": %.4e}\n",
               nc, B, 32 * B, sweeps, gpu, evals / gpu, 32 * evals / gpu);
    }
    return 0;
}
