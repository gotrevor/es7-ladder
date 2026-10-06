#!/usr/bin/env bash
# build.sh N K A B -> gpu/bin/enum-N-K-A-B (CPU reference).  The GPU host (gpu/bin/gpu) is
# instance-independent: it compiles dfs.h at runtime with the instance #defines.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$here/bin"
if [ "$#" -eq 4 ]; then
  out="$here/bin/enum-$1-$2-$3-$4"
  if [ ! -x "$out" ] || [ "$here/dfs.h" -nt "$out" ] || [ "$here/cpu.c" -nt "$out" ]; then
    clang -O3 -march=native -std=c11 -DN="$1" -DK="$2" -DA="$3" -DB="$4" "$here/cpu.c" -lm -o "$out"
  fi
  echo "$out"
elif [ "$1" = dpll ] || [ "$1" = dpllg ]; then
  out="$here/bin/$1"
  if [ ! -x "$out" ] || [ "$here/$1.c" -nt "$out" ] || [ "$here/dpll_core.h" -nt "$out" ] || [ "$here/host_cnf.h" -nt "$out" ]; then
    clang -O3 -march=native "$here/$1.c" -o "$out"
  fi
  echo "$out"
elif [ "$1" = sweep_bench ]; then
  out="$here/bin/sweep_bench"
  clang -O2 -fobjc-arc -framework Metal -framework Foundation "$here/sweep_bench.m" -o "$out"
  echo "$out"
elif [ "$1" = gpu ]; then
  out="$here/bin/gpu"
  if [ ! -x "$out" ] || [ "$here/gpu.m" -nt "$out" ] || [ "$here/host_cnf.h" -nt "$out" ] || [ "$here/dpll_core.h" -nt "$out" ]; then
    clang -O2 -fobjc-arc -framework Metal -framework Foundation "$here/gpu.m" -o "$out"
  fi
  echo "$out"
fi
