#!/bin/bash
# Compare chirality with the spectral gap on every flux block 3 <= m <= N/2 of every torus with
# shortest period^2 >= 3 and Nmin <= N <= Nmax, and check an exact certificate for each strict block.
# Usage: verify_blocks.sh Nmin Nmax /path/to/torus_gap [workdir]
# Build torus_gap first: g++ -O3 -march=native -fopenmp -o torus_gap scripts/word_sandwich/torus_gap.cpp
set -e
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
BIN=$3
W=${4:-$(mktemp -d)}
mkdir -p "$W"
for N in $(seq "$1" "$2"); do
  python3 "$ROOT/scripts/word_sandwich/tori.py" "$N" 3 | while read -r n1 n2 k rest; do
    python3 "$ROOT/scripts/equality_cases/layer_aut.py" "$n1" "$n2" "$k" > "$W/aut.txt"
    hdr=$(head -1 "$W/aut.txt" | sed 's/.*automorphisms \([0-9]*\), S_inf \([0-9]*\).*/aut=\1 Sinf=\2/')
    for m in $(seq 3 $((N / 2))); do
      ch=$(grep "^  m=$m:" "$W/aut.txt" | sed 's/.*: \([0-9]*\) orbits, \([0-9]*\) chiral/\1 \2/')
      g=$("$BIN" "$n1" "$n2" "$k" "$m" "$W/d.bin" "$W/m.bin" | awk '{printf "%.3e", log($8/$7)}')
      cert="-"
      if [ "${ch##* }" != "0" ]; then
        cert=$(python3 "$ROOT/scripts/equality_cases/strict_certificate.py" "$W/d.bin" "$W/m.bin" | sed 's/.*certificate \([A-Z]*\).*/\1/')
      fi
      echo "N=$N ($n1,$n2,$k) |v|^2=${rest%% *} $hdr m=$m orbits/chiral=$ch log(norm/rho)=$g cert=$cert"
    done
  done
done
