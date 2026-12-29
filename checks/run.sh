#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp *.py *.cpp pure.csv expected/trace_counts.csv "$out/"
cd "$out"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
unset PYTHONOPTIMIZE
g++ -std=c++17 -O3 -fPIC -shared rank.cpp -o rank.so
g++ -std=c++17 -O3 eliminate.cpp -lgmpxx -lgmp -o eliminate
python3 forces.py
python3 asym.py
python3 alt.py
python3 check.py
python3 check6.py
python3 compare6.py
for table in asym_coefficients exceptions polynomials six_summary; do
  cmp "$base/expected/$table.csv" "$table.csv"
done
echo 'All four deterministic tables matched byte for byte.'
