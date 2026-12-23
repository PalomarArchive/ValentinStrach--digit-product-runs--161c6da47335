#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}"
mkdir -p rerun
g++ -std=c++17 -O3 -march=native -fopenmp fast.cpp -o rerun/check
g++ -std=c++17 -O3 -march=native reduce.cpp -o rerun/reduce
python3 verify.py
rerun/check 5 9 10 | sort >rerun/positive
diff -u <(sort test5) rerun/positive
rerun/reduce 20 26 27 >rerun/all27
diff -u all27 rerun/all27
mapfile -t steps < <(cut -d' ' -f2 rerun/all27)
test "${#steps[@]}" -eq 34
rerun/check 6 20 26 "${steps[@]}" >rerun/rest 2>rerun/log
grep -q '^34/34 .* total 0 ' rerun/log
test ! -s rerun/rest
rerun/check 6 2 19 | sort >rerun/cores
diff -u cores.txt rerun/cores
echo 'OK: 28-39 digits'
