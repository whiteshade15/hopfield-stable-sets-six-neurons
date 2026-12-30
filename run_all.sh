#!/bin/bash
# Main verification: about 4 minutes on four cores. Run from this directory.
set -e
export OMP_NUM_THREADS=1
T=$(mktemp -d)
for n in 2 3 4 5; do python3 verify.py $n; done
for k in 0 1 2 3; do python3 verify.py 6 $k/4 > "$T/$k" & P[$k]=$!; done
for k in 0 1 2 3; do wait ${P[$k]}; done
cat "$T"/0 "$T"/1 "$T"/2 "$T"/3
python3 verify7.py
g++ -O2 brute4.cpp -o "$T/brute4" && "$T/brute4"
