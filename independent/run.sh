#!/bin/bash
# Independent check. Run from the main directory: bash independent/run.sh
set -e
T=$(mktemp -d)
g++ -O3 -march=native -pthread independent/burnside.cpp -o "$T/burnside"
g++ -O3 -march=native -pthread independent/orbites.cpp -o "$T/orbites"
grep -v '^#' classes.txt | awk '{print $1,$2}' > "$T/masks"
for n in 2 3 4 5 6; do "$T/burnside" $n; "$T/orbites" "$T/masks" $n; done
D=$(pwd); cd "$T"; python3 "$D/independent/controle.py" "$D"
