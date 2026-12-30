#!/bin/sh
# about 5 minutes on 4 cores
set -e; cd "$(dirname "$0")"; mkdir -p out; rm -f out/main.txt out/ends.out; sh build.sh
./cert coeffs.txt jobs.txt out/main.txt 1 6 14 4
./cert coeffs.txt ends.txt out/ends.out 1 6 14 2
python3 -I onepath.py out/main.txt plan.txt out/ends.out | tee out/result.txt
