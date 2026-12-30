#!/bin/sh
# about 5 minutes on 4 cores
set -e; cd "$(dirname "$0")"; mkdir -p out; rm -f out/main.txt; sh build.sh; ./cert coeffs.txt jobs.txt out/main.txt 6 6 14 4; python3 -I onepath.py out/main.txt plan.txt | tee out/result.txt
