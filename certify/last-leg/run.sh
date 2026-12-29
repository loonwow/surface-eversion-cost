#!/bin/sh
# about 1 minute on 4 cores
set -e; cd "$(dirname "$0")"; rm -f out/main.txt; sh build.sh; ./cert coeffs.txt jobs.txt out/main.txt 5 6 14 4; python3 -I leg.py out/main.txt plan.txt | tee out/result.txt
