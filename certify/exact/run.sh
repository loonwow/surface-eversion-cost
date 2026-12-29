#!/bin/sh
# One command: build, compute from scratch (3 threads, about 4 minutes), assemble with exact rationals. RESUME=1 keeps earlier results if no input changed.
set -e
cd "$(dirname "$0")"; mkdir -p out
sha256sum coeffs.txt src/main.rs src/tm.rs jobs.txt plan.txt assemble.py build.sh run.sh > out/inputs.new
[ -n "$RESUME" ] && cmp -s out/inputs.new out/inputs.sha256 || rm -f out/main.txt
mv out/inputs.new out/inputs.sha256; cat out/inputs.sha256
sh build.sh
./cert coeffs.txt jobs.txt out/main.txt 1 6 14 3
python3 -I assemble.py plan.txt out/main.txt > out/result.txt || { cat out/result.txt; exit 1; }
sha256sum out/main.txt; cat out/result.txt
