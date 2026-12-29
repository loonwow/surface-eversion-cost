#!/bin/sh
# Rechecks everything with Lean's kernel (about 4 minutes). Optional: ./check.sh full  also rebuilds the compiled programs,
# regenerates Data.lean, compares the Lean definitions with the Rust program, and runs the rational assembler (2 more minutes).
set -e
cd "$(dirname "$0")"; PATH="$PWD/toolchain/lean-4.37.1-linux/bin:$PATH"; export PATH LEAN_PATH="$PWD/build"
rm -rf build; mkdir build
lean --version
n() { sed 's/secs [0-9 ]*//' "$1" | sort; }; n data/main.txt > build/a; n ../out/main.txt > build/b
cmp build/a build/b && cmp data/plan.txt ../plan.txt && echo "data files equal those of the program (apart from timings)"
if grep -nwE "sorry|native_decide|axiom|unsafe|implemented_by|extern" src/*.lean; then echo "forbidden word found"; exit 1; else echo "no sorry / native_decide / axiom / unsafe / implemented_by / extern in the sources"; fi
c() { echo "checking $1"; (cd src; lean -o ../build/$1.olean -c ../build/$1.c $1.lean); }
for m in Basic0 TM Geo Cell Lagrange Q Interp Assemble KCheck; do c $m; done
if [ "$1" = full ]; then
  C="build/Basic0.c build/TM.c build/Geo.c build/Q.c build/Interp.c build/Assemble.c"
  c RunMain; leanc -O2 -o build/asm $C build/RunMain.c
  (cd src; lean -c ../build/Gen.c Gen.lean); leanc -O2 -o build/gen $C build/KCheck.c build/Gen.c
  build/gen data/plan.txt data/main.txt build/Data.new; cmp build/Data.new src/Data.lean && echo "Data.lean reproduced"
  python3 -I difftest.py 60000
  build/asm data/plan.txt data/main.txt
fi
c Data; c Final; c Axioms
echo "ALL CHECKED"
