#!/bin/sh
# whole path; each line prints its bound. about half an hour on 4 cores
set -e
cd "$(dirname "$0")"; mkdir -p out
python3 exact_start.py
rm -f out/*.json; sha256sum *.py nodes.npz > out/code.sha256
python3 run_all.py start .1
for r in "0 40 3 12" "0 40 12 21" "0 40 21 30" "0 40 30 40"; do python3 run_all.py leg $r; done
for a in 0 10 20 30 40 50 60 70 80 90; do python3 run_all.py leg 1 100 $a $((a+10)); python3 run_all.py leg 2 100 $a $((a+10)); done
for a in 0 10 20 30 40 50; do python3 run_all.py leg 3 60 $a $((a+10)); done
python3 summary.py
echo ALLDONE
