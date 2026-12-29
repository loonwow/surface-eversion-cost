#!/bin/bash
# Program 3 extended to a cubic path, with a bound on the slope dW/ds. Needs AVX-512. About 4 minutes on 4 cores. Output in out/.
F="-O3 -march=native -frounding-math -ffp-contract=off -DQL=8 -DN=12"; gcc $F -o w3c w3c.c -lm; gcc $F -DFINE -o w3cf w3c.c -lm
export CUBIC=1; mkdir -p out; T=1e-7
( echo "./w3cf cubic.txt 0 start 0.0234375 0.5 1e-8 > out/start.txt"          # 0 < s <= 3/256
  echo "./w3cf cubic.txt 0 mono 1 2 128 $T > out/m000.txt"                     # 1/128 .. 1/64
  echo "./w3c cubic.txt 0 mono 1 2 64 $T > out/m00.txt"                        # 1/64 .. 1/32
  for k in $(seq 1 31); do echo "./w3c cubic.txt 0 mono $k $((k+1)) 32 $T > out/m$(printf %02d $k).txt"; done   # 1/32 .. 1
  echo "./w3c cubic.txt 0 1 2 -1 $T > out/end.txt" ) | xargs -P 4 -I{} bash -c "{}"
date > out/finished
# tests (slow): HALVINGS=0 CUBIC=1 ./w3c tests/X.txt 0 mono 31 33 64 1e-7 [0 = halfway shape off, for brk0-brk7]
