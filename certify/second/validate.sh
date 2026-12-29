#!/bin/bash
B=./w2_8_12
python3 -I exact.py; python3 -I quad.py
for l in 0 1 2 3; do $B nodes.txt $l self 3000; done
echo "# round sphere, ellipsoid (Psi off)"; $B t_sphere.txt 0 0 1 -1 1e-7 0; $B t_ell.txt 0 0 1 -1 1e-7 0
echo "# sphere to mirrored sphere, flat fold at t=1/2: pieces touching 1/2 must fail"; $B t_sphere.txt 0 0 4 4 1e-5 0
echo "# Psi + t(4y,4x,0), df=0 only at the north pole at t=1/2: must fail"; $B t_pole.txt 0 1 3 4 1e-5 1
