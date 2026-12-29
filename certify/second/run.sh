#!/bin/bash
# full run: at most 3 processes; ~2 min
B=./w2_8_12; O=${1:-out}; mkdir -p $O
( $B nodes.txt 0 start 0.25 0.75 1e-7; $B nodes.txt 0 4 32 32 1e-7; $B nodes.txt 3 1 2 -1 1e-7 ) > $O/a.txt &
( $B nodes.txt 1 0 32 32 1e-7; $B nodes.txt 3 0 16 32 1e-7 ) > $O/b.txt &
( $B nodes.txt 2 0 32 32 1e-7; $B nodes.txt 3 16 32 32 1e-7 ) > $O/c.txt &
wait
