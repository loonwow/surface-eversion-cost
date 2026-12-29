#!/bin/bash
# full path, 4 processes. output out/*.txt
W=./w3; O=${1:-out}; mkdir -p $O; T=1e-7
( $W nodes.txt 0 start 0.25 0.75 $T; $W nodes.txt 0 4 32 32 $T; $W nodes.txt 3 1 2 -1 $T ) > $O/a.txt &
( $W nodes.txt 1 0 32 32 $T ) > $O/b.txt &
( $W nodes.txt 2 0 32 32 $T ) > $O/c.txt &
( $W nodes.txt 3 0 32 32 $T ) > $O/d.txt &
wait; date > $O/finished
