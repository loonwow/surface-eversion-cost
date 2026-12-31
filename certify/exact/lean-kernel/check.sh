#!/bin/bash
# Checks one stretch of the flip with Lean's kernel only. Needs Lean 4.37.1 and about 2.5 GB of memory per job. JOBS=2 runs two at a time.
set -e
cd "$(dirname "$0")/src"; export LEAN_PATH=$PWD
if grep -nwE "sorry|native_decide|axiom|unsafe|implemented_by|extern|skipKernelTC" *.lean; then echo "FORBIDDEN WORD"; exit 1; fi
for f in Basic0 Base Pk Mdl Nrm Ops Fst Gen Tail Rel GR GL Spec HD SJ SK SV SP OP1 OP2a OP2 OP3 TL1 TL2 TL3 TL4 TL5 TL6 TL7 Tree; do lean -o $f.olean $f.lean; done
seq 0 27 | xargs -P${JOBS:-4} -I{} sh -c 'lean -j1 -o S22_{}.olean S22_{}.lean || exit 255'
lean -o S22.olean S22.lean
lean -o S22_final.olean S22_final.lean
if [ -z "$NOREPLAY" ]; then seq 0 27 | xargs -P${JOBS:-4} -I{} sh -c 'leanchecker S22_{} || exit 255'; for f in Basic0 Base Pk Mdl Nrm Ops Fst Gen Tail Rel GR GL Spec HD SJ SK SV SP OP1 OP2a OP2 OP3 TL1 TL2 TL3 TL4 TL5 TL6 TL7 Tree S22 S22_final; do leanchecker $f; done; fi
echo "ALL CHECKED"
