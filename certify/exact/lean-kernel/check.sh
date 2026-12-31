#!/bin/bash
# Checks the whole flip with Lean's kernel only. Needs Lean 4.37.1 and 2.5 GB of memory for each of 4 jobs.
# JOBS=1 runs one job at a time. SECOND=1 also gives the finished proof to nanoda, a separate checker that comes with Lean.
set -e
cd "$(dirname "$0")/src"; export LEAN_PATH=$PWD
if grep -nwE "sorry|sorryAx|admit|native_decide|axiom|extern|skipKernelTC|csimp|ofReduceBool|reduceBool" *.lean; then echo "FORBIDDEN WORD"; exit 1; fi
# Fill and Join may contain ordinary code: they only propose claims
if grep -nwE "unsafe|implemented_by|opaque|run_cmd|elab|initialize" $(ls *.lean | grep -v "Fill\|Join"); then echo "FORBIDDEN WORD"; exit 1; fi
for f in Program Data Fill Spec Numbers Model Calculus Patch Path Join; do lean -o $f.olean $f.lean; done
printf '%s\n' Part1 Part2 Part3 Part4 | xargs -P${JOBS:-4} -I{} sh -c 'lean -j1 -o {}.olean {}.lean || exit 255'
lean -o Result.olean Result.lean
lean -o Geometry.olean Geometry.lean
lean -o Halfway.olean Halfway.lean
if [ -n "$SECOND" ]; then
  leanexport Result Geometry Halfway -- price_is_16pi_from_flux Half.halfway_16pi path_energy price_is_16pi path_ends path_mirror path_half path_depends_on_z integrand_is_H2dA Geo.chart_cover Geo.chart_unique > all.ndjson
  echo '{"export_file_path":"all.ndjson","use_stdin":false,"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"num_threads":'${JOBS:-4}',"stack_size_bytes":2147483648}' > nanoda.json
  nanoda_bin nanoda.json && echo "SECOND CHECKER: ACCEPTED"
fi
echo "ALL CHECKED"
