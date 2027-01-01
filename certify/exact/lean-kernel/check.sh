#!/bin/bash
# Checks the whole flip, and that its energy falls all the way, with Lean's kernel only. Needs Lean 4.37.1 and 2.5 GB of memory for each of 4 jobs.
# JOBS=1 runs one job at a time. SECOND=1 also gives the finished proof to nanoda, a separate checker that comes with Lean.
set -e
cd "$(dirname "$0")/src"; export LEAN_PATH=$PWD
if grep -nwE "sorry|sorryAx|admit|native_decide|axiom|extern|skipKernelTC|csimp|ofReduceBool|reduceBool" *.lean; then echo "FORBIDDEN WORD"; exit 1; fi
# Fill and Join may contain ordinary code: they only propose claims. So does the tactic krfl in Calculus: it proposes "both sides compute to the same"
if grep -nwE "unsafe|implemented_by|opaque|run_cmd|elab|initialize" $(ls *.lean | grep -v "Fill\|Join") | grep -v '^Calculus.lean:[0-9]*:elab "krfl" : tactic'; then echo "FORBIDDEN WORD"; exit 1; fi
check() { lean -Dlinter.all=false -o $1.olean $1.lean; }
for f in Program Data Fill Spec Real Numbers Model Calculus Reals Integral Bounds Pi Patch Density Path Geometry Halfway Change Half16 Energy Faces Round Smooth Plane Stokes Simon Turn Exists Bump Local LiYau Cochain Signs OddEnd Param Push Grid Counts Halve Slide Ends Four Join; do check $f; done
printf '%s\n' Part1 Part2 Part3 Part4 | xargs -P${JOBS:-4} -I{} sh -c 'lean -j1 -o {}.olean {}.lean || exit 255'
check Result
if [ -n "$SECOND" ]; then
  leanexport Result -- flip_falls flip_costs_16pi price_is_16pi Energy.energy_round Sheets.four_sheets Plane.li_yau path_ends path_mirror path_half path_depends_on_z integrand_is_H2dA Geo.face_cover Geo.face_unique Half.half16 > all.ndjson
  echo '{"export_file_path":"all.ndjson","use_stdin":false,"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"num_threads":'${JOBS:-4}',"stack_size_bytes":2147483648}' > nanoda.json
  leanexport Exists -- Plane.energy_exists > ex.ndjson; sed s/all.ndjson/ex.ndjson/ nanoda.json > ex.json; nanoda_bin ex.json
  nanoda_bin nanoda.json && echo "SECOND CHECKER: ACCEPTED"
fi
echo "ALL CHECKED"
