#!/bin/bash
# Checks the steps of the argument by hand that are in Lean so far (README.md lists them). Needs Lean 4.37.1; about 2 minutes.
# It uses twelve files of ../../certify/exact/lean-kernel/src. SECOND=1 also gives the proofs to nanoda, a separate checker that comes with Lean.
set -e
here=$(cd "$(dirname "$0")" && pwd); k=${KERNEL:-$here/../../certify/exact/lean-kernel/src}
t=$(mktemp -d); for f in Program Data Fill Spec Real Numbers Model Calculus Reals Integral Bounds Pi; do cp "$k/$f.lean" $t/; done; cp "$here"/src/*.lean $t/; cd $t; export LEAN_PATH=$PWD
if grep -nwE "sorry|sorryAx|admit|native_decide|axiom|extern|skipKernelTC|csimp|ofReduceBool|reduceBool" *.lean; then echo "FORBIDDEN WORD"; exit 1; fi
if grep -nwE "unsafe|implemented_by|opaque|run_cmd|elab|initialize" $(ls *.lean | grep -v "Fill") | grep -v '^Calculus.lean:[0-9]*:elab "krfl" : tactic'; then echo "FORBIDDEN WORD"; exit 1; fi
for f in Program Data Fill Spec Real Numbers Model Calculus Reals Integral Bounds Pi Cx Wei Log Ends Poles Stage3 Limits Sides Dens Sph Tail Glue Cat Cap Reg; do lean -Dlinter.all=false -o $f.olean $f.lean; done
T="Hand.height Hand.grows Hand.Stage3.signs Hand.Par.lim_K Hand.Par.lim_L Hand.Par.lim_K' Hand.sides Hand.cap_sphere Hand.cap_touch Hand.sphere_0 Hand.sphere_jets Hand.cap_loss Hand.capping Hand.newh_ends Hand.jcat_cat Hand.jcat_jet Hand.cut_jet"
{ echo "import Sides"; echo "import Reg"; echo "import Sph"; for x in $T; do echo "#print axioms $x"; done; } > All.lean
lean -o All.olean All.lean | tee axioms.txt
if grep -v "depends on axioms: \[propext, Classical.choice, Quot.sound\]" axioms.txt; then echo "OTHER AXIOMS"; exit 1; fi
if [ -n "$SECOND" ]; then
  leanexport All -- $T > all.ndjson
  echo '{"export_file_path":"all.ndjson","use_stdin":false,"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"num_threads":4,"stack_size_bytes":2147483648}' > nanoda.json
  nanoda_bin nanoda.json && echo "SECOND CHECKER: ACCEPTED"
fi
cd /; rm -r $t; echo "ALL CHECKED"
