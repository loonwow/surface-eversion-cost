#!/bin/bash
# Rebuild everything from scratch in a temporary folder, print the axioms, run the computation (about 2.5 h of CPU time, 4 threads).
# usage: ./check.sh [--norun]      --norun: proofs only, without the computation;  ONLY=RunFlip ./check.sh runs only the one the paper uses
# Lean 4.37.1 is taken from ./toolchain (its bin folder at any depth ≤ 2) or, if there is none, from PATH.
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd) || exit 1
for b in "$here"/toolchain/bin "$here"/toolchain/*/bin; do [ -x "$b/lean" ] && export PATH="$b:$PATH" && break; done
command -v lean >/dev/null && command -v leanc >/dev/null || { echo "lean/leanc not found"; exit 1; }
lean --version | cut -d, -f1 | tr -d '('
case "$(lean --version)" in *4.37.1*) ;; *) echo "note: written for Lean 4.37.1";; esac
F="Basic0 TM Geo Cell Spec Fast PA EV FA FB FM FN FR GR GL HD SJ SK SV SP SE HI CT IN SW Check JB FI Statement Cover Line LP One OP OF Statement2 Bridge Cross Main Price"
RUNS="RunLine RunFlip Run"
O=$(mktemp -d) || exit 1; trap 'rm -r "$O"' EXIT
for f in $F $RUNS; do cp "$here/src/$f.lean" "$O/" || exit 1; done
cd "$O" || exit 1; export LEAN_PATH=$O
echo "== words that could hide a gap"
bad=$(grep -nwE "sorry|sorryAx|axiom|admit|implemented_by|extern|unsafe|partial def|initialize|builtin_initialize|run_cmd|elab|reduceBool|ofReduceBool|debug.skipKernelTC|csimp|opaque|native_decide" *.lean | grep -vE "^Run(Flip|Line)?.lean:.*theorem computed(Flip|Line)? .* := by native_decide$")
[ -z "$bad" ] && echo "none, except the native_decide in Run.lean, RunFlip.lean and RunLine.lean (one each)" || { echo "$bad"; exit 1; }
echo "== build"
for f in $F; do
  lean -M 8000 -o $f.olean -c $f.c $f.lean > $f.log 2>&1 || { echo "$f FAILED"; head -c 3000 $f.log; exit 1; }
  if grep -q "declaration uses" $f.log; then echo "$f uses sorry"; exit 1; fi
done; echo "all files compiled"
printf 'import Statement\nimport Statement2\nimport Cover\nimport Main\nimport Price\n#print axioms price_is_16pi\n#print axioms flip_four_sheets\n#print axioms flip_opposite_ends\n#print axioms whole_flip\n#print axioms exact_cost\n#print axioms integrand_is_H2dA\n#print axioms flip_half\n#print axioms flip_depends_on_z\n#print axioms speed_real\n#print axioms speed_imag\n#print axioms speed_big\n#print axioms zero_real\n#print axioms zero_imag\n#print axioms clean_crossing\n#print axioms flip_path\n#print axioms flip_ends\n#print axioms flip_mirror\n#print axioms line_path\n#print axioms willmore_path\n#print axioms Cert.chart_cover\n#print axioms Cert.chart_unique\n#print axioms Cert.P_neg\n' > Ax.lean
lean Ax.lean || exit 1
if command -v leanchecker >/dev/null; then echo "== kernel replay of all proofs (leanchecker)"; leanchecker $F && echo "accepted" || exit 1; else echo "leanchecker not found: replay skipped"; fi
[ "$1" = --norun ] && exit 0
echo "== computation"; date -u
leanc -O3 -DLEAN_EXPORTING -shared -fPIC -o libchk.so Basic0.c TM.c Geo.c Cell.c Fast.c Check.c Line.c One.c || exit 1
for f in ${ONLY:-$RUNS}; do echo "-- $f"; time lean --load-dynlib=./libchk.so $f.lean || { echo "COMPUTATION FAILED: $f"; exit 1; }; done
date -u; echo "OK: everything checked"
