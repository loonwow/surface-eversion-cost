#!/bin/bash
# Rebuild everything from scratch in a temporary folder, print the axioms, run the computation (about 1 h of CPU time, 4 threads).
# usage: ./check.sh [--norun]      --norun: proofs only, without the computation
# Lean 4.37.1 is taken from ./toolchain (its bin folder at any depth ≤ 2) or, if there is none, from PATH.
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd) || exit 1
for b in "$here"/toolchain/bin "$here"/toolchain/*/bin; do [ -x "$b/lean" ] && export PATH="$b:$PATH" && break; done
command -v lean >/dev/null && command -v leanc >/dev/null || { echo "lean/leanc not found"; exit 1; }
lean --version | cut -d, -f1 | tr -d '('
case "$(lean --version)" in *4.37.1*) ;; *) echo "note: written for Lean 4.37.1";; esac
F="Basic0 TM Geo Cell Spec Fast PA EV FA FB FM FN FR GR GL HD SJ SK SV SP SE HI CT IN SW Check JB FI Statement Cover"
O=$(mktemp -d) || exit 1; trap 'rm -r "$O"' EXIT
for f in $F Run; do cp "$here/src/$f.lean" "$O/" || exit 1; done
cd "$O" || exit 1; export LEAN_PATH=$O
echo "== words that could hide a gap"
bad=$(grep -nwE "sorry|sorryAx|axiom|admit|implemented_by|extern|unsafe|debug.skipKernelTC|csimp|opaque|native_decide" *.lean | grep -v "^Run.lean:.*theorem computed .* := by native_decide$")
[ -z "$bad" ] && echo "none, except the one native_decide in Run.lean" || { echo "$bad"; exit 1; }
echo "== build"
for f in $F; do
  lean -M 8000 -o $f.olean -c $f.c $f.lean > $f.log 2>&1 || { echo "$f FAILED"; head -c 3000 $f.log; exit 1; }
  if grep -q "declaration uses" $f.log; then echo "$f uses sorry"; exit 1; fi
done; echo "all files compiled"
printf 'import Statement\nimport Cover\n#print axioms willmore_path\n#print axioms Cert.chart_cover\n#print axioms Cert.chart_unique\n#print axioms Cert.P_neg\n' > Ax.lean
lean Ax.lean || exit 1
[ "$1" = --norun ] && exit 0
echo "== computation"; date -u
leanc -O3 -DLEAN_EXPORTING -shared -fPIC -o libchk.so Basic0.c TM.c Geo.c Cell.c Fast.c Check.c || exit 1
time lean --load-dynlib=./libchk.so Run.lean || { echo "COMPUTATION FAILED"; exit 1; }
date -u; echo "OK: everything checked"
