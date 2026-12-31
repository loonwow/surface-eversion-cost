# Exact-arithmetic checker for the claims of ../SPEC.md
Run everything: `sh run.sh` (3-4 minutes on 3 threads, 8-10 core-minutes; delete `out/main.txt` for a fresh run). Exit code 0 only if all claims are certified.
Tests (after a run): `python3 tests/test_arith.py`, `python3 tests/test_geometry.py` (some minutes).
Proof: METHOD.md. Output: `out/main.txt` (one line per disc), `out/result.txt`. `plan.py` regenerates jobs.txt/plan.txt (untrusted, floats).

## What failed on the way / what stays open
- First version of the disc check refused everything: a too strict overflow guard in the scalar product (fixed; it could only refuse, not accept wrongly).
- W(0)=16 pi and W'(0)=0 are taken as given, as the SPEC allows. The run itself only shows W(P_s) consistent with it near 0.
- The proof in METHOD.md and the code were written and read by one author; no second person or proof assistant checked them.
- The sabotaged halfway surfaces are refused because no enclosure closes (they appear to be singular), not because a closed bound came out wrong.
  The reversed path gives closed, positive slope bounds and is refused for that reason (three intervals tested, not the whole path).
- The tests of the final numbers use ordinary floating-point numerics as reference.
- Exactness rests on compiler and CPU; the result was not repeated on other hardware or with another compiler.
- Later: lean-full/ holds a separate check of the same claims, written, proved sound and run inside Lean (see its README). It does not verify this Rust program.
- Newest: lean-kernel/ checks the simple path of ../../paper/ with Lean's kernel only. lean-kernel-long-path/ does the same for the previous, longer formula. lean-kernel-trial/ was a first trial on one stretch.
