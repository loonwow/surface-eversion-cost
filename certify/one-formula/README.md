# One formula for the whole flip (29 Dec 2026)
AI-made and AI-checked only. Statement: SPEC.md. Run: `sh run.sh` (Rust and Python 3, about 5 minutes on 4 cores). It must end with two lines `CERTIFIED`.

- `src/` is Program 4 of `../exact/` with these changes: the surface is a polynomial of degree 5 in s instead of 3 (the array `Base`, its assembly at the end of `base`,
  the evaluation in `node`, and the re-centring in `disc`). `src/tm.rs` and `assemble.py` are unchanged.
- `onepath.py` is the last step in exact fractions. Everywhere except near s = 1 it is the argument of `../exact/METHOD.md`, part C.
  Near s = 1 it is the argument C3 for s = 0, read backwards: W = 4 pi + (1-s)^2 V(s), V analytic, x = (1-s)/h, and dW/ds = -(1-s)(2V + x dV/dx).
- In METHOD.md B8 the degrees 3, 12, 15 in the time variable become 5, 20, 25. Nothing else depends on them.
- `plan.py`, `mkjobs.py` choose discs with ordinary numerics and are not trusted.
- `own-check/`: ordinary numerics from separately written code (`mine.py`, `one2.py`; `cmp.py` compares 64 energies with the enclosures), the scans of the constants, and the data for the figures.
- Also checked in Lean, by a separate program: `../exact/lean-full/`, theorem `flip_path` (immersions for 0 <= s <= 1; W falls up to s = 0.98 and is at most 7.71 pi after that).
- `audit/audit_independent.py`: a stand-alone check that uses no code of the checkers (about 15 seconds, plain Python 3). Output: `audit/output.txt`.
