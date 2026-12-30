# One formula for the whole flip (29 Dec 2026)
AI-made and AI-checked only. Statement: SPEC.md. Run: `sh run.sh` (Rust and Python 3, about 5 minutes on 4 cores). It must end with two lines `CERTIFIED`.

- `src/` is Program 4 of `../exact/` with these changes: the surface is a polynomial of degree 5 in s instead of 3 (the array `Base`, its assembly at the end of `base`,
  the evaluation in `node`, the re-centring in `disc`, and a check there that no factor is negative). `src/tm.rs` has one guard more (`widen` refuses a negative number), and its products, sums and conversions to 64 bits are all checked: an overflow would stop the program; `assemble.py` holds only the tools that `onepath.py` uses (the last step for the older path was taken out), with one new option (`even`).
- `METHOD.md` says why the two lines `CERTIFIED` imply the statement. `onepath.py` is the last step in exact fractions (METHOD.md, part C).
- The value W(0) = 16 pi is not put in; near s = 0 only the symmetry W(-s) = W(s) is used. Two enclosures of W(0) are printed as a cross-check, and one of W(1).
- `plan.py`, `mkjobs.py` choose discs with ordinary numerics and are not trusted.
- `own-check/`: ordinary numerics from separately written code (`mine.py`, `one2.py`; `cmp.py` compares 64 energies with the enclosures), the scans of the constants, and the data for the figures.
- Also checked in Lean, by a separate program: `../exact/lean-full/`, theorem `flip_path` (immersions for 0 <= s <= 1; W falls up to s = 0.98 and is at most 7.71 pi after that).
- `audit/audit_independent.py`: a stand-alone check that uses no code of the checkers (about 15 seconds, plain Python 3). Output: `audit/output.txt`.
