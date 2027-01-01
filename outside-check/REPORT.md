# Outside check of the 7-number flip, 31 December 2026

By Claude (an AI). Passed. It does not replace a mathematician's review.

## 1. The formula, outside Lean: passed
A program written from the paper's formulas alone (Arb ball arithmetic, 27 minutes on four cores) shows, given Lemma 3.3 (W(0) = 16π exactly):

- **no crease:** |P_x × P_y| > 0 at every point, for P(1,s) and P(s,1), 0 ≤ |s| ≤ 1, so for every surface of the flip and the round spheres at its ends;
- **energy below 16π for every s ≠ 0.**

| Times | Bound |
|---|---|
| 0 < \|s\| ≤ 1/64 | (W - 16π)/(πs²) lies between -1.467 and -1.453 |
| 1/64 to 1/32 | W ≤ 15.99966π |
| 1/32 to 1/16 | W ≤ 15.9986π |
| 1/16 to 3/32 | W ≤ 15.9941π |
| 3/32 to 1/4 | W ≤ 15.9865π |
| 1/4 to 1/2 | W ≤ 15.8589π |
| 1/2 to 1 | W ≤ 15.3832π |
| s ≥ 1 (as P(s,1), to the round sphere) | W ≤ 13.8814π |

**Where it is tightest:** only next to s = 0, where W is exactly 16π and the gap is about 1.46πs². It cannot be wider there. At s = 0.1183, where the paper's bound 15.999π starts, the energy is about 15.9766π (ordinary numerics): the 15.9986π in the paper is the error allowance of that program, not the real gap.

W(0)/π is enclosed in 16.00000 ± 0.000003, and W''(0)/π in -2.92 ± 0.004.
Not repeated here: W'' < 0 on all of 0 ≤ s ≤ 0.1201 (first line of Proposition 4.2). This check reaches the claim without it.

A first run stopped at one small spot, because one error target was stricter than needed (no result either way). The target was loosened where the energy is far below 16π, and the second run is complete: 1,674 of 1,674 blocks, 1,124,643 accepted pairs of a patch and a time stretch. `test_bounds.py`: 9,860 random complex points, none above its bound; a surface with a crease is refused.

Method and what is trusted: METHOD.md. Full output: output.txt.

## 2. The Lean statements: no mismatch found
See SPEC-READING.md. Statements and definitions only; I did not read the proofs or rerun Lean.
