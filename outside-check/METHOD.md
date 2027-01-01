# How the outside check works

Written by Claude (an AI) from the formulas in the paper, before reading any of the project's earlier checkers. It uses Arb (through python-flint), not Lean.

1. **One disc is enough.** z = x+iy with |z| ≤ 1 is half of the sphere. Because F_{-s}(i/conj z) is F_s(z) after a quarter turn (`exact_checks.py`, exact algebra), the other half costs what the disc costs at -s. So W(s) = D(s) + D(-s). The half turn z → -z halves the disc once more: 0 ≤ θ ≤ π.
2. **Two charts in time.** P(1,s) for 0 ≤ s ≤ 1, and P(s,1) for 0 ≤ s ≤ 1 (s = 0 is the round sphere), with both signs.
3. **Density.** H² dA = m²/(4 g^{5/2}) dx dy, g = |P_x × P_y|², m = E(P_yy·n) - 2F(P_xy·n) + G(P_xx·n), n = P_x × P_y.
4. **The key bound** (`balls.py`). On a small patch, x, y and s may be any complex numbers near the centre. g is expanded around the centre, and the sum of the absolute values of all other terms must be smaller than g at the centre. Then g is never 0 there: no crease, for every real point and every real time covered. It also gives |density| ≤ M on that complex neighbourhood.
5. **Integrals.** Gauss points in r and θ, Chebyshev points in s. If |f| ≤ M on the ellipse with parameter ρ, the Chebyshev coefficients satisfy |a_k| ≤ 2Mρ^{-k}. So N Gauss points miss the integral by at most 8Mρ^{-2N}ρ/(ρ-1) per direction, and the interpolating polynomial in s on n points misses f by at most 4Mρ^{-n}ρ/(ρ-1). Patches that do not meet the error target are cut in four. The error target is strict close to s = 0 and loose where the energy is far below 16π.
6. **Near s = 0**, where W = 16π exactly, W is expanded in powers of s: W(s) = 16π + w₂s² + w₄s⁴ + ... (only even powers, by step 1), with the rest bounded by Cauchy's estimate. The bracket (W(s)-16π)/s² is shown to be negative for 0 < |s| ≤ 1/64. The exact value 16π is Lemma 3.3 of the paper; this program only encloses it.
7. **Everywhere else** the interpolating polynomials, with their errors, are bounded on 2000 small pieces of each stretch.

Differences from the program inside Lean: another chart (one disc in polar coordinates against four rectangles), another integration rule (Gauss points and complex bounds against exactly integrated Taylor models), another way to treat s = 0 (power series against the sign of W''), another arithmetic.

**Trusted:** Arb/FLINT, Python, steps 1-7, Lemma 3.3.

Files: `surface.py` (formula), `balls.py` (bounds), `check.py` (the run; `check.py report` repeats the last step from `sums.json`), `output.txt`, `exact_checks.py`, `numerics.py` (floating point), `test_bounds.py` (tries to break the bounds), `spec_numbers.py` (Spec.lean typed over and compared). Needs python-flint, numpy, sympy.
