# A shorter proof that the halfway surface costs 16 pi (31 December 2026, by Claude, AI only, unreviewed)
Now in the paper (../paper/, Lemma 3.3) and in Lean (../certify/exact/lean-kernel/src/Halfway.lean). The previous texts are in ../paper/before-halfway-shortcut/.

Psi = X/|X|^2, X = Re(N/D) + (0,0,h) minimal and conformal in z = x+iy, L = |X_x|^2 = |X_y|^2, n = unit normal of X, |X|^2 = C/|D|^2.
1. X harmonic and conformal: Lap |X|^2 = 4L and |grad |X|^2|^2 = 4L(|X|^2 - (X.n)^2), so Lap log|X|^2 = 4L (X.n)^2/|X|^4.
2. Inversion turns the principal curvatures k, -k into 2 X.n +- k|X|^2 and the area into L/|X|^4 dx dy, so H^2 dA of Psi = Lap log|X|^2 dx dy.
3. log|D|^2 is harmonic away from the zeros of D, so H^2 dA = Lap log C dx dy everywhere, with the polynomial C > 0.
4. C has degree 8 with top part (9/256)|z|^8. The integral of Lap log C over a large disc is the flux of grad log C through its edge, 2 pi r * 8/r = 16 pi.

In polynomials (this is what Lean checks): with p = sqrt3 z^2 + 1, q = z(z^2 - sqrt3), S = |p|^2 + |q|^2 and
B = (3/16)(|q|^2 - |p|^2) + sqrt3 Im(z^2)(1 + |z|^2): |Psi_x| = |Psi_y| = S/C, Psi_x.Psi_y = 0, and C Lap C - |grad C|^2 = 4 B^2. So H = 2B/S up to sign.

Not needed any more: the degree-3 normal map, Gauss-Bonnet, invariance of (H^2-K)dA.
check.py: ordinary numerics (h = 3/16 and 1/2): steps 2 and 3 at four points to 13 digits; integral = 16.000000000000 pi.
Lean takes as given: the integral in step 4 (hypothesis `flux`) and that the z-plane carries the whole energy (`plane`).
Literature: the ingredients are standard (Lap|X|^2 = 4 on minimal surfaces, inversion formulas; Hirsch, Kusner, Mader-Baumdicker arXiv 2110.14367 and 1905.04185
use both). That the value is 4 pi per end is known (Bryant 1984, Kusner 1989). This exact way of writing it was not found in a short search; no claim that it is new.
