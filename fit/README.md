# Fitting a simpler formula to the flip path (29 December 2026, by Claude)

STATUS: the fits below are NUMERICAL ONLY. UPDATE same day: a cubic whose energy only falls (cubic.npz, ends at 7.71pi) passed the
guaranteed-bounds checker, see certify_cubic/. Not reviewed by a mathematician.

## Result
One smooth curve in s replaces the four straight legs:  f_s = Psi + s C1 + s^2 C2 + s^3 C3,  s from -1 to 1,
C1..C3 polynomials of degree <= 3 on the sphere (x,y,z). C1, C3 are odd and C2 even under the quarter turn, so negative s is the mirrored half.
| version | terms (each with its symmetry partner) | peak W | end W (s=1) |
| certified path, 4 legs, degree 5 | 54 free numbers per node, 4 nodes | <= 16pi (certified) | 7.53pi |
| cubic, degree 3 (cubic_deg3.npz) | 36 | 16pi at s=0 (grid) | 7.607pi |
| trimmed (sparse18.npz) | 18 | 16pi at s=0 (grid) | 7.694pi |
Checked: quadrature grids 64, 96, 128 per direction agree; 401 values of s; immersion margin stays >= 0.025 on the grid points.
Energy below 16pi for s != 0 but not strictly decreasing (small rises).

## The 18 terms (coefficient of the symmetrised monomial; component listed is the representative one)
    s^1  fx: x^0 y^1 z^0  5.4309
    s^1  fy: x^0 y^1 z^0  -3.6192
    s^1  fz: x^0 y^2 z^0  -3.5163
    s^1  fx: x^0 y^3 z^0  -2.9035
    s^1  fz: x^1 y^1 z^0  -1.9241
    s^1  fx: x^1 y^2 z^0  -8.6389
    s^1  fy: x^1 y^2 z^0  -5.0564
    s^1  fx: x^0 y^1 z^1  -3.3578
    s^1  fz: x^0 y^2 z^1  6.5668
    s^2  fz: x^0 y^0 z^0  9.6229
    s^2  fx: x^0 y^1 z^0  8.4267
    s^2  fz: x^0 y^2 z^0  -31.2643
    s^2  fy: x^1 y^2 z^0  15.6279
    s^2  fx: x^0 y^1 z^1  -27.0509
    s^3  fx: x^0 y^1 z^0  25.4193
    s^3  fy: x^0 y^1 z^0  -11.7400
    s^3  fz: x^1 y^1 z^0  -8.1930
    s^3  fz: x^0 y^0 z^1  -9.8555

## What did not work (within my short search; not proof of impossibility)
One straight line: reached about 14pi. Degree-2 polynomials (quadratic or cubic in s): did not leave 16pi.
Quadratic curve: degree 3 reached about 11.6pi, degree 5 symmetric about 8.4pi; degree 5 without the symmetry split reached 7.6pi.

## No pattern in the numbers
I saw no ratios or simple constants. Coefficients are not unique (many curves work, and relabelling points of the surface changes them), so no
"true equation" can be read off. To get one, first fix that freedom (e.g. choose the curve minimising a natural quantity).

## Published work (searched 29 Dec 2026, short search)
The "Optiverse" flip from the 16pi shape is computed numerically, no formula for the path (arxiv.org/pdf/math/9905020).
Bednorz-Bednorz give explicit formulas for a whole flip, with no energy bound in the abstract (arxiv.org/abs/1711.10466; only abstract read).

## Files
lib.py, opt.py (python3 opt.py cubic_deg3), prune.py, ver.py NAME, dense.py. Coefficients: npz key C (3 x 36 x 3, monomial order geom.MON).
ver.py and dense.py are the checks. Search is not exactly repeatable (time limits).
