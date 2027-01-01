# The flip whose energy falls from 16 pi to 4 pi, checked by Lean's kernel alone

The path is Psi + s U1 + s^2 U2 + s^3 U3. `src/Spec.lean` defines it, and for any map of the sphere to space what an immersion, the energy and a regular homotopy are. No compiled code is trusted.
Axioms used: propext, Classical.choice, Quot.sound (Lean's three standard ones).

**What is proved:** three theorems at the end of `src/Result.lean`, about the actual real numbers.
0. `flip_falls`: the path is a regular homotopy that turns the round sphere inside out; four sheets meet at the halfway surface; the energy is 16 pi there and 4 pi at both ends, the same at s and -s, and it falls strictly from the halfway surface to either end.
1. `flip_costs_16pi`, which follows from it: the path is a regular homotopy that turns the round sphere inside out; it costs at most 16 pi, and 16 pi only at the halfway surface, where four sheets meet.
2. `price_is_16pi`: every eversion from a round sphere to the same sphere with every point at the opposite place has a time at which four sheets meet, and at that time it costs at least 16 pi. (Every path that satisfies `Regular` and `OppositeEnds` in `Spec.lean`.)

The first two are about one path and have no hypothesis. The third has only the two that say what an eversion is. Nothing else is assumed.

Two known theorems are proved on the way: every such eversion has four sheets through a point at some time (Max and Banchoff; Hughes; `Sheets.four_sheets`), and n sheets through a point cost at least 4 pi n (Li and Yau 1982; `Plane.li_yau`). `TRUST.md` says what a reader has to judge.

**How it works.** The halfway surface: its bending density is the Laplacian of log C, with a positive polynomial C of degree 8, and by the divergence theorem on the six faces of the sphere the integral of that is 16 pi. After it, the time is cut into 37 stretches, and on each the sign of a derivative of the energy is proved. From the halfway surface to s = 1: the second derivative is negative for 0 <= s <= 1/16, where the slope is 0 at s = 0 by symmetry, and the slope is negative for 1/16 <= s <= 1. From the round sphere, with t = 1/s: the second derivative is positive for 0 <= t <= 1/32, where the slope is 0 at t = 0 by symmetry, and the slope is positive for 1/32 <= t <= 1. The round sphere costs exactly 4 pi (`src/Round.lean`, by the divergence theorem, without patches). For each stretch the surface is cut into patches, and on each patch every quantity is a polynomial plus a proved bound for the error.
- *Four sheets.* The number of pairs of opposite points that meet during an eversion is odd; if four sheets never met it would be even. Lean counts with sums over a fine grid, so nothing has to be in general position. The argument is in `FOUR-SHEETS.md`.
- *The halfway surface as one fraction.* In the coordinates of the sphere it is a polynomial of degree 4 divided by another (`half_v` in `src/Calculus.lean`), so one division gives it on a whole patch.
- *Degree.* Polynomials have degree at most 10 in the two coordinates of a patch and at most 4 in time.
- *Large numbers.* All coefficients of a polynomial are packed into one large whole number, 128 bits for each. One multiplication of whole numbers then multiplies two polynomials (Kronecker substitution, a standard method). Lean's kernel hands such multiplications to the GMP library, so GMP is trusted, as it is for the kernel in general.
- *One rule for all stretches.* The stretches use 9,709 patches in all (423 of them for second derivatives), in groups. The kernel works out the shape of a patch once for each group and uses it for every stretch in the group (`AccR.run` in `src/Path.lean`). The groups cover 1,195 different rectangles: some are reached by more than one order of cuts and are worked out again each time.

| File | Content | Has to be read? |
|---|---|---|
| Spec | the definitions | yes |
| Result | the final theorems | yes, their statements and the definitions before them |
| Geometry | the integrand is H^2 dA, the six faces cover the sphere once, the symmetries | the statements of `integrand_is_H2dA`, `face_cover`, `face_unique`, which say how to read the definition of the energy |
| Program | the calculation, as definitions | no |
| Data | the stretches, and how the surface is cut up for each (one letter for each cut or patch, 5 kB) | no |
| Fill, Join, Part1 to Part4 | write down the claims for the groups of patches and add them up. Not trusted: the kernel checks every claim | no |
| Halfway, Half16 | why the halfway surface costs 16 pi | no |
| Change, Energy, Faces | change of variables in the integral and in H^2 dA; the energy is twice the integral over the four rectangles that the program uses, and the same at the times s and -s | no |
| Smooth | the path is a regular homotopy | no |
| Plane, Stokes, Simon, Turn, Bump, Local, LiYau | n sheets through a point cost at least 4 pi n: smooth functions of two variables, the divergence theorem on the six faces, L. Simon's monotonicity identity, moving the points inside a face, the share of each sheet | no; `li_yau` in LiYau can be read by itself |
| Exists | the integrals in the definition of the energy exist, at every time of every regular homotopy. No other file uses it | no; the statement of `energy_exists` can be read by itself |
| Cochain, Signs, OddEnd | four sheets, the counting tools: sums over a grid, Stokes' formula for them, signs of slowly varying functions | no |
| Param, Push, Grid | four sheets, the geometry: the sphere in two parameters, a field transverse to all sheets, the fact that nearby points on pushed sheets stay apart, and all of it on a fine grid | no |
| Counts, Halve, Slide, Ends, Four | four sheets, the argument: the same count is even (Halve) and odd (Slide, Ends) | no; `four_sheets` in Four can be read by itself |
| Real | the real numbers, constructed from fractions, and the least upper bound property | no |
| Reals, Integral, Bounds, Pi | square roots, integrals and their rules, differentiation under the integral, 3.14159265 <= pi, all from the least upper bound property | no |
| Density | the energy has the two derivatives in time that the program bounds | no |
| Round | the round sphere costs exactly 4 pi | no |
| Numbers, Model, Calculus, Patch, Path | the proof that the answers of the program enclose the exact integrals, that the derivatives are the right ones, and that the stretches cover the path | no |

**Checked besides:** nanoda, a checker written separately from Lean's kernel, accepted the finished proof with the same three axioms (1 January 2027, 15 minutes on four cores). In earlier versions of these files the check failed when one sign in the table of coefficients was changed, and when the limit was set a little lower than was proved. This shows that the check can fail.

Run `./check.sh` (about 19 minutes on four cores, about 2.5 GB of memory for each of four jobs). `SECOND=1 ./check.sh` also runs nanoda (about 35 minutes in all; nanoda needs about 7 GB). The full run of 1 January 2027 took 34 minutes 46 seconds. The check before it, which bounded the energy and not its slope, took 17 minutes 31 seconds. Written and checked by AI; no mathematician has reviewed it.
