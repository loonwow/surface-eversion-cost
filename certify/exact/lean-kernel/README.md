# The flip that stays at or below 16 pi, checked by Lean's kernel alone

The path is Psi + s U1 + s^2 U2 + s^3 U3. `src/Spec.lean` defines it, together with immersion and the energy density. No compiled code is trusted.
Axioms used: propext, Classical.choice, Quot.sound (Lean's three standard ones).

**What is proved:** one theorem, `price_is_16pi` in `src/Result.lean`. The path is an eversion; it costs at most 16 pi, and 16 pi only at the halfway surface, where four sheets meet; no eversion has a lower peak.
**What it assumes:** the hypotheses written in the theorem: the real numbers, what the energy is, that the immersion statement gives a regular homotopy, two published theorems and the link to them. `TRUST.md` lists them all, and what is done outside Lean.

**How it works.** The halfway surface: its bending density is the Laplacian of log C, with a positive polynomial C of degree 8, and by the divergence theorem the integral of that is 16 pi. After it, the time is cut into 28 stretches. On two of them, next to the halfway surface, the second derivative of the energy is shown to be negative; on the others the energy itself is bounded by 15.999 pi. For each stretch the surface is cut into patches, and on each patch every quantity is a polynomial plus a proved bound for the error.
- *Large numbers.* All coefficients of a polynomial are packed into one large whole number, 128 bits for each. One multiplication of whole numbers then multiplies two polynomials (Kronecker substitution, a standard method). Lean's kernel hands such multiplications to the GMP library, so GMP is trusted, as it is for the kernel in general.
- *One rule for all stretches.* The stretches use 24,116 patches in all, but only 7,208 different ones. The kernel works out the shape of a patch once and uses it for every stretch that needs it (`AccR.run` in `src/Path.lean`).

| File | Content | Has to be read? |
|---|---|---|
| Spec | the definitions | yes |
| Result | the final theorem | yes, its statement and the definitions before it |
| Geometry | the integrand is H^2 dA, the four rectangles are half of the sphere, the symmetries | `conj`, `imul`, `quart`, used in the final theorem; and the statements of `integrand_is_H2dA`, `chart_cover`, `chart_unique`, `path_half`, which say how to read it |
| Program | the calculation, as definitions | no |
| Data | the stretches, and how the surface is cut up for each (one letter for each cut or patch, 20 kB) | no |
| Fill, Join, Part1 to Part4 | write down the claims for the groups of patches and add them up. Not trusted: the kernel checks every claim | no |
| Halfway, Flux | why the halfway surface costs 16 pi | no |
| Reals, Integral, Bounds, Pi | square roots, integrals and their rules, differentiation under the integral, 3.14159265 <= pi, all from the least upper bound property | no |
| Density | the energy has the two derivatives in time that the program bounds | no |
| Numbers, Model, Calculus, Patch, Path | the proof that the answers of the program enclose the exact integrals, that the derivatives are the right ones, and that the stretches cover the path | no |

**Checked besides:** nanoda, a checker written separately from Lean's kernel, accepted the finished proof with the same three axioms (31 December 2026, 19 minutes on four cores). Asking for slightly more than was proved (a limit of 15.998 pi, or either range one step of 2^-20 longer) is rejected. So were, in an earlier version of these files, the ones with one sign changed in the table of coefficients.

Run `./check.sh` (24 minutes on four cores, 2.3 GB of memory for each of four jobs). `SECOND=1 ./check.sh` also runs nanoda. Written and checked by AI; no mathematician has reviewed it.
