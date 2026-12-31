# The flip that stays at or below 16 pi, checked by Lean's kernel alone

The path is Psi + s U1 + s^2 U2 + s^3 U3. `src/Spec.lean` defines it, together with immersion and the energy. No compiled code is trusted.
Axioms used: propext, Classical.choice, Quot.sound (Lean's three standard ones).

**What is proved** (`src/Result.lean`)
- `path_energy`: all surfaces of the second half are immersions, and their energy is below that of the halfway surface or at most 15.999 pi. The half is cut in two: (1, s) and (s, 1) for 0 <= s <= 1, where (u, v) stands for the time v/u.
- `path_ends`, `path_mirror`: the halfway surface, the round ends, and the quarter turn that gives the first half from the second.
- `price_is_16pi`: the whole claim as one theorem: the path is an eversion, it costs at most 16 pi, 16 pi only at the halfway surface, where four sheets meet, and no eversion has a lower peak. Here the value 16 pi of the halfway surface is a hypothesis.
- `price_is_16pi_from_flux` (`src/Halfway.lean`): the same without that hypothesis. Lean checks that the bending density of the halfway surface is the Laplacian of log C, with a positive polynomial C of degree 8. What is left as a hypothesis is a textbook fact, the integral of such a Laplacian over the plane.

**What it assumes:** the hypotheses written in the theorems. `TRUST.md` lists them, and what is done outside Lean.

**How it works.** The time is cut into 28 stretches. On two of them, next to the halfway surface, the second derivative of the energy is shown to be negative; on the others the energy itself is bounded.
For each stretch the surface is cut into patches, and on each patch every quantity is a polynomial plus a proved bound for the error.
- *Large numbers.* All coefficients of a polynomial are packed into one large whole number, 128 bits for each. One multiplication of whole numbers then multiplies two
  polynomials (Kronecker substitution, a standard method). Lean's kernel hands such multiplications to the GMP library, so GMP is trusted, as it is for the kernel in general.
- *One rule for all stretches.* The stretches use 24,116 patches in all, but only 7,208 different ones. The theorem `runU_ok` in `src/Path.lean` lets the kernel work out the shape of a patch once
  and use it for every stretch that needs it.

| File | Content | Has to be read? |
|---|---|---|
| Spec | what is claimed | yes |
| Result | the final theorems | yes, the statements |
| Halfway | why the halfway surface costs 16 pi | `LogFlux`, `PlanePartials`, `bend` and the last theorem |
| Geometry | the integrand is H^2 dA, and the four rectangles are half of the sphere | the statements at the `#print axioms` lines |
| Program | the calculation, as definitions | no |
| Data | the stretches, and how the surface is cut up for each (one letter for each cut or patch, 20 kB). These are all the data | no |
| Fill, Join, Part1 to Part4 | write down the claims for the groups of patches and add them up. Not trusted: the kernel checks every claim | no |
| Numbers, Model, Calculus, Patch, Path | the proof that the answers of the program enclose the exact integrals, and that the stretches cover the path | no |

**Checked besides:** nanoda accepted the finished proof with the same three axioms (31 December 2026, 18 minutes on four cores). Asking for slightly more than was proved (a limit of 15.998 pi, or either range one step of 2^-20 longer) is rejected, and so are the files with one sign changed in the table of coefficients.

**Measured:** about 1.2 hours of processor time, 24 minutes on four cores, 2.3 GB of memory for each of four jobs.

Run `./check.sh`. `SECOND=1 ./check.sh` also gives the finished proof to nanoda, a checker written separately from Lean's kernel. Written and checked by AI; no mathematician has reviewed it.
