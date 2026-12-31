# One stretch of the flip, checked by Lean's kernel alone

A trial, not a replacement for the full check in `../lean-full/`. That check covers all 41 stretches of 0 <= s <= 1 but runs its arithmetic
as compiled code (`native_decide`, one extra axiom). Here one of the 41 stretches is checked without compiled code.

**What is proved** (`src/S22_final.lean`, theorem `stretch22`): for every s with |s - 581959/2^20| <= 22719/2^20 (0.5333 to 0.5767) the surface F_s is an
immersion, and the integral of the s-derivative of the energy density is negative. The surface, the energy density, the derivatives and the integral are those of `src/Spec.lean`,
the same file as in `../lean-full/`.
Axioms used: propext, Classical.choice, Quot.sound (Lean's three standard ones).

**What it assumes** (hypotheses in the theorem): a square root of 3, a function t^(-5/2), and an integral with the usual properties exist.
That W'(s) equals the integral in the theorem is not part of the statement; in `../lean-full/` it is a hypothesis taken from the paper.

**How it works.** A polynomial with many coefficients is packed into one large whole number, 128 bits for each coefficient. One multiplication of large whole numbers
then multiplies two polynomials. Lean's kernel hands such multiplications to the GMP library, so GMP is trusted, as it is for the kernel in general.
The guesses (the inverse, the root, the subdivision into 1009 patches) are not trusted; each is checked.

**Measured:** about 0.5 s for a patch, 9 minutes of processor time for the stretch, 2.3 GB of memory for each of the 28 files.

**Not done:** the other 40 stretches. 35 of them have the same form as this one. Three (near s = 0) need the second derivative and two (near s = 1) the energy itself.

Run `./check.sh`. Written and checked by AI; no mathematician has reviewed it.
