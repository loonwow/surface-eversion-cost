# The previous, longer formula, checked by Lean's kernel alone

The current version is `../lean-kernel/`, a much shorter formula. This one is kept as a second path to the same claim.

The check in `../lean-full/` runs its arithmetic as compiled code (`native_decide`, one extra axiom). Here all of it is done by Lean's kernel, the small part of
Lean that accepts or rejects proofs. No compiled code is trusted. Axioms used: propext, Classical.choice, Quot.sound (Lean's three standard ones).

**What is proved** (`src/Result.lean`). The statements are those of `../lean-full/` with the hypothesis `check` removed:
- `flip_path`: every F_s, 0 <= s <= 1, is an immersion on the four rectangles; W' < 0 for 0 < s <= 0.98; W <= 7.71 pi for 0.98 <= s <= 1.
- `whole_flip`: W <= 16 pi for -1 <= s <= 1, with equality only at s = 0.
- `price_is_16pi`: the whole claim about the formula itself.

`src/Spec.lean` says what the surfaces, the energy density, the derivatives and the integral are. It is the same file as in `../lean-full/`.

**What it still assumes.** The hypotheses written in the theorems, as in `../lean-full/TRUST.md`, section 3: a square root of 3, the function t^(-5/2), an integral with the usual properties,
the mean value theorem, that W, W' and W'' are the integrals of the density and its s-derivatives, W'(0) = 0, the value 16 pi of the halfway surface, and the theorems of
Max and Banchoff, Hughes, and Li and Yau.

**How it works.** The interval 0 <= s <= 1 is cut into 42 stretches. On three of them, next to s = 0, the second derivative of the energy is shown to be negative; on 37 the first derivative;
on two, next to s = 1, the energy itself is bounded. For each stretch the surface is cut into patches, and on each patch every quantity is a polynomial plus a proved bound for the error.
- *Large numbers.* All coefficients of a polynomial are packed into one large whole number, 128 bits for each. One multiplication of whole numbers then multiplies two
  polynomials (Kronecker substitution, a standard method). Lean's kernel hands such multiplications to the GMP library, so GMP is trusted, as it is for the kernel in general.
- *One rule for all stretches.* The stretches use 56,158 patches in all, but only 6,756 different ones. The theorem `runU_ok` in `src/Path.lean` lets the kernel work out the shape of a patch once
  and use it for every stretch that needs it.

| File | Content | Has to be read? |
|---|---|---|
| Spec | what is claimed | yes |
| Result | the final theorems | yes, the statements |
| Program | the calculation, as definitions | no |
| Data | the stretches, and how the surface is cut up for each (one letter for each cut or patch, 113 kB). These are all the data | no |
| Fill, Join, Part1 to Part4 | write down the claims for the groups of patches and add them up. Not trusted: the kernel checks every claim | no |
| Numbers, Model, Calculus, Patch, Path | the proof that the answers of the program enclose the exact integrals, and that the stretches cover the path | no |

**Checked besides:** nanoda accepted the finished proof with the same three axioms and no errors (31 December 2026, exit code 0, 79 minutes with 3 threads on a busy machine).

**Measured:** about 3.3 hours of processor time, 65 minutes on four cores, 2.3 GB of memory for each of four jobs.

Run `./check.sh`. `SECOND=1 ./check.sh` also gives the finished proof to nanoda, a checker written separately from Lean's kernel. Written and checked by AI; no mathematician has reviewed it.
