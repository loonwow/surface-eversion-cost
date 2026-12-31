# A path of surfaces with decreasing Willmore energy: Lean proof

Plain Lean 4 (version 4.37.1), no Mathlib, no other packages.

**Three theorems, one method.** `flip_path` (added last, the one the paper now uses) is about the single formula for the whole flip. `line_path` and
`willmore_path` are about two earlier versions of the route. The statements are in `src/Statement2.lean` and `src/Statement.lean`.

## The one formula (`src/Statement2.lean`)

`Spec.Flip` is F_s = (1 - s²) P_(3s/2) + 6 s⁵ (Y, X, -Z), with P as below. Under the assumptions below, with W'(0) = 0:

- `flip_path`: every F_s with 0 ≤ s ≤ 1 is an immersion on the four rectangles; W'(s) < 0 for 0 < s ≤ 0.98; W is strictly decreasing on [0, 0.98];
  W ≤ 7.71 π for 0.98 ≤ s ≤ 1, where the surface is already nearly round;
- `flip_ends`: F_0 = Psi, F_1 = 6 (Y, X, -Z), F_(-1) = -F_1 (no assumptions);
- `flip_mirror`: F_(-s)(i/conj z) is F_s(z) turned by 90 degrees (no assumptions).

W'(0) = 0 is not deep here: by `flip_mirror` W is an even function of s. It is a hypothesis in Lean.
The program shows W'' < 0 on 3 stretches at the start, W' < 0 on 36 stretches up to s = 0.98875, and W ≤ 7.71 π on 2 stretches from s = 0.9775 to 1.
(An earlier version tried W'' > 0 at the end. The program answered "no": the error allowance was too large to tell. That the energy falls there too is checked only by ../../one-formula/.)

`src/Bridge.lean`, no assumptions beyond t^(-5/2):
- `integrand_is_H2dA`: `Spec.h` is ((k1+k2)/2)² times the area element, with k1, k2 the principal curvatures defined by the two fundamental forms;
- `flip_half`: F_s(-z) = diag(-1,-1,1) F_s(z); `flip_depends_on_z`: F_s depends only on z = a/b.

`src/Cross.lean`: the four zeros of D, the normals there, the exact speeds v, v, -v, -v with v > 4, and `clean_crossing`: the four normals in space-time are linearly independent.

`src/Main.lean` joins the pieces:
- `whole_flip`: with W(0) = 16 π and W(-s) = W(s) as hypotheses, W ≤ 16 π on [-1,1], with equality only at s = 0. `result_flip` in `src/RunFlip.lean` is this with the computation plugged in;
- `exact_cost`: if also every eversion has four sheets through a point at some time, and that costs 16 π (hypotheses), then 16 π is the least possible peak. Pure logic about arbitrary objects.

`src/Price.lean` says the whole claim about the formula itself:
- `FourSheets f`: four different points of the sphere go to one point of space (a definition). `flip_four_sheets`: proved for F_0;
- `OppositeEnds p`: round spheres at times 1 and -1, every point of one opposite to the same point of the other (a definition). `flip_opposite_ends`: proved for F;
- `price_is_16pi`: F costs at most 16 π, and 16 π only at s = 0; no eversion has a lower peak. Its hypotheses, all named: those of `flip_path`; the energy
  ignores a quarter turn and a relabelling; W(F_0) = 16 π; the immersion statement makes F a regular homotopy; every eversion has a time with `FourSheets` (Hughes,
  with the limit argument); `FourSheets` costs 16 π (Li-Yau). The energy `E` is a function of the surface, tied to `Spec.h` through `Analysis`.

`line_path`: the straight line (1-t) P_1 + t Q from P_1 to a round sphere consists of immersions with W ≤ 7.71 π (13 stretches).

## The cubic path (`src/Statement.lean`)

`src/Spec.lean` defines an explicit family of surfaces P_s, 0 ≤ s ≤ 1: P_s = Psi + s·C1 + s²·C2 + s³·C3, with exact coefficients.
W(s) is the energy, the integral of H² dA (H = average of the principal curvatures). The theorem `willmore_path` in
`src/Statement.lean` says, under the assumptions below:

- (I) every P_s with 0 ≤ s ≤ 1 is an immersion on the four parameter rectangles;
- (M) W'(s) < 0 for 0 < s ≤ 1;
- (D) W is strictly decreasing on [0,1], so W(s) < W(0) for 0 < s ≤ 1;
- (E) W(1) ≤ 7.71 π.

`src/Cover.lean` proves in addition (the theorem does not use it):

- `chart_cover`: every point of the sphere is, up to z → -z, in one of the four closed rectangles;
- `chart_unique`: interior points are met only once;
- `P_neg`: P_s(-z) = diag(-1,-1,1) P_s(z). Together these are the reason for the factor 2 in `Spec.total`.

## What is assumed

These are hypotheses of the theorem, stated for an arbitrary ordered field. They are true for the real numbers, but that is not
proved in Lean here.

| hypothesis | content | why it is standard |
|---|---|---|
| `r3`, `hr3` | a number ≥ 0 with square 3 | √3 exists |
| `hpi` | 3.14159265 ≤ pi | digits of π; `pi` is used only in (E) |
| `rt`, `hrt` | for t > 0: rt t > 0 and (rt t)² t⁵ = 1 | t^(-5/2) exists |
| `IsInt K J` | J is linear and monotone on a class K of functions on [-1,1]², right on monomials, additive under halving | Riemann integral on continuous functions |
| `Partials` | the first and second partial derivatives of the surfaces exist where the denominator C is not 0 | rational functions |
| `NegDeriv` | negative derivative on [a,b] implies f(b) < f(a) | mean value theorem |
| `Analysis.d1, d2` | the integrand h has two derivatives h1, h2 in s | smooth formula, because every P_s is an immersion |
| `Analysis.k0, k1, k2` | h, h1, h2 can be integrated | they are continuous |
| `Analysis.W_eq` | W is the integral of h | definition of W |
| `Analysis.W1_eq, W2_eq, dW, dW1` | W' = W1 and W'' = W2 are the integrals of h1 and h2 | differentiation under the integral over a compact set |
| `Analysis.crit` | W'(0) = 0 | Psi is a critical point of the energy; this is a fact about this surface, taken from outside |

`Analysis` is assumed only after (I): the theorem first proves (I), then uses it. At s = 0 and s = 1 the derivatives are two-sided;
this is harmless. The surfaces are defined for all s. For s < 0 they are mirror images (`flip_mirror`), so immersions too. Beyond s = 1: C and g are continuous in (x, y, s) and
not 0 on the compact set rectangles × {1}, so they are not 0 for s slightly above 1. This step is read on paper, not in Lean. (The separate program one-formula/ certifies immersions on -0.024 ≤ s ≤ 1.006.)

Read on paper, not stated in Lean: immersion
on the rectangles together with the cover gives an immersion of the whole sphere. Reason: F_s is one map of the sphere, it depends only on the point z (`flip_depends_on_z`), and whether its
derivative is injective at a point does not depend on the chart. Every point lies in a closed rectangle or is -z of such a point (`chart_cover`, `flip_half`), and the charts are smooth with
invertible derivative there. So nothing has to match along the edges.

## What has to be trusted

- `src/Spec.lean`, `src/Price.lean`, `src/Main.lean`, `src/Statement2.lean` and `src/Statement.lean` say what is meant. The other files need not be read.
- Lean's kernel, for `willmore_path`. It uses only Lean's three usual axioms (propext, Classical.choice, Quot.sound).
- For the numerical part, `computed`, `computedFlip` and `computedLine` in the three `Run` files: also Lean's compiler and runtime and the C compiler that
  comes with Lean. The check is run as compiled code (`native_decide`, one extra axiom), not by the kernel. What is evaluated is
  `instDecidableEqBool (Cert.checkOne 30) true`. For the check as written here the kernel alone would be far too slow: about 0.6 ms
  for one fixed-point multiplication step, by estimate 10^5 times as long as compiled code, for a run that takes more than an hour of processor time.
  That is not a limit in principle: `../lean-kernel/` checks one of the 41 stretches with other arithmetic and the kernel alone, in 9 minutes. The other 40 rest on the compiler.
  `result` is `willmore_path` with `computed` put in.

## How to run

    ./check.sh            # everything
    ./check.sh --norun    # proofs only
    ONLY=RunFlip ./check.sh    # proofs and the computation for the one formula

Lean is taken from `./toolchain` if present, otherwise from PATH. The script builds in a temporary folder, looks for `sorry`, axioms and
similar words, compiles all files, prints the axioms and runs the computation. `check.log` is the output of one full run.
Time on 4 cores: about 45 minutes on 4 cores, of which the one-formula flip takes 20 minutes.

See `TRUST.md` for one page on what is proved, what is trusted and what is assumed.

## How it works

For the cubic path [0,1] is cut into 27 stretches. On the first three (0 ≤ s ≤ 0.06) the program shows W'' < 0, which gives W' < 0 because W'(0) = 0; on the
others it shows W' < 0 directly. (E) is one more integral at s = 1. Each rectangle is subdivided into cells; on a cell the
integrand is enclosed by a polynomial with integer coefficients plus an error bound, and integrated exactly.
Order of the files: `Basic0 TM Geo Cell` (basics), `Fast Check` (the program), `PA … FR` (its arithmetic is sound), `GR … SE`
(surfaces and derivatives), `HI CT IN SW` (integrand, cells, subdivision), `JB FI` (stretches, conclusion).
`Line LP` belong to the straight line, `One OP OF Bridge Cross Main Price` to the one formula.
Comments with labels such as "METHOD A2" refer to steps of a written derivation that is not needed for the check.

## Changes since the first version of statement and program

- Statement: the mean value step is now the general hypothesis `NegDeriv` instead of one about W'; `Analysis` contains
  W' = W1 on all of [0,1] and W1' = W2; conclusion (D) is new.
- Program: a missing test was added (the sign of the guess for g^(-1/2)); a shift fallback that could not be proved was replaced; all
  operations got overflow and shape guards. The computation was repeated afterwards.
