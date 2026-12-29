# A path of surfaces with decreasing Willmore energy: Lean proof

Plain Lean 4 (version 4.37.1), no Mathlib, no other packages.

## What is proved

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
this is harmless because P_s is defined for all s and stays an immersion slightly beyond [0,1].

Read on paper, not stated in Lean: H² dA equals the formula `Spec.h`; P_s depends only on z = a/b, not on a and b; and immersion
on the rectangles together with the cover gives an immersion of the whole sphere.

## What has to be trusted

- `src/Spec.lean` and `src/Statement.lean` say what is meant. The other files need not be read.
- Lean's kernel, for `willmore_path`. It uses only Lean's three usual axioms (propext, Classical.choice, Quot.sound).
- For the numerical part, `computed : checkAll 30 = true` in `src/Run.lean`: also Lean's compiler and runtime and the C compiler that
  comes with Lean. The check is run as compiled code (`native_decide`, one extra axiom), not by the kernel.
  `result` is `willmore_path` with `computed` put in.

## How to run

    ./check.sh            # everything
    ./check.sh --norun    # proofs only

Lean is taken from `./toolchain` if present, otherwise from PATH. The script builds in a temporary folder, looks for `sorry`, axioms and
similar words, compiles all files, prints the axioms and runs the computation. `check.log` is the output of one full run.
Time on 4 cores: about 1 minute for the proofs, 13 to 16 minutes for the computation (about 1 hour of CPU time).

## How it works

[0,1] is cut into 27 stretches. On the first three (0 ≤ s ≤ 0.06) the program shows W'' < 0, which gives W' < 0 because W'(0) = 0; on the
others it shows W' < 0 directly. (E) is one more integral at s = 1. Each rectangle is subdivided into cells; on a cell the
integrand is enclosed by a polynomial with integer coefficients plus an error bound, and integrated exactly.
Order of the files: `Basic0 TM Geo Cell` (basics), `Fast Check` (the program), `PA … FR` (its arithmetic is sound), `GR … SE`
(surfaces and derivatives), `HI CT IN SW` (integrand, cells, subdivision), `JB FI` (stretches, conclusion).
Comments with labels such as "METHOD A2" refer to steps of a written derivation that is not needed for the check.

## Changes since the first version of statement and program

- Statement: the mean value step is now the general hypothesis `NegDeriv` instead of one about W'; `Analysis` contains
  W' = W1 on all of [0,1] and W1' = W2; conclusion (D) is new.
- Program: a missing test was added (the sign of the guess for g^(-1/2)); a shift fallback that could not be proved was replaced; all
  operations got overflow and shape guards. The computation was repeated afterwards.
