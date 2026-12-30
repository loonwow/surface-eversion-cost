# The Lean files as text

30 December 2026. For chats that cannot open `Lean check.zip`. AI-made, not reviewed by any mathematician.
These are the files that say what is claimed and that connect it with the geometry, copied unchanged. The zip holds the rest: the program inside Lean and the proof that it is correct (about 30 files).

**What to check:** does `Spec.lean` describe the surface and the energy of the draft? Do `Statement2.lean`, `Main.lean` and `Price.lean` say what the draft says they say, with every assumption visible as a hypothesis?

# FILE TRUST.md

~~~~text
# What Lean proves here, and what is trusted

30 December 2026, by Claude (AI). Not reviewed by any mathematician. Names refer to the files in `src/`.

## At a glance
| Step | Lean's kernel | Lean's compiled run | Outside Lean |
|---|---|---|---|
| No crease along the formula, 0 ≤ s ≤ 1 | proof that a "yes" of the checker implies it | the "yes" itself (`native_decide`: compiled code, not kernel reduction) | derivatives exist (`PartialsOf`); from four rectangles to the sphere |
| Energy falls for 0 < s ≤ 0.98, then stays ≤ 7.71π | same | same | calculus (`Analysis`, `IsInt`, `NegDeriv`, `rt`) |
| Energy also falls for 0.98 < s < 1 | no | no | the Rust and Python program; not needed for "at most 16π" |
| The integrand is H² dA | yes | - | - |
| Mirror half (s < 0), both ends, four sheets meeting at s = 0 | yes | - | that the energy ignores a turn and a relabelling (`turn`, `relabel`) |
| Halfway surface costs 16π | only its algebra (`Halfway.lean`, a separate file) | - | pen and paper, Lemma 3.3 (`half`) |
| Four sheets through a point cost 16π | no | - | Li and Yau 1982 (`liYau`) |
| Every eversion has such a moment | no | - | Hughes, Smale, a limit argument (`hughes`) |

"No `sorry` and no extra axioms" therefore does not mean "nothing left to trust".

Energy at some times, in units of π (ordinary numerics, not guaranteed bounds):

| s | 0 | 0.25 | 0.5 | 0.75 | 0.98 | 1 |
|---|---|---|---|---|---|---|
| W/π | 16 | 15.3069 | 11.2012 | 6.6202 | 4.0449 | 4 |

## 1. Proved by Lean's kernel, for every ordered field α
Axioms used: only `propext`, `Classical.choice`, `Quot.sound` (printed by `check.sh`; and `check.sh` also runs `leanchecker`, which replays all 40 files in the kernel; that would catch a proof that skipped the kernel, which a list of axioms alone might not show).
These theorems say "if the checker answers yes and the hypotheses of section 3 hold, then ...".

| Theorem | Content |
|---|---|
| `flip_path` | F_s immersed on the four rectangles for 0 ≤ s ≤ 1; W' < 0 for 0 < s ≤ 0.98; W ≤ 7.71π for 0.98 ≤ s ≤ 1 |
| `whole_flip` | W ≤ 16π for -1 ≤ s ≤ 1, equality only at s = 0 |
| `flip_ends`, `flip_mirror`, `flip_half`, `flip_depends_on_z` | the ends, both symmetries, independence of the coordinates a, b. No hypotheses |
| `integrand_is_H2dA` | the integrand is ((k1+k2)/2)² times the area element |
| `chart_cover`, `chart_unique` | the four rectangles cover the sphere up to z → -z; interior points are met once |
| `zero_real`, `zero_imag`, `speed_real`, `speed_imag`, `speed_big`, `clean_crossing` | the exact numbers of the four-sheet crossing |
| `price_is_16pi` | the whole claim about the formula itself: F ends at opposite round spheres, costs at most 16π, 16π only at s = 0, and no eversion has a lower peak. "Four sheets" and "opposite ends" are definitions here. Extra hypotheses: `turn`, `relabel`, `half`, `reg`, `hughes`, `liYau` (see `Price.lean`) |
| `flip_four_sheets`, `flip_opposite_ends` | F_0 sends four different points of the sphere to one point; the ends of F are round spheres with opposite points. No hypotheses beyond the square roots |
| `exact_cost` | the same last step as pure logic about arbitrary objects |
| `line_path`, `willmore_path` | two earlier versions of the route |

Overflow, array bounds and rounding are part of these proofs. They are not assumptions.

## 2. Trusted because the check runs as compiled code
Three theorems have one extra axiom each:

| Theorem | Statement | Extra axiom |
|---|---|---|
| `computedFlip` (the one the paper uses) | `Cert.checkOne 30 = true` | `computedFlip._native.native_decide.ax_1_1` |
| `computedLine` (earlier version) | `Cert.checkLine 30 = true` | `computedLine._native.native_decide.ax_1_1` |
| `computed` (earlier version) | `Cert.checkAll 30 = true` | `computed._native.native_decide.ax_1_1` |

`result_flip` and `result` inherit them. The axiom says: the compiled program answered `true`, so the Lean definition equals `true`. This trusts Lean's compiler, the C compiler that comes with it, the processor, and
the built-in versions of basic operations. `TrustedOps.lean` lists the latter for the 1004 definitions the three checks can reach (its full output: `TrustedOps-output.txt`):

- **Whole numbers:** `Nat` and `Int` (add, sub, mul, div, mod, pow, shifts, `land`, `log2`, comparisons, `natAbs`). They are exact and unbounded in Lean; the compiled code uses a big-number library.
- **Machine words:** `Int64` and the `UInt` conversions. They wrap at 2^64 by definition; the proofs show that no wrap occurs where it would matter.
- **Arrays:** `push`, `size`, `mkEmpty`, `get!`. `a[i]!` gives a default value outside the array; the proofs deal with that case.
- **Tasks:** `Task.spawn`, `Task.pure`, `Task.get`. In Lean's logic a task is just its value, so the order of threads cannot matter there. Trusted: the thread runtime returns that value.
- **Faster replacements inside Lean's library:** for lists (`map`, `append`, `take`, `length`, `flatten`; Lean proves these equal, `csimp`), and `Array.mapMUnsafe` for `Array.mapM` (trusted, `implemented_by`). Our own files contain no such replacement and no `unsafe` or `partial` definition.

Not relevant: the unbounded `Int` models in `TM.lean`. The running checker does not use them. It uses the 64-bit models of `Fast.lean`.

## 3. Hypotheses, visible in the theorem statements
| Name | Content | Where it is justified |
|---|---|---|
| `r3`, `rt`, `hpi` | √3 and t^(-5/2) exist; π ≥ 3.14159265 | textbook |
| `IsInt K J` | an integral over the square: linear, monotone, right on u^i v^j, additive under halving | textbook (Riemann integral of continuous functions) |
| `NegDeriv` | negative derivative on [a,b] gives f(b) < f(a) | mean value theorem; false in some ordered fields, for instance the rationals, true for the reals |
| `PartialsOf` | the partial derivatives exist on the closed rectangles | rational functions with nonzero denominator |
| `Analysis` | W, W', W'' are the integrals of the integrand and its s-derivatives, two-sided also at s = 0 and 1 | differentiation under the integral; immersion is an open condition (README) |
| `Analysis.crit` | W'(0) = 0 | W(-s) = W(s) |
| `mirror`; in `price_is_16pi` instead `turn`, `relabel` | W(-s) = W(s); there derived from: the energy ignores a quarter turn of space and a relabelling of the sphere | `flip_mirror`; the energy is defined by the shape alone |
| `half` | W(0) = 16π | paper, Lemma 3.3, by hand; its algebra in `Halfway.lean` (separate file) |
| `reg` | the immersion statement makes the flip a regular homotopy (`Regular` itself is not defined in Lean) | F_s is a polynomial in s; chart gluing; mirror half |
| `fourSheets`, `hughes` | every eversion has four sheets through a point at some time | paper, Section 6: Hughes, Smale, our example, a limit argument |
| `liYau` | that costs at least 16π | Li and Yau 1982, Theorem 6 |

**Smoothness.** `PartialsOf` and `Analysis` speak only about the flip itself, which is given by polynomials and quotients with nonzero denominators, so it has all derivatives, also a little beyond s = 0 and s = 1. Other eversions enter only through `Regular`, `hughes` and `liYau`; no derivative in time is asked of them.

**Rounding in the checker.** Its right shift (`rshift` in `Fast.lean`) tests its own condition while it runs (shift ≤ 50, numbers below 2^62) and otherwise puts the whole polynomial into the error. `rshift_sound` proves both cases; nothing is left as an assumption. The shift capped at 63 belongs to the other program, in Rust. Lean has the rule for it too (`clip_shift`, for numbers below 2^63, and `norm_I0`, that rounded numbers are far smaller), but that the Rust code equals the Lean model is read, not proved.

## 4. Not in Lean at all
- That W falls between s = 0.98 and 1 (only the Rust and Python program shows it; not needed for "at most 16π").
- That immersion on the four rectangles gives immersion of the sphere, and that F_s for s < 0 is an immersion (short steps from the theorems above).

## 5. Comments compared with definitions and proofs
Every comment in the files that define or run the check was compared with the code; in the files that only contain proofs, the comments were read next to the statements they describe.
No definition or theorem was wrong. These comments were wrong or too vague and were corrected on 30 December (the code without comments is unchanged, symbol for symbol):

| Place | Was | Now |
|---|---|---|
| `Fast.lean`, top | 28-bit coefficients | 37-bit |
| `One.lean`, stretches | third group is "the last 1 %" | it starts at 0.9775 and overlaps the second group, which ends at 0.98875 |
| `Statement.lean`, top | "the final theorem" | the theorem about an earlier route |
| `Main.lean`, `exact_cost` | "`F` is the flip" | intended reading, not stated in Lean |
| `Main.lean`, `whole_flip` | silent about immersions for s < 0 | says that Lean knows only `mirror` there |
| `Spec.lean`, `Analysis` | W'(0) = 0 "because Psi is critical" | for F_s because W is even |
| `Spec.lean`, `PartialsOf` | "wherever C is not 0" | only on the closed rectangles |
| `Spec.lean`, `NegDeriv` | "the only place" where the reals matter | together with roots, the integral and `Analysis` |
| `Spec.lean`, `Q`; rectangles; `Check.lean`; `Fast.lean` `lsh`; README | vague | precise |

Checked and right:
- `corr` divides by 65536 and the checker's table `corrM` holds the same numbers times 2^16; `corr_v` proves that they agree.
- `qM` holds 674250 = 44950·15, 359600 = 44950·8 and 764150 = 44950·17. `q_v` proves that it is `Spec.Q`, and `L_end` that the last surface has radius 44950·17/65536 = 11.66.
- 7.71π: the checker compares with 7.71 · 3.14159265, a rational number; `hpi` turns that into 7.71π. The error is on the safe side.
- `startC` = 1024986 is 0.97750 · 2^20. The check also demands that it is at most 0.98 and that the second group reaches 0.98.
- `IsInt` asks for less than a real integral has, so the theorem is stronger for it, not weaker.
~~~~

# FILE README.md

~~~~text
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
  `instDecidableEqBool (Cert.checkOne 30) true`. The kernel alone would be far too slow: about 0.6 ms for one fixed-point multiplication step, by estimate 10^5 times
  as long as compiled code, for a run that takes more than an hour of processor time.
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
~~~~

# FILE src/Spec.lean

~~~~text
/- What is claimed, in ordinary notation over an arbitrary ordered field α (the reals are an instance).
   Nothing in this file mentions the checker. The coefficient table is the exact one that defines the family. -/
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
namespace Spec
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-! ## Vectors and complex numbers -/
abbrev Vec (α : Type w) := Fin 3 → α
def dot (u v : Vec α) : α := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
def cross (u v : Vec α) : Vec α
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0
structure Co (α : Type w) where
  re : α
  im : α
namespace Co
def add (a b : Co α) : Co α := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : Co α) : Co α := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : Co α) : Co α := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
instance : Add (Co α) := ⟨add⟩
instance : Sub (Co α) := ⟨sub⟩
instance : Mul (Co α) := ⟨mul⟩
def real (r : α) : Co α := ⟨r, 0⟩
def i : Co α := ⟨0, 1⟩
/-- Re(a · conj b); in particular reConj a a = |a|² -/
def reConj (a b : Co α) : α := a.re * b.re + a.im * b.im
end Co
open Co

/-! ## The surfaces P_s = Psi + s C1(p) + s² C2(p) + s³ C3(p)
A point of the sphere is z = a/b (z = ∞ is b = 0). With b = 1 the formulas are the usual ones in z; for general b they are
the same formulas with numerators and denominators multiplied by |b|⁸ (Psi) and |b|² (p). r3 stands for the square root of 3. -/
/-- D = z⁴ + 2√3 z² - 1 -/
def D (r3 : α) (a b : Co α) : Co α := a*a*a*a + real (2 * r3) * (a*a*b*b) - b*b*b*b
/-- D* = z⁴ - 2√3 z² - 1 -/
def Dst (r3 : α) (a b : Co α) : Co α := a*a*a*a - real (2 * r3) * (a*a*b*b) - b*b*b*b
/-- N = ( i(z³ - z), z³ + z, (i/2)(z⁴ + 1) ) -/
def N (a b : Co α) : Fin 3 → Co α
  | 0 => i * (a*a*a*b - a*b*b*b)
  | 1 => a*a*a*b + a*b*b*b
  | 2 => i * real (1/2) * (a*a*a*a + b*b*b*b)
/-- A = Re(N conj D) + (1/2)|D|² e₃ -/
def A (r3 : α) (a b : Co α) : Vec α
  | 0 => reConj (N a b 0) (D r3 a b)
  | 1 => reConj (N a b 1) (D r3 a b)
  | 2 => reConj (N a b 2) (D r3 a b) + 1/2 * reConj (D r3 a b) (D r3 a b)
/-- C = (1/2)|N|² - (1/8) Re(D* conj D) + Re(N₃ conj D) + (1/4)|D|² -/
def C (r3 : α) (a b : Co α) : α :=
  1/2 * (reConj (N a b 0) (N a b 0) + reConj (N a b 1) (N a b 1) + reConj (N a b 2) (N a b 2))
  - 1/8 * reConj (Dst r3 a b) (D r3 a b) + reConj (N a b 2) (D r3 a b) + 1/4 * reConj (D r3 a b) (D r3 a b)
def Psi (r3 : α) (a b : Co α) (j : Fin 3) : α := A r3 a b j / C r3 a b
/-- p = (2x, 2y, 1 - |z|²)/(1 + |z|²) -/
def sph (a b : Co α) : Vec α
  | 0 => 2 * reConj a b / (reConj a a + reConj b b)
  | 1 => 2 * (a.im * b.re - a.re * b.im) / (reConj a a + reConj b b)
  | 2 => (reConj b b - reConj a a) / (reConj a a + reConj b b)
/-- (k,i,j,l,c0,c1,c2) means that (c0,c1,c2)/65536 · X^i Y^j Z^l is a term of C_k -/
def coeffs : List (Nat × Nat × Nat × Nat × Int × Int × Int) := [
  (1, 0, 1, 0, 326986, -165492, 0),
  (1, 0, 2, 0, 0, 0, -102621),
  (1, 0, 3, 0, -179674, 21280, 0),
  (1, 1, 0, 0, 165492, 326986, 0),
  (1, 1, 1, 0, 0, 0, -196302),
  (1, 1, 2, 0, -289105, -258214, 0),
  (1, 2, 0, 0, 0, 0, 102621),
  (1, 2, 1, 0, -258214, 289105, 0),
  (1, 3, 0, 0, -21280, -179674, 0),
  (1, 0, 0, 1, 0, 0, -163951),
  (1, 0, 1, 1, -87566, 26055, 0),
  (1, 0, 2, 1, 0, 0, 356746),
  (1, 1, 0, 1, 26055, 87566, 0),
  (1, 2, 0, 1, 0, 0, 356746),
  (2, 0, 0, 0, 0, 0, 627305),
  (2, 0, 1, 0, 215210, 26714, 0),
  (2, 0, 2, 0, 0, 0, -1018306),
  (2, 0, 3, 0, 1212, -24461, 0),
  (2, 1, 0, 0, 26714, -215210, 0),
  (2, 1, 2, 0, -475, 380205, 0),
  (2, 2, 0, 0, 0, 0, -1018306),
  (2, 2, 1, 0, -380205, -475, 0),
  (2, 3, 0, 0, -24461, -1212, 0),
  (2, 0, 1, 1, -1024947, -208950, 0),
  (2, 0, 2, 1, 0, 0, 116527),
  (2, 1, 0, 1, 208950, -1024947, 0),
  (2, 1, 1, 1, 0, 0, -155853),
  (2, 2, 0, 1, 0, 0, -116527),
  (3, 0, 1, 0, 760802, -80765, 0),
  (3, 0, 2, 0, 0, 0, 18897),
  (3, 0, 3, 0, -327017, -132043, 0),
  (3, 1, 0, 0, 80765, 760802, 0),
  (3, 1, 1, 0, 0, 0, -189736),
  (3, 1, 2, 0, 353266, -203451, 0),
  (3, 2, 0, 0, 0, 0, -18897),
  (3, 2, 1, 0, -203451, -353266, 0),
  (3, 3, 0, 0, 132043, -327017, 0),
  (3, 0, 0, 1, 0, 0, -374506),
  (3, 0, 1, 1, 180925, -41700, 0),
  (3, 0, 2, 1, 0, 0, 127496),
  (3, 1, 0, 1, -41700, -180925, 0),
  (3, 2, 0, 1, 0, 0, 127496)]
def sel (c : Int × Int × Int) : Fin 3 → Int
  | 0 => c.1
  | 1 => c.2.1
  | 2 => c.2.2
/-- component c of C_k at the point p -/
def corr (k : Nat) (p : Vec α) (c : Fin 3) : α :=
  coeffs.foldr (fun t sum => if t.1 = k then
    ((sel t.2.2.2.2 c : Int) : α) / 65536 * (p 0 ^ t.2.1 * p 1 ^ t.2.2.1 * p 2 ^ t.2.2.2.1) + sum else sum) 0
/-- the point of the surface P_s belonging to z = a/b -/
def P (r3 : α) (a b : Co α) (s : α) (c : Fin 3) : α :=
  Psi r3 a b c + s * corr 1 (sph a b) c + s^2 * corr 2 (sph a b) c + s^3 * corr 3 (sph a b) c

/-! ## Four parameter rectangles
 0: z = x+iy;  1: 1/z = x+iy;  on [0,1/2]×[-1/2,1/2]
 2: z = q/(1-iy); 3: z = iq/(1-iy);  q = 2x + (1-x)(1+y²)/2, on [0,1]×[-1,1]
 Together they contain exactly one point of each pair {z,-z}, except on edges (`chart_cover`, `chart_unique` in Cover.lean). -/
def za (k : Fin 4) (x y : α) : Co α :=
  match k with
  | 0 => ⟨x, y⟩ | 1 => ⟨1, 0⟩
  | 2 => ⟨2*x + (1 - x) * (1 + y^2) / 2, 0⟩ | 3 => ⟨0, 2*x + (1 - x) * (1 + y^2) / 2⟩
def zb (k : Fin 4) (x y : α) : Co α :=
  match k with
  | 0 => ⟨1, 0⟩ | 1 => ⟨x, y⟩ | 2 => ⟨1, -y⟩ | 3 => ⟨1, -y⟩
/-- centre and half widths of rectangle k -/
def cx (k : Fin 4) : α := match k with | 0 => 1/4 | 1 => 1/4 | 2 => 1/2 | 3 => 1/2
def hx (k : Fin 4) : α := match k with | 0 => 1/4 | 1 => 1/4 | 2 => 1/2 | 3 => 1/2
def hy (k : Fin 4) : α := match k with | 0 => 1/2 | 1 => 1/2 | 2 => 1 | 3 => 1
def InRect (k : Fin 4) (x y : α) : Prop := cx k - hx k ≤ x ∧ x ≤ cx k + hx k ∧ -hy k ≤ y ∧ y ≤ hy k
/-- the surface in rectangle k -/
def S (r3 : α) (k : Fin 4) (s x y : α) (c : Fin 3) : α := P r3 (za k x y) (zb k x y) s c

/-! ## The straight line from P_1 to a round sphere -/
/-- Q(p) = (44950/65536) (8X + 15Y, 15X - 8Y, -17Z): 44950·17/65536 times a rotation (a half turn), since 8² + 15² = 17² -/
def Q (p : Vec α) : Vec α
  | 0 => 44950 / 65536 * (8 * p 0 + 15 * p 1)
  | 1 => 44950 / 65536 * (15 * p 0 - 8 * p 1)
  | 2 => 44950 / 65536 * (-17 * p 2)
/-- (1 - t) P_1 + t Q, 0 ≤ t ≤ 1, in rectangle k -/
def L (r3 : α) (k : Fin 4) (t x y : α) (c : Fin 3) : α :=
  (1 - t) * S r3 k 1 x y c + t * Q (sph (za k x y) (zb k x y)) c

/-! ## One formula for the whole path -/
/-- F_s = (1 - s²) P_(3s/2) + 6 s⁵ (Y, X, -Z), -1 ≤ s ≤ 1, at the point z = a/b -/
def Flip (r3 : α) (a b : Co α) (s : α) : Vec α
  | 0 => (1 - s^2) * P r3 a b (3/2 * s) 0 + 6 * s^5 * sph a b 1
  | 1 => (1 - s^2) * P r3 a b (3/2 * s) 1 + 6 * s^5 * sph a b 0
  | 2 => (1 - s^2) * P r3 a b (3/2 * s) 2 - 6 * s^5 * sph a b 2
/-- the same in rectangle k -/
def O (r3 : α) (k : Fin 4) (s x y : α) (c : Fin 3) : α := Flip r3 (za k x y) (zb k x y) s c

/-! ## Derivatives and integrals, by their properties -/
/-- f has derivative f' at x: |f(x+t) - f(x) - t f'| ≤ ε|t| for |t| < δ -/
def HasD (f : α → α) (f' x : α) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ t r, -δ < t → t < δ → -r ≤ t → t ≤ r → 
    -(ε * r) ≤ f (x + t) - f x - t * f' ∧ f (x + t) - f x - t * f' ≤ ε * r
/-- ∫ u^n over [-1,1] -/
def mom (n : Nat) : α := (if n % 2 = 0 then 2 else 0) / ((n + 1 : Nat) : α)
/-- J is an integral over [-1,1]² on a class K of functions: linear, monotone, right on monomials, and additive under
    halving the square in either direction. (Riemann integral, K = continuous functions.) -/
structure IsInt (K : (α → α → α) → Prop) (J : (α → α → α) → α) : Prop where
  add : ∀ f g, K f → K g → K (fun u v => f u v + g u v) ∧ J (fun u v => f u v + g u v) = J f + J g
  smul : ∀ c f, K f → K (fun u v => c * f u v) ∧ J (fun u v => c * f u v) = c * J f
  mono : ∀ f g, K f → K g → (∀ u v, -1 ≤ u → u ≤ 1 → -1 ≤ v → v ≤ 1 → f u v ≤ g u v) → J f ≤ J g
  mon : ∀ i j, K (fun u v => u ^ i * v ^ j) ∧ J (fun u v => u ^ i * v ^ j) = mom i * mom j
  halfu : ∀ f, K f → K (fun u v => f ((u - 1) / 2) v) ∧ K (fun u v => f ((u + 1) / 2) v) ∧
    J f = (J (fun u v => f ((u - 1) / 2) v) + J (fun u v => f ((u + 1) / 2) v)) / 2
  halfv : ∀ f, K f → K (fun u v => f u ((v - 1) / 2)) ∧ K (fun u v => f u ((v + 1) / 2)) ∧
    J f = (J (fun u v => f u ((v - 1) / 2)) + J (fun u v => f u ((v + 1) / 2))) / 2
/-- f on rectangle k, pulled back to [-1,1]² -/
def pull (k : Fin 4) (f : α → α → α) : α → α → α := fun u v => f (cx k + hx k * u) (hy k * v)
/-- 2 · Σ over the four rectangles of ∫ f_k dx dy  (2 because of the symmetry z → -z) -/
def total (J : (α → α → α) → α) (f : Fin 4 → α → α → α) : α :=
  2 * (hx 0 * hy 0 * J (pull 0 (f 0)) + hx 1 * hy 1 * J (pull 1 (f 1)) + hx 2 * hy 2 * J (pull 2 (f 2)) + hx 3 * hy 3 * J (pull 3 (f 3)))

/-! ## Geometry of the surfaces -/
/-- first and second parameter derivatives of a family F of surfaces at the points of the closed rectangles where the
    denominator C is not 0; elsewhere the fields x, y, xx, xy, yy are not constrained. Arguments k s x y -/
structure PartialsOf (r3 : α) (F : Fin 4 → α → α → α → Vec α) where
  x : Fin 4 → α → α → α → Vec α
  y : Fin 4 → α → α → α → Vec α
  xx : Fin 4 → α → α → α → Vec α
  xy : Fin 4 → α → α → α → Vec α
  yy : Fin 4 → α → α → α → Vec α
  hx : ∀ k s u v c, InRect k u v → C r3 (za k u v) (zb k u v) ≠ 0 → HasD (fun t => F k s t v c) (x k s u v c) u
  hy : ∀ k s u v c, InRect k u v → C r3 (za k u v) (zb k u v) ≠ 0 → HasD (fun t => F k s u t c) (y k s u v c) v
  hxx : ∀ k s u v c, InRect k u v → C r3 (za k u v) (zb k u v) ≠ 0 → HasD (fun t => x k s t v c) (xx k s u v c) u
  hxy : ∀ k s u v c, InRect k u v → C r3 (za k u v) (zb k u v) ≠ 0 → HasD (fun t => x k s u t c) (xy k s u v c) v
  hyy : ∀ k s u v c, InRect k u v → C r3 (za k u v) (zb k u v) ≠ 0 → HasD (fun t => y k s u t c) (yy k s u v c) v
/-- the family P_s -/
abbrev Partials (r3 : α) := PartialsOf r3 (S r3)
section
variable {r3 : α} {F : Fin 4 → α → α → α → Vec α} (d : PartialsOf r3 F) (k : Fin 4) (s x y : α)
def normal : Vec α := cross (d.x k s x y) (d.y k s x y)
def E1 : α := dot (d.x k s x y) (d.x k s x y)
def F1 : α := dot (d.x k s x y) (d.y k s x y)
def G1 : α := dot (d.y k s x y) (d.y k s x y)
/-- squared area element EG - F² -/
def g : α := E1 d k s x y * G1 d k s x y - F1 d k s x y ^ 2
/-- E (P_yy·n) - 2F (P_xy·n) + G (P_xx·n), n = P_x × P_y; the average of the principal curvatures is H = M/(2 g^(3/2)) -/
def M : α := E1 d k s x y * dot (d.yy k s x y) (normal d k s x y) - 2 * F1 d k s x y * dot (d.xy k s x y) (normal d k s x y)
  + G1 d k s x y * dot (d.xx k s x y) (normal d k s x y)
/-- H² dA = M²/(4 g^(5/2)) dx dy; `rt t` stands for t^(-5/2) -/
def h (rt : α → α) : α := M d k s x y ^ 2 * rt (g d k s x y) / 4
end
/-- the surface at s is an immersion (and Psi has a nonzero denominator) on all four rectangles -/
def Immersed {r3 : α} {F : Fin 4 → α → α → α → Vec α} (d : PartialsOf r3 F) (s : α) : Prop :=
  ∀ k x y, InRect k x y → C r3 (za k x y) (zb k x y) ≠ 0 ∧ 0 < g d k s x y

/-- The analysis taken from paper, for the family of immersions: the energy W, its first and second derivatives W1, W2 in s
    are the integrals of h and of its s-derivatives h1, h2 (continuity, differentiation under the integral sign), and
    W1(0) = 0 (for P_s because Psi is a critical point; for F_s because W(-s) = W(s), see `flip_mirror`; not used for the line L). At s = 0 and s = 1 the derivatives are two-sided: the surfaces are defined for all s and stay
    immersed for s slightly outside [0,1]. -/
structure Analysis {r3 : α} {F : Fin 4 → α → α → α → Vec α} (d : PartialsOf r3 F) (rt : α → α) (J : (α → α → α) → α) (K : (α → α → α) → Prop) (W W1 W2 : α → α) where
  h1 : Fin 4 → α → α → α → α
  h2 : Fin 4 → α → α → α → α
  d1 : ∀ k s x y, 0 ≤ s → s ≤ 1 → InRect k x y → HasD (fun t => h d k t x y rt) (h1 k s x y) s
  d2 : ∀ k s x y, 0 ≤ s → s ≤ 1 → InRect k x y → HasD (fun t => h1 k t x y) (h2 k s x y) s
  k0 : ∀ k s, 0 ≤ s → s ≤ 1 → K (pull k fun x y => h d k s x y rt)
  k1 : ∀ k s, 0 ≤ s → s ≤ 1 → K (pull k (h1 k s))
  k2 : ∀ k s, 0 ≤ s → s ≤ 1 → K (pull k (h2 k s))
  W_eq : ∀ s, 0 ≤ s → s ≤ 1 → W s = total J fun k x y => h d k s x y rt
  W1_eq : ∀ s, 0 ≤ s → s ≤ 1 → W1 s = total J fun k => h1 k s
  W2_eq : ∀ s, 0 ≤ s → s ≤ 1 → W2 s = total J fun k => h2 k s
  dW : ∀ s, 0 ≤ s → s ≤ 1 → HasD W (W1 s) s
  dW1 : ∀ s, 0 ≤ s → s ≤ 1 → HasD W1 (W2 s) s
  crit : W1 0 = 0
/-- Textbook consequence of the mean value theorem: a function with negative derivative on [a,b] is smaller at b than at a.
    True for the reals; together with roots, the integral and `Analysis` it is what is used about the reals beyond the axioms of an ordered field. -/
def NegDeriv (α : Type w) [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] : Prop :=
  ∀ (f f' : α → α) (a b : α), a < b → (∀ s, a ≤ s → s ≤ b → HasD f (f' s) s ∧ f' s < 0) → f b < f a
end Spec
~~~~

# FILE src/Statement2.lean

~~~~text
/- TWO MORE FINAL THEOREMS, in the form of `Statement.lean`.
   flip_path: the single formula F_s = (1 - s²) P_(3s/2) + 6 s⁵ (Y, X, -Z) of `Spec.Flip`.
   line_path: the straight line from P_1 to a round sphere (`Spec.L`), an earlier ending.
   Proofs in OF.lean and LP.lean and the files they import. -/
import Spec
import One
import Line
import OF
import LP
open Lean Lean.Grind Std Spec
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

theorem flip_path
    (check : Cert.checkOne 30 = true)
    (r3 pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : PartialsOf r3 (O r3)) (W W1 W2 : α → α)
    (mvt : NegDeriv α)
    (paper : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s) → Analysis d rt J K W W1 W2) :
    (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s) ∧                     -- every F_s, 0 ≤ s ≤ 1, is an immersion
    (∀ s, 0 < s → s ≤ 98/100 → W1 s < 0) ∧                     -- the energy falls up to s = 0.98
    (∀ a b, 0 ≤ a → a < b → b ≤ 98/100 → W b < W a) ∧        -- W is strictly decreasing on [0, 0.98]
    (∀ s, 98/100 ≤ s → s ≤ 1 → W s ≤ 771 / 100 * pi) :=        -- and from there to the round sphere it stays far below 16 π
  Cert.flip_path' check r3 pi hr3 hpi rt hrt K J hJ d W W1 W2 mvt paper

/-- F starts at the halfway surface, ends at 6 (Y, X, -Z), and at s = -1 at the same sphere with every point sent to its opposite -/
theorem flip_ends (r3 : α) (a b : Co α) :
    (∀ c, Flip r3 a b 0 c = Psi r3 a b c) ∧
    (Flip r3 a b 1 0 = 6 * sph a b 1 ∧ Flip r3 a b 1 1 = 6 * sph a b 0 ∧ Flip r3 a b 1 2 = -(6 * sph a b 2)) ∧
    (∀ c, Flip r3 a b (-1) c = - Flip r3 a b 1 c) :=
  ⟨fun c => Cert.flip_zero r3 a b c, Cert.flip_one r3 a b, fun c => Cert.flip_ends r3 a b c⟩

/-- negative times: F_(-s) at the point i/conj(z) is F_s at z, turned by 90 degrees about the axis: quart (x,y,z) = (-y,x,z); conj and imul are conjugation and multiplication by i -/
theorem flip_mirror (r3 : α) (a b : Co α) (s : α) (c : Fin 3) :
    Flip r3 (Cert.imul (Cert.conj b)) (Cert.conj a) (-s) c = Cert.quart (Flip r3 a b s) c := Cert.flip_sym r3 a b s c

theorem line_path
    (check : Cert.checkLine 30 = true)
    (r3 pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : PartialsOf r3 (L r3)) (V : α → α)
    (paper : (∀ t, 0 ≤ t → t ≤ 1 → Immersed d t) → ∀ t, 0 ≤ t → t ≤ 1 →
      (∀ k, K (pull k fun x y => h d k t x y rt)) ∧ V t = Spec.total J fun k x y => h d k t x y rt) :
    (∀ t, 0 ≤ t → t ≤ 1 → Immersed d t) ∧ (∀ t, 0 ≤ t → t ≤ 1 → V t ≤ 771 / 100 * pi) :=
  Cert.line_path' check r3 pi hr3 hpi rt hrt K J hJ d V paper
~~~~

# FILE src/Bridge.lean

~~~~text
/- The bridge from geometry to the formula that is integrated.
   `Spec.h` is M²/(4 g^(5/2)). Here Lean checks that this is H² times the area element, with H the average of the two principal curvatures. -/
import Spec
import Cover
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-- EG - F² is the squared length of P_x × P_y (Lagrange) -/
theorem area_is_cross {r3 : α} {F : Fin 4 → α → α → α → Vec α} (d : PartialsOf r3 F) (k : Fin 4) (s x y : α) :
    g d k s x y = dot (normal d k s x y) (normal d k s x y) := by
  simp only [g, E1, F1, G1, normal, dot, cross]; grind

/-- Let w > 0 be the area element (w² = EG - F²), ν = (P_x × P_y)/w the unit normal, and k1, k2 the principal curvatures: the two numbers for which
    det(II - k I) = (EG - F²)(k - k1)(k - k2) for all k, where I = (E, F, G) and II = (P_xx·ν, P_xy·ν, P_yy·ν) are the two fundamental forms.
    Then ((k1 + k2)/2)² w, that is H² dA, is the integrand `h`. -/
theorem integrand_is_H2dA {r3 : α} {F : Fin 4 → α → α → α → Vec α} (d : PartialsOf r3 F) (k : Fin 4) (s x y : α)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (w : α) (hw : 0 < w) (hg : w ^ 2 = g d k s x y) (ν : Vec α) (hν : ∀ c, ν c = normal d k s x y c / w)
    (k1 k2 : α)
    (hk : ∀ κ : α, (dot (d.xx k s x y) ν - κ * E1 d k s x y) * (dot (d.yy k s x y) ν - κ * G1 d k s x y)
        - (dot (d.xy k s x y) ν - κ * F1 d k s x y) ^ 2 = g d k s x y * (κ - k1) * (κ - k2)) :
    ((k1 + k2) / 2) ^ 2 * w = h d k s x y rt := by
  have hgpos : 0 < g d k s x y := by rw [← hg]; have := OrderedRing.mul_pos hw hw; grind
  obtain ⟨r0, r1⟩ := hrt _ hgpos
  rw [← hg] at r1
  have dv : ∀ u : Vec α, dot u ν * w = dot u (normal d k s x y) := fun u => by
    simp only [dot, hν]; have : w ≠ 0 := by grind
    grind
  have e := dv (d.xx k s x y); have f := dv (d.xy k s x y); have g' := dv (d.yy k s x y)
  have a := hk 1; have b := hk (-1)
  -- the middle coefficient: (k1 + k2) (EG - F²) = e G - 2 f F + g E
  have c : 2 * (g d k s x y * (k1 + k2)) = 2 * (E1 d k s x y * dot (d.yy k s x y) ν - 2 * F1 d k s x y * dot (d.xy k s x y) ν + G1 d k s x y * dot (d.xx k s x y) ν) := by grind
  have m : (k1 + k2) * w ^ 3 = M d k s x y := by
    simp only [M]; rw [← e, ← f, ← g']; rw [← hg] at c; grind
  have p5 : 0 < rt (w ^ 2) * w ^ 5 := by
    have h2 := OrderedRing.mul_pos hw hw; have h4 := OrderedRing.mul_pos h2 h2; have h5 := OrderedRing.mul_pos h4 hw
    rw [← hg] at r0; have := OrderedRing.mul_pos r0 h5; grind
  have one : rt (w ^ 2) * w ^ 5 = 1 := by
    generalize rt (w ^ 2) = q at p5 r1
    have sq : (q * w ^ 5) * (q * w ^ 5) = 1 := by grind
    generalize q * w ^ 5 = z at p5 sq
    have : (z - 1) * (z + 1) = 0 := by grind
    have hz : z + 1 ≠ 0 := by grind
    grind
  simp only [h]; rw [← m, ← hg]; generalize rt (w ^ 2) = q at one ⊢; generalize k1 + k2 = T; grind

/-- the half turn: F_s(-z) = diag(-1,-1,1) F_s(z), for every s. So the four rectangles, which contain one of each pair z, -z, give half of the energy. -/
theorem flip_half (r3 : α) (a b : Co α) (s : α) (c : Fin 3) :
    Flip r3 (Cert.neg a) b s c = Cert.turn c * Flip r3 a b s c := by
  match c with
  | 0 | 1 | 2 => simp only [Flip]; rw [Cert.P_neg, Cert.sph_neg]; simp only [Cert.turn]; grind
/-! F_s depends only on the point z = a/b of the sphere: multiplying a and b by the same complex number c ≠ 0 changes nothing. -/
namespace Cert
def four (c : Co α) : Co α := c*c*c*c
theorem D_scale (r3 : α) (c a b : Co α) : D r3 (c*a) (c*b) = four c * D r3 a b := by
  apply co_ext <;> simp only [D, four, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real] <;> grind
theorem Dst_scale (r3 : α) (c a b : Co α) : Dst r3 (c*a) (c*b) = four c * Dst r3 a b := by
  apply co_ext <;> simp only [Dst, four, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real] <;> grind
theorem N_scale (c a b : Co α) (j : Fin 3) : N (c*a) (c*b) j = four c * N a b j := by
  match j with
  | 0 | 1 | 2 => apply co_ext <;> simp only [N, four, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real, Co.i] <;> grind
theorem rc_scale (p u v : Co α) : Co.reConj (p*u) (p*v) = Co.reConj p p * Co.reConj u v := by
  simp only [Co.reConj, mul_re, mul_im]; grind
theorem rc_pos (c : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) : Co.reConj c c ≠ 0 := by
  have q : ∀ x : α, 0 ≤ x * x := fun x => by have := OrderedRing.sq_nonneg (a := x); grind
  have p : ∀ x : α, x ≠ 0 → 0 < x * x := fun x hx => by
    have : x * x ≠ 0 := by intro e; have := Field.of_mul_eq_zero e; grind
    have := q x; grind
  simp only [Co.reConj]
  have := q c.re; have := q c.im
  rcases h with h | h <;> have := p _ h <;> grind
theorem four_ne (c : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) : Co.reConj (four c) (four c) ≠ 0 := by
  have n := rc_pos c h
  have : Co.reConj (four c) (four c) = Co.reConj c c ^ 4 := by simp only [four, Co.reConj, mul_re, mul_im]; grind
  rw [this]; generalize Co.reConj c c = x at n; intro e
  have e' : (x*x)*(x*x) = 0 := by grind
  rcases Field.of_mul_eq_zero e' with e | e <;> rcases Field.of_mul_eq_zero e with e | e <;> exact n e
theorem cancel {l x y : α} (h : l ≠ 0) : l * x / (l * y) = x / y := by
  by_cases hy : y = 0
  · rw [hy]; simp only [Field.div_eq_mul_inv, Semiring.mul_zero, Field.inv_zero]
  · grind
theorem Psi_scale (r3 : α) (c a b : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) (j : Fin 3) : Psi r3 (c*a) (c*b) j = Psi r3 a b j := by
  have l := four_ne c h
  have eC : C r3 (c*a) (c*b) = Co.reConj (four c) (four c) * C r3 a b := by
    unfold C; simp only [N_scale, D_scale, Dst_scale, rc_scale]; grind
  have eA : A r3 (c*a) (c*b) j = Co.reConj (four c) (four c) * A r3 a b j := by
    match j with
    | 0 | 1 | 2 => simp only [A, N_scale, D_scale, rc_scale]; try grind
  unfold Psi; rw [eC, eA, cancel l]
theorem sph_scale (c a b : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) : sph (c*a) (c*b) = sph a b := by
  have l := rc_pos c h
  funext j
  match j with
  | 0 => simp only [sph, rc_scale]; rw [← cancel l (x := 2 * Co.reConj a b)]; congr 1 <;> grind
  | 1 => simp only [sph, rc_scale]; rw [← cancel l (x := 2 * (a.im * b.re - a.re * b.im))]; congr 1
         · simp only [mul_re, mul_im, Co.reConj]; grind
         · grind
  | 2 => simp only [sph, rc_scale]; rw [← cancel l (x := Co.reConj b b - Co.reConj a a)]; congr 1 <;> grind
end Cert
theorem flip_depends_on_z (r3 : α) (c a b : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) (s : α) : Flip r3 (c*a) (c*b) s = Flip r3 a b s := by
  funext j
  match j with
  | 0 | 1 | 2 => simp only [Flip, Spec.P]; rw [Cert.Psi_scale r3 c a b h, Cert.sph_scale c a b h]
~~~~

# FILE src/Cross.lean

~~~~text
/- The four-sheet point of the halfway surface: exact numbers for the lower bound.
   At s = 0 the four sheets through the origin belong to the four zeros of D. Lean checks where they are, their normals,
   the speeds with which they move, and that the four normals in space-time are linearly independent. -/
import Spec
import Cover
import SV
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-- the vectors Re N(z) and Im N(z), which span the tangent plane of Psi at a zero of D (paper, proof that Psi is an immersion) -/
def reN (z : Co α) : Vec α := fun c => (N z (Co.real 1) c).re
def imN (z : Co α) : Vec α := fun c => (N z (Co.real 1) c).im

/-- real zeros: z = t with t² = 2 - √3. The point of the sphere is p = (X, 0, √3/3) with X² = 2/3, and p itself is normal to the sheet. -/
theorem zero_real (r3 t : α) (h3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (ht : t ^ 2 = 2 - r3) :
    D r3 ⟨t, 0⟩ (Co.real 1) = ⟨0, 0⟩ ∧ (sph ⟨t, 0⟩ (Co.real 1) 0) ^ 2 = 2/3 ∧ sph ⟨t, 0⟩ (Co.real 1) 1 = 0 ∧ sph ⟨t, 0⟩ (Co.real 1) 2 = r3 / 3 ∧
    dot (sph ⟨t, 0⟩ (Co.real 1)) (reN ⟨t, 0⟩) = 0 ∧ dot (sph ⟨t, 0⟩ (Co.real 1)) (imN ⟨t, 0⟩) = 0 := by
  obtain ⟨_, h3⟩ := h3
  have k : (3 - r3) * ((3 + r3) / 6) = 1 := by grind
  have d : t * t + 0 * 0 + (1 * 1 + 0 * 0) = 3 - r3 := by grind
  have i : (3 - r3)⁻¹ = (3 + r3) / 6 := by
    have : (3 - r3) ≠ 0 := by intro e; rw [e] at k; grind
    have := Field.mul_inv_cancel this; grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Cert.co_ext <;> simp only [D, Cert.mul_re, Cert.mul_im, Cert.add_re, Cert.add_im, Cert.sub_re, Cert.sub_im, Co.real] <;> grind
  all_goals simp only [dot, sph, reN, imN, N, Co.reConj, Co.real, Co.i, Cert.mul_re, Cert.mul_im, Cert.add_re, Cert.add_im, Cert.sub_re, Cert.sub_im, d, Field.div_eq_mul_inv, i]
  all_goals grind

/-- imaginary zeros: z = i t with t² = 2 + √3. The point is p = (0, Y, -√3/3) with Y² = 2/3, and (0, Y, √3/3) is normal to the sheet. -/
theorem zero_imag (r3 t : α) (h3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (ht : t ^ 2 = 2 + r3) :
    D r3 ⟨0, t⟩ (Co.real 1) = ⟨0, 0⟩ ∧ sph ⟨0, t⟩ (Co.real 1) 0 = 0 ∧ (sph ⟨0, t⟩ (Co.real 1) 1) ^ 2 = 2/3 ∧ sph ⟨0, t⟩ (Co.real 1) 2 = -(r3 / 3) ∧
    (sph ⟨0, t⟩ (Co.real 1) 1) * reN ⟨0, t⟩ 1 + r3 / 3 * reN ⟨0, t⟩ 2 = 0 ∧ (sph ⟨0, t⟩ (Co.real 1) 1) * imN ⟨0, t⟩ 1 + r3 / 3 * imN ⟨0, t⟩ 2 = 0 := by
  obtain ⟨_, h3⟩ := h3
  have k : (3 + r3) * ((3 - r3) / 6) = 1 := by grind
  have d : 0 * 0 + t * t + (1 * 1 + 0 * 0) = 3 + r3 := by grind
  have i : (3 + r3)⁻¹ = (3 - r3) / 6 := by
    have : (3 + r3) ≠ 0 := by intro e; rw [e] at k; grind
    have := Field.mul_inv_cancel this; grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Cert.co_ext <;> simp only [D, Cert.mul_re, Cert.mul_im, Cert.add_re, Cert.add_im, Cert.sub_re, Cert.sub_im, Co.real] <;> grind
  all_goals simp only [dot, sph, reN, imN, N, Co.reConj, Co.real, Co.i, Cert.mul_re, Cert.mul_im, Cert.add_re, Cert.add_im, Cert.sub_re, Cert.sub_im, d, Field.div_eq_mul_inv, i]
  all_goals grind

/-- the speed v = (3/2)(1129471/9 + 85784/√3)/65536 = 4.0059… (1/√3 is written √3/3) -/
def speed (r3 : α) : α := 3/2 * ((1129471/9 + 85784 * (r3 / 3)) / 65536)
theorem speed_big (r3 : α) (h3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) : 4 < speed r3 := by
  have : 173/100 < r3 := by
    by_cases h : 173/100 < r3
    · exact h
    · have a : r3 ≤ 173/100 := by grind
      have b := OrderedRing.mul_le_mul_of_nonneg_left a h3.1
      grind
  unfold speed; grind
/-- d/ds F_s = (3/2) C1 at s = 0. At the two real zeros its normal component is +v, at the two imaginary ones -v. -/
theorem speed_real (r3 : α) (h3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (p : Vec α) (h0 : p 0 ^ 2 = 2/3) (h1 : p 1 = 0) (h2 : p 2 = r3 / 3) :
    3/2 * (corr 1 p 0 * p 0 + corr 1 p 1 * p 1 + corr 1 p 2 * (r3 / 3)) = speed r3 := by
  obtain ⟨_, h3⟩ := h3
  obtain ⟨⟨a0, a1, a2⟩, _⟩ := Cert.corr_v p
  have z0 : ((0:Int):α) = 0 := Ring.intCast_zero
  rw [← a0, ← a1, ← a2]; unfold speed
  simp only [Cert.corrM, List.getD_cons_zero, List.getD_cons_succ, Cert.monV, Cert.linV, z0, Cert.c1', Cert.P_zero, Cert.P16, reduceIte, Int.reduceEq, Int.reduceNeg, Ring.intCast_neg, Ring.intCast_ofNat, h1, h2]
  generalize p 0 = X at *
  grind
theorem speed_imag (r3 : α) (h3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (p : Vec α) (h0 : p 0 = 0) (h1 : p 1 ^ 2 = 2/3) (h2 : p 2 = -(r3 / 3)) :
    3/2 * (corr 1 p 0 * p 0 + corr 1 p 1 * p 1 + corr 1 p 2 * (r3 / 3)) = - speed r3 := by
  obtain ⟨_, h3⟩ := h3
  obtain ⟨⟨a0, a1, a2⟩, _⟩ := Cert.corr_v p
  have z0 : ((0:Int):α) = 0 := Ring.intCast_zero
  rw [← a0, ← a1, ← a2]; unfold speed
  simp only [Cert.corrM, List.getD_cons_zero, List.getD_cons_succ, Cert.monV, Cert.linV, z0, Cert.c1', Cert.P_zero, Cert.P16, reduceIte, Int.reduceEq, Int.reduceNeg, Ring.intCast_neg, Ring.intCast_ofNat, h0, h2]
  generalize p 1 = Y at *
  grind
/-- The four sheets of the track in space-time have normals (n_j, -v_j) with n = (±q, 0, r), (0, ±q, r) and v = (v, v, -v, -v).
    They are linearly independent: the crossing is clean. This is the statement that the 4×4 determinant is not 0. -/
theorem clean_crossing (q r v : α) (hq : q ≠ 0) (hr : r ≠ 0) (hv : v ≠ 0) (a b c d : α)
    (e0 : a * q + b * (-q) + c * 0 + d * 0 = 0) (e1 : a * 0 + b * 0 + c * q + d * (-q) = 0)
    (e2 : a * r + b * r + c * r + d * r = 0) (e3 : a * (-v) + b * (-v) + c * v + d * v = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have f0 : (a - b) * q = 0 := by grind
  have f1 : (c - d) * q = 0 := by grind
  have f2 : (a + b + c + d) * r = 0 := by grind
  have f3 : (c + d - a - b) * v = 0 := by grind
  have g0 := (Field.of_mul_eq_zero f0).resolve_right hq
  have g1 := (Field.of_mul_eq_zero f1).resolve_right hq
  have g2 := (Field.of_mul_eq_zero f2).resolve_right hr
  have g3 := (Field.of_mul_eq_zero f3).resolve_right hv
  refine ⟨by grind, by grind, by grind, by grind⟩
~~~~

# FILE src/Main.lean

~~~~text
/- HOW THE PIECES JOIN, for the one formula. This replaces `Assembly.lean` (which belongs to the first version of the route):
   no Willmore flow, no theorem on diffeomorphisms of the sphere, no separate last stretch.
   Facts of geometry that Lean does not have are hypotheses; each is named. -/
import Statement2
import Bridge
import Cross
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-- The whole flip, -1 ≤ s ≤ 1. V s is the energy of F_s.
    `mirror`: V(-s) = V(s), because by `flip_mirror` F_(-s) is F_s relabelled and turned, and the energy ignores both.
    `half`: the halfway surface costs 16π (paper, Section 3; not checked by Lean).
    Conclusion: the energy never exceeds 16π, and equals it only at s = 0.
    About negative s Lean knows only `mirror` here. That F_s is an immersion there too follows from `flip_mirror` on paper. -/
theorem whole_flip
    (check : Cert.checkOne 30 = true)
    (r3 pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : PartialsOf r3 (O r3)) (V W1 W2 : α → α)
    (mvt : NegDeriv α)
    (paper : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s) → Analysis d rt J K V W1 W2)
    (mirror : ∀ s, V (-s) = V s) (half : V 0 = 16 * pi) :
    ∀ s, -1 ≤ s → s ≤ 1 → V s ≤ 16 * pi ∧ (V s = 16 * pi → s = 0) := by
  obtain ⟨_, _, dec, last⟩ := flip_path check r3 pi hr3 hpi rt hrt K J hJ d V W1 W2 mvt paper
  have key : ∀ s, 0 ≤ s → s ≤ 1 → V s ≤ 16 * pi ∧ (V s = 16 * pi → s = 0) := fun s h0 h1 => by
    by_cases e : s = 0
    · rw [e]; exact ⟨by grind, fun _ => rfl⟩
    · by_cases q : s ≤ 98/100
      · have := dec 0 s (by grind) (by grind) q
        exact ⟨by grind, by grind⟩
      · have := last s (by grind) h1
        exact ⟨by grind, by grind⟩
  intro s h0 h1
  by_cases p : 0 ≤ s
  · exact key s p h1
  · have := key (-s) (by grind) (by grind)
    rw [mirror] at this; exact ⟨this.1, fun h => by have := this.2 h; grind⟩

/-- 16π is the exact price. `Path` is the type of eversions, E p t the energy of p at time t, `four p t`: four sheets of p meet at time t.
    `fourSheets`: every eversion has such a time (paper, Section 6: Hughes, with Smale's classification and the example F).
    `liYau`: four sheets through a point cost 16π (Li and Yau 1982, Theorem 6).
    This is pure logic: `Path`, `E`, `four` and `F` are arbitrary here. That `F` is the flip, that it is an eversion, and that `cost` is the conclusion of
    `whole_flip` is the intended reading and is not stated in Lean. -/
theorem exact_cost (pi : α) {Path : Type} (E : Path → α → α) (four : Path → α → Prop)
    (fourSheets : ∀ p, ∃ t, -1 ≤ t ∧ t ≤ 1 ∧ four p t)
    (liYau : ∀ p t, four p t → 16 * pi ≤ E p t)
    (F : Path) (cost : ∀ s, -1 ≤ s → s ≤ 1 → E F s ≤ 16 * pi) :
    (∀ p b, (∀ t, -1 ≤ t → t ≤ 1 → E p t ≤ b) → 16 * pi ≤ b) ∧ (∀ s, -1 ≤ s → s ≤ 1 → E F s ≤ 16 * pi) :=
  ⟨fun p b h => by obtain ⟨t, a, c, q⟩ := fourSheets p; exact Std.le_trans (liYau p t q) (h t a c), cost⟩
~~~~

# FILE src/Price.lean

~~~~text
/- THE CLAIM IN ONE THEOREM, stated for the actual formula `Spec.Flip`.
   `exact_cost` in Main.lean is pure logic about arbitrary objects. Here the objects are the real ones:
   a surface is a map from points z = a/b of the sphere to space, the path is `Spec.Flip`, "four sheets meet" is a definition,
   the two ends are a definition, and the four-sheet point of the flip at s = 0 is proved.
   What Lean does not have (the energy as an integral over a surface, smoothness, Hughes, Li-Yau, the value 16π) stays a named hypothesis. -/
import Main
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-- a map of the sphere to space, written in homogeneous coordinates z = a/b -/
abbrev Surf (α : Type w) := Co α → Co α → Vec α
/-- F_s as a surface -/
def flipAt (r3 s : α) : Surf α := fun a b => Flip r3 a b s
/-- a/b and c/d are different points of the sphere (this also excludes the meaningless pair a = b = 0) -/
def Differ (z w : Co α × Co α) : Prop := z.1 * w.2 ≠ w.1 * z.2
/-- four different points of the sphere are sent to the same point of space -/
def FourSheets (f : Surf α) : Prop :=
  ∃ z1 z2 z3 z4 : Co α × Co α, Differ z1 z2 ∧ Differ z1 z3 ∧ Differ z1 z4 ∧ Differ z2 z3 ∧ Differ z2 z4 ∧ Differ z3 z4 ∧
    f z1.1 z1.2 = f z2.1 z2.2 ∧ f z1.1 z1.2 = f z3.1 z3.2 ∧ f z1.1 z1.2 = f z4.1 z4.2
/-- the linear map with columns e0, e1, e2 -/
def lin (e0 e1 e2 : Vec α) (p : Vec α) : Vec α := fun c => p 0 * e0 c + p 1 * e1 c + p 2 * e2 c
/-- at time 1 the path is a round sphere (the standard one, enlarged by r and rotated or reflected), at time -1 the same with every point at the opposite place -/
def OppositeEnds (p : α → Surf α) : Prop :=
  ∃ (r : α) (e0 e1 e2 : Vec α), 0 < r ∧ dot e0 e0 = r^2 ∧ dot e1 e1 = r^2 ∧ dot e2 e2 = r^2 ∧ dot e0 e1 = 0 ∧ dot e0 e2 = 0 ∧ dot e1 e2 = 0 ∧
    (∀ a b, p 1 a b = lin e0 e1 e2 (sph a b)) ∧ (∀ a b c, p (-1) a b c = - lin e0 e1 e2 (sph a b) c)

theorem flip_opposite_ends (r3 : α) : OppositeEnds (flipAt r3) := by
  refine ⟨6, (fun | 0 => 0 | 1 => 6 | 2 => 0), (fun | 0 => 6 | 1 => 0 | 2 => 0), (fun | 0 => 0 | 1 => 0 | 2 => -6), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := OrderedRing.zero_lt_one (R := α); grind
  all_goals try (simp only [dot]; grind)
  · intro a b; obtain ⟨_, ⟨h0, h1, h2⟩, _⟩ := flip_ends r3 a b
    funext c; match c with | 0 | 1 | 2 => simp only [flipAt, lin, h0, h1, h2]; grind
  · intro a b c; obtain ⟨_, ⟨h0, h1, h2⟩, h⟩ := flip_ends r3 a b
    simp only [flipAt, h c]; match c with | 0 | 1 | 2 => simp only [lin, h0, h1, h2]; grind

/-- where D = 0 the halfway surface passes through the origin -/
theorem psi_origin (r3 : α) (a b : Co α) (h : D r3 a b = ⟨0, 0⟩) : flipAt r3 0 a b = fun _ => 0 := by
  funext c
  simp only [flipAt]; rw [(flip_ends r3 a b).1 c]
  match c with | 0 | 1 | 2 => simp only [Psi, A, h, Co.reConj, Field.div_eq_mul_inv]; grind

/-- At s = 0 four sheets of the flip pass through the origin. t and u are the square roots of 2 - √3 and 2 + √3. -/
theorem flip_four_sheets (r3 t u : α) (h3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (ht : t ^ 2 = 2 - r3) (hu : u ^ 2 = 2 + r3) :
    FourSheets (flipAt r3 0) := by
  have pr : t ^ 2 * u ^ 2 = 1 := by have := h3.2; grind
  have t0 : t ≠ 0 := by intro e; rw [e] at pr; grind
  have u0 : u ≠ 0 := by intro e; rw [e] at pr; grind
  have a := psi_origin r3 _ _ (zero_real r3 t h3 ht).1
  have b := psi_origin r3 _ _ (zero_real r3 (-t) h3 (by grind)).1
  have c := psi_origin r3 _ _ (zero_imag r3 u h3 hu).1
  have d := psi_origin r3 _ _ (zero_imag r3 (-u) h3 (by grind)).1
  refine ⟨(⟨t, 0⟩, Co.real 1), (⟨-t, 0⟩, Co.real 1), (⟨0, u⟩, Co.real 1), (⟨0, -u⟩, Co.real 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_7 => exact a.trans b.symm
  case refine_8 => exact a.trans c.symm
  case refine_9 => exact a.trans d.symm
  all_goals
    intro e
    have e1 := congrArg Co.re e
    have e2 := congrArg Co.im e
    simp only [Cert.mul_re, Cert.mul_im, Co.real] at e1 e2
    grind

/-- THE CLAIM. E f is the energy of the surface f; `Regular p`: p is a regular homotopy (a C¹-continuous path of C² immersions of the sphere).
    Hypotheses about the energy: `turn`, `relabel` (it ignores a quarter turn of space and the relabelling z ↦ i/conj z of the sphere),
    `half` (the halfway surface costs 16π; paper, Section 3), `paper` (calculus, as in `flip_path`).
    Hypotheses from topology and geometry: `reg` (Lean's immersion statement gives a regular homotopy), `hughes` (every eversion has four sheets
    meeting at some time; paper, Section 6), `liYau` (that costs 16π; Li and Yau 1982).
    Conclusions: the flip is an eversion; it costs at most 16π, and 16π only at s = 0, where four sheets meet; no eversion has a lower peak. -/
theorem price_is_16pi
    (check : Cert.checkOne 30 = true)
    (r3 t u pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (ht : t ^ 2 = 2 - r3) (hu : u ^ 2 = 2 + r3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : PartialsOf r3 (O r3)) (E : Surf α → α) (W1 W2 : α → α)
    (mvt : NegDeriv α)
    (paper : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s) → Analysis d rt J K (fun s => E (flipAt r3 s)) W1 W2)
    (turn : ∀ f, E (fun a b => Cert.quart (f a b)) = E f)
    (relabel : ∀ f, E (fun a b => f (Cert.imul (Cert.conj b)) (Cert.conj a)) = E f)
    (half : E (fun a b => Psi r3 a b) = 16 * pi)
    (Regular : (α → Surf α) → Prop)
    (reg : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s) → Regular (flipAt r3))
    (hughes : ∀ p, Regular p → OppositeEnds p → ∃ s, -1 ≤ s ∧ s ≤ 1 ∧ FourSheets (p s))
    (liYau : ∀ p s, Regular p → -1 ≤ s → s ≤ 1 → FourSheets (p s) → 16 * pi ≤ E (p s)) :
    (Regular (flipAt r3) ∧ OppositeEnds (flipAt r3)) ∧
    (∀ s, -1 ≤ s → s ≤ 1 → E (flipAt r3 s) ≤ 16 * pi ∧ (E (flipAt r3 s) = 16 * pi ↔ s = 0)) ∧
    FourSheets (flipAt r3 0) ∧
    (∀ p, Regular p → OppositeEnds p → ∀ b, (∀ s, -1 ≤ s → s ≤ 1 → E (p s) ≤ b) → 16 * pi ≤ b) := by
  have mirror : ∀ s, E (flipAt r3 (-s)) = E (flipAt r3 s) := fun s => by
    rw [← relabel (flipAt r3 (-s)), ← turn (flipAt r3 s)]
    congr 1; funext a b c; exact flip_mirror r3 a b s c
  have h0 : E (flipAt r3 0) = 16 * pi := by
    rw [← half]; congr 1; funext a b c; exact (flip_ends r3 a b).1 c
  have imm := (flip_path check r3 pi hr3 hpi rt hrt K J hJ d _ W1 W2 mvt paper).1
  have cost := whole_flip check r3 pi hr3 hpi rt hrt K J hJ d _ W1 W2 mvt paper mirror h0
  refine ⟨⟨reg imm, flip_opposite_ends r3⟩, fun s a b => ⟨(cost s a b).1, (cost s a b).2, fun e => by rw [e]; exact h0⟩,
    flip_four_sheets r3 t u hr3 ht hu, fun p rp ep b hb => ?_⟩
  obtain ⟨s, a, c, q⟩ := hughes p rp ep
  exact Std.le_trans (liYau p s rp a c q) (hb s a c)
~~~~

# FILE src/RunFlip.lean

~~~~text
import Main
open Lean Lean.Grind Std Spec
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- The computation for the one-formula path, done by compiled code. The tactic below evaluates the instance
    `instDecidableEqBool (Cert.checkOne 30) true`, that is, it runs `checkOne 30` and compares the answer with `true`. -/
theorem computedFlip : Cert.checkOne 30 = true := by native_decide
/-- `whole_flip` with the computation plugged in: the final statement -/
theorem result_flip
    (r3 pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : PartialsOf r3 (O r3)) (V W1 W2 : α → α)
    (mvt : NegDeriv α)
    (paper : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s) → Analysis d rt J K V W1 W2)
    (mirror : ∀ s, V (-s) = V s) (half : V 0 = 16 * pi) :
    ∀ s, -1 ≤ s → s ≤ 1 → V s ≤ 16 * pi ∧ (V s = 16 * pi → s = 0) :=
  whole_flip computedFlip r3 pi hr3 hpi rt hrt K J hJ d V W1 W2 mvt paper mirror half
#print axioms whole_flip
#print axioms computedFlip
#print axioms result_flip
~~~~

# FILE src/One.lean

~~~~text
/- The checker for the one-formula path F_s = (1 - s²) P_(3s/2) + 6 s⁵ (y, x, -ζ), 0 ≤ s ≤ 1.
   It uses the cell arithmetic of Fast.lean unchanged; only the surface and its polynomials in s are new. -/
import Line
namespace Cert
open Ar
universe uA
variable {A : Type uA} [Ar A]
/-- 6 (y, x, -ζ) times 2^16 on the 16 monomials of `monos` -/
def bM : List (List Int) := [[0, 0, 393216], [0, 0, 0, 0, 0, 0, 0, 393216], [0, -393216]]
def D5.sc (a : D5 A) (k j : Int) : D5 A := ⟨Ar.sc a.x k j, Ar.sc a.y k j, Ar.sc a.xx k j, Ar.sc a.xy k j, Ar.sc a.yy k j⟩
/-- the six coefficients of (1 - s²)(q0 + (3s/2) q1 + (3s/2)² q2 + (3s/2)³ q3) + s⁵ b -/
def oneOf (c : Cub A) (b : D5 A) : List (D5 A) :=
  let a1 := c.q1.sc 3 1; let a2 := c.q2.sc 9 2; let a3 := c.q3.sc 27 3
  [c.q0, a1, a2.sub c.q0, a3.sub a1, a2.sc (-1) 0, b.sub a3]
abbrev T3 (A : Type uA) := List (D5 A) × List (D5 A) × List (D5 A)
def ocubs (psi XYZ : J A × J A × J A) : T3 A :=
  let c := cubs psi XYZ
  let ms := (monos XYZ.1 XYZ.2.1 XYZ.2.2).map J.d5
  (oneOf c.1 (linD (bM.getD 0 []) ms), oneOf c.2.1 (linD (bM.getD 1 []) ms), oneOf c.2.2 (linD (bM.getD 2 []) ms))
/-- coefficients in sigma of Σ f(q_i) s^i, s = m/2^20 + sigma h/2^20 (Horner) -/
def recP (m h : Int) (f : D5 A → A) : List (D5 A) → List A
  | [] => []
  | q :: qs => let t := recP m h f qs; addL [f q] (addL (scL t m 20) (zr :: scL t h 20))
/-- `gM` for polynomials of any degree -/
def gMP (m h : Int) (c : T3 A) : List A × List A :=
  let v := fun f => (⟨recP m h f c.1, recP m h f c.2.1, recP m h f c.2.2⟩ : V3 A)
  let px := v D5.x; let py := v D5.y
  let n := V3.cross px py
  (n.sq, addL (subL (mulL 0 px.sq ((v D5.yy).dot n)) (scL (mulL 0 (px.dot py) ((v D5.xy).dot n)) 2 0)) (mulL 0 py.sq ((v D5.xx).dot n)))
def cellCubO (c : Cell) : Option (T3 F) := do
  let ab := chart c.ch (⟨F.affu c.x c.kx, cst 1 0, zr, zr, zr, zr⟩ : J F) ⟨F.affv c.y c.ky, zr, cst 1 0, zr, zr, zr⟩
  let (n, d) := psiND r3F ab
  let i ← inverse d.v
  let (m, e) := sphND ab
  let k ← inverse e.v
  return ocubs (n.1.div d i, n.2.1.div d i, n.2.2.div d i) (m.1.div e k, m.2.1.div e k, m.2.2.div e k)
/-- i-th derivative of the energy density with respect to sigma -/
def cellOutO (i : Nat) (m h : Int) (tol : Int) (c : Cell) : Except Bool Out :=
  match cellCubO c with
  | none => .error (c.kx > c.ky)
  | some q =>
    let gm := gMP m h q
    let p := guessP gm.1
    match cellTail i tol c.kx c.ky gm.1 gm.2 p with
    | some o => .ok o
    | none => .error (dirOf (p.headD F.zero))
def runOne (fuel : Nat) (j : Job) : Task (Option Out) × Task (Option Out) × Task (Option Out) × Task (Option Out) :=
  let t := fun r => Task.spawn fun _ => sweep (cellOutO j.i j.m j.h j.tol) fuel (roots.getD r default)
  (t 0, t 1, t 2, t 3)
/-- lower bound of Σ_k c_k σ^k - error over |σ| ≤ 1, times 2^50 -/
def Out.lower (o : Out) : Int := o.lo.headD 0 - maxAbs o.lo.tail o.hi.tail - o.er
end Cert
namespace Cert
/-- stretches s = (m + σ h)/2^20, |σ| ≤ 1: W'' < 0 on the first group, W' < 0 on the second, W ≤ 7.71 π on the third.
    The second group ends at 0.98875 and the third starts at 0.9775, so they overlap. Near s = 1 the sign of W' is not checked: W' tends to 0 there and its sign would be costly to compute. -/
def oneA : List Job := [
  ⟨2, 6991, 6991, 841235836⟩,
  ⟨2, 20972, 6990, 1029781453⟩,
  ⟨2, 34952, 6990, 1267748615⟩]
def oneB : List Job := [
  ⟨1, 48933, 6991, 8344390012⟩,
  ⟨1, 62915, 6991, 11467545430⟩,
  ⟨1, 76896, 6990, 11941839005⟩,
  ⟨1, 92624, 8738, 10782221463⟩,
  ⟨1, 110100, 8738, 34359738368⟩,
  ⟨1, 129324, 10486, 34359738368⟩,
  ⟨1, 150296, 10486, 137438953472⟩,
  ⟨1, 173015, 12233, 137438953472⟩,
  ⟨1, 191365, 6117, 68719476736⟩,
  ⟨1, 203598, 6116, 29527738327⟩,
  ⟨1, 216705, 6991, 22937652972⟩,
  ⟨1, 230687, 6991, 68719476736⟩,
  ⟨1, 251658, 13980, 137438953472⟩,
  ⟨1, 281367, 15729, 137438953472⟩,
  ⟨1, 312825, 15729, 137438953472⟩,
  ⟨1, 346030, 17476, 137438953472⟩,
  ⟨1, 380982, 17476, 137438953472⟩,
  ⟨1, 417682, 19224, 137438953472⟩,
  ⟨1, 456130, 19224, 137438953472⟩,
  ⟨1, 496326, 20972, 137438953472⟩,
  ⟨1, 538269, 20971, 137438953472⟩,
  ⟨1, 581959, 22719, 137438953472⟩,
  ⟨1, 627398, 22720, 137438953472⟩,
  ⟨1, 674584, 24466, 137438953472⟩,
  ⟨1, 715847, 16797, 137438953472⟩,
  ⟨1, 749440, 16796, 137438953472⟩,
  ⟨1, 783033, 16797, 137438953472⟩,
  ⟨1, 816627, 16797, 137438953472⟩,
  ⟨1, 850220, 16796, 137438953472⟩,
  ⟨1, 883813, 16797, 137438953472⟩,
  ⟨1, 917407, 16797, 137438953472⟩,
  ⟨1, 951000, 16796, 137438953472⟩,
  ⟨1, 984593, 16797, 137438953472⟩,
  ⟨1, 1007289, 5899, 34359738368⟩,
  ⟨1, 1019087, 5899, 34359738368⟩,
  ⟨1, 1030883, 5897, 17179869184⟩]
def oneC : List Job := [
  ⟨0, 1030883, 5897, 137438953472⟩,
  ⟨0, 1042678, 5898, 137438953472⟩]
/-- where the third group starts: 0.9775, below 98/100 -/
def startC : Int := 1024986
/-- the stretches of a group start at a, follow each other without gaps and end at b; all bound the i-th derivative -/
def frameR (i : Nat) (b : Int) : Int → List Job → Bool
  | _, [] => false
  | e, [j] => j.i == i && decide (0 < j.h) && j.m - j.h == e && j.m + j.h == b
  | e, j :: k :: js => j.i == i && decide (0 < j.h) && j.m - j.h == e && frameR i b (j.m + j.h) (k :: js)
def totO (t : Task (Option Out) × Task (Option Out) × Task (Option Out) × Task (Option Out)) : Option Out := do
  let a ← t.1.get; let b ← t.2.1.get; let c ← t.2.2.1.get; let d ← t.2.2.2.get
  return ((a.add b).add c).add d
def endOf (js : List Job) : Int := match js.getLast? with | some j => j.m + j.h | none => 0
def checkOne (fuel : Nat) : Bool :=
  let ta := oneA.map (runOne fuel); let tb := oneB.map (runOne fuel); let tc := oneC.map (runOne fuel)
  frameR 2 (endOf oneA) 0 oneA && frameR 1 (endOf oneB) (endOf oneA) oneB && frameR 0 (2 ^ 20) startC oneC && decide (0 ≤ startC ∧ 100 * startC ≤ 98 * 2 ^ 20 ∧ 98 * 2 ^ 20 ≤ 100 * endOf oneB ∧ endOf oneB ≤ 2 ^ 20) &&
  ta.all (fun t => (totO t).any (fun o => o.upper < 0)) && tb.all (fun t => (totO t).any (fun o => o.upper < 0)) &&
  tc.all (fun t => (totO t).any (fun o => endOK o.upper))
end Cert
~~~~

# FILE check.log

~~~~text
### 1. The one formula, with the final files (30 Dec 2026 UTC)
Lean version 4.37.1
== words that could hide a gap
none, except the native_decide in Run.lean, RunFlip.lean and RunLine.lean (one each)
== build
all files compiled
'whole_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
'exact_cost' does not depend on any axioms
'integrand_is_H2dA' depends on axioms: [propext, Classical.choice, Quot.sound]
'flip_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'flip_depends_on_z' depends on axioms: [propext, Classical.choice, Quot.sound]
'speed_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'speed_imag' depends on axioms: [propext, Classical.choice, Quot.sound]
'speed_big' depends on axioms: [propext, Classical.choice, Quot.sound]
'zero_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'zero_imag' depends on axioms: [propext, Classical.choice, Quot.sound]
'clean_crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'flip_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'flip_ends' depends on axioms: [propext, Classical.choice, Quot.sound]
'flip_mirror' depends on axioms: [propext, Classical.choice, Quot.sound]
'line_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'willmore_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cert.chart_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cert.chart_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cert.P_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
== computation
Wed Dec 30 00:32:39 UTC 2026
-- RunFlip
'whole_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
'computedFlip' depends on axioms: [propext, Classical.choice, Quot.sound, computedFlip._native.native_decide.ax_1_1]
'result_flip' depends on axioms: [propext, Classical.choice, Quot.sound, computedFlip._native.native_decide.ax_1_1]

real	19m55.686s
user	75m47.572s
sys	0m0.287s
Wed Dec 30 00:52:41 UTC 2026
OK: everything checked

### 2. The straight line (29 Dec 2026). The files this computation uses have not changed since.
== computation
Tue Dec 29 23:17:05 UTC 2026
-- RunLine
'computedLine' depends on axioms: [propext, Classical.choice, Quot.sound, computedLine._native.native_decide.ax_1_1]

real	5m46.180s
user	17m23.360s
sys	0m0.351s

### 3. The cubic path (29 Dec 2026). The files this computation uses have not changed since.
== computation
Tue Dec 29 23:50:52 UTC 2026
-- Run
'willmore_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'computed' depends on axioms: [propext, Classical.choice, Quot.sound, computed._native.native_decide.ax_1_1]
'result' depends on axioms: [propext, Classical.choice, Quot.sound, computed._native.native_decide.ax_1_1]

real	26m15.821s
user	49m20.928s
sys	0m0.228s
Wed Dec 30 00:17:13 UTC 2026
OK: everything checked

### 4. All proofs once more after some comments were corrected (30 Dec 2026 UTC, ./check.sh --norun). The code without comments is the same as in runs 1 to 3.
Lean version 4.37.1
== words that could hide a gap
none, except the native_decide in Run.lean, RunFlip.lean and RunLine.lean (one each)
== build
all files compiled
'whole_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
'exact_cost' does not depend on any axioms
'integrand_is_H2dA' depends on axioms: [propext, Classical.choice, Quot.sound]
'flip_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'flip_depends_on_z' depends on axioms: [propext, Classical.choice, Quot.sound]
'speed_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'speed_imag' depends on axioms: [propext, Classical.choice, Quot.sound]
'speed_big' depends on axioms: [propext, Classical.choice, Quot.sound]
'zero_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'zero_imag' depends on axioms: [propext, Classical.choice, Quot.sound]
'clean_crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'flip_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'flip_ends' depends on axioms: [propext, Classical.choice, Quot.sound]
'flip_mirror' depends on axioms: [propext, Classical.choice, Quot.sound]
'line_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'willmore_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cert.chart_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cert.chart_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cert.P_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
== kernel replay of all proofs (leanchecker)
accepted

### 5. All proofs once more after `Price.lean` was added and the word scan in check.sh made longer (30 Dec 2026 UTC, ./check.sh --norun). No other file in src/ changed, so the computation was not repeated.
Lean version 4.37.1
== words that could hide a gap
none, except the native_decide in Run.lean, RunFlip.lean and RunLine.lean (one each)
== build
all files compiled
'price_is_16pi' depends on axioms: [propext, Classical.choice, Quot.sound]
'flip_four_sheets' depends on axioms: [propext, Classical.choice, Quot.sound]
'flip_opposite_ends' depends on axioms: [propext, Classical.choice, Quot.sound]
'whole_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
'exact_cost' does not depend on any axioms
'integrand_is_H2dA' depends on axioms: [propext, Classical.choice, Quot.sound]
'flip_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'flip_depends_on_z' depends on axioms: [propext, Classical.choice, Quot.sound]
'speed_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'speed_imag' depends on axioms: [propext, Classical.choice, Quot.sound]
'speed_big' depends on axioms: [propext, Classical.choice, Quot.sound]
'zero_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'zero_imag' depends on axioms: [propext, Classical.choice, Quot.sound]
'clean_crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'flip_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'flip_ends' depends on axioms: [propext, Classical.choice, Quot.sound]
'flip_mirror' depends on axioms: [propext, Classical.choice, Quot.sound]
'line_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'willmore_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cert.chart_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cert.chart_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cert.P_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
== kernel replay of all proofs (leanchecker)
accepted
~~~~

# FILE check.sh

~~~~text
#!/bin/bash
# Rebuild everything from scratch in a temporary folder, print the axioms, run the computation (about 2.5 h of CPU time, 4 threads).
# usage: ./check.sh [--norun]      --norun: proofs only, without the computation;  ONLY=RunFlip ./check.sh runs only the one the paper uses
# Lean 4.37.1 is taken from ./toolchain (its bin folder at any depth ≤ 2) or, if there is none, from PATH.
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd) || exit 1
for b in "$here"/toolchain/bin "$here"/toolchain/*/bin; do [ -x "$b/lean" ] && export PATH="$b:$PATH" && break; done
command -v lean >/dev/null && command -v leanc >/dev/null || { echo "lean/leanc not found"; exit 1; }
lean --version | cut -d, -f1 | tr -d '('
case "$(lean --version)" in *4.37.1*) ;; *) echo "note: written for Lean 4.37.1";; esac
F="Basic0 TM Geo Cell Spec Fast PA EV FA FB FM FN FR GR GL HD SJ SK SV SP SE HI CT IN SW Check JB FI Statement Cover Line LP One OP OF Statement2 Bridge Cross Main Price"
RUNS="RunLine RunFlip Run"
O=$(mktemp -d) || exit 1; trap 'rm -r "$O"' EXIT
for f in $F $RUNS; do cp "$here/src/$f.lean" "$O/" || exit 1; done
cd "$O" || exit 1; export LEAN_PATH=$O
echo "== words that could hide a gap"
bad=$(grep -nwE "sorry|sorryAx|axiom|admit|implemented_by|extern|unsafe|partial def|initialize|builtin_initialize|run_cmd|elab|reduceBool|ofReduceBool|debug.skipKernelTC|csimp|opaque|native_decide" *.lean | grep -vE "^Run(Flip|Line)?.lean:.*theorem computed(Flip|Line)? .* := by native_decide$")
[ -z "$bad" ] && echo "none, except the native_decide in Run.lean, RunFlip.lean and RunLine.lean (one each)" || { echo "$bad"; exit 1; }
echo "== build"
for f in $F; do
  lean -M 8000 -o $f.olean -c $f.c $f.lean > $f.log 2>&1 || { echo "$f FAILED"; head -c 3000 $f.log; exit 1; }
  if grep -q "declaration uses" $f.log; then echo "$f uses sorry"; exit 1; fi
done; echo "all files compiled"
printf 'import Statement\nimport Statement2\nimport Cover\nimport Main\nimport Price\n#print axioms price_is_16pi\n#print axioms flip_four_sheets\n#print axioms flip_opposite_ends\n#print axioms whole_flip\n#print axioms exact_cost\n#print axioms integrand_is_H2dA\n#print axioms flip_half\n#print axioms flip_depends_on_z\n#print axioms speed_real\n#print axioms speed_imag\n#print axioms speed_big\n#print axioms zero_real\n#print axioms zero_imag\n#print axioms clean_crossing\n#print axioms flip_path\n#print axioms flip_ends\n#print axioms flip_mirror\n#print axioms line_path\n#print axioms willmore_path\n#print axioms Cert.chart_cover\n#print axioms Cert.chart_unique\n#print axioms Cert.P_neg\n' > Ax.lean
lean Ax.lean || exit 1
if command -v leanchecker >/dev/null; then echo "== kernel replay of all proofs (leanchecker)"; leanchecker $F && echo "accepted" || exit 1; else echo "leanchecker not found: replay skipped"; fi
[ "$1" = --norun ] && exit 0
echo "== computation"; date -u
leanc -O3 -DLEAN_EXPORTING -shared -fPIC -o libchk.so Basic0.c TM.c Geo.c Cell.c Fast.c Check.c Line.c One.c || exit 1
for f in ${ONLY:-$RUNS}; do echo "-- $f"; time lean --load-dynlib=./libchk.so $f.lean || { echo "COMPUTATION FAILED: $f"; exit 1; }; done
date -u; echo "OK: everything checked"
~~~~

# FILE Halfway.lean (separate from the zip: exact algebra of the halfway surface)

~~~~text
/- Exact algebra behind the 16π draft, checked in core Lean (no Mathlib). 29 Dec 2026.
   z, w stand for a complex number and its conjugate; s for √3; i for the imaginary unit.
   Everything is proved in an arbitrary commutative ring, so it holds in ℂ. Denominators are cleared. -/
open Lean.Grind
variable {R : Type} [CommRing R]

def D  (s z : R) : R := z^4 + 2*s*z^2 - 1
def Ds (s z : R) : R := z^4 - 2*s*z^2 - 1
/-- twice the numerator N of the paper; pass `-i` for `i` to get the conjugate -/
def M1 (i z : R) : R := 2*i*(z^3 - z)
def M2 (z : R) : R := 2*(z^3 + z)
def M3 (i z : R) : R := i*(z^4 + 1)
/- derivatives in z -/
def D'  (s z : R) : R := 4*z^3 + 4*s*z
def M1' (i z : R) : R := 2*i*(3*z^2 - 1)
def M2' (z : R) : R := 2*(3*z^2 + 1)
def M3' (i z : R) : R := 4*i*z^3

/-- N·N = -¼ D D* -/
theorem N_dot_N (i s z : R) (hi : i^2 = -1) (hs : s^2 = 3) :
    M1 i z^2 + M2 z^2 + M3 i z^2 = -(D s z * Ds s z) := by
  simp only [M1, M2, M3, D, Ds]; grind

/-- Φ'·Φ' = 0 for Φ = N/D (multiplied by 4 D⁴): Re Φ is conformal, and harmonic, so minimal -/
theorem null_curve (i s z : R) (hi : i^2 = -1) (hs : s^2 = 3) :
    (M1' i z * D s z - M1 i z * D' s z)^2 + (M2' z * D s z - M2 z * D' s z)^2
      + (M3' i z * D s z - M3 i z * D' s z)^2 = 0 := by
  simp only [M1, M2, M3, M1', M2', M3', D, D']; grind

/-- N has no zero in common with D (nor any two of its first parts): 1 is a combination of them -/
theorem no_common_zero (s z : R) (h1 : z^3 - z = 0) (h2 : z^3 + z = 0) (hD : D s z = 0) :
    (2:R) = 0 := by
  simp only [D] at hD; grind

/-- D has only simple zeros (√3 ± 2 are nonzero): a common zero of D and D' forces 16 = 0 -/
theorem simple_zeros (s z : R) (hs : s^2 = 3) (h : D s z = 0) (h' : D' s z = 0) : (16:R) = 0 := by
  simp only [D] at h; simp only [D'] at h'; grind

/-- A·A = |D|² C (Lemma 3.1(2)), so A/C = X/|X|². Left: (4A)·(4A). Right: |D|² times 16C. -/
theorem A_dot_A (i s z w : R) (hi : i^2 = -1) (hs : s^2 = 3) :
    (M1 i z * D s w + M1 (-i) w * D s z)^2 + (M2 z * D s w + M2 w * D s z)^2
      + (M3 i z * D s w + M3 (-i) w * D s z + 2 * D s z * D s w)^2
    = D s z * D s w * (2*(M1 i z * M1 (-i) w + M2 z * M2 w + M3 i z * M3 (-i) w)
        - (Ds s z * D s w + Ds s w * D s z)
        + 4*(M3 i z * D s w + M3 (-i) w * D s z) + 4 * D s z * D s w) := by
  simp only [M1, M2, M3, D, Ds]; grind

/-- Quarter-turn symmetry, σ(z) = i/z̄. With u·w = 1 and z' = i·u: D(z') = -u⁴ D(w), and
    N(z') = u⁴·(N̄₂, -N̄₁, -N̄₃), so Φ(σz) = (-Φ̄₂, Φ̄₁, Φ̄₃) = R Φ̄. -/
theorem sigma_symmetry (i s u w : R) (hi : i^2 = -1) (hu : u*w = 1) :
    D s (i*u) = -(u^4 * D s w) ∧ M1 i (i*u) = u^4 * M2 w ∧
    M2 (i*u) = -(u^4 * M1 (-i) w) ∧ M3 i (i*u) = -(u^4 * M3 (-i) w) := by
  have h4 : u^4*w^4 = 1 := by grind
  have h3 : u^4*w^3 = u := by grind
  have h2 : u^4*w^2 = u^2 := by grind
  have h1 : u^4*w = u^3 := by grind
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [M1, M2, M3, D] <;> grind

/-- Half-turn symmetry -/
theorem half_turn (i s z : R) :
    D s (-z) = D s z ∧ M1 i (-z) = -M1 i z ∧ M2 (-z) = -M2 z ∧ M3 i (-z) = M3 i z := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [M1, M2, M3, D] <;> grind

/-- Second-order coefficient of (H-eK)²/(1-2eH+e²K), and its rewriting by principal curvatures
    (H = h/2 with h = k1+k2). The paper's Lemma on c; not used in the argument. -/
theorem second_order (k1 k2 : R) :
    4*((k1+k2)^4 - 5*(k1+k2)^2*(k1*k2) + 4*(k1*k2)^2)
      = 4*((k1-k2)^2*(k1^2 + k1*k2 + k2^2)) := by grind
theorem parallel_expansion (H K e : R) :
    ∃ r : R, (H - e*K)^2 = (1 - 2*e*H + e^2*K) *
      (H^2 + e*(2*H^3 - 2*H*K) + e^2*(4*H^4 - 5*H^2*K + K^2)) + e^3*r :=
  ⟨-( (2*H^3-2*H*K)*K - 2*H*(4*H^4-5*H^2*K+K^2)) - e*K*(4*H^4-5*H^2*K+K^2), by grind⟩

/-- Jorge-Meeks/Osserman count: 4 embedded ends, genus 0, plus Gauss-Bonnet, in units of π -/
theorem sixteen : -(2*((2-4:Int) - 4)) + 4 = 16 := by decide

/-! ### The halfway surface is smooth and has no pinch point (exact, no computer bounds)
    Up to a constant change of basis Φ is (z³/D, z/D, (z⁴+1)/D). -/

/-- numerator of (z/D)': D - z D' = -(√3 z² + 1)² -/
theorem deriv_g (s z : R) (hs : s^2 = 3) : D s z - z * D' s z = -(s*z^2 + 1)^2 := by
  simp only [D, D']; grind
/-- numerator of (z³/D)': 3z² D - z³ D' = -z² (z² - √3)² -/
theorem deriv_f (s z : R) (hs : s^2 = 3) : 3*z^2 * D s z - z^3 * D' s z = -(z^2 * (z^2 - s)^2) := by
  simp only [D, D']; grind
/-- They have no common zero, so Φ' ≠ 0 wherever D ≠ 0 -/
theorem phi'_ne (s z : R) (hs : s^2 = 3) (h1 : s*z^2 + 1 = 0) (h2 : z^2 * (z^2 - s)^2 = 0) :
    (48:R) = 0 := by grind

/-- X = 0 forces |z| = 1 or z = 0. Here p, q are real with (z³-z)/D = p and (z³+z)/D = i q, written as
    z³ - z = p D, z³ + z = i q D and the conjugates. Then z³ w = ... gives (z w)³ = z w up to the factor D D̄. -/
theorem unit_circle (i s z w p q : R)
    (h1 : z^3 - z = p * D s z) (h2 : z^3 + z = i*q * D s z)
    (h3 : w^3 - w = p * D s w) (h4 : w^3 + w = -(i*q) * D s w) :
    4*(z^3 * w^3) = 4*(z * w) := by
  have a : 2*z^3 = (p + i*q) * D s z := by grind
  have b : 2*w^3 = (p - i*q) * D s w := by grind
  have c : 2*z = (i*q - p) * D s z := by grind
  have d : 2*w = (-(i*q) - p) * D s w := by grind
  have e : (2*z^3)*(2*w^3) = (2*z)*(2*w) := by rw [a, b, c, d]; grind
  grind

/-- On |z| = 1 put z² = c + i t with c² + t² = 1. Then D z̄² = 2(√3 + i t), z̄²(z⁴+1) = 2c -/
theorem on_circle (i s c t : R) (hi : i^2 = -1) (h : c^2 + t^2 = 1) :
    ((c + i*t)^2 + 2*s*(c + i*t) - 1) * (c - i*t) = 2*(s + i*t) ∧
    ((c + i*t)^2 + 1) * (c - i*t) = 2*c := by
  constructor <;> grind
/-- so Re Φ₃ = Re( i c / (2(√3 + i t)) ) = c t / (2(3 + t²)), and Re Φ₃ + 1/2 has the sign of
    2(c t + 3 + t²) = (c + t)² + 2t² + 5 > 0 -/
theorem re_phi3 (i s c t : R) (hi : i^2 = -1) (hs : s^2 = 3) :
    i*c*(s - i*t) = c*t + i*(s*c) ∧ (s + i*t)*(s - i*t) = 3 + t^2 := by constructor <;> grind
theorem positive_form (c t : R) (h : c^2 + t^2 = 1) :
    2*(c*t + 3 + t^2) = (c + t)^2 + 2*t^2 + 5 := by grind

/- The Gauss map of the minimal surface X = Re Φ, Φ = N/D: a second way to the energy 16π.
   With φ = Φ' the three numerators below are complete products, so g = φ₃/(φ₁ - iφ₂) = z(z²-√3)/(√3z²+1),
   of degree 3. Added 30 Dec 2026. -/
/-- 2D²(φ₁ - iφ₂) = 4i(√3z²+1)² , with φ = Φ' -/
theorem gauss_minus (i s z : R) (hi : i^2 = -1) (hs : s^2 = 3) :
    (M1' i z * D s z - M1 i z * D' s z) - i*(M2' z * D s z - M2 z * D' s z) = 4*i*(s*z^2 + 1)^2 := by
  simp only [M1, M2, M1', M2', D, D']; grind
/-- 2D²(φ₁ + iφ₂) = -4i z²(z²-√3)² -/
theorem gauss_plus (i s z : R) (hi : i^2 = -1) (hs : s^2 = 3) :
    (M1' i z * D s z - M1 i z * D' s z) + i*(M2' z * D s z - M2 z * D' s z) = -4*i*(z*(z^2 - s))^2 := by
  simp only [M1, M2, M1', M2', D, D']; grind
/-- 2D²φ₃ = 4iz(z²-√3)(√3z²+1) -/
theorem gauss_three (i s z : R) (hs : s^2 = 3) :
    M3' i z * D s z - M3 i z * D' s z = 4*i*(z*(z^2 - s))*(s*z^2 + 1) := by
  simp only [M3, M3', D, D']; grind
/-- numerator z(z²-√3) and denominator √3z²+1 have no common zero, so the degree of g is exactly 3 -/
theorem gauss_degree (s z : R) (hs : s^2 = 3) (h1 : z*(z^2 - s) = 0) (h2 : s*z^2 + 1 = 0) : (4:R) = 0 := by
  grind

#print axioms N_dot_N
#print axioms null_curve
#print axioms no_common_zero
#print axioms simple_zeros
#print axioms A_dot_A
#print axioms sigma_symmetry
#print axioms half_turn
#print axioms second_order
#print axioms parallel_expansion
#print axioms sixteen
#print axioms deriv_g
#print axioms deriv_f
#print axioms phi'_ne
#print axioms unit_circle
#print axioms on_circle
#print axioms re_phi3
#print axioms positive_form
#print axioms gauss_minus
#print axioms gauss_plus
#print axioms gauss_three
#print axioms gauss_degree
~~~~
