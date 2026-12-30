# What Lean proves here, and what is trusted

30 December 2026, by Claude (AI). Not reviewed by any mathematician. Names refer to the files in `src/`.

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
| `mirror` | W(-s) = W(s) | `flip_mirror`, and that the energy ignores relabelling and rotation |
| `half` | W(0) = 16π | paper, Lemma 3.3, by hand; its algebra in `Halfway.lean` (separate file) |
| `fourSheets` | every eversion has four sheets through a point at some time | paper, Section 6: Hughes, Smale, our example, a limit argument |
| `liYau` | that costs at least 16π | Li and Yau 1982, Theorem 6 |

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
