> Superseded on 29 Dec 2026: a full Lean check now exists in lean-full/. Kept as the design it started from.

# C: a Lean-4-proved checker for the Willmore path bound — design and verdict

Status of evidence: everything numeric below comes from floating-point *emulations* of the proposed checker
(`tm.py`, `e1_cells.py`; same remainder bookkeeping as the design, but float rounding is not enclosed) and from
ordinary quadrature (`e0_scales.py`). No Lean was run: there is no `lean` binary in this sandbox, so every Lean
statement, class name and speed figure below is untested.

## 0. Verdict

- **Compute: go.** With the certificate below the whole claim needs about 3.5e4 cell-stretch evaluations at
  degree 8, i.e. 3e10 - 2e11 big-integer multiply-adds: 10-100 times less than the existing C run. At 1e7 ops/s per
  core (my assumption for 2-limb `Int`) that is 15-70 minutes on 4 cores.
- **Proof: no-go for "a few hours".** The soundness proof is about 25 lemmas, 800-1200 lines of Mathlib-free
  Lean; I estimate 2-4 working days to make it sorry-free. A few hours gives the checker *running* in Lean with
  the algebraic half of the proofs done (section 4). That partial result is an independent exact-integer
  re-computation, not a proof; with `sorry`s it adds little trust beyond the two interval programs you have.
- The path does **not** need to be changed.

## 1. Certificate

**Coordinates.** Two charts, z and w = 1/z, each restricted to the half disc Re >= 0, |.| <= 1 (the symmetry
z -> -z gives the other half). Each half disc is the rectangle (rho, t) in [0,1] x [-1,1] under
x = rho(1-t^2)/(1+t^2), y = 2 rho t/(1+t^2), area factor jac = 2 rho/(1+t^2). So the half sphere is exactly two
rectangles: cells are sub-rectangles from a bisection tree, there is no curved boundary and no overlap. Everything is
rational over Q(sqrt3); sqrt3 enters as an abstract r3 with r3^2 = 3, r3 >= 0. Surface derivatives are taken in the
chart coordinates (x, y) by 2-jet arithmetic (the formulas of `ref_numeric.surf`), with x, y given as Taylor models
in the cell variables; the degenerate point rho = 0 is harmless because only jac vanishes there.

**Two kinds of stretch.** s = mid + hw*sigma, |sigma| <= 1.
- *Direct* (s in [0.06, 1]): bound h*jac = jac*M^2/(4 g^(5/2)) from above and check the integral is < 16 pi.
- *Start* (s in [0, 0.06]): bound h_ss*jac from above, giving W''(s) <= kappa_j < 0. Then
  W(s) = 16 pi + int_0^s (s-t) W''(t) dt < 16 pi, using W(0) = 16 pi and W'(0) = 0 from the known theorem. No
  expansion with cancelling s^0, s^1 terms is needed. With (M, g) polynomials in s,
  4 h_ss = [2(M_s^2 + M M_ss) g^2 - 10 M M_s g g_s - (5/2) M^2 g g_ss + (35/4) M^2 g_s^2] g^(-9/2).
- Endpoint: one direct evaluation at s = 1.
- Immersion: every cell of every stretch certifies |g u^2 - 1| <= e < 1, hence g > 0, for all s in [0,1].

Why the split at about 0.06: measured int|h_ss| is 540-1280 while the W'' budget is only about 3 pi near 0, and
W'' itself swings between -130 pi and +165 pi on [0,1] (`e0_scales.py`), so the second-derivative route is costly
and is used only where the direct margin 16 pi - W ~ 1.5 pi s^2 is too thin.

**What the checker does per cell (all inside the proved program).**
1. s-free: Taylor models (degree p = 8 in the two cell variables, one remainder) of the 2-jets of Psi and C1..C3.
   Reciprocals (1/(1+t^2), 1/C, 1/(1+|z|^2)) are *guess and verify*: a Newton iterate G computed with remainders
   thrown away, then one verified product a*G - 1 giving the remainder.
2. M and g as polynomials in sigma (degree d = 4 for direct, 5 for start) with Taylor-model coefficients.
3. u ~ g^(-1/2): unverified Newton guess, one verified product e >= |g u^2 - 1|. Then use the **balanced form**
   N_i = (d/ds)^i M * u^2, G_i = (d/ds)^i g * u^2, theta = (g u^2)^(-1/2) in [(1+e)^(-1/2), (1-e)^(-1/2)]:
   h = N_0^2 u theta^5 / 4, and
   4 h_ss = [2(N_1^2 + N_0 N_2) - 10 N_0 N_1 G_1 theta^2 - (5/2) N_0^2 G_2 theta^2 + (35/4) N_0^2 G_1^2 theta^4] u theta^5.
   The balanced form matters: computing Q*u^9 directly gave remainders about 70 times larger.
4. Integrate the polynomial part exactly over the cell, add 4*remainder*area, sum over the tree, compare.

**Untrusted input** is therefore only the bisection tree of each stretch and the stretch list; the guesses are
recomputed inside the checker. Rounding: fixed-point `Int` coefficients with scale about 2^-44; a rounded value r of
x is accepted by adding the exactly computed |x - r| to the remainder, so no floor/shift lemma is needed.

**Measured cell counts** (float emulation, both charts together, adaptive bisection, p = 8 unless stated;
"slack" = certified excess over the true integral; bound is the worst case over the stretch):

| stretch | mode, d | cells | slack | bound | needed |
|---|---|---|---|---|---|
| [0, 0.02] start | h_ss, 5 | 1614 | 2.49 | W'' <= -6.3 | < 0 |
| [0, 0.02], p = 6 | h_ss, 5 | 4500 | 1.89 | | |
| [0, 0.02], p = 10 | h_ss, 5 | 1017 | 1.03 | | |
| [0.08, 0.1] | h_ss, 5 | 1991 | 1.25 | W'' <= -1.98 at the worst end | < 0 |
| [0.06, 0.07] | h, 4 | 1462 | 0.0056 | 50.2521 | < 16 pi = 50.2655 |
| [0.1, 0.12] ordinary | h, 4 | 1208 | 0.018 | 50.230 | < 50.2655 |
| [0.2, 0.23] | h, 4 | 1023 | 0.061 | 49.91 | < 50.2655 |
| [0.5, 0.55] | h, 4 | 582 | 0.74 | about 44.5 | < 50.2655 |
| [0.8, 0.9] | h, 4 | 512 | 2.54 | about 35.4 | < 50.2655 |
| s = 1 | h | 491 | 0.14 | 24.354 = 7.752 pi | < 8 pi |

Slack falls about 3-fold for each 1.23-fold increase in cells at p = 8, so tighter targets are cheap; reaching
(E) 7.71 pi (slack < 0.0085) at s = 1 is an extrapolated ~1000 cells, not measured. Degrees 6, 8, 10 cost about the
same work per stretch; 8 is the choice.

**Operation count.** Stretches: 3 start (width 0.02), about 12 direct on [0.06, 0.2], 10 on [0.2, 0.5], 6 on
[0.5, 1], plus s = 1: about 32, and about 3.5e4 cell-stretches (only the six rows above were actually run; the
rest is interpolated). Measured bivariate products per cell-stretch: 787 (jets, naive) + 849 (M, g) + 441 (direct)
or 1099 (start). One product at p = 8 is 495 multiply-adds if the dropped part is bounded by degree-wise norms,
2025 if bounded term by term as in the emulation. Total: 3e10 (optimised jets, cheap bound) to 2e11 (as emulated).
Not measured: the effect of fixed-point rounding and of the cheaper dropped-part bound on cell counts.

## 2. The Lean theorem and what is left to a human

No reals and no integrals exist without Mathlib, so the theorem is pointwise over an arbitrary ordered field
(`Lean.Grind.Field`, `Lean.Grind.OrderedRing`, linear order), plus a finite sum.

The surface formulas are written **once**, generic over an arithmetic structure `A` (add, mul, integer and dyadic
constants, reciprocal), and instantiated at `A = F` (the specification) and `A = TM` (the checker):
`jets : Bool -> A -> A -> Jets A`, `Mg : Jets A -> A -> A x A` (and, for the start, the s-jet version giving
M, M_s, M_ss, g, g_s, g_ss).

For each direct stretch j (`K c` is the certified polynomial in the cell variables and sigma, remainder included):

    theorem direct_j : checkH cert_j = true ->
      (forall c in leaves cert_j.tree, forall a b sg r3 w : F,
         |a| <= 1 -> |b| <= 1 -> |sg| <= 1 -> 0 <= r3 -> r3*r3 = 3 -> 0 < w ->
         let (M, g) := Mg (jets c.chart (c.rho a) (c.t b)) (mid_j + hw_j*sg);
         w*w = g -> 0 < g  /\  jac * M^2 <= 4 * g^2 * w * (K c).eval a b sg)
      /\ (forall sg, |sg| <= 1 -> 2 * Sum_c c.area * ((K c).integrate).eval sg <= 16 * (314159265/10^8))

and `checkH cert_j = true` by `native_decide` (one file per stretch, built in parallel). The start theorem is the
same with the h_ss expression (written with g^4 * w in the denominator) and right-hand side `-kappa_j < 0`.

Facts left to a human, each short and standard:
1. R is an ordered field with square roots (take w = sqrt g, r3 = sqrt 3) and pi > 3.14159265.
2. The 2-jet rules (sum, product, reciprocal) compute partial derivatives; likewise the s-jets and the displayed
   formula for h_ss.
3. H^2 dA = M^2/(4 g^(5/2)) dx dy in a chart.
4. Change of variables to (rho, t), the two charts and the z -> -z symmetry cover the sphere once.
5. A bisection tree partitions its root rectangle; the integral is additive and monotone; the integral of a
   monomial over [-1,1]^3-slices is the formula used by `integrate`.
6. For the start: W'' = int h_ss dA (differentiation under the integral on a compact smooth family) and Taylor's
   formula with integral remainder, with W(0) = 16 pi, W'(0) = 0 from the known theorem.
7. g > 0 in a chart means immersion.
8. Trust in `native_decide` (Lean compiler and GMP), and that the generic formulas transcribe SPEC.md.

## 3. Ordered Lean work list

| # | item | difficulty |
|---|---|---|
| 1 | `Arith` class; generic `jets`, `Mg`, s-jets (transcribe `ref_numeric.surf`) | easy |
| 2 | `Poly` = nested lists of `Int` in (a, b, sigma); eval into F; add, scale, mul | easy to write |
| 3 | eval is a homomorphism for add, scale | easy |
| 4 | **eval (p*q) = eval p * eval q**, nested induction with `grind` ring | hard (the main risk) |
| 5 | `Int -> F` cast is monotone and respects +, * (may be missing from core) | medium |
| 6 | sup bound: all variables in [-1,1] implies |eval p| <= sum of |coefficients| | medium |
| 7 | truncation by weight: p = low + high, with 6 for the high part | medium |
| 8 | rounding by exact defect (pure ring identity plus 6) | easy |
| 9 | `TM` and relation `Encl T v` (lo <= v - eval <= hi); sound add, scale, const | easy |
| 10 | sound `TM.mul` (from 4, 6, 7, 8) | medium |
| 11 | sound reciprocal from a verified product: \|aG-1\| <= e < 1 gives a != 0 and the remainder | medium |
| 12 | relational lemma for each generic function of item 1 (about 30 short `apply` chains) | easy, tedious |
| 13 | root lemma: w > 0, w^2 = g, \|g u^2-1\| <= e gives g > 0 and two-sided bounds on 1/(u w) | medium |
| 14 | final inequality for h (one-sided) | medium |
| 15 | final inequality for h_ss (sign-indefinite terms, powers theta^5, theta^7, theta^9) | hard |
| 16 | formal integration of `K`, sum over leaves, comparison | easy |
| 17 | Newton guesses, tree walk, `check` functions (no proofs needed) | easy |
| 18 | certificate generator (port `e1_cells.py`), `native_decide` per stretch | easy; hours of CPU |

## 4. Realistic in a few hours, and the best partial result

Realistic: items 1, 2, 9 (statements), 16, 17, 18 and the Lean checker running on all stretches, with 3, 8 proved
and 4-7, 10-15 as explicitly listed `sorry`s. That confirms the cell counts with exact integers and fixes the
theorem statement, and it is the natural first milestone.

Best fully proved subset, if a second session is available: items 1-14 plus 16-18 give, sorry-free, immersion for
all s in [0,1], W < 16 pi on [0.06, 1] and W(P_1) < 8 pi. Only the start stretch [0, 0.06] then rests on item 15
and human fact 6; until that is done it stays with the existing interval program.

If the proof budget really is a few hours, do not start: the result would be a third unverified program.
