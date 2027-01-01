# Outside check of the flip with numbers 7, 5, 1/3, 4, 2/3, 3, 5, height 3/16. 1 January 2027

By Claude (an AI). Passed. It does not replace a mathematician's review.

The path: F_s = Ψ + sU₁ + s²U₂ + s³U₃ with U₁ = ((7 - 5|w|²) w̄ + w³/3, 4ζ - 2 Im(w²)/3); U₂, U₃ and Ψ as before. An earlier version of this program checked the previous numbers (1/4 and 1/2 in place of 1/3 and 2/3); it did not yet bound the slope.

## 1. What is shown, outside Lean
A program written from the paper's formulas alone (Arb ball arithmetic, 34 minutes on four cores) shows, given Lemma 3.3 (W(0) = 16π exactly):

- **no crease:** |P_x × P_y| > 0 at every point, for P(1,s) and P(s,1), 0 ≤ |s| ≤ 1, so for every surface of the flip and the round spheres at its ends;
- **energy below 16π for every s ≠ 0;**
- **new: W'(s) < 0 for every s > 0.** By the symmetry W(-s) = W(s), the energy rises all the way from 4π to 16π and then falls all the way back to 4π.

| Times | Bound for the energy | Slope W'(s) |
|---|---|---|
| 0 < \|s\| ≤ 1/64 | (W - 16π)/(πs²) lies between -1.8937 and -1.8815 | W'(s)/(πs) between -3.843 and -3.715 |
| 1/64 to 1/32 | W ≤ 15.99955π | ≤ -0.056π |
| 1/32 to 1/16 | W ≤ 15.9982π | ≤ -0.117π |
| 1/16 to 3/32 | W ≤ 15.9925π | ≤ -0.248π |
| 3/32 to 1/4 | W ≤ 15.9825π | ≤ -0.363π |
| 1/4 to 1/2 | W ≤ 15.8392π | ≤ -1.447π |
| 1/2 to 1 | W ≤ 15.3126π | ≤ -0.392π |
| s ≥ 1 (as P(t,1), t = 1/s, to the round sphere) | W ≤ 14.4135π | dW/dt ≥ 0.166π for 1/128 ≤ t ≤ 1; (dW/dt)/(πt) between 21.9 and 22.3 for 0 < t ≤ 1/128 |

(The slopes are for s > 0.)

**At the two ends.** W(0)/π is enclosed in 16.000000 ± 0.000003, and W''(0)/π lies between -3.7727 and -3.7698, so the coefficient of πs² is between -1.8864 and -1.8849. At the round sphere W/π = 4.000000 ± 0.000002, and the coefficient of πt² is between 10.970 and 10.973, which agrees with the hand formula (96/35)·2² = 10.9714.

**Where it is tightest.** For the energy: only next to s = 0. For the slope: near s = 0.58, where W' is about -0.44π by ordinary numerics and the check gives at most -0.39π. (Next to s = 0 and at the round sphere W' goes to 0 as it must; there the quotients in the table are what was bounded.)

At s = 0.1183, where the paper's bound 15.999π starts, the energy is about 15.9707π (ordinary numerics).

**Not repeated here:** W'' < 0 on an interval next to 0 (first line of Proposition 4.2). This check reaches its claims without it. **Lean does not check** that the energy falls all the way; that statement rests on this program and METHOD.md.

Complete: 1,674 of 1,674 blocks, 1,184,337 accepted pairs of a patch and a time stretch, nothing refused. Two short trials before it stopped at one spot, because the error target for the power series at the round end was too strict there (no result either way). Its radius was changed from 0.06 to 0.04 and its range from 1/64 to 1/128 before the full run.

## 2. Tests (other-checks.txt)
- `exact_checks.py`: the symmetries, with the new U₁, by exact algebra: all true.
- `spec_numbers.py`: the definitions of `Spec.lean` (in ../certify/exact/lean-kernel/src/), typed over by hand, give the same energies as my formula at 8 times (difference at most 0.0000005π, ordinary numerics), and the same round spheres at the ends. Statements and definitions only: I did not rerun Lean. In Spec.lean only the two numbers of U₁ differ from the version read before (SPEC-READING.md).
- `test_bounds.py`: 9,800 random complex points, none above its bound; a surface with a crease is refused.
- `test_slope.py`: the error bound for the slope on 360 functions with known slopes, none above it.

Method and what is trusted: METHOD.md (step 8 is new). Full output: output.txt. Slope columns there are in s for P(1,s) and in t = 1/s for P(s,1), which must be positive.
