# What Lean proves here, and what is trusted

31 December 2026, by Claude (AI). Not reviewed by any mathematician. Names refer to the files in `src/`.

| Step | Lean's kernel | Taken from outside Lean |
|---|---|---|
| The path is a regular homotopy: smooth immersions, changing continuously | yes (`Smooth.regular`) | - |
| Its ends are the round sphere and the same sphere with opposite places | yes (`flip_opposite_ends`) | - |
| The energy is the integral of H² dA over the sphere | this is the definition (`energy`), on six faces. Proved: the faces cover the sphere and interior points are met once (`face_cover`, `face_unique`); the integrand is H² times the area element (`integrand_is_H2dA`) | - |
| The energy is twice the integral over the four rectangles that the program uses, and the same at s and -s | yes (`Energy.all_faces`), from the change of variables for H² dA (`density_sub`) and for integrals (`Change.lean`) | - |
| After the halfway moment the energy is at most 15.999π, or its second derivative is negative | yes, the whole computation included (`chainA`, `chainB`, `chainC`) | - |
| The derivatives used are the derivatives of the surfaces, of the density and of the energy in time, and W' = 0 at s = 0 | yes | - |
| Rules for integrals, π ≥ 3.14159265 | yes (`Integral.lean`, `Bounds.lean`, `Pi.lean`). The integral of f from a to b is defined as F(b) - F(a) with F' = f, over the square as an integral of integrals | - |
| The halfway surface costs 16π, and four sheets meet there | yes (`Half.half16`, `Energy.energy_half`, `flip_four_sheets`) | - |
| Every eversion has a moment with four sheets through a point | no | Max and Banchoff, Hughes, Nowik, and a limit argument (`hughes`) |
| That costs 16π | no | Li and Yau 1982 (`liYau`) |

**Axioms.** `propext`, `Classical.choice`, `Quot.sound`, Lean's three standard ones. `check.sh` prints them. No `sorry`, no compiled code.
**Software trusted.** Lean's kernel, and the GMP library to which it hands multiplications of large whole numbers. nanoda, a checker written separately from Lean's kernel, accepted the finished proof with the same three axioms (23 minutes on four cores).

## The hypotheses of `price_is_16pi` (`Result.lean`)
| Name | Content | Where it is justified |
|---|---|---|
| `H : Complete` | nonempty sets with an upper bound have a least one | this is what makes the ordered field the real numbers |
| `hughes` | every regular homotopy from a round sphere (of any size, turned or mirrored) to the same with every point at the opposite place has four sheets through a point at some time | paper, Section 5: Lemma 5.5, from the published theorem 5.1 |
| `liYau` | a surface of a regular homotopy with four sheets through a point costs at least 16π | Li and Yau 1982, Theorem 6 |

`r3 = sqrt 3` only gives √3 a name. The two theorems are used only for the last conclusion, that no eversion has a lower peak.

## What a reader has to judge
Whether the definitions in `Spec.lean` (155 lines) and before the theorem in `Result.lean` say what they should. Two facts behind them are not written out in Lean:
- *The faces are local coordinates.* Each is a smooth map of the plane to the sphere, and near its closed square it is invertible (faces 2 to 5: ∂q/∂u = (3 - v²)/4 > 0 and q > 0). So smooth on the faces means smooth on the sphere, and `Regular` is the usual notion: C^∞ immersions, continuous in the C¹ topology.
- *The integral is the usual one.* `integral` is 0 for a function without an antiderivative. For a smooth immersion H² dA is continuous, so that case does not occur.

- *Which eversions.* Those from a round sphere to the same sphere with every point at the opposite place, by C^∞ surfaces. Other parametrisations of the end sphere, and rougher surfaces, are not covered.

`Calculus.lean` defines a small tactic, `krfl`: it proposes that two sides compute to the same thing, and the kernel decides. It adds nothing to trust.
