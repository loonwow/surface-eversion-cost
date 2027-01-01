# What Lean proves here, and what is trusted

1 January 2027, by Claude (AI). Not reviewed by any mathematician. Names refer to the files in `src/`.

| Step | Lean's kernel | Taken from outside Lean |
|---|---|---|
| The path is a regular homotopy: smooth immersions, changing continuously | yes (`Smooth.regular`) | - |
| Its ends are the round sphere and the same sphere with opposite places | yes (`flip_opposite_ends`) | - |
| The energy is the integral of H² dA over the sphere | this is the definition (`energy`), on six faces. Proved: the faces cover the sphere and interior points are met once (`face_cover`, `face_unique`); the integrand is H² times the area element (`integrand_is_H2dA`) | - |
| The energy is twice the integral over the four rectangles that the program uses, and the same at s and -s | yes (`Energy.all_faces`), from the change of variables for H² dA (`density_sub`) and for integrals (`Change.lean`) | - |
| The energy falls from the halfway moment to the round sphere: its slope has the right sign, or its second derivative has next to the two ends, where the slope is 0 | yes, the whole computation included (`chainA` to `chainD`) | - |
| The round sphere costs exactly 4π | yes (`Energy.energy_round`) | - |
| The derivatives used are the derivatives of the surfaces, of the density and of the energy in time, and W' = 0 at s = 0 | yes | - |
| Rules for integrals, π ≥ 3.14159265 | yes (`Integral.lean`, `Bounds.lean`, `Pi.lean`). The integral of f from a to b is defined as F(b) - F(a) with F' = f, over the square as an integral of integrals. Those in the energy exist (`energy_exists`) | - |
| The halfway surface costs 16π, and four sheets meet there | yes (`Half.half16`, `Energy.energy_half`, `flip_four_sheets`) | - |
| Every eversion has a moment with four sheets through a point | yes (`Sheets.four_sheets`), by an argument of its own, see `FOUR-SHEETS.md`; the theorem is due to Max and Banchoff, with later proofs by Hughes and Nowik | - |
| That costs 16π | yes, for smooth spheres and any number of sheets (`Plane.li_yau`; Li and Yau 1982, by L. Simon's identity) | - |
| The numbers are the real numbers | yes: constructed from Cauchy sequences of fractions, with least upper bounds (`Real.lean`) | - |

**Axioms.** `propext`, `Classical.choice`, `Quot.sound`, Lean's three standard ones. `check.sh` prints them. No `sorry`, no compiled code.
**Software trusted.** Lean's kernel, and the GMP library to which it hands multiplications of large whole numbers. nanoda, a checker written separately from Lean's kernel, accepted the finished proof with the same three axioms (15 minutes on four cores).

## What is assumed
Nothing beyond the three axioms. `flip_falls` (on this flip the energy falls from 16π to 4π) and `flip_costs_16pi` (this flip never costs more than 16π) are about one path and have no hypothesis. `price_is_16pi` (no flip does better) is about every path that satisfies `Regular` and `OppositeEnds`, the two conditions in `Spec.lean` that say what an eversion is; it has no other hypothesis.

## What a reader has to judge
Whether the definitions in `Spec.lean` (167 lines) and before the theorems in `Result.lean` say what they should. The first point below is not written out in Lean; the others say what is.
- *The faces are local coordinates.* Each is a smooth map of the plane to the sphere, and near its closed square it is invertible (faces 2 to 5: ∂q/∂u = (3 - v²)/4 > 0 and q > 0). So smooth on the faces means smooth on the sphere, and `Regular` is the usual notion: C^∞ immersions, continuous in the C¹ topology.
- *The integral is the usual one.* `integral` is 0 for a function without an antiderivative. That case does not occur in the energy: at every time of every regular homotopy all its integrals exist (`energy_exists` in `Exists.lean`).
- *The derivatives are the usual ones.* `deriv` is 0 at a point where a function has no derivative. That case does not occur either: `Regular` asks that every surface of the path is C^∞ on every face (`Smooth`), and `Smooth` asks for an actual derivative of every order (`HasD`), not for `deriv`. So for every surface of a regular homotopy `energy` is the integral of H² dA, and neither default value is used. `Immersed` (no crease) does not by itself ask for smoothness, and applied to a surface that is not smooth `energy` can return a number without meaning. Both final theorems use it only on the surfaces of regular homotopies.
- *Which eversions.* Those from a round sphere (of any size, turned or mirrored) to the same sphere with every point at the opposite place, by C^∞ surfaces. Other parametrisations of the end sphere, and rougher surfaces, are not covered.

`Calculus.lean` defines a small tactic, `krfl`: it proposes that two sides compute to the same thing, and the kernel decides. It adds nothing to trust.
