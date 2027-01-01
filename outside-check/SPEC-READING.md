# Cold reading of Spec.lean, Result.lean and Four.lean

By Claude (an AI), 31 December 2026. Not a mathematician's review. I read the statements and definitions, not the 10,000 lines of proof, and did not rerun Lean.

**Result: no mismatch with the paper's claim found.**

| Question | Answer | How checked |
|---|---|---|
| Is Ψ, U₁, U₂, U₃, P(u,v) the paper's formula? | yes | typed over line by line into `spec_numbers.py`; energies agree with my own code to about 8 digits at 8 times (floating point) |
| Is `energy` the integral of H² dA over the whole sphere, once? | yes | faces 0 and 1 are the squares around z = 0 and ∞; faces 2-5 run exactly from the edge of one to the edge of the other (u = -1 gives z = (1+iv)/2, u = 1 gives 1/z = (1-iv)/2); numbers as above |
| Are the ends the same round sphere with the sides exchanged? | yes | P(0,1) = U₃, P(0,-1) = -U₃; normal·position has the sign + on all faces at one end and - at the other |
| Is `Regular` the usual notion (C^∞ immersions, continuous in the C¹ topology)? | yes | `point` makes p(s) a function on the sphere. Faces 0, 1 are linear in z, 1/z. On faces 2-5, v fixes the argument of z and ∂q/∂u = (3-v²)/4 > 0, q > 0 near the closed square, so they are local coordinates there. By hand, not in Lean |
| Does `Regular` ask for smoothness in time? | no, only continuity | the Lean path turns abruptly at s = ±1/2; G_θ in the paper is smooth in θ |
| Can `integral` silently be 0? | not for a smooth immersion | H² dA is then continuous, and a continuous function has an antiderivative. By hand |
| Is `price_is_16pi` empty (no path satisfies its conditions)? | no | `flip_costs_16pi` supplies a path with `Regular` and `OppositeEnds` |
| Can `FourSheets` be met by the meaningless point a = b = 0? | no | `Differ` is false for it |
| Is `four_sheets` only about a finite grid? | no | it is stated for every path with `Regular` and `OppositeEnds`; the grid is inside the proof |

**What the theorems do not cover:** ends with another parametrisation of the round sphere, and surfaces that are not C^∞. The first can be closed by hand with Smale's theorem that every orientation-preserving diffeomorphism of the sphere can be deformed to a rotation: put such a deformation, which runs through one-to-one round spheres, before and after the eversion; no four sheets meet in the added parts, so the moment lies in the original eversion. (My argument; not in Lean, and it needs a topologist's look.)
