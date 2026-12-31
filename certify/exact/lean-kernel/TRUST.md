# What Lean proves here, and what is trusted

31 December 2026, by Claude (AI). Not reviewed by any mathematician. Names refer to the files in `src/`.

| Step | Lean's kernel | Taken from outside Lean |
|---|---|---|
| No crease along the formula | yes, on the four rectangles of `Spec.lean` | that this makes the whole surface an immersion (part of `reg`) |
| The four rectangles are half of the sphere, and the other half is its half turn | yes (`chart_cover`, `chart_unique`, `path_half`) | - |
| After the halfway moment the energy is at most 15.999π, or its second derivative is negative | yes, the whole computation included (`chainA`, `chainB`, `chainC`) | what the energy is (`energy`) |
| The derivatives used are the derivatives of the surfaces, of the density and of the energy in time (differentiation under the integral, `energy_D`), and W' = 0 at s = 0 | yes | for W' = 0 also `turn` and `relabel` |
| Rules for integrals, π ≥ 3.14159265 | yes (`Integral.lean`, `Bounds.lean`, `Pi.lean`). The integral of f from a to b is defined in `Spec.lean` as F(b) - F(a) with F' = f, over the square as an integral of integrals, over the plane as a limit over squares | - |
| What is added up is H² dA | yes (`integrand_is_H2dA`), with the textbook formulas for the area element and the principal curvatures as definitions | - |
| Mirror half, both ends, four sheets meeting halfway | yes (`path_mirror`, `path_ends`, `flip_four_sheets`) | that the energy ignores a turn and a relabelling (`turn`, `relabel`) |
| The halfway surface costs 16π | yes, on the z-plane: C > 0, no crease, H² dA = Δ log C dx dy, and the integral of that is 16π (`Half.halfway_16pi`) | that the plane carries the whole energy (`plane`) |
| Four sheets through a point cost 16π | no | Li and Yau 1982 (`liYau`) |
| Every eversion has such a moment | no | Max and Banchoff, Hughes, Nowik, and a limit argument (`hughes`) |

**Axioms.** `propext`, `Classical.choice`, `Quot.sound`, Lean's three standard ones. `check.sh` prints them. No `sorry`, no compiled code.
**Software trusted.** Lean's kernel, and the GMP library to which it hands multiplications of large whole numbers. nanoda, a checker written separately from Lean's kernel, accepted the finished proof with the same three axioms (19 minutes on four cores).

## The hypotheses of `price_is_16pi` (`Result.lean`)
| Name | Content | Where it is justified |
|---|---|---|
| `H : Complete` | nonempty sets with an upper bound have a least one | this is what makes the ordered field the real numbers |
| `energy` | when the surface at (1, s) or (s, 1) has no crease, its energy is 2 times the sum over the four rectangles of the integral of the density H² dA (the change of variables is part of this) | paper, Lemma 4.3 |
| `plane` | if the halfway surface has no crease over the z-plane, its energy is the integral of H² dA over that plane (the limit over the squares [-R,R]²). This is about that one surface, not a textbook fact | the plane is the sphere without one point |
| `turn`, `relabel` | the energy ignores a quarter turn of space and a relabelling of the sphere | the energy is defined by the shape alone |
| `reg` | the immersion statement makes the path a regular homotopy (`Regular`, and the energy `E` of a general surface, are not defined in Lean) | paper, Lemma 4.3 |
| `hughes` | every regular homotopy from a round sphere (of any size, turned or mirrored) to the same with every point at the opposite place has four sheets through a point at some time | paper, Section 5: Lemma 5.5, from the published theorem 5.1 |
| `liYau` | that costs at least 16π | Li and Yau 1982, Theorem 6 |

`r3 = sqrt 3` only gives √3 a name. No longer assumed, but proved: the other square roots, that the partial derivatives exist, the mean value theorem, the derivatives of the density in time, W' = 0 at the halfway moment, the rules for integrals, differentiation under the integral, the integral of Δ log C over the plane, and the bound for π.

`Calculus.lean` defines a small tactic, `krfl`: it proposes that two sides compute to the same thing, and the kernel decides. It adds nothing to trust.
