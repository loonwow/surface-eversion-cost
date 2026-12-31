# What Lean proves here, and what is trusted

31 December 2026, by Claude (AI). Not reviewed by any mathematician. Names refer to the files in `src/`.

| Step | Lean's kernel | Taken from outside Lean |
|---|---|---|
| No crease along the formula | yes, on the four rectangles of `Spec.lean` | that this makes the whole surface an immersion (part of `reg`) |
| The four rectangles are half of the sphere, and the other half is its half turn | yes (`chart_cover`, `chart_unique`, `path_half`) | - |
| After the halfway moment the energy is at most 15.999π, or its second derivative is negative | yes, the whole computation included (`chainA`, `chainB`, `chainC`) | rules for integrals (`hJ`), what the energy is (`energy`), π ≥ 3.14159265 |
| The derivatives used are the derivatives of the surfaces, of the density in time, and W' = 0 at s = 0 | yes | that W may be differentiated under the integral (part of `energy`); for W' = 0 also `turn` and `relabel` |
| What is added up is H² dA | yes (`integrand_is_H2dA`), with the textbook formulas for the area element and the principal curvatures as definitions | - |
| Mirror half, both ends, four sheets meeting halfway | yes (`path_mirror`, `path_ends`, `flip_four_sheets`) | that the energy ignores a turn and a relabelling (`turn`, `relabel`) |
| The halfway surface costs 16π | the algebra: C > 0, no crease on the z-plane, H² dA = Δ log C dx dy, C has degree 8 with top part (3/16)²\|z\|⁸ (`Half.halfway_16pi`) | the integral of Δ log C over the plane (`flux`), and that the plane carries the whole energy (`plane`) |
| Four sheets through a point cost 16π | no | Li and Yau 1982 (`liYau`) |
| Every eversion has such a moment | no | Max and Banchoff, Hughes, Nowik, and a limit argument (`hughes`) |

**Axioms.** `propext`, `Classical.choice`, `Quot.sound`, Lean's three standard ones. `check.sh` prints them. No `sorry`, no compiled code.
**Software trusted.** Lean's kernel, and the GMP library to which it hands multiplications of large whole numbers. nanoda, a checker written separately from Lean's kernel, accepted the finished proof with the same three axioms (20 minutes on four cores).

## The hypotheses of `price_is_16pi` (`Result.lean`)
| Name | Content | Where it is justified |
|---|---|---|
| `H : Complete` | nonempty sets with an upper bound have a least one | this is what makes the ordered field the real numbers |
| `hpi` | π ≥ 3.14159265 | textbook |
| `hJ : IsInt K J` | an integral over the square: linear, monotone, right on u^i v^j, additive under halving | textbook (Riemann integral of functions continuous on the closed square) |
| `flux : LogFlux` | a positive polynomial f in x, y with top part k(x²+y²)^m, k > 0: the integral of Δ log f over the plane is 4πm | divergence theorem on a large disc (paper, end of Lemma 3.3) |
| `energy` | if the surfaces have no crease, their energy is 2 times the sum over the four rectangles of the integral of the density (the change of variables is part of this, and that the densities are continuous on the closed rectangles); at (1, s) it may be differentiated twice under the integral, two-sided also at s = 0 and 1, and the second derivative of the density is continuous on the closed rectangles too | paper, Lemma 4.3 |
| `plane` | if the halfway surface has no crease over the z-plane, its energy is the integral of H² dA over that plane. This is about that one surface, not a textbook fact | the plane is the sphere without one point |
| `turn`, `relabel` | the energy ignores a quarter turn of space and a relabelling of the sphere | the energy is defined by the shape alone |
| `reg` | the immersion statement makes the path a regular homotopy (`Regular`, and the energy `E` of a general surface, are not defined in Lean) | paper, Lemma 4.3 |
| `hughes` | every regular homotopy from a round sphere (of any size, turned or mirrored) to the same with every point at the opposite place has four sheets through a point at some time | paper, Section 5: Lemma 5.5, from the published theorem 5.1 |
| `liYau` | that costs at least 16π | Li and Yau 1982, Theorem 6 |

`r3 = sqrt 3` only gives √3 a name. No longer assumed, but proved: the other square roots, that the partial derivatives exist, the mean value theorem, the derivatives of the density in time, and W' = 0 at the halfway moment.
