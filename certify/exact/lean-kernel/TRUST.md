# What Lean proves here, and what is trusted

31 December 2026, by Claude (AI). Not reviewed by any mathematician. Names refer to the files in `src/`.

| Step | Lean's kernel | Taken from outside Lean |
|---|---|---|
| No crease along the formula | yes, on the four rectangles of `Spec.lean` (`path_energy`) | that the partial derivatives exist (`PartialsOf`) |
| The four rectangles are half of the sphere, and the other half is its half turn | yes (`chart_cover`, `chart_unique`, `path_half`) | that this makes the whole surface an immersion |
| The energy is below 16π after the halfway moment | yes, the whole computation included (`path_energy`) | calculus (`IsInt`, `Energy`, `Analysis`, `NegDeriv`, `rt`, π ≥ 3.14159265) |
| What is added up is H² dA | yes (`integrand_is_H2dA`) | - |
| Mirror half, both ends, four sheets meeting halfway | yes (`path_mirror`, `path_ends`, `flip_four_sheets`) | that the energy ignores a turn and a relabelling (`turn`, `relabel`) |
| The halfway surface costs 16π | no | pen and paper, Lemma 3.3 (`half`) |
| Four sheets through a point cost 16π | no | Li and Yau 1982 (`liYau`) |
| Every eversion has such a moment | no | Max and Banchoff, Hughes, Nowik, and a limit argument (`hughes`) |

**Axioms.** `propext`, `Classical.choice`, `Quot.sound`, Lean's three standard ones. `check.sh` prints them. No `sorry`, no compiled code.
**Software trusted.** Lean's kernel, and the GMP library to which it hands multiplications of large whole numbers. The finished proof was also given to nanoda, a checker written separately from Lean's kernel. It accepted it, with the same three axioms (17 minutes on four cores).

## The hypotheses of `price_is_16pi`
| Name | Content | Where it is justified |
|---|---|---|
| `r3`, `t`, `u`, `rt`, `hpi` | √3, √(2-√3), √(2+√3) and t^(-5/2) exist; π ≥ 3.14159265 | textbook |
| `hJ : IsInt K J` | an integral over the square: linear, monotone, right on u^i v^j, additive under halving | textbook (Riemann integral of continuous functions) |
| `d`, `e : PartialsOf` | the partial derivatives exist on the closed rectangles | quotients of polynomials with nonzero denominator |
| `mvt : NegDeriv` | negative derivative on [a,b] gives f(b) < f(a) | mean value theorem; true for the reals, false in some other ordered fields |
| `energy` | the energy is the integral of the integrand; at (1, s), 0 ≤ s ≤ 1, its first two derivatives in time exist, the second is the integral of the second derivative, and the first is 0 at s = 0 | differentiation under the integral; the energy is the same at -s and s |
| `turn`, `relabel` | the energy ignores a quarter turn of space and a relabelling of the sphere | the energy is defined by the shape alone |
| `half` | the halfway surface costs 16π | paper, Lemma 3.3, by hand |
| `reg` | the immersion statement makes the path a regular homotopy (`Regular`, and the energy `E` of a general surface, are not defined in Lean) | paper, Lemma 4.3 |
| `hughes` | every eversion has four sheets through a point at some time | paper, Section 5: the published theorem and Lemma 5.6 |
| `liYau` | that costs at least 16π | Li and Yau 1982, Theorem 6 |
