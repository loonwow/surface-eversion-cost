# What Lean proves here, and what is trusted

31 December 2026, by Claude (AI). Not reviewed by any mathematician. Names refer to the files in `src/`.

| Step | Lean's kernel | Taken from outside Lean |
|---|---|---|
| No crease along the formula | yes, on the four rectangles of `Spec.lean` (`path_energy`) | that the partial derivatives exist (`PartialsOf`) |
| The four rectangles are half of the sphere, and the other half is its half turn | yes (`chart_cover`, `chart_unique`, `path_half`) | that this makes the whole surface an immersion |
| The energy is below 16π after the halfway moment | yes, the whole computation included (`path_energy`) | calculus (`IsInt`, `Energy`, `Analysis`, `NegDeriv`, `rt`, π ≥ 3.14159265) |
| What is added up is H² dA | yes (`integrand_is_H2dA`) | - |
| Mirror half, both ends, four sheets meeting halfway | yes (`path_mirror`, `path_ends`, `flip_four_sheets`) | that the energy ignores a turn and a relabelling (`turn`, `relabel`) |
| The halfway surface costs 16π | the algebra: C > 0, no crease on the z-plane, H² dA = Δ log C dx dy, C has degree 8 with top part (3/16)²\|z\|⁸ (`Halfway.lean`) | the integral of Δ log C over the plane (`flux`), and that the plane carries the whole energy (`plane`) |
| Four sheets through a point cost 16π | no | Li and Yau 1982 (`liYau`) |
| Every eversion has such a moment | no | Max and Banchoff, Hughes, Nowik, and a limit argument (`hughes`) |

**Axioms.** `propext`, `Classical.choice`, `Quot.sound`, Lean's three standard ones. `check.sh` prints them. No `sorry`, no compiled code.
**Software trusted.** Lean's kernel, and the GMP library to which it hands multiplications of large whole numbers. The finished proof was also given to nanoda, a checker written separately from Lean's kernel. It accepted it, with the same three axioms (18 minutes on four cores).

## The hypotheses of `price_is_16pi_from_flux`
This is the final theorem (`Halfway.lean`). `price_is_16pi` (`Result.lean`) is the same with one hypothesis `half`, the value 16π itself, in place of `q`, `plane` and `flux`.
| Name | Content | Where it is justified |
|---|---|---|
| `r3`, `t`, `u`, `rt`, `hpi` | √3, √(2-√3), √(2+√3) and t^(-5/2) exist; π ≥ 3.14159265 | textbook |
| `hJ : IsInt K J` | an integral over the square: linear, monotone, right on u^i v^j, additive under halving | textbook (Riemann integral of continuous functions) |
| `d`, `e : PartialsOf` | the partial derivatives exist on the closed rectangles | quotients of polynomials with nonzero denominator |
| `mvt : NegDeriv` | negative derivative on [a,b] gives f(b) < f(a) | mean value theorem; true for the reals, false in some other ordered fields |
| `energy` | the energy is the integral of the integrand; at (1, s), 0 ≤ s ≤ 1, its first two derivatives in time exist, the second is the integral of the second derivative, and the first is 0 at s = 0 | differentiation under the integral; the energy is the same at -s and s |
| `turn`, `relabel` | the energy ignores a quarter turn of space and a relabelling of the sphere | the energy is defined by the shape alone |
| `q : PlanePartials` | the partial derivatives of the halfway surface exist in the z-plane | quotients of polynomials with positive denominator |
| `plane` | if the halfway surface has no crease over the z-plane, its energy is the integral of H² dA over that plane | the plane is the sphere without one point |
| `flux : LogFlux` | a positive polynomial f in x, y with top part k(x²+y²)^m, k > 0: the integral of Δ log f over the plane is 4πm | divergence theorem on a large disc (paper, end of Lemma 3.3) |
| `reg` | the immersion statement makes the path a regular homotopy (`Regular`, and the energy `E` of a general surface, are not defined in Lean) | paper, Lemma 4.3 |
| `hughes` | every eversion has four sheets through a point at some time | paper, Section 5: the published theorem and Lemma 5.6 |
| `liYau` | that costs at least 16π | Li and Yau 1982, Theorem 6 |
