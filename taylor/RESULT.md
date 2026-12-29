# Taylor expansion of the bending energy at the 16π halfway shape

29 December 2026, by Claude (AI). No mathematician has checked this.

## Result

Push the halfway shape along its normal by e·(s + t·v0), where s is a uniform push and v0 is the special direction below.

    W = 16π + π e² (92.6859 s² + 16 s t) + (order e⁴)

- **First order: zero.** No e term. By the 4-fold symmetry there is no e³ term for these pushes either.
- **The 16 is exact.** It is 4π × (4 sheets × log strength 1), given the published second-variation formula. 92.6859 is a computed number. That it is positive is exact.
- **Downhill:** any mix with 92.6859 s² + 16 s t < 0. Neither push goes down alone at second order: the uniform push goes up and v0 is flat. For t = 1 the best mix is s = -0.0863, giving W = 16π - 0.6905π e².
- **Exactly one independent downhill direction.** To go down at second order, the pushes on the four sheets at the crossing point must have a nonzero sum. If the sum is zero, a space-bending (Möbius) move cancels them, and what is left costs half the integral of a square, so it cannot go down.

## The shape and the direction, exactly

With D = z⁴ + 2√3 z² - 1:

- Soap film: X = Re[ i(z³-z), z³+z, (i/2)(z⁴+1) ] / D. Halfway shape: Psi = (X+c)/|X+c|², c = (0, 0, 1/2).
- X meets the third axis only at the origin (short hand argument), so c is off the surface and Psi is well defined.
- Direction: u0 = Re(Y)·n + 2 n₃, with Y' = (64i/√3) z² F'/D, X = Re F and n the normal. Then v0 = u0/|X+c|².
- Y = Q/D² + the sum over the four ends of n(p)·log(z-p). Q is a short polynomial, printed in ends-output.txt.
- v0 has a mild r² log r kink at the crossing point. Rounding it off slightly keeps the downhill sign.

## What was checked, and how strongly

| Claim | Status |
|---|---|
| Surface is conformal (degree at most 12, zero at 31 exact points); Y' equals the derivative of the closed form (all coefficients) | proved exactly |
| At the four ends: X·n = 0, log strengths are all 1, residue = normal | proved exactly |
| Energy equation (first order zero), L u0 = 0, Möbius identity, uniform push identity | exact at 12 random exact points, and at 40 random points on each of 6 prime clocks. Strong evidence from the points alone. They also follow from standard facts about soap films |
| Second-variation formula with end terms | published (Hirsch and Mäder-Baumdicker, Thm 3.3/3.4); used, not re-proved |
| 92.6859 and 16 | separate numerical integration of the energy's own series gives 92.68593795, 16.00000000, and 0 for v0 alone. Finest grids agree to 8 decimals |
| Pushed shape really has less energy | direct energy at e = 0.0003 to 0.0015 matches the series |

## What the prime-clock filter did

- Clocks: 5, 7, 11, 13, 101, 10007, each extended so that √3 and i exist.
- A mismatch disproves an identity. A match is only evidence, unless there are enough exact values to cover the degree.
- **It caught a real mistake of mine.** I had the sign wrong in "mean curvature of the halfway shape = 2 X·n". It failed at 39 or 40 of 40 points on every clock.
- Six wrong formulas were all rejected. Small clocks let some points slip: on mod 5, two of them passed at 2 of 40 points. On 101 and 10007 none slipped.
- All derivatives are exact, so derivative identities were filtered too.

## Compared with the literature

Read through an automated reader, so fine details may be off.

- Hirsch and Mäder-Baumdicker, "On the index of Willmore spheres", arXiv 1905.04185: 16π Willmore spheres have exactly one downhill direction. We agree. Their paper also gives the recipe used here (uniform push plus a log-growing solution), and log strength 1 at each end.
- Hirsch, Kusner and Mäder-Baumdicker, arXiv 2110.14367: the count is (number of ends) - 3, so 1 for four ends. We agree.
- So the downhill direction is **not new**. I did not look for the closed form of u0 or the numbers 16 and 92.6859 elsewhere, so I make no claim that they are new.
- The earlier L = 20 computer run also found one downhill direction, equal on all four sheets with nonzero sum, as required.

## What this shows, and what stays open

- **Near the halfway shape:** you can leave it on both sides with energy strictly below 16π. The two sides are mirror-type copies of each other. This rests on the published formula plus the exact checks above.
- **How near:** very near. Along this straight push the e⁴ term is large (about +166658π e⁴ for the best mix), so the dip is under 0.000001π deep before it turns up. A path that curves can go further, and the earlier computer run did; that is numerical only.
- **Open:** the long stretch from just under 16π down to 12π or 8π. A Taylor expansion at one shape cannot reach it. So "16π is enough" is still unproved.

## Files

shape.py (exact shape, exact numbers and prime clocks), checks.py (filter), ends.py (exact proofs), energy_series.py (numerical check), compare.py (best mix and older run). Outputs: filter-output.txt, exact-output.txt, ends-output.txt, series-output.txt, compare-output.txt. Only numpy is needed, and only for the last two scripts.
