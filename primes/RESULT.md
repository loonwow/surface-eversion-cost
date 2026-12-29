# Finding where the sheets meet using primes (29 December 2026, by Claude; not reviewed by a person)

The owner's idea: the surface sits at an unknown place; use arithmetic mod primes to find the pattern, and so the point where the sheets meet.

## Method
Primes p = 11 mod 12. Parameter z = a+bi runs over all p^2 values, each is mapped to a point of F_p^3, and we look for points hit
4 or more times. Halfway shape Psi (exact formula, contains sqrt3; both choices of sqrt3 mod p exist) plus a hidden fraction shift h.
Answers from several primes are glued (Chinese remainder theorem) and turned back into fractions; we stop when two primes running agree.

## 1. Hidden centre: recovered
| size of the hidden fractions | primes used (incl. one confirming) |
|---|---|
| up to 10 | 3 (small primes) or 2 (primes near 500) |
| up to 1,000 | 4 |
| up to 1,000,000 | 6, plus one bad prime skipped (647 divides a hidden denominator) |
| up to 10^12 | 10 |
Catch: from p = 47 on, most primes also show EXTRA four-hit points (about p/10 of them). They lie on the two symmetry planes through
one axis, so the centre is the point on both commonest planes. That rule was chosen after seeing the extras.
Nothing new about the surface: the four preimages are the roots of z^4 + 2 sqrt3 z^2 - 1 = 0, where Psi = 0, so solving
directly gives h in one step. We recovered what we put in.

## 2. Why the extras (conic.py; numerical check)
On each symmetry plane the real axis z = t maps onto a conic (fit of degree 2 is exact to 1e-16). Each point of it has 4 preimages t:
2 real, 2 a non-real conjugate pair. On the real surface that is an ordinary 2-sheet crossing curve. Mod p there is no "real"
versus "non-real", so some of these look like 4-sheet points. Not checked: whether this conic is in the literature; assume it is known.

## 3. The cubic flip path (coefficients are exact binary fractions)
24 primes from 11 to 1571, both sqrt3 choices, s = 0, 1/8, 1/4, 1/2, 3/4, 1.
- s = 0: a four-sheet point at all 24 primes (the control).
- s > 0: none at any prime. A random map of the same size also gives none (chance rate about 0.01 over all the primes).
**This does not prove there is none.** Only parameters in F_{p^2} are searched. A point with irrational coordinates shows up only at
primes where its equations split, maybe rarely or at none of these. Skipped: z = infinity and places where the formula divides by
zero mod p. And mod p cannot tell a real point from a non-real one. A proof needs elimination (an exact certificate) or
interval bounds. s values between the samples were not looked at.

## 4. Lattices and donuts (judgment, not computed)
A donut's parameter is a flat torus C/lattice, and mod p that becomes an elliptic curve, so the same search makes sense when the
lattice is a special one (square, hexagonal) with a whole-number equation. The project's donut flip path is numerical grid data with no
exact formula, so primes cannot be used on it.

## Run
python3 primes.py centre | path | control ; python3 conic.py   (numpy; about 3 minutes in all). Outputs: *-output.txt
