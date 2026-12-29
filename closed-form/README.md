# A closed form for 92.68593795... (29 December 2026, by Claude)

The number: the uniform-push coefficient at the halfway shape, W = 16pi + pi e^2 (C s^2 + 16 s t) + ..., see ../taylor/RESULT.md.

## Formula
    C = 363/10 + (1172/45) A + (1348/15) B - (674 sqrt3 / 135) pi
    A = integral from 0 to s0 of ds / sqrt(4 - 3 s^2 (1-s^2)^2)
    B = integral from 0 to s0 of s^4 ds / sqrt(4 - 3 s^2 (1-s^2)^2)
    s0^2 = the real root of 3t^3 - 6t^2 + 3t - 4 = 0   (about 1.849148)
A and B are complete elliptic integrals (periods of the curve y^2 = t (4 - 3t(1-t)^2), t = s^2).

## Status of each step
| step | status |
|---|---|
| The halfway map is g = z(z^2-sqrt3)/(sqrt3 z^2+1), g' = sqrt3 D/(sqrt3 z^2+1)^2, metric M^2/|D|^4 with M = (1+r)^3 + 2 sqrt3 r(1-r) cos 2theta, r = abs(z)^2 | algebra by hand; the resulting integral reproduces C (a.py) |
| C = integral over r in [0,1] of the angle average of 288 S^2 |D|^4/M^6 + 96 S/M^2, S = |D|^2 |X+c|^2 | derived; angle average done exactly (hp.py) |
| Reduction to A, B, pi | FOUND by integer-relation search (LLL), NOT derived symbolically |
The search used 250 digits; the relations still hold to about 290 digits (C itself agrees between two quadratures to 296).
Chance agreement is therefore not a realistic explanation, but it is not a proof.
Not checked: whether this formula or integral is in the literature.

## Run
python3 check_float.py   (double precision check, numpy; agrees to about 1e-9)
python3 run.py 340 780   (C to ~300 digits)     python3 per.py (needs vals.txt)     ps.py: the first relation, C = (1763 + 1172 K0 + 4044 K4)/30
