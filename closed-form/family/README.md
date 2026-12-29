# The same number along Kusner's family (29 December 2026, by Claude)

Kusner 1989 (pp. 323-325): Weierstrass map with s = sqrt(2p-1), r = 2s/(p-1), D = z^2p + r z^p - 1. p=2 is our halfway sphere.

## General formulas (all p; hand algebra, metric checked numerically for p=2..5 in chk.py)
    g = z^(p-1) (z^p - s) / (s z^p + 1)          g' = s(p-1) z^(p-2) D / (s z^p + 1)^2
    metric |dX|^2 = M^2/|D|^4 |dz|^2,  M = |z|^(2p-2) |z^p - s|^2 + |s z^p + 1|^2
    C_p(c) = (1/pi) * integral over |z|<1 of (2 K^2 r^4 - 8 K r^2) dA = a0 + a2 c^2 + a4 c^4,  r = |X + c e3|
C_2(1/2) = 92.68593795...  c (the inversion centre) is a choice, so the number is not a property of the shape alone.

## p = 2 (A, B as in ../README.md)
    a0 = (117 + 184 A + 648 B - 36 sqrt3 pi)/30
    a2 = (13608 + 7296 A + 12672 B - 704 sqrt3 pi)/135
    a4 = (5184 + 4608 A + 32256 B - 1792 sqrt3 pi)/45
a0 + a2/4 + a4/16 gives back 363/10 + ... (separate code, a cross-check).

## p = 3
With Q = (r^4 - r^3 + 6r^2 - r + 1)^2 - 20 r^3 (1-r)^2 and I_k = integral 0..1 of r^k / sqrt(Q) dr, k=0..6:
    a4 = (2869715 + 534087 I0 + 2929167 I1 - 19900863 I2 + 13006890 I3 - 7284015 I4 + 1144575 I5 - 856485 I6)/2100
    a2 = (18727283 - 2795817 I0 + 37194015 I1 - 145624911 I2 + 87688458 I3 - 55435263 I4 + 6450639 I5 - 7039893 I6)/22050
    a0 = -(49800785 + 2132301 I0 + 61283301 I1 - 303261429 I2 + 192796110 I3 - 111086085 I4 + 16342005 I5 - 13318935 I6)/510300
The I_k are periods of a more complicated (higher genus) curve than p=2's elliptic one.

## Status
Coefficients FOUND by integer-relation search, not derived. p=2: hold to ~163 digits. p=3: ~190 digits, same result at two search precisions.
No visible rule in p. p=4 and up not attempted.

## Prior work
Hirsch and Mader-Baumdicker (arXiv 1905.04185, proof of Theorem 3.5) define this integral as c_X^2 (our pi*C) and say it is a positive
constant; in the parts read it is not evaluated. Short web searches found no value or formula. NOT searched: MathSciNet, zbMATH, paywalled
journals, theses, books.

## Run
python3 main3.py (writes v3b.txt, ~2 min); python3 go3.py 175. p=2: python3 fam.py 320 900 then main2.py (needs A,B code in ..).
