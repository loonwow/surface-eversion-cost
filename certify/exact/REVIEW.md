# Referee report on /tmp/x/A
Result: no error found that affects the claims. Every step of METHOD.md was re-derived by hand; two wording gaps, weak shipped tests.
"Right" = I derived it and the code does it. This is a reading by one reviewer, not a machine-checked proof.

## 1-2. Steps, proof and code
| step | verdict | remark |
|---|---|---|
| A1 | right | |
| A2 `norm` | right | floor of negatives via `>>`, loss <1 each; e <= 2^54+121 |
| A3 `mul` | right, wording gap | indices, dropped terms and 2^117/2^124 bounds right. "All other operations panic" is not literally true: overflow checks do not see bits lost by `<<` or `as` casts. I checked each: `t.c<<k` k<=64, `c<<22`, `d<<Q` (d<2^38), `r<<14`, `x<<k` guarded by 100 bits, `>>k as i64` after normalising, `isqrt` arguments. All safe |
| A4 `addsub`,`scale` | right | shift capped at 63 still loses <1 |
| A5 `shift_up`,`shift_dn` | right | floor+1 used as ceil |
| A6 `inverse` | right | 1/f-q = q t/(1-t) |
| A7 sqrt3 | right | checked before the cast; nothing tests the value afterwards (R5b) |
| B1 | right | all formulas and the |b|^8 weight match SPEC |
| B2 partition | right | rho range, Jacobian (3-t^2)/2, sectors, w-square re-derived; no overlap of positive area |
| B3 symmetry | right | parity asserted on the data; factor 2 once in each of DISC and NODES |
| B4 | right | Split adds nothing; REFUSED gives no numbers |
| B5 jets, division | right | derivatives in chart coordinates, so only the half widths enter |
| B6 | right | |
| B7 | right | needs p>0 on the cell: follows from p(0,0)>0 and no zero |
| B8 disc | right | Q_k, degrees 12/15, principal branch (Re(g p^2)>=1/64), 1/p bound, l^(-5/2) rounding, area 4hxhy/4 |
| B9 | right | |
| C1-C2 | right | Cauchy, reproduction, tail sum re-derived: q^61((Lam+63)/(1-q)+q/(1-q)^2) |
| C3 s=0 disc | right | coefficients of V in x are <= (B/r^2)q^k; needs the given W(0)=16pi, W'(0)=0 |
| C4-C5 | right | closed intervals, touching ends allowed; covers [0,1] |
| discs/nodes identity | right, small gap | c, r, s are read from the output line itself, r>h and |x_i|<=1 asserted, test surfaces refused. The line does not record which coefficient file was used; only run.sh's hash file ties them |

## 3. Mutations (26 one-line changes; script w/mut.py, log w/mut.log)
Shipped = tests/test_arith.py + tests/test_geometry.py without its section 5, with jobs 1 and 12 of main.txt recomputed by the mutant (the other lines are the original ones).
New = tests/test_extra.py (X), tests/test_perturbed.py (V).
| mutation | program output with it | shipped | new |
|---|---|---|---|
| R1 norm loss not counted | certified | caught | |
| R2 mul truncation dropped | certified | caught | X |
| R3 inverse error too small | certified | caught | |
| R4 half a chart dropped | refused | caught | X |
| R5a sqrt3 + 2^-20 | certified | caught | |
| R5b sqrt3 + 2^-40 | certified | MISSED | V |
| R6 wrong factor in integrand | refused | caught | V |
| R7 (1-t)^(-5/2) ignored | certified | MISSED | V |
| R8 model error of F0 not integrated | certified | MISSED | V |
| R9 G keeps only k=1 | certified | MISSED | X |
| R10 disc radius halved | certified | MISSED | X |
| R11 disc area /4 | certified | MISSED | X |
| R12 1/p omitted | certified | MISSED | X |
| R13 recentring 3c->2c | certified | MISSED | X |
| R14 disc not doubled | certified | MISSED | X |
| R15 floor for ceil of hi | certified | MISSED | MISSED (hidden by the +1 in `ex`; size about 2^-60 k per cell) |
| R16 immersion test skipped | certified | MISSED | X |
| P1 T_J omitted | certified | caught | X |
| P2 r for h/r | certified | caught | X |
| P3 node errors omitted | certified | MISSED | X |
| P4 B/r^2 -> B | certified | MISSED | X |
| P5 tail k>60 omitted | certified | MISSED | X |
| P6 subinterval remainder omitted | certified | MISSED | X |
| P7 wrong operator at s=0 | certified | MISSED | X |
| P8 gap test removed | certified | caught | |
| P9 refused jobs skipped silently | certified | MISSED | MISSED, harmless: the coverage test still refuses |
"Certified" shows the claims have slack; the printed verdict does not reveal such bugs.
R15 would need a check of the rounding itself (unit test of the last lines of `node`).

## 4. Independent numbers (w/spot.py, long double, theta-phi parametrisation, own jets; not rigorous)
W(0)/pi-16 about 1e-18. W at s=0.00197, 0.17072, 0.29528, 0.65079, 1: all inside, at the middle of the enclosure (width about 5e-7 to 1e-6).
W' (or W'/s) on 6 intervals, 8-9 points each: largest true value vs bound -9.363/-6.570, -0.197/-0.177, -1.112/-0.993, -2.770/-1.953, -3.006/-1.919, -4.761/-4.634: all below.
Complex s on the rim of all 27 discs (2 to 7 angles): integral of |F| 25 to 50.5, B 212 to 709: all below.

## 5. Rebuild
Fresh full run from source, 1 thread: all 28 lines identical except timings; binary identical to the shipped one.
opt-level 1 (no target-cpu, debug assertions): jobs 1, 6, 28 identical. opt-level 0 finished job 28 only; its two numbers equal the shipped ones.

## Findings by severity
- Fatal: none. Serious: none.
- Medium (tests, not proof): shipped tests miss 17 of 26 mutations, among them every one in the disc bound (R9-R14, R16). The "crease" test does not exercise the immersion test: it is refused by the d0 check at the centre. 15 of the 17 are caught by the two new tests.
- Low: A3 wording; main.txt has no coefficient hash; run.sh reuses main.txt when only build.sh or the degrees on its command line change.

## Not checked
Given facts W(P_0)=16pi, W'(0)=0 as a proof (only numerically W(0)); compiler, CPU, CPython; other hardware or compiler; jobs other than 1, 6, 28 at lower optimisation; section 5 of the geometry test on mutants; plan.py (untrusted by design).
