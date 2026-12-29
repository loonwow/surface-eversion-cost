# Second, independent check (C)

`bash build.sh && bash run.sh` (AVX-512 gcc machine, 3 processes, about 3 min); `bash validate.sh`; `python3 -I compare.py`. All output is in `second.log`. `nodes.txt` is `nodes.npz` times MASK, in hex floats. ball.py, certify.py, jets.py and run_all.py were not read.

Method (`w2.c`): the sphere is the cylinder w = exp(rho + i theta), |rho| <= 6.283, theta in [0, 3.14160...], doubled by the exact half-turn symmetry, plus one flat square cell at each pole. All overlaps only add to an upper bound.
Psi = Y/C, Y = Re(N conj D) + |D|^2 e3/2, C = |N|^2/2 - Re(D* conj D)/8 + Re(N3 conj D) + |D|^2/4, D* = w^4 - 2 sqrt3 w^2 - 1; this uses sum N_i^2 = -D D*/4 (checked exactly in `exact.py`).
On each adaptive cell, and for a whole parameter interval t = t0 + T s, every quantity is a Taylor polynomial (surface degree 12, s-degree 7) plus a sup-norm remainder. H^2 dA is integrated exactly from the polynomial. No quadrature nodes.
Immersion: p ~ g^(-1/2), and |1 - g p^2| < 0.9 on the cell proves g = EG - F^2 > 0; C > 0 is proved similarly.
Rounding: the whole program runs in FE_UPWARD; coefficient rounding is charged to the remainder by an a-priori bound (512 ulp of the l1 norm).
Start of leg 0: the remainder is analytic and bounded for complex |s| <= 1, so Cauchy bounds each of its Taylor coefficients. With W(0) = 16 pi and W'(0) = 0 this gives (W - 16 pi)/t^2 < 0.

Results (W/pi): leg 0, 0 < t <= 0.1875: W <= 16 pi - 0.7277 t^2; leg 0, [0.125,1]: 15.996226; leg 1: 15.825215; leg 2: 13.251720; leg 3: 8.470891; node 4: 7.496316. All pieces immersed (including t = 0), no gaps.

Assumed, not computed: W(0) = 16 pi exactly and W'(0) = 0, from the classical theory (inverted minimal surface with 4 embedded planar ends). `exact.py` checks the minimal-surface identity exactly; the program encloses W(0)/pi in [15.99986, 16.00026] and W'(0) near 0.
Trust: gcc honouring -frounding-math, the CPU, and this code, which nobody else has reviewed.
