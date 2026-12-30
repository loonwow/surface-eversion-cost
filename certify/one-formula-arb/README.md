# Third check: the whole flip in Arb ball arithmetic
Written 30 Dec 2026 by Claude (AI), after an outside audit asked for a check built on a standard library. Not reviewed by a person.
It proves, for the surfaces F_s of `../one-formula/SPEC.md`: **F_s is an immersion for 0<=s<=1, and dW/ds<0 for 0<s<1.**

All error bounds come from [Arb](https://arblib.org) (F. Johansson), through python-flint 0.9.0 (FLINT 3.6.0). No code is shared with the Rust or the Lean program.
Shared with them: the 42 lines of coefficients, the definition of the flip, and the author.

| | Rust program | Lean program | this one |
|---|---|---|---|
| arithmetic | own whole-number code | own, proved in Lean | Arb balls |
| coordinates on the sphere | stereographic, four pieces | the same four pieces | faces of a cube |
| integral | term by term, polynomial models | term by term, polynomial models | Gauss quadrature with an error bound |
| time s | interpolation at 16 times per disc | polynomial models in s | power series in s, all derivatives at once |

Run: `pip install python-flint==0.9.0`, then `./run.sh`. `plan.py` (needs NumPy) only chose the stretches in `plan.txt` and need not be trusted or rerun.

## Why "CERTIFIED" implies the claim
**1. Coordinates.** Every point of the sphere is q/|q| with q on the surface of a cube. F_s(-x,-y,zeta)=diag(-1,-1,1)F_s(x,y,zeta), so it is enough to use the faces x=1 and y=1 and the
halves a>=0 of zeta=1 and zeta=-1. Together with their images they cover the sphere and overlap only in curves, and q -> q/|q| is a smooth coordinate on each face, also a little beyond its edges.
So injectivity of the derivative there means immersion, and W is twice the integral over these pieces.

**2. Formula.** With z=a1/b1, |a1|^2=(r-zeta)/2, |b1|^2=(r+zeta)/2, a1*conj(b1)=(x+iy)/2 and r=|q|, the terms z^j conj(z)^k |b1|^8 of numerator and denominator of the halfway surface are polynomials in x, y, zeta, r.
So nothing special happens at z=infinity. With n=F_a x F_b, g=|n|^2 and m=|F_a|^2 F_bb.n-2(F_a.F_b)F_ab.n+|F_b|^2 F_aa.n one has H=m/(2g^(3/2)), so H^2 dA=m^2/(4g^(5/2)) da db.
g and m are polynomials in s. This is `surface.py`.

**3. Bounds on complex neighbourhoods** (`model.py`). A TM is a polynomial in (x,y) and a number e with |f-polynomial|<=e for all complex |x|,|y|<=1. The sup of a polynomial there is at most the sum of its |coefficients|.
Sums, products (dropped terms go into e) and the series of 1/(1+u) and sqrt(1+u) with sup|u|<1 (tail at most sup|u|^6/(1-sup|u|)) follow.

**4. One cell and one stretch** (`sup` in `check.py`). A cell has centre (a0,b0) and half widths (ha,hb). a=a0+KAPPA ha x, b=b0+KAPPA hb y. A stretch has centre c and radius r. After re-centring, g(c+t)=sum G_k t^k. If
Re G_0 - sum_{k>=1} sup|G_k| r^k = lo > 0, then Re g>=lo for all these a, b and all complex |t|<=r. So f=m^2/(4g^(5/2)) is analytic there, with |f|<=S=(sum sup|m_k| r^k)^2/(4 lo^(5/2)).
In particular g>0 for real points: F_s is an immersion on the cell for |s-c|<=r. A cell that fails is halved. If that does not end, the program stops with REFUSED.

**5. Quadrature.** Let f_k be the coefficient of t^k in f. By Cauchy |f_k|<=S/r^k on the complex neighbourhood, which contains the product of two Bernstein ellipses with parameter RHO, as KAPPA=(RHO+1/RHO)/2.
A function analytic in such an ellipse with bound B differs from its Chebyshev sum of degree 2n-1 by at most 2B RHO^(1-2n)/(RHO-1). The n-point Gauss rule is exact on that sum and has positive weights, so
for mean values its error is at most twice that. In two variables the errors add. So each mean value over a cell has error at most QERR*S/r^k, with QERR=8 RHO^(1-2n)/(RHO-1).
The Gauss points and weights are Arb balls that contain the exact ones.

**6. Sum over cells.** W(c+t)=sum a_k t^k for |t|<r. The program gets a_k for k<N as balls, and M=sum over cells of 2*area*S. Then |a_k|<=M/r^k for all k, and the quadrature error of a_k is at most QERR*M/r^k.

Settings: N=24, n=10, RHO=5/2 on the inner stretches; N=36, n=16, RHO=2 on the first and the last, where the second derivative is needed. (With the first settings everywhere, 48 stretches passed and these two were refused, because the error of W'' was too large there.)

**7. Verdict.** On each stretch |s-c|<=h<r the derivative is bounded on 64 pieces by the first N terms plus a geometric tail. The stretches overlap and cover [0,1].
`plan.txt` holds c, h, r of each stretch in millionths.
- Around s=0 it shows W''<0. As W is even in s, W'(0)=0, so W'<0 there for s>0.
- Around s=1 it shows W''>0. F_1 is a round sphere, where W is least, so W'(1)=0 and W'<0 there for s<1.
- Elsewhere it shows W'<0.

The values W(0)=16 pi and W(1)=4 pi are printed as a cross-check and not used.

**What has to be trusted:** Arb and python-flint, Python, the processor, and that this page and the files say the same.

## What was run
30 Dec 2026, 4 cores: `mid` 60 minutes, `ends` 22 minutes; all 50 stretches certified (`out/result.txt`). `mid` was run with a slightly earlier copy of `check.py`, before the two settings were separated; on four pieces tried, the final file gives the same numbers.
Tests (`tests.py`, `crease.py`, `compare.py`; output in `out/tests.txt`): 36,000 comparisons of the model arithmetic and 1,152 of the bound on complex neighbourhoods, none outside; 400 functions with a pole
next to the ellipse, all within the quadrature bound; twelve spoiled inputs of the verdict, all refused; a planted crease, refused at its place and time and accepted elsewhere;
504 enclosures of W from the Rust program, all overlapping, midpoints within 1e-11. The series also gives W''(0) = -6.70082 pi. The tests are ordinary spot checks, not part of the proof.
