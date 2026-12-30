# Why the two lines "CERTIFIED" imply (I) and (M) of SPEC.md

Written for the one formula F_s (29 Dec 2026). It replaces ../exact/METHOD.md, which is about the earlier cubic path.

Files: `src/tm.rs` (Taylor models), `src/main.rs` (geometry), `onepath.py` with the tools in `assemble.py` (last step, `int`/`Fraction`).
`plan.py`, `mkjobs.py` (floats) only propose `jobs.txt`, `plan.txt`; nothing they say is believed. In detail: the program `cert` prints the disc (c, r) and the times s
it really used next to each result, and the last step takes them from there. `plan.txt` only says which stretch to claim from which disc; the claim is then computed, and
the stretches must cover [0,1]. A wrong job or plan can lead to a refusal, not to a false "CERTIFIED". `coeffs.txt` is data that defines the surface: a change there changes the
statement. `audit/audit_independent.py` compares it with the two other copies.
Write F(s;.) = H^2 dA for the integrand and W(s)=W(F_s). The idea: do not carry s in the Taylor models.
Enclose W at finitely many rational s, bound |W| on complex discs in s (this also gives the immersion property), and
turn values + bound into a bound of W' by interpolation with an explicit error.
Units: energies and slopes printed by the program are plain numbers unless the line says "/pi". The figures and tables of the paper are in units of pi: -20.05 is -6.38 pi.

## A. Arithmetic (`tm.rs`)
A1. A model T is an integer polynomial c, scale s, error e: |f - 2^-s sum c_ij u^i v^j| <= e 2^-s on [-1,1]^2.
Invariant (I0): |c|<=2^55, 0<=e<=2^55, at most 120 coefficients (total degree <=14).
A2. `norm` shifts an i128 result right by k so that everything is <=2^54. Each floor loses <1 unit; as |u|,|v|<=1 the
sum of the losses is <= number of coefficients, and floor(e) loses <1. So e' = floor(e/2^k)+1+nc is valid, and (I0) holds.
A3. `mul`: kept coefficients are sums of <=120 products <=2^110 (<2^117). With Na, Nb the coefficient sums (<2^62),
|fg-AB| <= Na eb+Nb ea+ea eb, and the terms above the degree cap are at most the sum over p+q>n of (row sum p)(row sum q)
<= Na Nb<2^124. All fits in i128. No arithmetic wraps: this loop uses checked operations, and +,-,* elsewhere have overflow checks on (panic, never wrap; the conversions of results to 64 bits in `norm` and `widen` are checked too; bits lost by << or by the other `as` casts are not seen by these checks, and each such place was checked by hand, see ../exact/REVIEW.md;
a panic loses the job and the assembler then refuses).
A4. `addsub`: alignment by an exact left shift <=64 (<2^120), or by floors, each counted with 1. A right shift by more than 63 is done as a shift by 63. That is safe: every number shifted is at most 2^55 in size, so the true value is below 1 in size, the floor gives 0 or -1, and the 1 counted for it covers the difference. `scale`: exact factor k 2^-j, |k|<=2^40.
A5. sup|f| <= (sum|c|+e)2^-s. `shift_up`, `shift_dn` round outward, or return None (= no proof on this cell).
A6. `inverse`: q is any polynomial. If d>=sup|1-fq| and d<1/4, then f has no zero and |1/f-q| = |q||t/(1-t)| <= |q| d/(1-d), t=1-fq. This is added to e.
A7. sqrt3: r=floor(2^50 sqrt3), checked by r^2<=3*2^100<(r+1)^2 in `isqrt`; the model has error 1 unit.

## B. Geometry (`main.rs`)
B1. *Homogeneous form.* z=a/b. Multiplying N, D, D* by b^4 gives the forms i(a^3b-ab^3), a^3b+ab^3, (i/2)(a^4+b^4), a^4+-2sqrt3 a^2b^2-b^4.
A and C are both multiplied by |b|^8, so Psi=A/C is computed from (a,b), z=infinity (b=0) included.
p=(2Re a conj b, 2Im a conj b, |b|^2-|a|^2)/(|a|^2+|b|^2).
B2. *Exact partition of half the sphere.* The four closed pieces are
Z: z=x+iy, 0<=x<=1/2, |y|<=1/2;  Wc: the same half square for w=1/z;
S0, S1: z=i^k q/(1-it), q=2m+(1-m)(1+t^2)/2, 0<=m<=1, |t|<=1, k=0,1.
Since 1/(1-it)=(1+it)/(1+t^2), z=i^k rho(1+it), rho=q/(1+t^2). For fixed t, rho increases strictly from 1/2 (m=0) to 2/(1+t^2) (m=1),
dq/dm=(3-t^2)/2>0, so (m,t)->z is a diffeomorphism onto its image. Every z!=0 lies in exactly one (up to rays) of the four sectors
{i^k rho(1+it): rho>0,|t|<=1}, k=0..3. In sector 0, |z|_inf=rho, so rho<=1/2 is the part of the square |z|_inf<=1/2; and 1/z=(1-it)/(rho(1+t^2)),
|1/z|_inf=1/(rho(1+t^2)), so rho>=2/(1+t^2) is the part of |w|_inf<=1/2. Same for the other k. Hence the sphere is
{|z|_inf<=1/2} u {|w|_inf<=1/2} u S0..S3, overlapping only in curves. z->-z swaps S0,S2 and S1,S3, and the two halves x>=0, x<=0
of each square (w->-w). So the four pieces and their images under z->-z tile the sphere.
B3. *Symmetry used:* only z->-z. D, D*, N3 are even and N1, N2 odd in z, so A1,A2 are odd, A3, C even: Psi(-z)=diag(-1,-1,1)Psi(z).
For C1..C3 and the final sphere Q=6(Y,X,-Z) the same parity (in i+j) is asserted on the integer data at start. So the integrand F(-z)=F(z), and W is twice the integral over the half. The symmetry
with i/conj z is used only in C3.
B4. *Cells.* Each piece is an axis box; cells arise by exact halving (centre x/2^k, half width 2^-k), so leaves tile the boxes. The program returns
a value only if every leaf was accepted; otherwise "REFUSED".
B5. *Derivatives.* a, b are polynomials in the chart coordinates with exact jets (value, 2 first, 3 second derivatives). `J::mul` is Leibniz, `jdiv` solves
(PC)=A, (PC)_x=A_x, ... for P. Every entry is a model of the true derivative (models are never differentiated).
Division uses A6 on C and |a|^2+|b|^2: hence C!=0 and Psi is smooth on every cell, also at infinity.
B5a. *The formula in powers of s.* F_s=(1-s^2)(Psi+(3s/2)C1+(3s/2)^2C2+(3s/2)^3C3)+s^5Q = sum_{k<=5} s^k T_k with
T0=Psi, T1=(3/2)C1, T2=(9/4)C2-Psi, T3=(27/8)C3-(3/2)C1, T4=-(9/4)C2, T5=Q-(27/8)C3. The end of `base` builds exactly these.
B6. *Integrand.* n=Px x Py, g=|n|^2, M=E(Pyy.n)-2F(Pxy.n)+G(Pxx.n), F=M^2/(4 g^(5/2)) dxdy (from H=M/(2 g^(3/2)), dA=g^(1/2) dxdy; independent of the
parametrisation and orientation; H is the average of the principal curvatures, so a round sphere gives 4pi).
B7. *Value at a real node s* (`node`). p is any error-free polynomial with p(0,0)>0; t=1-g p^2, |t|<=d<1/4 is verified. So g>0 and p has no zero, p>0, and
g^(-5/2)=p^5(1-t)^(-5/2). F0=(M p^2)^2 p>=0 is a model; F=F0(1-t)^(-5/2)/4. With k=(1-d)^-3-1: (1-d)^(-5/2)-1<=k and 1-(1+d)^(-5/2)<=5d/2<=k.
So the integral of F is that of F0/4 up to a relative error k. The polynomial is integrated exactly (4/((i+1)(j+1)) for i,j even, else 0) with floor/ceil, +-4e, times
the half widths. Sums over cells, times 2, are the printed lo,hi (units 2^-60).
B8. *Disc bound* (`disc`). For complex s=c+x, |x|<=r: F_{c+x}=sum x^k Q_k (k<=5) exactly (re-centring by repeated synthetic division), so n, g, M are polynomials in x with coefficient functions g_k (k<=20), M_k (k<=25) of (u,v),
enclosed by models. With p~g_0^(-1/2), d0>=sup|1-g_0p^2|, G=d0+sum_{k>=1} sup|g_k p^2| r^k: |g p^2-1|<=G, and G<=63/64 is required.
So g!=0 on the closed disc, Re(g p^2)>0, and g^(-5/2):=p^5(g p^2)^(-5/2) (principal branch) is analytic in x and equals the positive root for real x. Moreover
4|F| <= (sum sup|M_k p^3| r^k)^2 * (1/p) * (1-G)^(-5/2), 1/p = p g_0/(g_0p^2) <= sup|p g_0|/(1-d0). 
Here F on the disc is the analytic function M^2 p^5 (gp^2)^(-5/2)/4 itself, for complex s, and the program bounds its absolute value at every point of the cell and of the disc.
The area of a cell is 4 hx hy with hx=2^-kx, hy=2^-ky, so |integral of F over the cell| <= sup(4|F|) hx hy; that is the factor 2^-(kx+ky) in the code. The sum over the
cells covers half the sphere, so |W(s)| <= 2*sum =: B for every complex s in the disc. This is the hypothesis Cauchy's estimate needs in C1; no real-line bound is used in its place.
All factors in these products are bounds of absolute values. The code stops if one were negative (`assert`), and refuses if a product could overflow.
B9. Consequences for each accepted disc: (a) for real s in [c-r,c+r], g>0 everywhere, i.e. F_s is an immersion (B2: charts are diffeomorphisms; z->-z covers the rest);
(b) W extends analytically to |s-c|<r, with |W|<=B (finite sum of integrals over compact cells of functions continuous in all variables and analytic in s).

## C. From values to slopes (`assemble.py`, exact rationals)
C1. Disc (c,r,B), 0<h<r, q=h/r, x=(s-c)/h, f(x)=W(c+hx)=sum a_k x^k, |a_k|<=B q^k (Cauchy). Nodes x_i in [-1,1], n of them, values W(s_i) in [lo_i,hi_i]
(mid m_i, radius e_i). I = polynomial interpolation at the x_i, l_i the Lagrange basis (exact rational coefficients). Polynomials of degree<n are reproduced, so on [-1,1]
f' = sum_i f(x_i) l_i' + sum_{k>=n} a_k (x^k - I x^k)'.
C2. [-1,1] is cut in 32 intervals J. On J a polynomial is re-expanded about the midpoint x0: value plus sum|coef| d^j. So on J
f' <= sup_J sum m_i l_i' + sum e_i sup_J|l_i'| + B T_J,  T_J = sum_{n<=k<=60} q^k sup_J|(x^k-I x^k)'| + sum_{k>60} q^k(k+2+Lam_J), Lam_J=sum_i sup_J|l_i'|,
because |x_i|<=1. The last sum is q^61((Lam+63)/(1-q)+q/(1-q)^2). Rounding (`up`) is upward. W'=f'/h. Interpolation of f (convergence): the k-sum converges absolutely as q<1.
C3. Disc at c=0. By F_{-s}(i/conj z)=R F_s(z), exact, W is even: W(hx)=sum_k a_{2k}x^{2k}=:g(y), y=x^2, coefficients |b_k|<=B Q^k, Q=q^2. The nodes come in pairs +-s_i; both
enclosures hold for the same number, so they are intersected, which leaves 8 nodes y_i in (0,1]. dW/ds=(2s/h^2)g'(y). C2 with g, Q, and J in [0,1] bounds 2g'(y)/h^2, which is W'(s)/s,
on (0,h]. Neither W(0)=16pi nor W'(0)=0 is put in. (Until 29 Dec 2026 this step divided W-16pi by s^2 and so used the value 16pi.)
As a cross-check the same interpolation at y=0 gives an enclosure of W(0), with error sum e_i|l_i(0)| + B La Q^n/(1-Q), La=sum|l_i(0)|, because y^k is 0 at y=0 and |I y^k|<=La for k>=n.
It has to contain 16pi. A second one comes from direct integration at s=0 and s=1, printed at the end.
C3a. Disc at c=1. F_1 is an exactly round sphere, so W(1)=4pi, the least value of W, and W'(1)=0. With t=1-s, W=4pi+t^2V, V analytic, V=sum c_k x^k in x=t/h with |c_k|<=(B/r^2)q^k.
Nodes give V(s_i) in [(lo-4pi_hi)/t_i^2,(hi-4pi_lo)/t_i^2]. dW/ds=-dW/dt=-(2tV+t^2 dV/dt)=-t(2V+x dV/dx). The program bounds -(2V+x dV/dx) from above on J in [0,1], with the
operator L p=2p+x p' (|L x^k|<=k+2). If the bound is negative, W'<0 on [1-h,1).
C4. pi: Machin's formula; partial sums of the alternating atan series enclose.
C5. (M) is printed only if each planned stretch has bound <0 and the stretches, cut to [0,1] and sorted, cover [0,1] without a gap; the first gives W'<0 on (0,h], the last on [1-h,1).
(I) only if the discs' real intervals [c-r,c+r] cover [0,1]. QED

## Trusted base
SPEC.md and coeffs.txt; the evenness of W, and that F_1 is a round sphere with least energy 4pi (used only in C3, C3a); this proof; rustc/LLVM and CPython's integers; the CPU;
that `out/main.txt` was written by `cert` (`run.sh` deletes it and makes it anew). That W(0)=16pi is needed for the claim W<=16pi, not for (I) or (M): paper, Lemma 3.3.
No float is used in `src/`, `assemble.py`, `onepath.py`. Not trusted: `plan.py`, `mkjobs.py`, the polynomial guesses, the splitting rule, degrees and tolerances.
