# What must be certified (pure statement, no method)
All data are exact. z=x+iy is the stereographic coordinate on the unit sphere S^2 (z=infinity included);
sphere point p=(X,Y,Z)=(2x,2y,1-|z|^2)/(1+|z|^2).
D = z^4 + 2*sqrt3*z^2 - 1,  D* = z^4 - 2*sqrt3*z^2 - 1,  N = ( i(z^3-z), z^3+z, (i/2)(z^4+1) ).
A = Re(N * conj D) + (1/2)|D|^2 e_3   (vector in R^3, conj D multiplies each component)
C = (1/2)|N|^2 - (1/8) Re(D* conj D) + Re(N_3 conj D) + (1/4)|D|^2      (|N|^2 = sum |N_j|^2)
Psi = A/C  (the halfway surface; known: C>0, smooth at infinity, Willmore energy exactly 16*pi, critical point).
C1, C2, C3 : polynomial maps R^3->R^3, evaluated at p. coeffs.txt lines "k i j l a b c" mean:
   (a,b,c)/65536 * X^i Y^j Z^l is a term of C_k, k=1,2,3 (first column).
Surface: P_s = Psi + s*C1(p) + s^2*C2(p) + s^3*C3(p),  0<=s<=1.
Energy: W(P) = integral over S^2 of H^2 dA, H = AVERAGE of the principal curvatures (round sphere has W=4*pi).
Symmetry: P_s(-z)=diag(-1,-1,1)P_s(z), so half the sphere suffices. (Also Psi(i/conj z)=R Psi(z), R(x1,x2,x3)=(-x2,x1,x3); check whether you use it.)
CLAIMS
 (I) P_s is an immersion for every s in [0,1].
 (M) d/ds W(P_s) < 0 for every s in (0,1]. You may use W(P_0)=16*pi exactly and W'(0)=0 exactly.
 (E) W(P_1) <= 7.71*pi.
 Weaker fallback for (M): W(P_s) < 16*pi for every s in (0,1].
Sample values from ordinary numerics, for debugging only: W/pi = 16, 13.93343728, 7.70727361 at s=0, 1/2, 1; slope at s about .3 is only about -1.4*pi (the flattest place away from 0).
