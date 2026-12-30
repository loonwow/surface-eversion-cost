# What must be certified (pure statement, no method)
All data are exact. z=x+iy is the stereographic coordinate on the unit sphere S^2 (z=infinity included);
sphere point p=(X,Y,Z)=(2x,2y,1-|z|^2)/(1+|z|^2).
D = z^4 + 2*sqrt3*z^2 - 1,  D* = z^4 - 2*sqrt3*z^2 - 1,  N = ( i(z^3-z), z^3+z, (i/2)(z^4+1) ).
A = Re(N * conj D) + (1/2)|D|^2 e_3   (vector in R^3, conj D multiplies each component)
C = (1/2)|N|^2 - (1/8) Re(D* conj D) + Re(N_3 conj D) + (1/4)|D|^2      (|N|^2 = sum |N_j|^2)
Psi = A/C  (the halfway surface; known: C>0, smooth at infinity, Willmore energy exactly 16*pi).
C1, C2, C3 : polynomial maps R^3->R^3, evaluated at p. coeffs.txt lines "k i j l a b c" mean:
   (a,b,c)/65536 * X^i Y^j Z^l is a term of C_k, k=1,2,3 (first column). The three lines with k=4 are the final sphere, 6*(Y,X,-Z).
Path:  P_u = Psi + u*C1(p) + u^2*C2(p) + u^3*C3(p)
Flip:  F_s = (1-s^2)*P_{3s/2} + 6*s^5*(Y,X,-Z),  -1<=s<=1.      F_0=Psi, F_1=6*(Y,X,-Z), F_{-1}=-F_1.
Energy: W(P) = integral over S^2 of H^2 dA, H = AVERAGE of the principal curvatures (round sphere has W=4*pi).
Symmetries: F_s(-z)=diag(-1,-1,1)F_s(z), so half the sphere suffices. With sigma(z)=i/conj(z), R(x1,x2,x3)=(-x2,x1,x3):
   F_{-s}(sigma z) = R F_s(z), so W(F_{-s})=W(F_s) and 0<=s<=1 suffices.
CLAIMS
 (I) F_s is an immersion for every s in [0,1].
 (M) d/ds W(F_s) < 0 for every s in (0,1). You may use that W is even in s, and W(F_1)=4*pi, dW/ds=0 at s=1 (round sphere, the minimum).
With W(F_0)=16*pi (by hand, paper Lemma 3.3) W(F_s) <= 16*pi for -1<=s<=1, with equality only at s=0, and the path goes from the sphere to the same sphere with every point sent to its opposite.
