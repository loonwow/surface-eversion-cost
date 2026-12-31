# The simple path (31 December 2026, by Claude)
STATUS: not reviewed by a mathematician. The guaranteed limits are in ../certify/exact/lean-kernel/ (Lean, kernel only). path.py here is ordinary numerics.

Path(u,v) = u^3 Psi + u^2 v U1 + u v^2 U2 + v^3 U3,   time t = v/u from -infinity to infinity (t = 0 halfway, u = 0 the round sphere).
Point of the sphere (w, zeta), w = X + iY, zeta = Z; space = (complex, height).
    U1 = ( (7 - 5|w|^2) conj(w) + w^3/4 , 4 zeta - Im(w^2)/2 )
    U2 = ( -3 i conj(w) zeta , -5|w|^2 )        (5 zeta^2 is the same up to moving the surface up or down)
    U3 = ( i conj(w) , -zeta )
Psi = (X0 + (0,0,h)) / |X0 + (0,0,h)|^2 with h = 3/16, where X0 = Re(N/D):
    D = z^4 + 2 sqrt3 z^2 - 1,  N = ( i(z^3 - z), z^3 + z, (i/2)(z^4 + 1) ),  z = (X + iY)/(1 + Z).
No other scale factor. The older files use h = 1/2.
path.py computes the energy W (in units of pi) at given times, with numpy only: python3 path.py 0 0.5 1 2 5
