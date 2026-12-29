"""Rigorous 'ball' numbers: a true value is guaranteed to lie within r of m (m may be complex). Vectorised on numpy doubles.
Every operation adds a rounding allowance U*|result| with U = 2e-15, about 9 units of roundoff: more than IEEE double needs for one
complex operation. Sums of n terms add n*U*sum|terms|. Radii are themselves inflated by (1+U)."""
import numpy as np
U = 2e-15; TINY = 1e-290
class B:
    __slots__ = ("m", "r")
    __array_priority__ = 100
    def __init__(s, m, r=None): s.m = np.asarray(m); s.r = np.zeros(s.m.shape) if r is None else r
    def __add__(s, o):
        o = b(o); m = s.m+o.m; return B(m, (s.r+o.r+U*(abs(s.m)+abs(o.m)))*(1+U)+TINY)
    __radd__ = __add__
    def __neg__(s): return B(-s.m, s.r)
    def __sub__(s, o): return s+(-b(o))
    def __rsub__(s, o): return b(o)+(-s)
    def __mul__(s, o):
        o = b(o); a, c = abs(s.m), abs(o.m); return B(s.m*o.m, (a*o.r+c*s.r+s.r*o.r+U*a*c)*(1+4*U)+TINY)
    __rmul__ = __mul__
    def inv(s):
        a = abs(s.m); lo = a*(1-U)-s.r
        ok = lo > 0                    # False also for nan: then the radius is infinite, never a finite false claim
        with np.errstate(all="ignore"): return B(np.where(ok, 1/s.m, 0*s.m+1), np.where(ok, (s.r/(a*lo)+U/a)*(1+8*U)+TINY, np.inf))
    def sqrt(s):                       # principal root; needs the ball inside the right half plane
        ok = s.m.real-U*abs(s.m)-s.r > 0
        with np.errstate(all="ignore"): q = np.where(ok, np.sqrt(s.m), 0*s.m+1); a = abs(q); return B(q, np.where(ok, (s.r/a+U*a)*(1+8*U)+TINY, np.inf))   # |sqrt x - sqrt m| <= |x-m|/|sqrt m|
    def __getitem__(s, k): return B(s.m[k], s.r[k])
    def sup(s): return (abs(s.m)+s.r)*(1+U)
    def sum(s, axis=None):
        n = s.m.size if axis is None else s.m.shape[axis]
        return B(s.m.sum(axis), (s.r.sum(axis)+(n+2)*U*abs(s.m).sum(axis))*(1+n*U)+TINY)
def b(x): return x if isinstance(x, B) else B(np.asarray(x))
SLOP = 1e-12
def lin(M, Mr, c):
    """sum_k M[...,k] c[k], M ball matrix (mid M, radius Mr). Holds for every coefficient array within SLOP of c, entry by entry. This
    covers rounding of midpoints and half-lengths of pieces, so neighbouring pieces really overlap."""
    n = c.shape[0]; ac = abs(c)+SLOP*(c != 0); return B(M@c, (Mr@ac+(n+2)*U*(abs(M)@ac))*(1+n*U)+TINY)
