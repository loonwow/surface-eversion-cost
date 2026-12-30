// Integer Taylor models in two variables u,v in [-1,1].  No floating point anywhere.
// A model T means:  | f(u,v) - 2^-s * sum c[idx(d,j)] u^(d-j) v^j | <= e * 2^-s   on [-1,1]^2.
// INVARIANT (I0): |c|<=2^55, 0<=e<=2^55, coefficients of total degree > deg are 0, deg<=NMAX.
pub const NMAX: usize = 14;
pub const NC: usize = 120;
const ROW: [usize; 16] = [0,1,3,6,10,15,21,28,36,45,55,66,78,91,105,120];
#[inline(always)] pub fn row(d: usize) -> usize { ROW[d] }
#[derive(Clone)]
pub struct T { pub c: [i64; NC], pub e: i64, pub s: i32, pub deg: usize }

fn blen(m: u128) -> i32 { 128 - m.leading_zeros() as i32 }
/// acc (scale s, error e>=0, all < 2^126 in size) -> T satisfying I0, outward rounding into e.
fn norm(acc: &[i128; NC], e: i128, s: i32, deg: usize) -> T {
    let nc = ROW[deg + 1];
    assert!(e >= 0 && e < 1i128 << 126);
    let mut m: u128 = e as u128;
    for x in &acc[..nc] { m |= x.unsigned_abs(); }
    assert!(m < 1u128 << 126);
    let mut t = T { c: [0; NC], e: 0, s, deg };
    if m == 0 { t.s = 0; t.deg = 0; return t; }
    let k = (blen(m) - 54).max(0);
    for i in 0..nc { t.c[i] = i64::try_from(acc[i] >> k).unwrap(); }       // floor, |.|<=2^54
    t.e = i64::try_from(e >> k).unwrap() + if k > 0 { 1 + nc as i64 } else { 0 };
    t.s = s.checked_sub(k).unwrap();
    t
}
impl T {
    pub fn zero() -> T { T { c: [0; NC], e: 0, s: 0, deg: 0 } }
    /// exact dyadic constant n*2^-s
    pub fn cst(n: i64, s: i32) -> T { assert!(n.unsigned_abs() <= 1 << 55); let mut t = T::zero(); t.c[0] = n; t.s = s; t }
    /// exact affine function (n + h*u) or (n + h*v), times 2^-s
    pub fn affine(n: i64, h: i64, s: i32, var: usize) -> T {
        assert!(n.unsigned_abs() <= 1 << 55 && h.unsigned_abs() <= 1 << 55);
        let mut t = T::cst(n, s); t.c[1 + var] = h; t.deg = 1; t }
    pub fn is_zero(&self) -> bool { self.e == 0 && self.c[..ROW[self.deg + 1]].iter().all(|x| *x == 0) }
    /// sum |c|   (<= 120*2^55 < 2^62)
    pub fn abs(&self) -> i128 { self.c[..ROW[self.deg + 1]].iter().map(|x| x.unsigned_abs() as i128).sum() }
    /// sup |f| <= sup()*2^-s
    pub fn sup(&self) -> i128 { self.abs() + self.e as i128 }
    fn rows(&self) -> [i128; NMAX + 1] {
        let mut r = [0; NMAX + 1];
        for d in 0..=self.deg { r[d] = self.c[ROW[d]..ROW[d + 1]].iter().map(|x| x.unsigned_abs() as i128).sum(); }
        r }
    pub fn mul(&self, b: &T, n: usize) -> T {
        let a = self;
        if a.is_zero() || b.is_zero() { return T::zero(); }
        let mut acc = [0i128; NC];
        // each acc entry is a sum of at most 120 products of size <=2^110: < 2^117, no overflow (and checked: the program stops if one occurred)
        let dm = n.min(a.deg + b.deg);
        for p in 0..=a.deg.min(n) {
            let ra = &a.c[ROW[p]..ROW[p + 1]];
            for q in 0..=b.deg.min(n - p) {
                let rb = &b.c[ROW[q]..ROW[q + 1]];
                let ro = &mut acc[ROW[p + q]..ROW[p + q + 1]];
                for (i, x) in ra.iter().enumerate() {
                    let x = *x as i128;
                    for (o, y) in ro[i..i + q + 1].iter_mut().zip(rb) { *o = o.checked_add(x.checked_mul(*y as i128).unwrap()).unwrap(); }
                }
            }
        }
        let (ra, rb) = (a.rows(), b.rows());
        let na: i128 = ra.iter().sum(); let nb: i128 = rb.iter().sum();
        let (ea, eb) = (a.e as i128, b.e as i128);
        let mut e = na * eb + nb * ea + ea * eb;            // < 2^119
        for p in 0..=a.deg { for q in (n + 1).saturating_sub(p)..=b.deg { e += ra[p] * rb[q]; } }  // total <= na*nb < 2^124
        norm(&acc, e, a.s.checked_add(b.s).unwrap(), dm)
    }
    pub fn add(&self, b: &T) -> T { self.addsub(b, false) }
    pub fn sub(&self, b: &T) -> T { self.addsub(b, true) }
    fn addsub(&self, b: &T, neg: bool) -> T {
        if b.is_zero() { return self.clone(); }
        if self.is_zero() { return if neg { b.neg() } else { b.clone() }; }
        // common scale s: the finer of the two, but at most 64 above the coarser
        let s = self.s.max(b.s).min(self.s.min(b.s) + 64);
        let deg = self.deg.max(b.deg);
        let mut acc = [0i128; NC]; let mut e = 0i128;
        for (t, neg) in [(self, false), (b, neg)] {
            let nc = ROW[t.deg + 1];
            if t.s <= s { let k = s - t.s;                       // exact shift left by k<=64: < 2^119
                for i in 0..nc { let x = (t.c[i] as i128) << k; if neg { acc[i] -= x } else { acc[i] += x } }
                e += (t.e as i128) << k;
            } else { let k = (t.s - s).min(63);                  // floor, error <=1 each
                for i in 0..nc { let x = (t.c[i] >> k) as i128; if neg { acc[i] -= x } else { acc[i] += x } }
                e += (t.e >> k) as i128 + 1 + nc as i128;
            }
        }
        norm(&acc, e, s, deg)
    }
    pub fn neg(&self) -> T { let mut t = self.clone(); for x in &mut t.c { *x = -*x; } t }
    /// exact factor k*2^-j
    pub fn scale(&self, k: i64, j: i32) -> T {
        assert!(k.unsigned_abs() <= 1 << 40);
        if k == 0 { return T::zero(); }
        let mut acc = [0i128; NC];
        for i in 0..ROW[self.deg + 1] { acc[i] = self.c[i] as i128 * k as i128; }
        norm(&acc, self.e as i128 * k.unsigned_abs() as i128, self.s + j, self.deg)
    }
    /// enlarge the error by x*2^-sx (x>=0), rounding up
    pub fn widen(&self, x: i128, sx: i32) -> T {
        assert!(x >= 0);
        let mut z = T::zero(); z.s = sx; let k = (blen(x as u128) - 54).max(0);
        z.e = i64::try_from(x >> k).unwrap() + if k > 0 { 1 } else { 0 }; z.s = sx - k;
        if x == 0 { self.clone() } else { self.add(&z) } }
    /// sup|f| <= result * 2^-q ; None if it does not fit in 100 bits
    pub fn sup_q(&self, q: i32) -> Option<i128> { shift_up(self.sup(), q - self.s) }
}
/// ceil(x*2^k), x>=0
pub fn shift_up(x: i128, k: i32) -> Option<i128> {
    assert!(x >= 0);
    if x == 0 { return Some(0); }
    if k >= 0 { if blen(x as u128) + k > 100 { None } else { Some(x << k) } }
    else if -k > 126 { Some(1) } else { Some((x >> -k) + 1) }
}
/// floor(x*2^k), any sign
pub fn shift_dn(x: i128, k: i32) -> Option<i128> {
    if k >= 0 { if x != 0 && blen(x.unsigned_abs()) + k > 100 { None } else if x == 0 { Some(0) } else { Some(x << k) } }
    else { Some(x >> (-k).min(127)) }
}
pub fn isqrt(n: u128) -> u128 { // floor sqrt, verified
    if n == 0 { return 0; }
    let mut x = 1u128 << ((blen(n) + 1) / 2).min(63);
    loop { let y = (x + n / x) / 2; if y >= x { break; } x = y; }
    assert!(x * x <= n && (x + 1) * (x + 1) > n); x
}
// ---- untrusted guesses (integers too): result has e=0 and is an exact polynomial, checked by the caller ----
fn strip(mut t: T) -> T { t.e = 0; t }
fn cut(t: &T, d: usize) -> T { let mut r = t.clone(); if d < r.deg { for x in &mut r.c[ROW[d + 1]..] { *x = 0; } r.deg = d; } r.e = 0; r }
/// polynomial q ~ 1/f
pub fn guess_inv(f: &T, n: usize) -> Option<T> {
    let c = f.c[0]; if c == 0 { return None; }
    let mut q = T::cst(((1i128 << 100) / c as i128).clamp(-(1 << 54), 1 << 54) as i64, 100 - f.s);
    if c.unsigned_abs() < 1 << 46 { q = T::cst(((1i128 << 54) / c as i128) as i64, 54 - f.s); }
    let two = T::cst(2, 0); let mut d = 1;
    loop { let g = cut(f, d);
        q = strip(q.mul(&strip(two.sub(&g.mul(&q, d))), d));
        if d >= n { break; } d = (2 * d).min(n); if d == n { } }
    Some(q)
}
/// polynomial p ~ f^(-1/2), p(0,0)>0
pub fn guess_rsqrt(f: &T, n: usize) -> Option<T> {
    let (mut c, mut s) = (f.c[0] as i128, f.s); if c <= 0 { return None; }
    if s.rem_euclid(2) == 1 { c *= 2; s += 1; }
    let r = isqrt((1u128 << 120) / c as u128); if r == 0 || r > 1 << 54 { return None; }
    let mut p = T::cst(r as i64, 60 - s / 2);
    let three = T::cst(3, 0); let mut d = 1;
    loop { let g = cut(f, d);
        let gp = strip(g.mul(&p, d)); let h = strip(three.sub(&gp.mul(&p, d)));
        p = strip(p.mul(&h, d)).scale(1, 1); p.e = 0;
        if d >= n { break; } d = (2 * d).min(n); }
    if p.c[0] <= 0 { return None; }
    Some(p)
}
