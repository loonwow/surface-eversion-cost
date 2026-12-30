// Integer certificate checker.  See METHOD.md.  All quantities are integers with explicit dyadic scales.
#![forbid(unsafe_code)]
mod tm;
use tm::*;
use std::io::Write;
const Q: i32 = 40;          // scale of the scalar bounds
const QI: i32 = 60;         // scale of the integrals
const SB: i32 = 26;         // s, centres and radii are integers / 2^26
const MAXDEPTH: u32 = 44;

#[derive(Clone)] struct J([T; 6]);      // value, x, y, xx, xy, yy   (derivatives in the chart coordinates)
impl J {
    fn cst(t: T) -> J { let z = T::zero; J([t, z(), z(), z(), z(), z()]) }
    fn lin(f: impl Fn(usize) -> T) -> J { J([f(0), f(1), f(2), f(3), f(4), f(5)]) }
    fn add(&self, o: &J) -> J { J::lin(|i| self.0[i].add(&o.0[i])) }
    fn sub(&self, o: &J) -> J { J::lin(|i| self.0[i].sub(&o.0[i])) }
    fn neg(&self) -> J { J::lin(|i| self.0[i].neg()) }
    fn scale(&self, k: i64, j: i32) -> J { J::lin(|i| self.0[i].scale(k, j)) }
    fn mul(&self, o: &J, n: usize) -> J {
        let (a, b) = (&self.0, &o.0); let m = |i: usize, j: usize| a[i].mul(&b[j], n);
        J([m(0, 0), m(1, 0).add(&m(0, 1)), m(2, 0).add(&m(0, 2)),
           m(3, 0).add(&m(1, 1).scale(2, 0)).add(&m(0, 3)),
           m(4, 0).add(&m(1, 2)).add(&m(2, 1)).add(&m(0, 4)),
           m(5, 0).add(&m(2, 2).scale(2, 0)).add(&m(0, 5))])
    }
}
/// model of 1/f, or None. Proves f != 0 on the cell.
fn inverse(f: &T, n: usize) -> Option<T> {
    let q = guess_inv(f, n)?;
    let d = T::cst(1, 0).sub(&f.mul(&q, n)).sup_q(Q)?;       // |1-fq| <= d/2^Q
    if d >= 1 << (Q - 2) { return None; }
    // |1/f - q| = |q||th/(1-th)| <= |q| d/(1-d)
    let rel = (d << Q) / ((1 << Q) - d) + 1;
    let a = q.sup();                                          // < 2^63, rel < 2^39
    Some(q.widen(a * rel, q.s + Q))
}
/// num/den with derivatives, iden = model of 1/den value
fn jdiv(a: &J, c: &J, i: &T, n: usize) -> J {
    let (a, c) = (&a.0, &c.0); let m = |x: &T, y: &T| x.mul(y, n);
    let p = m(&a[0], i);
    let px = m(&a[1].sub(&m(&p, &c[1])), i); let py = m(&a[2].sub(&m(&p, &c[2])), i);
    let xx = m(&a[3].sub(&m(&px, &c[1]).scale(2, 0)).sub(&m(&p, &c[3])), i);
    let xy = m(&a[4].sub(&m(&px, &c[2])).sub(&m(&py, &c[1])).sub(&m(&p, &c[4])), i);
    let yy = m(&a[5].sub(&m(&py, &c[2]).scale(2, 0)).sub(&m(&p, &c[5])), i);
    J([p, px, py, xx, xy, yy])
}
type C = (J, J); // complex jet
fn cm(a: &C, b: &C, n: usize) -> C { (a.0.mul(&b.0, n).sub(&a.1.mul(&b.1, n)), a.0.mul(&b.1, n).add(&a.1.mul(&b.0, n))) }
fn ca(a: &C, b: &C) -> C { (a.0.add(&b.0), a.1.add(&b.1)) }
fn cs(a: &C, b: &C) -> C { (a.0.sub(&b.0), a.1.sub(&b.1)) }
fn ci(a: &C) -> C { (a.1.neg(), a.0.clone()) }
fn re(a: &C, b: &C, n: usize) -> J { a.0.mul(&b.0, n).add(&a.1.mul(&b.1, n)) } // Re(a conj b)

#[derive(Clone, Copy)] struct Cell { ch: u8, x: i64, y: i64, kx: i32, ky: i32, depth: u32 } // centre x/2^(kx), half width 2^-kx (x odd or 0..), same for y
struct Surf { co: Vec<[i64; 7]>, psi: i32 } // psi: 1 the true one, 0 none, 2 and 3 sabotaged ones (self-tests only)
/// chart box -> (a,b) homogeneous coordinates z=a/b
fn chart(c: &Cell, n: usize) -> (C, C) {
    let one = T::cst(1, 0); let z = T::zero;
    let x = J([T::affine(c.x, 1, c.kx, 0), one.clone(), z(), z(), z(), z()]);
    let y = J([T::affine(c.y, 1, c.ky, 1), z(), one.clone(), z(), z(), z()]);
    let o = J::cst(one); let zz = J::cst(z());
    match c.ch {
        0 => ((x, y), (o, zz)),
        1 => ((o, zz), (x, y)),
        k => { // x=m in [0,1], y=t in [-1,1]; q = 2m+(1-m)(1+t^2)/2 ; a = i^(k-2) q , b = 1-it
            let q = x.scale(2, 0).add(&o.sub(&x).mul(&o.add(&y.mul(&y, n)), n).scale(1, 1));
            let a = if k == 2 { (q, zz) } else { (zz, q) };
            (a, (o, y.neg())) }
    }
}
fn roots() -> [Cell; 4] {
    let c = |ch, x, y, kx, ky| Cell { ch, x, y, kx, ky, depth: 0 };
    // x in [0,1/2] = 1/4 +- 1/4 ; y in [-1/2,1/2] ; charts 2,3: m in [0,1], t in [-1,1]. chart y-width 1/2: 0 +- 2^-1
    [c(0, 1, 0, 2, 1), c(1, 1, 0, 2, 1), c(2, 1, 0, 1, 0), c(3, 1, 0, 1, 0)]
}
fn split(c: &Cell, dir: usize) -> [Cell; 2] {
    let mut a = *c; a.depth += 1; let mut b = a;
    if dir == 0 { a.kx += 1; b.kx += 1; a.x = 2 * c.x - 1; b.x = 2 * c.x + 1; } else { a.ky += 1; b.ky += 1; a.y = 2 * c.y - 1; b.y = 2 * c.y + 1; }
    [a, b]
}
const ND: usize = 6; // F_s has degree 5 in s
type Base = [[J; 3]; ND];
/// models of Psi(+C0), C1, C2, C3 with their derivatives on the cell
fn base(sf: &Surf, c: &Cell, n: usize) -> Option<Base> {
    let (a, b) = chart(c, n);
    let zero = || J::cst(T::zero());
    let mut out: [[J; 3]; 5] = std::array::from_fn(|_| std::array::from_fn(|_| zero()));
    if sf.psi != 0 {
        let r3 = { let r = isqrt(3u128 << 100); let mut t = T::cst(r as i64, 50); t.e = 1; t }; // r <= 2^50 sqrt3 < r+1
        let (a2, b2, ab) = (cm(&a, &a, n), cm(&b, &b, n), cm(&a, &b, n));
        let (a4, b4, m) = (cm(&a2, &a2, n), cm(&b2, &b2, n), cm(&ab, &ab, n));
        let r = J::cst(r3.scale(2, 0)); let m = (m.0.mul(&r, n), m.1.mul(&r, n));
        let dif = cs(&a4, &b4); let d = ca(&dif, &m); let ds = cs(&dif, &m);
        let half = |x: C| (x.0.scale(1, 1), x.1.scale(1, 1));
        let nn = [ci(&cm(&ab, &cs(&a2, &b2), n)), cm(&ab, &ca(&a2, &b2), n), half(ci(&ca(&a4, &b4)))];
        let dd = re(&d, &d, n);
        let mut aa = [re(&nn[0], &d, n), re(&nn[1], &d, n), re(&nn[2], &d, n)];
        let n2 = re(&nn[0], &nn[0], n).add(&re(&nn[1], &nn[1], n)).add(&re(&nn[2], &nn[2], n));
        let cc = n2.scale(1, 1).sub(&re(&ds, &d, n).scale(1, 3)).add(&aa[2]).add(&dd.scale(1, 2));
        // self-tests only: psi=2 flips the sign of the D* term of C, psi=3 the sign of the e3 term of A
        let cc = if sf.psi == 2 { cc.add(&re(&ds, &d, n).scale(1, 2)) } else { cc };
        aa[2] = aa[2].add(&dd.scale(if sf.psi == 3 { -1 } else { 1 }, 1));
                        let ic = inverse(&cc.0[0], n)?;
        for k in 0..3 { out[0][k] = jdiv(&aa[k], &cc, &ic, n); }
    }
    let (aa, bb) = (re(&a, &a, n), re(&b, &b, n)); let den = aa.add(&bb);
    let id = inverse(&den.0[0], n)?;
    let abr = re(&a, &b, n).scale(2, 0); let abi = a.1.mul(&b.0, n).sub(&a.0.mul(&b.1, n)).scale(2, 0); // 2 Im(a conj b)
    let p = [jdiv(&abr, &den, &id, n), jdiv(&abi, &den, &id, n), jdiv(&bb.sub(&aa), &den, &id, n)];
    let mut mono: std::collections::BTreeMap<[i64; 3], J> = Default::default();
    mono.insert([0, 0, 0], J::cst(T::cst(1, 0)));
    fn get(e: [i64; 3], p: &[J; 3], n: usize, mono: &mut std::collections::BTreeMap<[i64; 3], J>) -> J {
        if let Some(j) = mono.get(&e) { return j.clone(); }
        let k = (0..3).rev().find(|&k| e[k] > 0).unwrap(); let mut f = e; f[k] -= 1;
        let r = if f == [0, 0, 0] { p[k].clone() } else { get(f, p, n, mono).mul(&p[k], n) };
        mono.insert(e, r.clone()); r }
    for l in &sf.co {
        let j = get([l[1], l[2], l[3]], &p, n, &mut mono);
        for d in 0..3 { if l[4 + d] != 0 { let o = &mut out[l[0] as usize][d]; *o = o.add(&j.scale(l[4 + d], 16)); } }
    }
    // F_s = (1-s^2)(Psi + (3s/2)C1 + (3s/2)^2 C2 + (3s/2)^3 C3) + s^5 Q, by powers of s; table rows 4 are Q
    let [ps, c1, c2, c3, q] = &out;
    Some(std::array::from_fn(|k| std::array::from_fn(|d| match k {
        0 => ps[d].clone(),
        1 => c1[d].scale(3, 1),
        2 => c2[d].scale(9, 2).sub(&ps[d]),
        3 => c3[d].scale(27, 3).sub(&c1[d].scale(3, 1)),
        4 => c2[d].scale(-9, 2),
        _ => q[d].sub(&c3[d].scale(27, 3)) })))
}
fn dot(a: [&T; 3], b: [&T; 3], n: usize) -> T { a[0].mul(b[0], n).add(&a[1].mul(b[1], n)).add(&a[2].mul(b[2], n)) }
fn cross(a: [&T; 3], b: [&T; 3], n: usize) -> [T; 3] {
    let f = |i: usize, j: usize| a[i].mul(b[j], n).sub(&a[j].mul(b[i], n)); [f(1, 2), f(2, 0), f(0, 1)] }
fn r3(a: &[T; 3]) -> [&T; 3] { [&a[0], &a[1], &a[2]] }

/// split direction heuristic (irrelevant for correctness)
fn direction(t: &T, from: usize) -> usize {
    let (mut u, mut v) = (0i128, 0i128);
    for d in from..=t.deg { for j in 0..=d { let x = t.c[row(d) + j].unsigned_abs() as i128; u += x * (d - j) as i128; v += x * j as i128; } }
    (v > u) as usize
}
enum Res<X> { Ok(X), Split(usize) }

/// enclosure (lo,hi)/2^QI of the integral of H^2 dA over the cell at parameter s/2^SB
fn node(b: &Base, c: &Cell, s: i64, n: usize) -> Res<(i128, i128)> {
    // derivatives of P_s by Horner
    let d: [[T; 3]; 5] = std::array::from_fn(|i| std::array::from_fn(|k| {
        let g = |j: usize| &b[j][k].0[i + 1];
        let mut t = g(ND - 1).clone(); for j in (0..ND - 1).rev() { t = t.scale(s, SB).add(g(j)); } t }));
    let [x, y, xx, xy, yy] = &d; let (x, y) = (r3(x), r3(y));
    let nv = cross(x, y, n); let nr = r3(&nv);
    let g = dot(nr, nr, n);
    let Some(p) = guess_rsqrt(&g, n) else { return Res::Split(direction(&g, 1)) };
    let dir = direction(&p, p.deg.saturating_sub(2).max(1));
    let p2 = p.mul(&p, n);
    let th = T::cst(1, 0).sub(&g.mul(&p2, n)).sup_q(Q);
    let Some(th) = th else { return Res::Split(dir) };
    if th >= 1 << (Q - 2) { return Res::Split(dir); }
    let (e, f, gg) = (dot(x, x, n), dot(x, y, n), dot(y, y, n));
    let m = e.mul(&dot(r3(yy), nr, n), n).sub(&f.mul(&dot(r3(xy), nr, n), n).scale(2, 0)).add(&gg.mul(&dot(r3(xx), nr, n), n));
    let mp = m.mul(&p2, n); let f0 = mp.mul(&mp, n).mul(&p, n);     // F0 = M^2 p^5
    // integral over [-1,1]^2 at scale s0 = f0.s + 20
    let (mut lo, mut hi) = (0i128, 0i128);
    for d in 0..=f0.deg { for j in 0..=d { let i = d - j; if i % 2 == 0 && j % 2 == 0 {
        let num = (f0.c[row(d) + j] as i128) << 22; let q = ((i + 1) * (j + 1)) as i128;
        lo += num.div_euclid(q); hi += num.div_euclid(q) + 1; } } }
    let er = (f0.e as i128) << 22; lo -= er; hi += er;
    // factor (1-th)^(-5/2) in [1-k,1+k], k = (1-d)^-3 - 1  (F0 >= 0)
    let one = 1i128 << Q; let iv = (one << Q) / (one - th) + 1;     // >= 1/(1-d), < 2^(Q+1)
    let up = |a: i128, b: i128| ((a * b) >> Q) + 1;
    let kap = up(up(iv, iv), iv) - one;
    let sh = f0.s + 20 + 2 + c.kx + c.ky;                            // /4 and the half widths 2^-kx 2^-ky
    let (Some(lo), Some(hi)) = (shift_dn(lo, QI - sh), shift_dn(hi, QI - sh)) else { return Res::Split(dir) };
    let (lo, hi) = (lo.max(0), hi + 1);
    if hi >= 1 << 80 { return Res::Split(dir); }
    let ex = up(hi, kap);
    let r = (lo - ex, hi + ex);
    if r.1 - r.0 > TOL.with(|t| t.get()) { return Res::Split(dir); }
    Res::Ok(r)
}
thread_local! { static TOL: std::cell::Cell<i128> = const { std::cell::Cell::new(0) }; static TOLB: std::cell::Cell<i128> = const { std::cell::Cell::new(0) }; }

/// disc |s-c|<=r (complex): bound /2^Q of the integral of |H^2 dA| over the cell; proves g != 0 there
fn disc(b: &Base, c: &Cell, s: i64, r: i64, n: usize) -> Res<i128> {
    // re-centre: P_{c+t} = sum t^k Q_k
    // repeated synthetic division: coefficients of P_{c+t} in t
    let mut q: Vec<Vec<Vec<T>>> = (0..ND).map(|j| (0..5).map(|i| (0..3).map(|l| b[j][l].0[i + 1].clone()).collect()).collect()).collect();
    for i in 0..ND - 1 { for j in (i..ND - 1).rev() { for d in 0..5 { for l in 0..3 { let t = q[j + 1][d][l].scale(s, SB); q[j][d][l] = q[j][d][l].add(&t); } } } }
    fn conv(a: &[T], b: &[T], n: usize) -> Vec<T> { let mut o = vec![T::zero(); a.len() + b.len() - 1];
        for (i, x) in a.iter().enumerate() { for (j, y) in b.iter().enumerate() { o[i + j] = o[i + j].add(&x.mul(y, n)); } } o }
    let col = |i: usize, l: usize| -> Vec<T> { (0..ND).map(|k| q[k][i][l].clone()).collect() };
    let addv = |a: Vec<T>, b: Vec<T>, neg: bool| -> Vec<T> { a.iter().zip(&b).map(|(x, y)| if neg { x.sub(y) } else { x.add(y) }).collect() };
    let v: Vec<Vec<Vec<T>>> = (0..5).map(|i| (0..3).map(|l| col(i, l)).collect()).collect();
    let nv: Vec<Vec<T>> = [(1, 2), (2, 0), (0, 1)].iter().map(|&(i, j)| addv(conv(&v[0][i], &v[1][j], n), conv(&v[0][j], &v[1][i], n), true)).collect();
    let dt = |a: &Vec<Vec<T>>, b: &Vec<Vec<T>>| addv(addv(conv(&a[0], &b[0], n), conv(&a[1], &b[1], n), false), conv(&a[2], &b[2], n), false);
    let g = dt(&nv, &nv);
    let Some(p) = guess_rsqrt(&g[0], n) else { return Res::Split(direction(&g[0], 1)) };
    let dir = direction(&p, 1); let bad = Res::Split(dir);
    let p2 = p.mul(&p, n); let one = 1i128 << Q;
    let Some(d0) = T::cst(1, 0).sub(&g[0].mul(&p2, n)).sup_q(Q) else { return bad };
    if d0 >= one / 4 { return bad; }
    let up = |a: i128, b: i128| -> Option<i128> { assert!(a >= 0 && b >= 0, "sign"); if a.leading_zeros() + b.leading_zeros() < 130 { None } else { Some(((a * b) >> Q) + 1) } };
    let rr = (r as i128) << (Q - SB);
    let f = || -> Option<i128> {
        let mut gsum = d0; let mut rk = one;
        for k in 1..g.len() { rk = up(rk, rr)?; gsum += up(g[k].mul(&p2, n).sup_q(Q)?, rk)?; }
        if gsum >= one - one / 64 { return None; }
        let (e, ff, gg) = (dt(&v[0], &v[0]), dt(&v[0], &v[1]), dt(&v[1], &v[1]));
        let w = |i: usize| dt(&v[i], &nv);
        let m = addv(addv(conv(&e, &w(4), n), conv(&ff, &w(3), n).iter().map(|t| t.scale(2, 0)).collect(), true), conv(&gg, &w(2), n), false);
        let p3 = p2.mul(&p, n); let mut ms = 0; let mut rk = one;
        for t in &m { ms += up(t.mul(&p3, n).sup_q(Q)?, rk)?; rk = up(rk, rr)?; }
        let ip = up(p.mul(&g[0], n).sup_q(Q)?, (one << Q) / (one - d0) + 1)?;     // >= 1/p
        let l = one - gsum;                                                         // > 0, |g p^2| >= l
        let sl = isqrt((l as u128) << Q) as i128;                                   // <= sqrt(l) 2^Q
        let i = up((one << Q) / l + 1, (one << Q) / l + 1)?; let i = up(i, (one << Q) / sl + 1)?; // >= l^(-5/2)
        let x = up(up(up(ms, ms)?, ip)?, i)?;                                       // sup of 4|F|
        shift_up(x, -(c.kx + c.ky))                                                 // * area(4 hx hy) / 4
    };
    match f() { Some(x) if x <= TOLB.with(|t| t.get()) => Res::Ok(x), _ => bad }
}
/// adaptive exact partition of the half sphere; `f` is summed over the leaves
fn sweep<X>(sf: &Surf, n: usize, mut f: impl FnMut(&Base, &Cell) -> Res<X>, mut acc: impl FnMut(X)) -> Result<u64, String> {
    let mut st: Vec<Cell> = roots().to_vec(); let mut cnt = 0;
    while let Some(c) = st.pop() {
        let dir = match base(sf, &c, n) {
            None => (c.kx > c.ky) as usize,
            Some(b) => match f(&b, &c) { Res::Ok(x) => { acc(x); cnt += 1; continue; } Res::Split(d) => d } };
        if c.depth >= MAXDEPTH { return Err(format!("no proof at depth {} chart {} x={}/2^{} y={}/2^{}", c.depth, c.ch, c.x, c.kx, c.y, c.ky)); }
        if cnt > 400000 { return Err("too many cells".into()); }
        let [a, b] = split(&c, dir); st.push(b); st.push(a);
    }
    Ok(cnt)
}
/// job line: id c r n s_1..s_n tol tolB   (c,r,s in units 2^-26; r=0: no disc)
fn job(sf: &Surf, l: &[i64], nd: usize, nn: usize) -> String {
    let t0 = std::time::Instant::now();
    let (id, c, r, k) = (l[0], l[1], l[2], l[3] as usize); let ss = &l[4..4 + k];
    assert!(c.abs() <= 2 << SB && r >= 0 && r < 1 << SB && ss.iter().all(|s| s.abs() <= 2 << SB));
    TOL.with(|t| t.set(l[4 + k] as i128)); TOLB.with(|t| t.set(l[5 + k] as i128));
    assert!(l.len() == 6 + k);
    let mut o = format!("JOB {} c {} r {}", id, c, r);
    if sf.psi != 1 { o += &format!(" TEST-SURFACE {}", sf.psi); }
    if r > 0 { let mut b = 0i128;
        match sweep(sf, nd, |bs, ce| disc(bs, ce, c, r, nd), |x| b += x) {
            Ok(n) => o += &format!(" DISC {} cells {}", 2 * b, n), Err(e) => return o + " REFUSED disc: " + &e } }
    let t1 = t0.elapsed().as_secs();
    if k > 0 {
        let mut tot = vec![(0i128, 0i128); k];
        // try the nodes in the order last, first, others, so that failing cells are split early
        let ord: Vec<usize> = std::iter::once(k - 1).chain(0..k - 1).collect();
        let res = sweep(sf, nn, |bs, ce| { let mut v = vec![(0, 0); k];
            for &i in &ord { match node(bs, ce, ss[i], nn) { Res::Ok(x) => v[i] = x, Res::Split(d) => return Res::Split(d) } } Res::Ok(v) },
            |v| for i in 0..k { tot[i].0 += v[i].0; tot[i].1 += v[i].1; });
        match res { Ok(n) => { o += &format!(" NODES {}", k); for i in 0..k { o += &format!(" {} {} {}", ss[i], 2 * tot[i].0, 2 * tot[i].1); } o += &format!(" cells {}", n); }
            Err(e) => return o + " REFUSED nodes: " + &e }
    }
    o + &format!(" secs {} {} END", t1, t0.elapsed().as_secs() - t1)
}
fn ints(l: &str) -> Vec<i64> { l.split_whitespace().map(|x| x.parse().expect("integer")).collect() }
/// arithmetic self-test server: reads two models and an op, prints the result (compared in Python with exact rationals)
fn arith() {
    let mut l = String::new();
    while { l.clear(); std::io::stdin().read_line(&mut l).unwrap() > 0 } {
        let v = ints(&l); let (op, n, da, db) = (v[0], v[1] as usize, v[2] as usize, v[3] as usize);
        let mut a = T::zero(); let mut b = T::zero(); let mut p = 4;
        for (t, d) in [(&mut a, da), (&mut b, db)] { t.deg = d; t.s = v[p] as i32; t.e = v[p + 1]; p += 2; for i in 0..row(d + 1) { t.c[i] = v[p]; p += 1; } }
        let r = match op { 0 => Some(a.mul(&b, n)), 1 => Some(a.add(&b)), 2 => Some(a.sub(&b)), 3 => Some(a.scale(v[p], v[p + 1] as i32)),
            4 => inverse(&a, n), 5 => guess_rsqrt(&a, n), 6 => Some(a.widen(v[p] as i128, v[p + 1] as i32)), _ => None };
        match r { None => println!("none"), Some(r) => { print!("{} {} {}", r.deg, r.s, r.e); for i in 0..row(r.deg + 1) { print!(" {}", r.c[i]); } println!(); } }
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() == 2 && a[1] == "arith" { return arith(); }
    if a.len() != 8 { eprintln!("usage: cert coeffs jobs out psi(1) degDisc degNode threads"); std::process::exit(2); }
    let co: Vec<[i64; 7]> = std::fs::read_to_string(&a[1]).unwrap().lines().filter(|l| !l.trim().is_empty()).map(|l| ints(l).try_into().expect("7 columns")).collect();
    assert!(co.iter().all(|l| (0..=4).contains(&l[0]) && l[1..4].iter().all(|e| (0..=9).contains(e)) && l[4..].iter().all(|x| x.abs() < 1 << 40)));
    // symmetry P(-z) = diag(-1,-1,1) P(z) of the polynomial part: components 1,2 odd, 3 even in (X,Y)
    assert!(co.iter().all(|l| if (l[1] + l[2]) % 2 == 0 { l[4] == 0 && l[5] == 0 } else { l[6] == 0 }), "symmetry");
    let sf = Surf { co, psi: a[4].parse().unwrap() };
    let (nd, nn, th): (usize, usize, usize) = (a[5].parse().unwrap(), a[6].parse().unwrap(), a[7].parse().unwrap());
    assert!(nd <= NMAX && nn <= NMAX && nd >= 1 && nn >= 1);
    let old = std::fs::read_to_string(&a[3]).unwrap_or_default();
    let done: Vec<i64> = old.lines().filter(|l| l.starts_with("JOB")).map(|l| l.split_whitespace().nth(1).unwrap().parse().unwrap()).collect();
    let jobs: Vec<Vec<i64>> = std::fs::read_to_string(&a[2]).unwrap().lines().map(ints).filter(|j| !j.is_empty() && !done.contains(&j[0])).collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let out = std::sync::Mutex::new(std::fs::OpenOptions::new().create(true).append(true).open(&a[3]).unwrap());
    std::thread::scope(|s| for _ in 0..th { s.spawn(|| loop {
        let i = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst); if i >= jobs.len() { break; }
        let r = job(&sf, &jobs[i], nd, nn);
        writeln!(out.lock().unwrap(), "{}", r).unwrap(); }); });
}
