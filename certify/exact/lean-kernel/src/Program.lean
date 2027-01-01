/- The program that is checked: whole numbers in, whole numbers out. Only definitions; that its answers mean something about the surface is proved in the other files. -/
section
/- Taylor models with all coefficients packed into one whole number, and the operations on them (definitions only).
   A model (c, m, e) stands for the functions f with |2^40 f - Σ a_i w_i| ≤ e, where c = Σ a_i 2^(128 i), Σ|a_i| ≤ m and w_i is the
   monomial u^(i mod 21) v^(i/21 mod 21) σ^(i/441). -/
namespace Cert
structure F where
  c : Int
  m : Nat
  e : Nat
deriving Inhabited
/-- which slots are kept; n = number of slots of a product -/
structure Lv where
  n : Nat
  nk : Nat            -- number of kept slots
  ones : Nat          -- 1 in every slot
  ko : Nat            -- 1 in every kept slot
/-- 1 in each of n slots of w bits -/
def rep (w n : Nat) : Nat := (2 ^ (w * n) - 1) / (2 ^ w - 1)
/-- total degree ≤ 10 in u, v -/
def ko1 : Nat := rep 128 11 + (rep 128 10 <<< 2688) + (rep 128 9 <<< 5376) + (rep 128 8 <<< 8064) + (rep 128 7 <<< 10752) + (rep 128 6 <<< 13440) + (rep 128 5 <<< 16128) + (rep 128 4 <<< 18816) + (rep 128 3 <<< 21504) + (rep 128 2 <<< 24192) + (rep 128 1 <<< 26880)
def L2 : Lv := ⟨441, 66, rep 128 441, ko1⟩
def L3 : Lv := ⟨3969, 330, rep 128 3969, ko1 * rep 56448 5⟩
def Lv.H (l : Lv) : Nat := l.ones <<< 118
def Lv.LM (l : Lv) : Nat := l.ones * (2 ^ 118 - 1)
def Lv.K (l : Lv) : Nat := l.ko * (2 ^ 128 - 1)
def Lv.KH (l : Lv) : Nat := l.ko * (2 ^ 128 - 2 ^ 40)
def Lv.kb (l : Lv) : Nat := l.ko <<< 78
/-- Σ|a_i| packed: T has the slots a_i + 2^118 -/
def absP (l : Lv) (T : Nat) : Nat :=
  let N := l.H - (T &&& l.H)
  (T &&& l.LM) + N - 2 * (T &&& (N - N >>> 118))
/-- from units of 2^-80 to units of 2^-40; slots that are not kept and roundings go into the error -/
def norm (l : Lv) (c : Int) (e : Nat) : F :=
  let T := (c + l.H).toNat
  let A := absP l T
  let k := (A &&& l.K) % (2 ^ 128 - 1)
  ⟨(((T &&& l.KH) >>> 40 : Nat) : Int) - (l.kb : Nat), k / 2 ^ 40 + l.nk, (e + (A % (2 ^ 128 - 1) - k)) / 2 ^ 40 + 1 + l.nk⟩
/-- a model that says nothing -/
def bad : F := ⟨0, 2 ^ 118, 0⟩
/-- sums of products -/
def sc_ : List (F × F) → Int
  | [] => 0
  | p :: l => p.1.c * p.2.c + sc_ l
def sm_ : List (F × F) → Nat
  | [] => 0
  | p :: l => (p.1.m + 1) * (p.2.m + 1) + sm_ l
def se_ : List (F × F) → Nat
  | [] => 0
  | p :: l => p.1.m * p.2.e + p.2.m * p.1.e + p.1.e * p.2.e + se_ l
def sop (l : Lv) (ps : List (F × F)) : F := bif Nat.blt (sm_ ps) (2 ^ 118) then norm l (sc_ ps) (se_ ps) else bad
/-- whole numbers with a sign, written out so that the kernel is fast: a - b for natural numbers, and the usual operations -/
def zB (a b : Nat) : Int := Nat.casesOn (Nat.sub b a) (Int.ofNat (Nat.sub a b)) (fun k => Int.negSucc k)
def zA (a b : Int) : Int := Int.casesOn a (fun x => Int.casesOn b (fun y => Int.ofNat (Nat.add x y)) (fun y => zB x (Nat.succ y))) (fun x => Int.casesOn b (fun y => zB y (Nat.succ x)) (fun y => Int.negSucc (Nat.succ (Nat.add x y))))
def zN (a : Int) : Int := Int.casesOn a (fun x => zB 0 x) (fun x => Int.ofNat (Nat.succ x))
def zS (a b : Int) : Int := Int.casesOn a (fun x => Int.casesOn b (fun y => zB x y) (fun y => Int.ofNat (Nat.add x (Nat.succ y)))) (fun x => Int.casesOn b (fun y => Int.negSucc (Nat.add x y)) (fun y => zB (Nat.succ y) (Nat.succ x)))
/-- adds a b to P - N -/
def zP (a b : Int) (k : Nat → Nat → F) (P N : Nat) : F :=
  Int.casesOn a (fun x => Int.casesOn b (fun y => k (Nat.add P (Nat.mul x y)) N) (fun y => k P (Nat.add N (Nat.mul x (Nat.succ y)))))
    (fun x => Int.casesOn b (fun y => k P (Nat.add N (Nat.mul (Nat.succ x) y))) (fun y => k (Nat.add P (Nat.mul (Nat.succ x) (Nat.succ y))) N))
def F.add (a b : F) : F := ⟨zA a.c b.c, Nat.add a.m b.m, Nat.add a.e b.e⟩
def F.sub (a b : F) : F := ⟨zS a.c b.c, Nat.add a.m b.m, Nat.add a.e b.e⟩
def F.neg (a : F) : F := ⟨zN a.c, a.m, a.e⟩
/-- whole multiple -/
def F.zm (a : F) (k : Int) : F := ⟨Int.mul a.c k, Nat.mul a.m k.natAbs, Nat.mul a.e k.natAbs⟩
/-- n 2^-j for 0 ≤ j ≤ 40 -/
def F.cst (n j : Int) : F := bif decide (0 ≤ j) && decide (j ≤ 40) then ⟨n * 2 ^ (40 - j).toNat, n.natAbs * 2 ^ (40 - j).toNat, 0⟩ else bad
def H2 : Nat := L2.H
def LM2 : Nat := L2.LM
def K2 : Nat := L2.K
def KH2 : Nat := L2.KH
def kb2 : Nat := L2.kb
def nk2 : Nat := L2.nk
def BM : Nat := 2 ^ 128 - 1
def E40 : Nat := 2 ^ 40
@[reducible] def absQ (H LM T N : Nat) : Nat := Nat.sub (Nat.add (Nat.land T LM) N) (Nat.mul 2 (Nat.land T (Nat.sub N (Nat.shiftRight N 118))))
@[reducible] def nrA (KH K : Nat) (kb nk e T A k : Nat) : F :=
  ⟨zB (Nat.shiftRight (Nat.land T KH) 40) kb, Nat.add (Nat.div k E40) nk, Nat.add (Nat.add (Nat.div (Nat.add e (Nat.sub (Nat.mod A BM) k)) E40) 1) nk⟩
@[reducible] def nrB (KH K : Nat) (kb nk e T A : Nat) : F := nrA KH K kb nk e T A (Nat.mod (Nat.land A K) BM)
@[reducible] def nrC (H LM KH K : Nat) (kb nk e T : Nat) : F := nrB KH K kb nk e T (absQ H LM T (Nat.sub H (Nat.land T H)))
def norm2 (e P N : Nat) : F := nrC H2 LM2 KH2 K2 kb2 nk2 e (Nat.sub P N)
def E118 : Nat := 2 ^ 118
@[reducible] def mmp (a b : F) : Nat := Nat.mul (Nat.succ a.m) (Nat.succ b.m)
@[reducible] def eep (a b : F) : Nat := Nat.add (Nat.add (Nat.mul a.m b.e) (Nat.mul b.m a.e)) (Nat.mul a.e b.e)
/-- sums of 1, 2, 3, 4 and 6 products, `sop` written out so that the kernel is fast; `nr` is norm2 or norm3 -/
def pr1 (H : Nat) (nr : Nat → Nat → Nat → F) (a0 b0 : F) : F := bif Nat.blt (mmp a0 b0) E118 then zP a0.c b0.c (nr (eep a0 b0)) H 0 else bad
def pr2 (H : Nat) (nr : Nat → Nat → Nat → F) (a0 b0 a1 b1 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (mmp a1 b1)) E118 then zP a0.c b0.c (zP a1.c b1.c (nr (Nat.add (eep a0 b0) (eep a1 b1)))) H 0 else bad
def pr3 (H : Nat) (nr : Nat → Nat → Nat → F) (a0 b0 a1 b1 a2 b2 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (mmp a2 b2))) E118 then zP a0.c b0.c (zP a1.c b1.c (zP a2.c b2.c (nr (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (eep a2 b2)))))) H 0 else bad
def pr4 (H : Nat) (nr : Nat → Nat → Nat → F) (a0 b0 a1 b1 a2 b2 a3 b3 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (Nat.add (mmp a2 b2) (mmp a3 b3)))) E118 then zP a0.c b0.c (zP a1.c b1.c (zP a2.c b2.c (zP a3.c b3.c (nr (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (Nat.add (eep a2 b2) (eep a3 b3)))))))) H 0 else bad
def pr6 (H : Nat) (nr : Nat → Nat → Nat → F) (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (Nat.add (mmp a2 b2) (Nat.add (mmp a3 b3) (Nat.add (mmp a4 b4) (mmp a5 b5)))))) E118 then zP a0.c b0.c (zP a1.c b1.c (zP a2.c b2.c (zP a3.c b3.c (zP a4.c b4.c (zP a5.c b5.c (nr (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (Nat.add (eep a2 b2) (Nat.add (eep a3 b3) (Nat.add (eep a4 b4) (eep a5 b5)))))))))))) H 0 else bad
def H3 : Nat := L3.H
def LM3 : Nat := L3.LM
def K3 : Nat := L3.K
def KH3 : Nat := L3.KH
def kb3 : Nat := L3.kb
def nk3 : Nat := L3.nk
def norm3 (e P N : Nat) : F := nrC H3 LM3 KH3 K3 kb3 nk3 e (Nat.sub P N)
def q1 := pr1 H2 norm2
def q2 := pr2 H2 norm2
def q3 := pr3 H2 norm2
def q4 := pr4 H2 norm2
def q6 := pr6 H2 norm2
def t1 := pr1 H3 norm3
def t2 := pr2 H3 norm3
def t3 := pr3 H3 norm3
def t4 := pr4 H3 norm3
def t6 := pr6 H3 norm3
end Cert
end
section
namespace Cert
/-! ## the model arithmetic in two variables -/
def F.one : F := F.cst 1 0
/-- one third -/
def thF : F := ⟨366503875925, 366503875925, 1⟩
def F.mul (a b : F) : F := q1 a b
/-- exact factor k 2^-j -/
def F.sc (a : F) (k j : Int) : F := bif decide (j = 0) then a.zm k else q1 a (F.cst k j)
universe uA
class Ar (A : Type uA) extends Add A, Sub A, Mul A, Neg A where
  sc : A → Int → Int → A       -- x k 2^-j
  cst : Int → Int → A          -- n 2^-j
  th : A                       -- one third
  d2 : A → A → A → A → A       -- a b + c d, rounded once
  d3 : A → A → A → A → A → A → A
  d4 : A → A → A → A → A → A → A → A → A
  d6 : A → A → A → A → A → A → A → A → A → A → A → A → A
  s1 : A → A → A → A           -- a - b c
  s2 : A → A → A → A → A → A   -- a - b c - d e
  s3 : A → A → A → A → A → A → A → A
instance : Ar F where
  add := F.add
  sub := F.sub
  mul := F.mul
  neg := F.neg
  sc := F.sc
  cst := F.cst
  th := thF
  d2 := fun a b c d => q2 a b c d
  d3 := fun a b c d e f => q3 a b c d e f
  d4 := fun a b c d e f g h => q4 a b c d e f g h
  d6 := fun a b c d e f g h i j k l => q6 a b c d e f g h i j k l
  s1 := fun a b c => q2 a F.one (b.neg) c
  s2 := fun a b c d e => q3 a F.one (b.neg) c (d.neg) e
  s3 := fun a b c d e f g => q4 a F.one (b.neg) c (d.neg) e (f.neg) g
open Ar
variable {A : Type uA} [Ar A]
/-! ## jets: value and derivatives in x, y up to order 2 -/
structure J (A : Type uA) where
  v : A
  x : A
  y : A
  xx : A
  xy : A
  yy : A
def zr : A := cst 0 0
def J.cst (t : A) : J A := ⟨t, zr, zr, zr, zr, zr⟩
def J.add (a b : J A) : J A := ⟨a.v + b.v, a.x + b.x, a.y + b.y, a.xx + b.xx, a.xy + b.xy, a.yy + b.yy⟩
def J.sub (a b : J A) : J A := ⟨a.v - b.v, a.x - b.x, a.y - b.y, a.xx - b.xx, a.xy - b.xy, a.yy - b.yy⟩
def J.neg (a : J A) : J A := ⟨-a.v, -a.x, -a.y, -a.xx, -a.xy, -a.yy⟩
def J.sc (a : J A) (k j : Int) : J A := ⟨Ar.sc a.v k j, Ar.sc a.x k j, Ar.sc a.y k j, Ar.sc a.xx k j, Ar.sc a.xy k j, Ar.sc a.yy k j⟩
def J.mul (a b : J A) : J A :=
  ⟨a.v * b.v, d2 a.x b.v a.v b.x, d2 a.y b.v a.v b.y,
   d3 a.xx b.v (Ar.sc a.x 2 0) b.x a.v b.xx,
   d4 a.xy b.v a.x b.y a.y b.x a.v b.xy,
   d3 a.yy b.v (Ar.sc a.y 2 0) b.y a.v b.yy⟩
/-- a/c, i = 1/c.v -/
def J.div (a c : J A) (i : A) : J A :=
  let p := a.v * i
  let px := s1 a.x p c.x * i
  let py := s1 a.y p c.y * i
  ⟨p, px, py, s2 a.xx (Ar.sc px 2 0) c.x p c.xx * i, s3 a.xy px c.y py c.x p c.xy * i, s2 a.yy (Ar.sc py 2 0) c.y p c.yy * i⟩
instance : Add (J A) := ⟨J.add⟩
instance : Sub (J A) := ⟨J.sub⟩
instance : Mul (J A) := ⟨J.mul⟩
instance : Neg (J A) := ⟨J.neg⟩
structure C2 (A : Type uA) where
  re : J A
  im : J A
/-- Re(a conj b) -/
def dotC (a b : C2 A) : J A := a.re * b.re + a.im * b.im
/-- homogeneous coordinates z = a/b of the four pieces of the half sphere -/
def chart (k : Nat) (x y : J A) : C2 A × C2 A :=
  let o := J.cst (cst 1 0 : A); let z := J.cst (zr : A)
  if k = 0 then (⟨x, y⟩, ⟨o, z⟩) else if k = 1 then (⟨o, z⟩, ⟨x, y⟩) else
    let q := x.sc 2 0 + ((o - x) * (o + y * y)).sc 1 1
    (if k = 2 then ⟨q, z⟩ else ⟨z, q⟩, ⟨o, -y⟩)
/-- numerators and denominator of Psi at the sphere point (X,Y,Z), times 4; r = sqrt 3 -/
def halfN (r : A) (p : J A × J A × J A) : (J A × J A × J A) × J A :=
  let X := p.1; let Y := p.2.1; let Z := p.2.2
  let xx := X * X; let yy := Y * Y; let xy := X * Y; let R := J.cst r
  let h := xx + yy; let e := xx - yy; let t := R * Z; let u := R * h; let o := J.cst (cst 1 0)
  let m := xy * (e + t.sc 2 0)
  let d := Z * Z + xy * xy + (h * h).sc 3 2 - t * e
  ((-(((Y * Z) * (o - xx)).sc 2 0 + u * Y), u * X - ((X * Z) * (o - yy)).sc 2 0, m + d.sc 3 2),
   h - xy * xy + m.sc 3 3 + d.sc 9 6)
/-- numerators of the sphere point (X,Y,Z) and |a|²+|b|² -/
def sphND (ab : C2 A × C2 A) : (J A × J A × J A) × J A :=
  let a := ab.1; let b := ab.2
  let aa := dotC a a; let bb := dotC b b
  (((dotC a b).sc 2 0, (a.im * b.re - a.re * b.im).sc 2 0, bb - aa), aa + bb)
/-- the three quotients, i = 1/denominator -/
def divI (n : (J A × J A × J A) × J A) (i : A) : J A × J A × J A := (n.1.1.div n.2 i, n.1.2.1.div n.2 i, n.1.2.2.div n.2 i)
/-- three times the coefficients of the nine coordinate functions of U1, U2, U3 on the 12 monomials of `monos` -/
def corrM : List (List Int) := [
  [0, 0, 0, 0, 0, 21, 0, 0, -18, 0, 0, -14],
  [0, -21, 0, 0, 14, 0, 0, 0, 0, 0, 18],
  [12, 0, 0, 0, 0, 0, 0, -4],
  [0, 0, -9],
  [0, 0, 0, 0, 0, 0, -9],
  [0, 0, 0, -15, 0, 0, 0, 0, 0, -15],
  [0, 3],
  [0, 0, 0, 0, 0, 3],
  [-3]]
/-- the five derivatives x,y,xx,xy,yy of one coordinate function -/
structure D5 (A : Type uA) where
  x : A
  y : A
  xx : A
  xy : A
  yy : A
def J.d5 (a : J A) : D5 A := ⟨a.x, a.y, a.xx, a.xy, a.yy⟩
/-- Z, Y, YZ, YY, YYY, X, XZ, XY, XYY, XX, XXY, XXX -/
def monos (X Y Z : J A) : List (J A) :=
  let yy := Y * Y; let xy := X * Y; let xx := X * X
  [Z, Y, Y * Z, yy, yy * Y, X, X * Z, xy, xy * Y, xx, xx * Y, xx * X]
/-- whole-number combination -/
def lin0 (f : D5 A → A) : List Int → List (D5 A) → A
  | c :: cs, m :: ms => bif decide (c = 0) then lin0 f cs ms else sc (f m) c 0 + lin0 f cs ms
  | _, _ => zr
def lin (f : D5 A → A) (cs : List Int) (ms : List (D5 A)) : A := lin0 f cs ms * th
def linD (cs : List Int) (ms : List (D5 A)) : D5 A := ⟨lin D5.x cs ms, lin D5.y cs ms, lin D5.xx cs ms, lin D5.xy cs ms, lin D5.yy cs ms⟩
/-- for each coordinate the coefficients of 1, s, s², s³ -/
abbrev T3 (A : Type uA) := List (D5 A) × List (D5 A) × List (D5 A)
def ocubs (psi XYZ : J A × J A × J A) : T3 A :=
  let ms := (monos XYZ.1 XYZ.2.1 XYZ.2.2).map J.d5
  let c := fun i => linD (corrM.getD i []) ms
  ([psi.1.d5, c 0, c 3, c 6], [psi.2.1.d5, c 1, c 4, c 7], [psi.2.2.d5, c 2, c 5, c 8])
/-- the same surfaces with the roles of the two ends exchanged -/
def T3.rev (q : T3 A) : T3 A := (q.1.reverse, q.2.1.reverse, q.2.2.reverse)
/-- j = 0: the coefficients at (1, s); j = 1: at (s, 1) -/
def turnT (j : Nat) (q : T3 A) : T3 A := bif Nat.beq j 1 then q.rev else q
/-! ## one patch -/
structure Cell where
  ch : Nat
  x : Int            -- centre x/2^kx, half width 2^-kx
  y : Int
  kx : Nat
  ky : Nat
deriving Inhabited
/-- (n + u) 2^-k and (n + v) 2^-k, k ≤ 40 -/
def F.affu (n : Int) (k : Nat) : F := bif Nat.ble k 40 then ⟨n * 2 ^ (40 - k) + 2 ^ (40 - k) * 2 ^ 128, (n.natAbs + 1) * 2 ^ (40 - k), 0⟩ else bad
def F.affv (n : Int) (k : Nat) : F := bif Nat.ble k 40 then ⟨n * 2 ^ (40 - k) + 2 ^ (40 - k) * 2 ^ 2688, (n.natAbs + 1) * 2 ^ (40 - k), 0⟩ else bad
/-- the square root of 3 -/
def r3F : F := ⟨1904410002820, 1904410002820, 1⟩
def F.strip (t : F) : F := ⟨t.c, t.m, 0⟩
/-- constant coefficient times 2^40 -/
def F.c0 (l : Lv) (f : F) : Int := ((((f.c + l.H).toNat % 2 ^ 128 : Nat)) : Int) - 2 ^ 118
def nwt (f q : F) : F := (q * s1 (cst 2 0) f q).strip
/-- 1/f; the guess q is only checked: |1 - f q| ≤ d -/
def inverse (f : F) : Option F :=
  let g := f.strip
  let q := nwt g (nwt g (nwt g (nwt g (F.cst (2 ^ 80 / f.c0 L2) 40))))
  let r := s1 (cst 1 0) f q
  let d := r.m + r.e
  bif Nat.blt d (2 ^ 38) then some ⟨q.c, q.m, q.e + ((q.m + q.e) * d / (2 ^ 40 - d) + 1)⟩ else none
def cubF (r : F) (m : (J F × J F × J F) × J F) : Option (T3 F) :=
  (inverse m.2.v).bind fun k => let p := divI m k; let n := halfN r p; (inverse n.2.v).map fun i => ocubs (divI n i) p
def cellAB (c : Cell) : C2 F × C2 F := chart c.ch (⟨F.affu c.x c.kx, cst 1 0, zr, zr, zr, zr⟩ : J F) ⟨F.affv c.y c.ky, zr, cst 1 0, zr, zr, zr⟩
def cubG (ab : C2 F × C2 F) : Option (T3 F) := cubF r3F (sphND ab)
def cellCubO (c : Cell) : Option (T3 F) := cubG (cellAB c)
end Cert
end
section
namespace Cert
/-- models in three variables -/
def G : Type := F
def G.sc (a : F) (k j : Int) : F := bif decide (j = 0) then a.zm k else t1 a (F.cst k j)
instance : Ar G where
  add := F.add
  sub := F.sub
  mul := t1
  neg := F.neg
  sc := G.sc
  cst := F.cst
  th := thF
  d2 := fun a b c d => t2 a b c d
  d3 := fun a b c d e f => t3 a b c d e f
  d4 := fun a b c d e f g h => t4 a b c d e f g h
  d6 := fun a b c d e f g h i j k l => t6 a b c d e f g h i j k l
  s1 := fun a b c => t2 a F.one (b.neg) c
  s2 := fun a b c d e => t3 a F.one (b.neg) c (d.neg) e
  s3 := fun a b c d e f g => t4 a F.one (b.neg) c (d.neg) e (f.neg) g
open Ar
universe uA
variable {A : Type uA} [Ar A]
structure V3 (A : Type uA) where
  x : A
  y : A
  z : A
def dot (a b : V3 A) : A := d3 a.x b.x a.y b.y a.z b.z
/-- a·b' + a'·b -/
def dot' (a b a' b' : V3 A) : A := d6 a.x b'.x a.y b'.y a.z b'.z a'.x b.x a'.y b.y a'.z b.z
def crs (a b : V3 A) : V3 A := ⟨d2 a.y b.z (-a.z) b.y, d2 a.z b.x (-a.x) b.z, d2 a.x b.y (-a.y) b.x⟩
/-- a × b' + a' × b -/
def crs' (a b a' b' : V3 A) : V3 A :=
  ⟨d4 a.y b'.z (-a.z) b'.y a'.y b.z (-a'.z) b.y, d4 a.z b'.x (-a.x) b'.z a'.z b.x (-a'.x) b.z, d4 a.x b'.y (-a.y) b'.x a'.x b.y (-a'.y) b.x⟩
/-- the powers of s -/
structure Pw (A : Type uA) where
  s1 : A
  s2 : A
  s3 : A
def pws (s : A) : Pw A := let s2 := s * s; ⟨s, s2, s2 * s⟩
/-- value and derivative at s of the polynomial with coefficients f(q_i) -/
def ev4 (p : Pw A) (f : D5 A → A) : List (D5 A) → A
  | [a, b, c, d] => d4 (f a) (cst 1 0) (f b) p.s1 (f c) p.s2 (f d) p.s3
  | _ => zr
def ev4' (p : Pw A) (f : D5 A → A) : List (D5 A) → A
  | [_, b, c, d] => d3 (f b) (cst 1 0) (f c) (sc p.s1 2 0) (f d) (sc p.s2 3 0)
  | _ => zr
def vec (p : Pw A) (f : D5 A → A) (q : T3 A) : V3 A := ⟨ev4 p f q.1, ev4 p f q.2.1, ev4 p f q.2.2⟩
def vec' (p : Pw A) (f : D5 A → A) (q : T3 A) : V3 A := ⟨ev4' p f q.1, ev4' p f q.2.1, ev4' p f q.2.2⟩
structure GM (A : Type uA) where
  g : A
  g' : A
  M : A
  M' : A
/-- g = |Px × Py|², M = E Pyy·n - 2F Pxy·n + G Pxx·n and their derivatives in s -/
def gm (s : A) (q : T3 A) : GM A :=
  let p := pws s
  let a := vec p D5.x q; let b := vec p D5.y q; let a' := vec' p D5.x q; let b' := vec' p D5.y q
  let u := vec p D5.xx q; let v := vec p D5.xy q; let w := vec p D5.yy q
  let u' := vec' p D5.xx q; let v' := vec' p D5.xy q; let w' := vec' p D5.yy q
  let n := crs a b; let n' := crs' a b a' b'
  let E := dot a a; let E' := sc (dot a a') 2 0
  let F2 := sc (dot a b) 2 0; let F2' := sc (dot' a b a' b') 2 0
  let G := dot b b; let G' := sc (dot b b') 2 0
  let l := dot w n; let m := dot v n; let k := dot u n
  let l' := dot' w n w' n'; let m' := dot' v n v' n'; let k' := dot' u n u' n'
  ⟨dot n n, sc (dot n n') 2 0, d3 E l (-F2) m G k, d6 E' l E l' (-F2') m (-F2) m' G' k G k'⟩
/-- 1 - g p² -/
def dfc (g p : A) : A := s1 (cst 1 0) (g * p) p
/-! ## the untrusted guess p -/
def rtS (n x : Nat) : Nat := Nat.div (Nat.add x (Nat.div n x)) 2
def rt4 (n x : Nat) : Nat := rtS n (rtS n (rtS n (rtS n x)))
def nwP (g2 p : F) : F := F.strip (t2 p (F.cst 3 1) (F.neg (t1 (t1 g2 p) p)) p)
def guessP (g : F) : F :=
  let g := g.strip
  let n := (g.c0 L3).toNat
  let p0 : F := F.cst (Nat.div (2 ^ 60) (rt4 n (rt4 n (rt4 n (rt4 n (2 ^ 31))))) : Nat) 40
  let g2 := t1 g (F.cst 1 1)
  nwP g2 (nwP g2 (nwP g2 (nwP g2 p0)))
/-! ## integration -/
/-- a0 + a1 σ + ... + a4 σ⁴ with error er -/
structure Out where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  er : Int
def Out.add (a b : Out) : Out := ⟨Int.add a.a0 b.a0, Int.add a.a1 b.a1, Int.add a.a2 b.a2, Int.add a.a3 b.a3, Int.add a.a4 b.a4, Int.add a.er b.er⟩
/-- coefficient number i -/
def dgt (T i : Nat) : Int := Int.sub (Int.ofNat (Nat.mod (Nat.shiftRight T (Nat.mul 128 i)) (2 ^ 128))) (2 ^ 118)
/-- the slots with even powers u^a v^b, each with 51975 times the integral of u^a v^b over [-1,1]², that is 207900/((a+1)(b+1)) -/
def evens : List (Nat × Nat) := [(0, 207900), (2, 69300), (4, 41580), (6, 29700), (8, 23100), (10, 18900), (42, 69300), (44, 23100), (46, 13860), (48, 9900), (50, 7700), (84, 41580), (86, 13860), (88, 8316), (90, 5940), (126, 29700), (128, 9900), (130, 5940), 
  (168, 23100), (170, 7700), (210, 18900)]
/-- 51975 times the integral over [-1,1]² of the part with σ^k, for i = 441 k -/
def intK (T i : Nat) : List (Nat × Nat) → Int
  | [] => 0
  | (j, w) :: L => Int.add (Int.mul (dgt T (Nat.add i j)) (Int.ofNat w)) (intK T i L)
def upI (a b : Int) : Int := a * b / 2 ^ 40 + 1
def powI (iv : Int) : Nat → Int
  | 0 => iv
  | n + 1 => upI (powI iv n) iv
/-- 2^40 (c^(n+1) - 1), c = 1/(1-d) rounded up -/
def kapp (d : Int) (n : Nat) : Int := powI (2 ^ 80 / (2 ^ 40 - d) + 1) n - 2 ^ 40
def F.sup (a : F) : Nat := Nat.add a.m a.e
/-- s = (m + σ h)/2^20 -/
def sMod (m h : Int) : F := ⟨m * 2 ^ 20 + h * 2 ^ 20 * 2 ^ 56448, (m.natAbs + h.natAbs) * 2 ^ 20, 0⟩
def bindO {β γ : Type} (a : Option β) (f : β → Option γ) : Option γ := match a with | none => none | some q => f q
def roots : List Cell := [⟨0, 1, 0, 2, 1⟩, ⟨1, 1, 0, 2, 1⟩, ⟨2, 1, 0, 1, 0⟩, ⟨3, 1, 0, 1, 0⟩]
def split (c : Cell) (d : Bool) : Cell × Cell :=
  bif d then ({ c with y := 2 * c.y - 1, ky := c.ky + 1 }, { c with y := 2 * c.y + 1, ky := c.ky + 1 })
  else ({ c with x := 2 * c.x - 1, kx := c.kx + 1 }, { c with x := 2 * c.x + 1, kx := c.kx + 1 })
end Cert
end
section
namespace Cert
open Ar
section
universe uA
variable {A : Type uA} [Ar A]
/-- second derivative in s of the polynomial with coefficients f(q_i) -/
def ev4s (p : Pw A) (f : D5 A → A) : List (D5 A) → A
  | [_, _, c, d] => d2 (f c) (cst 2 0) (f d) (sc p.s1 6 0)
  | _ => zr
def vecs (p : Pw A) (f : D5 A → A) (q : T3 A) : V3 A := ⟨ev4s p f q.1, ev4s p f q.2.1, ev4s p f q.2.2⟩
/-- (a·b)'' = a·b'' + a''·b + 2 a'·b' -/
def dots (a b a' b' a2 b2 : V3 A) : A := dot' a b a2 b2 + sc (dot a' b') 2 0
/-- (a × b)'' -/
def crss (a b a' b' a2 b2 : V3 A) : V3 A :=
  ⟨d6 a.y b2.z (-a.z) b2.y a2.y b.z (-a2.z) b.y (sc a'.y 2 0) b'.z (-(sc a'.z 2 0)) b'.y,
   d6 a.z b2.x (-a.x) b2.z a2.z b.x (-a2.x) b.z (sc a'.z 2 0) b'.x (-(sc a'.x 2 0)) b'.z,
   d6 a.x b2.y (-a.y) b2.x a2.x b.y (-a2.y) b.x (sc a'.x 2 0) b'.y (-(sc a'.y 2 0)) b'.x⟩
/-- P_x, P_y, P_xx, P_xy, P_yy -/
structure V5 (A : Type uA) where
  a : V3 A
  b : V3 A
  u : V3 A
  v : V3 A
  w : V3 A
def v5 (p : Pw A) (q : T3 A) : V5 A := ⟨vec p D5.x q, vec p D5.y q, vec p D5.xx q, vec p D5.xy q, vec p D5.yy q⟩
def v5' (p : Pw A) (q : T3 A) : V5 A := ⟨vec' p D5.x q, vec' p D5.y q, vec' p D5.xx q, vec' p D5.xy q, vec' p D5.yy q⟩
def v5s (p : Pw A) (q : T3 A) : V5 A := ⟨vecs p D5.x q, vecs p D5.y q, vecs p D5.xx q, vecs p D5.xy q, vecs p D5.yy q⟩
/-- M'' from the first and second derivatives of its factors -/
def m2F (e l f m g k e' l' f' m' g' k' e2 l2 f2 m2 g2 k2 : A) : A :=
  d6 e2 l e l2 (-f2) m (-f) m2 g2 k g k2 + sc (d3 e' l' (-f') m' g' k') 2 0
def gsF (n n' n2 : V3 A) : A := sc (dot n n2 + dot n' n') 2 0
def m2N (t t' t2 : V5 A) (n n' n2 : V3 A) : A :=
  m2F (dot t.a t.a) (dot t.w n) (sc (dot t.a t.b) 2 0) (dot t.v n) (dot t.b t.b) (dot t.u n)
    (sc (dot t.a t'.a) 2 0) (dot' t.w n t'.w n') (sc (dot' t.a t.b t'.a t'.b) 2 0) (dot' t.v n t'.v n') (sc (dot t.b t'.b) 2 0) (dot' t.u n t'.u n')
    (sc (dot t.a t2.a + dot t'.a t'.a) 2 0) (dots t.w n t'.w n' t2.w n2) (sc (dots t.a t.b t'.a t'.b t2.a t2.b) 2 0) (dots t.v n t'.v n' t2.v n2)
    (sc (dot t.b t2.b + dot t'.b t'.b) 2 0) (dots t.u n t'.u n' t2.u n2)
/-- (g'', M'') -/
def gmsF (t t' t2 : V5 A) (n n' n2 : V3 A) : A × A := (gsF n n' n2, m2N t t' t2 n n' n2)
def gmsV (t t' t2 : V5 A) : A × A := gmsF t t' t2 (crs t.a t.b) (crs' t.a t.b t'.a t'.b) (crss t.a t.b t'.a t'.b t2.a t2.b)
def gmsP (p : Pw A) (q : T3 A) : A × A := gmsV (v5 p q) (v5' p q) (v5s p q)
def gms (s : A) (q : T3 A) : A × A := gmsP (pws s) q
/-- With n0, n1, n2 = M p², M' p², M'' p² and v, z = n0 g' p², n0 g'' p², where p stands for g^(-1/2): the derivative of M² g^(-5/2) is T = u (2 n1 - 5/2 v), u = p n0.
    `a * p * p` and not `a * (p * p)`: where `p` is small, `p * p` would lose digits to rounding. -/
def pt1A (p n0 n1 g1 : A) : A × A × A := let u := p * n0; let v := n0 * g1; (u, v, u * d2 n1 (cst 2 0) v (cst (-5) 1))
def pt1 (t : GM A) (p : A) : A × A × A := pt1A p (t.M * p * p) (t.M' * p * p) (t.g' * p * p)
/-- and the second derivative is T = p (2 (n1 - 5/2 v)² + n0 (2 n2 - 5/2 z) - 15/4 v²) -/
def pt2A (p n0 n1 n2 g1 g2 : A) : A × A × A × A × A :=
  let v := n0 * g1; let z := n0 * g2; let a := d2 n1 (cst 1 0) v (cst (-5) 1)
  (n0, n1, v, z, p * d3 (sc a 2 0) a n0 (d2 n2 (cst 2 0) z (cst (-5) 1)) (sc v (-15) 2) v)
def pt2 (t : GM A) (r : A × A) (p : A) : A × A × A × A × A := pt2A p (t.M * p * p) (t.M' * p * p) (r.2 * p * p) (t.g' * p * p) (r.1 * p * p)
end
/-! ## the checks and the result for one patch -/
/-- what has to be checked, and the enclosure of 51975·2^60 times the integral, from the model `tot` and the bound U of the other errors -/
def outE (kx ky : Nat) (tot : F) (U : Int) : Out :=
  let T := (Int.add tot.c (Int.ofNat L3.H)).toNat
  let z : Int := 2 ^ (Nat.sub 20 (Nat.add kx ky))
  ⟨Int.mul (intK T 0 evens) z, Int.mul (intK T 441 evens) z, Int.mul (intK T 882 evens) z, Int.mul (intK T 1323 evens) z, Int.mul (intK T 1764 evens) z, Int.mul (Int.mul (Int.add U tot.e) 207900) z⟩
def okP (kx ky : Nat) (p : F) (d : Nat) (m : Nat) : Bool :=
  Nat.blt p.m (2 ^ 118) && Nat.blt d (2 ^ 38) && decide ((p.m : Int) < Int.mul 2 (F.c0 L3 p)) && Nat.blt m (2 ^ 118) && Nat.ble (Nat.add kx ky) 20
/-- a b 2^-k, rounded up -/
def upN (k : Nat) (a b : Int) : Int := a * b / 2 ^ k + 1
def c1A (kx ky : Nat) (p : F) (d : Nat) (r : F × F × F) : Option Out :=
  bif okP kx ky p d (Nat.add (Nat.add r.1.m r.2.1.m) r.2.2.m) then
    some (outE kx ky r.2.2 (Int.add (upI (F.sup r.2.2) (kapp d 2)) (upN 81 (F.sup r.1) (Int.mul (Nat.mul 5 (F.sup r.2.1)) (Int.sub (kapp d 3) (kapp d 2))))))
  else none
def c1B (kx ky : Nat) (t : GM G) (p : F) : Option Out := c1A kx ky p (F.sup (dfc (A := G) t.g p)) (pt1 (A := G) t p)
def c1C (kx ky : Nat) (t : GM G) : Option Out := c1B kx ky t (guessP t.g)
/-- the slope on one patch; q is the shape -/
def c1Q (m h : Int) (c : Cell) (q : T3 F) : Option Out := c1C c.kx c.ky (gm (A := G) (sMod m h) q)
def c2A (kx ky : Nat) (p : F) (d : Nat) (r : F × F × F × F × F) : Option Out :=
  bif okP kx ky p d (Nat.add (Nat.add (Nat.add (Nat.add r.1.m r.2.1.m) r.2.2.1.m) r.2.2.2.1.m) r.2.2.2.2.m) then
    some (outE kx ky r.2.2.2.2 (Int.add (upI (F.sup r.2.2.2.2) (kapp d 2)) (upN 122 (F.sup p)
      (Int.add (Int.mul (Nat.add (Nat.mul 40 (Nat.mul (F.sup r.2.1) (F.sup r.2.2.1))) (Nat.mul 10 (Nat.mul (F.sup r.1) (F.sup r.2.2.2.1)))) (Int.sub (kapp d 3) (kapp d 2)))
        (Int.mul (Nat.mul 35 (Nat.mul (F.sup r.2.2.1) (F.sup r.2.2.1))) (Int.sub (kapp d 4) (kapp d 2)))))))
  else none
def c2B (kx ky : Nat) (t : GM G) (r : G × G) (p : F) : Option Out := c2A kx ky p (F.sup (dfc (A := G) t.g p)) (pt2 (A := G) t r p)
def c2C (kx ky : Nat) (t : GM G) (r : G × G) : Option Out := c2B kx ky t r (guessP t.g)
/-- the second derivative -/
def c2Q (m h : Int) (c : Cell) (q : T3 F) : Option Out := c2C c.kx c.ky (gm (A := G) (sMod m h) q) (gms (A := G) (sMod m h) q)
end Cert
end
section
namespace Cert
/-! ## what is asked of the totals -/
def Out.beq (a b : Out) : Bool := decide (a.a0 = b.a0) && decide (a.a1 = b.a1) && decide (a.a2 = b.a2) && decide (a.a3 = b.a3) && decide (a.a4 = b.a4) && decide (a.er = b.er)
/-- the total is negative for all |σ| ≤ 1 -/
def Out.neg (o : Out) : Bool := decide (o.a0 + (o.a1.natAbs + o.a2.toNat + o.a3.natAbs + o.a4.toNat : Nat) + o.er < 0)
/-- it is positive -/
def Out.pos (o : Out) : Bool := Out.neg ⟨-o.a0, -o.a1, -o.a2, -o.a3, -o.a4, o.er⟩
/-! ## all stretches at once -/
/-- i = 0, 1: slope of the energy at (1, s), at (s, 1); i = 2, 3: second derivative at (1, s), at (s, 1) -/
def cQ (i : Nat) (m h : Int) (c : Cell) (q : T3 F) : Option Out := match i with
  | 0 => c1Q m h c (turnT 0 q) | 1 => c1Q m h c (turnT 1 q) | 2 => c2Q m h c (turnT 0 q) | _ => c2Q m h c (turnT 1 q)
/-- a stretch: which mode, centre and half width -/
structure Jb where
  i : Nat
  m : Int
  h : Int
/-- subdivisions of all stretches in one tree: `l L r` = the stretches in L use this patch as it is; `x a b r`, `y a b r` = some stretches cut it; r = the other stretches at the same patch -/
inductive U
  | e
  | l (L : List Nat) (r : U)
  | x (a b r : U)
  | y (a b r : U)
abbrev Res := List (Nat × Out)
def leafs (J : List Jb) (c : Cell) (q : T3 F) : List Nat → Res
  | [] => []
  | j :: L => match J[j]? with
    | none => []
    | some b => match cQ b.i b.m b.h c q with
      | none => []
      | some o => (j, o) :: leafs J c q L
/-- adds the two halves, stretch by stretch -/
def zipA : Res → Res → Res
  | (p, a) :: A, (q, b) :: B => bif Nat.beq p q then (p, a.add b) :: zipA A B else []
  | _, _ => []
def ins (p : Nat × Out) : Res → Res
  | [] => [p]
  | q :: B => bif Nat.blt p.1 q.1 then p :: q :: B else q :: ins p B
def mrg : Res → Res → Res
  | [], B => B
  | p :: A, B => ins p (mrg A B)
def runU (J : List Jb) : U → Cell → Res
  | .e, _ => []
  | .l L r, c => mrg (match cellCubO c with | none => [] | some q => leafs J c q L) (runU J r c)
  | .x a b r, c => mrg (zipA (runU J a (split c false).1) (runU J b (split c false).2)) (runU J r c)
  | .y a b r, c => mrg (zipA (runU J a (split c true).1) (runU J b (split c true).2)) (runU J r c)
def Res.beq : Res → Res → Bool
  | [], [] => true
  | (p, a) :: A, (q, b) :: B => Nat.beq p q && a.beq b && Res.beq A B
  | _, _ => false
/-- the four pieces of the half sphere added up -/
def four (R0 R1 R2 R3 : Res) : Res := zipA (zipA (zipA R0 R1) R2) R3
/-- the totals of the stretches for the i-th derivative -/
def pick (J : List Jb) (i : Nat) : Res → List (Jb × Out)
  | [] => []
  | (j, o) :: R => match J[j]? with
    | none => pick J i R
    | some b => bif Nat.beq b.i i then (b, o) :: pick J i R else pick J i R
/-- the stretches in L follow each other without a gap from a to z, and p holds for each total -/
def linked (p : Out → Bool) : List (Jb × Out) → Int → Int → Bool
  | [], _, _ => false
  | [(b, o)], a, z => decide (b.m - b.h = a) && decide (b.m + b.h = z) && p o && decide (0 < b.h)
  | (b, o) :: x :: L, a, z => decide (b.m - b.h = a) && p o && decide (0 < b.h) && linked p (x :: L) (b.m + b.h) z
end Cert
end
