/- The program that is checked: whole numbers in, whole numbers out. Only definitions; that its answers mean something about the surface is proved in the other files. -/
section
/- Taylor models with all coefficients packed into one whole number, and the operations on them (definitions only).
   A model (c, m, e) stands for the functions f with |2^40 f - Σ a_i w_i| ≤ e, where c = Σ a_i 2^(128 i), Σ|a_i| ≤ m and w_i is the
   monomial u^(i mod 13) v^(i/13 mod 13) σ^(i/169). -/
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
/-- total degree ≤ 6 in u, v -/
def ko1 : Nat := rep 128 7 + (rep 128 6 <<< 1664) + (rep 128 5 <<< 3328) + (rep 128 4 <<< 4992) + (rep 128 3 <<< 6656) + (rep 128 2 <<< 8320) + (1 <<< 9984)
def L2 : Lv := ⟨169, 28, rep 128 169, ko1⟩
def L3 : Lv := ⟨1521, 140, rep 128 1521, ko1 * rep 21632 5⟩
def Lv.H (l : Lv) : Nat := l.ones <<< 114
def Lv.LM (l : Lv) : Nat := l.ones * (2 ^ 114 - 1)
def Lv.K (l : Lv) : Nat := l.ko * (2 ^ 128 - 1)
def Lv.KH (l : Lv) : Nat := l.ko * (2 ^ 128 - 2 ^ 40)
def Lv.kb (l : Lv) : Nat := l.ko <<< 74
/-- Σ|a_i| packed: T has the slots a_i + 2^114 -/
def absP (l : Lv) (T : Nat) : Nat :=
  let N := l.H - (T &&& l.H)
  (T &&& l.LM) + N - 2 * (T &&& (N - N >>> 114))
/-- from units of 2^-80 to units of 2^-40; slots that are not kept and roundings go into the error -/
def norm (l : Lv) (c : Int) (e : Nat) : F :=
  let T := (c + l.H).toNat
  let A := absP l T
  let k := (A &&& l.K) % (2 ^ 128 - 1)
  ⟨(((T &&& l.KH) >>> 40 : Nat) : Int) - (l.kb : Nat), k / 2 ^ 40 + l.nk, (e + (A % (2 ^ 128 - 1) - k)) / 2 ^ 40 + 1 + l.nk⟩
/-- a model that says nothing -/
def bad : F := ⟨0, 2 ^ 114, 0⟩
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
def sop (l : Lv) (ps : List (F × F)) : F := bif Nat.blt (sm_ ps) (2 ^ 114) then norm l (sc_ ps) (se_ ps) else bad
def F.add (a b : F) : F := ⟨Int.add a.c b.c, Nat.add a.m b.m, Nat.add a.e b.e⟩
def F.sub (a b : F) : F := ⟨Int.sub a.c b.c, Nat.add a.m b.m, Nat.add a.e b.e⟩
def F.neg (a : F) : F := ⟨Int.neg a.c, a.m, a.e⟩
/-- whole multiple -/
def F.zm (a : F) (k : Int) : F := ⟨Int.mul a.c k, Nat.mul a.m k.natAbs, Nat.mul a.e k.natAbs⟩
/-- n 2^-j for 0 ≤ j ≤ 40 -/
def F.cst (n j : Int) : F := bif decide (0 ≤ j) && decide (j ≤ 40) then ⟨n * 2 ^ (40 - j).toNat, n.natAbs * 2 ^ (40 - j).toNat, 0⟩ else bad
end Cert
end
section
namespace Cert
def H2 : Nat := L2.H
def LM2 : Nat := L2.LM
def K2 : Nat := L2.K
def KH2 : Nat := L2.KH
def kb2 : Int := (L2.kb : Nat)
def nk2 : Nat := L2.nk
def BM : Nat := 2 ^ 128 - 1
def E40 : Nat := 2 ^ 40
@[reducible] def absQ (H LM T N : Nat) : Nat := Nat.sub (Nat.add (Nat.land T LM) N) (Nat.mul 2 (Nat.land T (Nat.sub N (Nat.shiftRight N 114))))
@[reducible] def nrA (KH K : Nat) (kb : Int) (nk e T A k : Nat) : F :=
  ⟨Int.sub (Int.ofNat (Nat.shiftRight (Nat.land T KH) 40)) kb, Nat.add (Nat.div k E40) nk, Nat.add (Nat.add (Nat.div (Nat.add e (Nat.sub (Nat.mod A BM) k)) E40) 1) nk⟩
@[reducible] def nrB (KH K : Nat) (kb : Int) (nk e T A : Nat) : F := nrA KH K kb nk e T A (Nat.mod (Nat.land A K) BM)
@[reducible] def nrC (H LM KH K : Nat) (kb : Int) (nk e T : Nat) : F := nrB KH K kb nk e T (absQ H LM T (Nat.sub H (Nat.land T H)))
def norm2 (c : Int) (e : Nat) : F := nrC H2 LM2 KH2 K2 kb2 nk2 e (Int.toNat (Int.add c (Int.ofNat H2)))
def E114 : Nat := 2 ^ 114
@[reducible] def mmp (a b : F) : Nat := Nat.mul (Nat.succ a.m) (Nat.succ b.m)
@[reducible] def eep (a b : F) : Nat := Nat.add (Nat.add (Nat.mul a.m b.e) (Nat.mul b.m a.e)) (Nat.mul a.e b.e)
def q1 (a0 b0 : F) : F := bif Nat.blt (mmp a0 b0) E114 then norm2 (Int.mul a0.c b0.c) (eep a0 b0) else bad
def q2 (a0 b0 a1 b1 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (mmp a1 b1)) E114 then norm2 (Int.add (Int.mul a0.c b0.c) (Int.mul a1.c b1.c)) (Nat.add (eep a0 b0) (eep a1 b1)) else bad
def q3 (a0 b0 a1 b1 a2 b2 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (mmp a2 b2))) E114 then norm2 (Int.add (Int.mul a0.c b0.c) (Int.add (Int.mul a1.c b1.c) (Int.mul a2.c b2.c))) (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (eep a2 b2))) else bad
def q4 (a0 b0 a1 b1 a2 b2 a3 b3 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (Nat.add (mmp a2 b2) (mmp a3 b3)))) E114 then norm2 (Int.add (Int.mul a0.c b0.c) (Int.add (Int.mul a1.c b1.c) (Int.add (Int.mul a2.c b2.c) (Int.mul a3.c b3.c)))) (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (Nat.add (eep a2 b2) (eep a3 b3)))) else bad
def q5 (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (Nat.add (mmp a2 b2) (Nat.add (mmp a3 b3) (mmp a4 b4))))) E114 then norm2 (Int.add (Int.mul a0.c b0.c) (Int.add (Int.mul a1.c b1.c) (Int.add (Int.mul a2.c b2.c) (Int.add (Int.mul a3.c b3.c) (Int.mul a4.c b4.c))))) (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (Nat.add (eep a2 b2) (Nat.add (eep a3 b3) (eep a4 b4))))) else bad
def q6 (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (Nat.add (mmp a2 b2) (Nat.add (mmp a3 b3) (Nat.add (mmp a4 b4) (mmp a5 b5)))))) E114 then norm2 (Int.add (Int.mul a0.c b0.c) (Int.add (Int.mul a1.c b1.c) (Int.add (Int.mul a2.c b2.c) (Int.add (Int.mul a3.c b3.c) (Int.add (Int.mul a4.c b4.c) (Int.mul a5.c b5.c)))))) (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (Nat.add (eep a2 b2) (Nat.add (eep a3 b3) (Nat.add (eep a4 b4) (eep a5 b5)))))) else bad
def H3 : Nat := L3.H
def LM3 : Nat := L3.LM
def K3 : Nat := L3.K
def KH3 : Nat := L3.KH
def kb3 : Int := (L3.kb : Nat)
def nk3 : Nat := L3.nk
def norm3 (c : Int) (e : Nat) : F := nrC H3 LM3 KH3 K3 kb3 nk3 e (Int.toNat (Int.add c (Int.ofNat H3)))
def t1 (a0 b0 : F) : F := bif Nat.blt (mmp a0 b0) E114 then norm3 (Int.mul a0.c b0.c) (eep a0 b0) else bad
def t2 (a0 b0 a1 b1 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (mmp a1 b1)) E114 then norm3 (Int.add (Int.mul a0.c b0.c) (Int.mul a1.c b1.c)) (Nat.add (eep a0 b0) (eep a1 b1)) else bad
def t3 (a0 b0 a1 b1 a2 b2 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (mmp a2 b2))) E114 then norm3 (Int.add (Int.mul a0.c b0.c) (Int.add (Int.mul a1.c b1.c) (Int.mul a2.c b2.c))) (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (eep a2 b2))) else bad
def t4 (a0 b0 a1 b1 a2 b2 a3 b3 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (Nat.add (mmp a2 b2) (mmp a3 b3)))) E114 then norm3 (Int.add (Int.mul a0.c b0.c) (Int.add (Int.mul a1.c b1.c) (Int.add (Int.mul a2.c b2.c) (Int.mul a3.c b3.c)))) (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (Nat.add (eep a2 b2) (eep a3 b3)))) else bad
def t5 (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (Nat.add (mmp a2 b2) (Nat.add (mmp a3 b3) (mmp a4 b4))))) E114 then norm3 (Int.add (Int.mul a0.c b0.c) (Int.add (Int.mul a1.c b1.c) (Int.add (Int.mul a2.c b2.c) (Int.add (Int.mul a3.c b3.c) (Int.mul a4.c b4.c))))) (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (Nat.add (eep a2 b2) (Nat.add (eep a3 b3) (eep a4 b4))))) else bad
def t6 (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (Nat.add (mmp a2 b2) (Nat.add (mmp a3 b3) (Nat.add (mmp a4 b4) (mmp a5 b5)))))) E114 then norm3 (Int.add (Int.mul a0.c b0.c) (Int.add (Int.mul a1.c b1.c) (Int.add (Int.mul a2.c b2.c) (Int.add (Int.mul a3.c b3.c) (Int.add (Int.mul a4.c b4.c) (Int.mul a5.c b5.c)))))) (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (Nat.add (eep a2 b2) (Nat.add (eep a3 b3) (Nat.add (eep a4 b4) (eep a5 b5)))))) else bad
end Cert
end
section
namespace Cert
/-! ## the model arithmetic in two variables -/
def F.one : F := F.cst 1 0
def F.mul (a b : F) : F := q1 a b
/-- exact factor k 2^-j -/
def F.sc (a : F) (k j : Int) : F := bif decide (j = 0) then a.zm k else q1 a (F.cst k j)
universe uA
class Ar (A : Type uA) extends Add A, Sub A, Mul A, Neg A where
  sc : A → Int → Int → A       -- x k 2^-j
  cst : Int → Int → A          -- n 2^-j
  d2 : A → A → A → A → A       -- a b + c d, rounded once
  d3 : A → A → A → A → A → A → A
  d4 : A → A → A → A → A → A → A → A → A
  d5 : A → A → A → A → A → A → A → A → A → A → A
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
  d2 := fun a b c d => q2 a b c d
  d3 := fun a b c d e f => q3 a b c d e f
  d4 := fun a b c d e f g h => q4 a b c d e f g h
  d5 := fun a b c d e f g h i j => q5 a b c d e f g h i j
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
def C2.add (a b : C2 A) : C2 A := ⟨a.re + b.re, a.im + b.im⟩
def C2.sub (a b : C2 A) : C2 A := ⟨a.re - b.re, a.im - b.im⟩
def C2.mul (a b : C2 A) : C2 A := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def C2.mi (a : C2 A) : C2 A := ⟨-a.im, a.re⟩              -- times i
def C2.half (a : C2 A) : C2 A := ⟨a.re.sc 1 1, a.im.sc 1 1⟩
instance : Add (C2 A) := ⟨C2.add⟩
instance : Sub (C2 A) := ⟨C2.sub⟩
instance : Mul (C2 A) := ⟨C2.mul⟩
/-- Re(a conj b) -/
def dotC (a b : C2 A) : J A := a.re * b.re + a.im * b.im
/-- homogeneous coordinates z = a/b of the four pieces of the half sphere -/
def chart (k : Nat) (x y : J A) : C2 A × C2 A :=
  let o := J.cst (cst 1 0 : A); let z := J.cst (zr : A)
  if k = 0 then (⟨x, y⟩, ⟨o, z⟩) else if k = 1 then (⟨o, z⟩, ⟨x, y⟩) else
    let q := x.sc 2 0 + ((o - x) * (o + y * y)).sc 1 1
    (if k = 2 then ⟨q, z⟩ else ⟨z, q⟩, ⟨o, -y⟩)
/-- numerators A1,A2,A3 and denominator C of Psi, times |b|^8; r = sqrt 3 -/
def psiND (r : A) (ab : C2 A × C2 A) : (J A × J A × J A) × J A :=
  let a := ab.1; let b := ab.2
  let a2 := a * a; let b2 := b * b; let p := a * b
  let a4 := a2 * a2; let b4 := b2 * b2; let q := p * p
  let r2 := J.cst (sc r 2 0)
  let m : C2 A := ⟨q.re * r2, q.im * r2⟩
  let df := a4 - b4
  let d := df + m; let ds := df - m
  let n1 := (p * (a2 - b2)).mi; let n2 := p * (a2 + b2); let n3 := ((a4 + b4).mi).half
  let dd := dotC d d; let nd := dotC n3 d
  ((dotC n1 d, dotC n2 d, nd + dd.sc 1 1),
   (dotC n1 n1 + dotC n2 n2 + dotC n3 n3).sc 1 1 - (dotC ds d).sc 1 3 + nd + dd.sc 1 2)
/-- numerators of the sphere point (X,Y,Z) and |a|²+|b|² -/
def sphND (ab : C2 A × C2 A) : (J A × J A × J A) × J A :=
  let a := ab.1; let b := ab.2
  let aa := dotC a a; let bb := dotC b b
  (((dotC a b).sc 2 0, (a.im * b.re - a.re * b.im).sc 2 0, bb - aa), aa + bb)
/-- coefficients (times 2^16) of the nine coordinate functions of C1, C2, C3 on the 16 monomials of `monos`; from coeffs.txt -/
def corrM : List (List Int) := [
  [0, 0, 326986, -87566, 0, 0, -179674, 165492, 26055, 0, 0, -289105, 0, 0, -258214, -21280],
  [0, 0, -165492, 26055, 0, 0, 21280, 326986, 87566, 0, 0, -258214, 0, 0, 289105, -179674],
  [0, -163951, 0, 0, -102621, 356746, 0, 0, 0, -196302, 0, 0, 102621, 356746, 0, 0],
  [0, 0, 215210, -1024947, 0, 0, 1212, 26714, 208950, 0, 0, -475, 0, 0, -380205, -24461],
  [0, 0, 26714, -208950, 0, 0, -24461, -215210, -1024947, 0, 0, 380205, 0, 0, -475, -1212],
  [627305, 0, 0, 0, -1018306, 116527, 0, 0, 0, 0, -155853, 0, -1018306, -116527, 0, 0],
  [0, 0, 760802, 180925, 0, 0, -327017, 80765, -41700, 0, 0, 353266, 0, 0, -203451, 132043],
  [0, 0, -80765, -41700, 0, 0, -132043, 760802, -180925, 0, 0, -203451, 0, 0, -353266, -327017],
  [0, -374506, 0, 0, 18897, 127496, 0, 0, 0, -189736, 0, 0, -18897, 127496, 0, 0]]
/-- the five derivatives x,y,xx,xy,yy of one coordinate function -/
structure D5 (A : Type uA) where
  x : A
  y : A
  xx : A
  xy : A
  yy : A
def J.d5 (a : J A) : D5 A := ⟨a.x, a.y, a.xx, a.xy, a.yy⟩
/-- 1, Z, Y, YZ, YY, YYZ, YYY, X, XZ, XY, XYZ, XYY, XX, XXZ, XXY, XXX -/
def monos (X Y Z : J A) : List (J A) :=
  let yz := Y * Z; let yy := Y * Y; let xz := X * Z; let xy := X * Y; let xx := X * X
  [J.cst (cst 1 0), Z, Y, yz, yy, yy * Z, yy * Y, X, xz, xy, xy * Z, xy * Y, xx, xx * Z, xx * Y, xx * X]
/-- whole-number combination -/
def lin0 (f : D5 A → A) : List Int → List (D5 A) → A
  | c :: cs, m :: ms => bif decide (c = 0) then lin0 f cs ms else sc (f m) c 0 + lin0 f cs ms
  | _, _ => zr
def lin (f : D5 A → A) (cs : List Int) (ms : List (D5 A)) : A := sc (lin0 f cs ms) 1 16
def linD (cs : List Int) (ms : List (D5 A)) : D5 A := ⟨lin D5.x cs ms, lin D5.y cs ms, lin D5.xx cs ms, lin D5.xy cs ms, lin D5.yy cs ms⟩
def D5.sub (a b : D5 A) : D5 A := ⟨a.x - b.x, a.y - b.y, a.xx - b.xx, a.xy - b.xy, a.yy - b.yy⟩
/-- a coordinate function as polynomial in s: Psi, C1, C2, C3 -/
structure Cub (A : Type uA) where
  q0 : D5 A
  q1 : D5 A
  q2 : D5 A
  q3 : D5 A
def cubs (psi : J A × J A × J A) (XYZ : J A × J A × J A) : Cub A × Cub A × Cub A :=
  let ms := (monos XYZ.1 XYZ.2.1 XYZ.2.2).map J.d5
  let c := fun i => linD (corrM.getD i []) ms
  (⟨psi.1.d5, c 0, c 3, c 6⟩, ⟨psi.2.1.d5, c 1, c 4, c 7⟩, ⟨psi.2.2.d5, c 2, c 5, c 8⟩)
/-- 6 (y, x, -ζ) times 2^16 on the 16 monomials of `monos` -/
def bM : List (List Int) := [[0, 0, 393216], [0, 0, 0, 0, 0, 0, 0, 393216], [0, -393216]]
def D5.sc (a : D5 A) (k j : Int) : D5 A := ⟨Ar.sc a.x k j, Ar.sc a.y k j, Ar.sc a.xx k j, Ar.sc a.xy k j, Ar.sc a.yy k j⟩
/-- the six coefficients of (1 - s²)(q0 + (3s/2) q1 + (3s/2)² q2 + (3s/2)³ q3) + s⁵ b -/
def oneOf (c : Cub A) (b : D5 A) : List (D5 A) :=
  let a1 := c.q1.sc 3 1; let a2 := c.q2.sc 9 2; let a3 := c.q3.sc 27 3
  [c.q0, a1, a2.sub c.q0, a3.sub a1, a2.sc (-1) 0, b.sub a3]
abbrev T3 (A : Type uA) := List (D5 A) × List (D5 A) × List (D5 A)
def ocubs (psi XYZ : J A × J A × J A) : T3 A :=
  let c := cubs psi XYZ
  let ms := (monos XYZ.1 XYZ.2.1 XYZ.2.2).map J.d5
  (oneOf c.1 (linD (bM.getD 0 []) ms), oneOf c.2.1 (linD (bM.getD 1 []) ms), oneOf c.2.2 (linD (bM.getD 2 []) ms))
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
def F.affv (n : Int) (k : Nat) : F := bif Nat.ble k 40 then ⟨n * 2 ^ (40 - k) + 2 ^ (40 - k) * 2 ^ 1664, (n.natAbs + 1) * 2 ^ (40 - k), 0⟩ else bad
/-- the square root of 3 -/
def r3F : F := ⟨1904410002820, 1904410002820, 1⟩
def F.strip (t : F) : F := ⟨t.c, t.m, 0⟩
/-- constant coefficient times 2^40 -/
def F.c0 (l : Lv) (f : F) : Int := ((((f.c + l.H).toNat % 2 ^ 128 : Nat)) : Int) - 2 ^ 114
def nwt (f q : F) : F := (q * s1 (cst 2 0) f q).strip
/-- 1/f; the guess q is only checked: |1 - f q| ≤ d -/
def inverse (f : F) : Option F :=
  let g := f.strip
  let q := nwt g (nwt g (nwt g (F.cst (2 ^ 80 / f.c0 L2) 40)))
  let r := s1 (cst 1 0) f q
  let d := r.m + r.e
  bif Nat.blt d (2 ^ 38) then some ⟨q.c, q.m, q.e + ((q.m + q.e) * d / (2 ^ 40 - d) + 1)⟩ else none
def cubF (n m : (J F × J F × J F) × J F) : Option (T3 F) :=
  match inverse n.2.v with
  | none => none
  | some i => match inverse m.2.v with
    | none => none
    | some k => some (ocubs (n.1.1.div n.2 i, n.1.2.1.div n.2 i, n.1.2.2.div n.2 i) (m.1.1.div m.2 k, m.1.2.1.div m.2 k, m.1.2.2.div m.2 k))
def cellAB (c : Cell) : C2 F × C2 F := chart c.ch (⟨F.affu c.x c.kx, cst 1 0, zr, zr, zr, zr⟩ : J F) ⟨F.affv c.y c.ky, zr, cst 1 0, zr, zr, zr⟩
def cubG (ab : C2 F × C2 F) : Option (T3 F) := cubF (psiND r3F ab) (sphND ab)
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
  d2 := fun a b c d => t2 a b c d
  d3 := fun a b c d e f => t3 a b c d e f
  d4 := fun a b c d e f g h => t4 a b c d e f g h
  d5 := fun a b c d e f g h i j => t5 a b c d e f g h i j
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
/-- the powers of s, and i s^(i-1) -/
structure Pw (A : Type uA) where
  s1 : A
  s2 : A
  s3 : A
  s4 : A
  s5 : A
def pws (s : A) : Pw A := let s2 := s * s; let s4 := s2 * s2; ⟨s, s2, s2 * s, s4, s4 * s⟩
/-- value and derivative at s of the polynomial with coefficients f(q_i) -/
def ev6 (p : Pw A) (f : D5 A → A) : List (D5 A) → A
  | [a, b, c, d, e, g] => d6 (f a) (cst 1 0) (f b) p.s1 (f c) p.s2 (f d) p.s3 (f e) p.s4 (f g) p.s5
  | _ => zr
def ev6' (p : Pw A) (f : D5 A → A) : List (D5 A) → A
  | [_, b, c, d, e, g] => d5 (f b) (cst 1 0) (f c) (sc p.s1 2 0) (f d) (sc p.s2 3 0) (f e) (sc p.s3 4 0) (f g) (sc p.s4 5 0)
  | _ => zr
def vec (p : Pw A) (f : D5 A → A) (q : T3 A) : V3 A := ⟨ev6 p f q.1, ev6 p f q.2.1, ev6 p f q.2.2⟩
def vec' (p : Pw A) (f : D5 A → A) (q : T3 A) : V3 A := ⟨ev6' p f q.1, ev6' p f q.2.1, ev6' p f q.2.2⟩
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
/-- the two parts of the derivative of M² g^(-5/2); p stands for g^(-1/2) -/
def parts (t : GM A) (p : A) : A × A :=
  let p2 := p * p; let n0 := t.M * p2; let n1 := t.M' * p2; let g1 := t.g' * p2
  (p * sc (n0 * n1) 2 0, p * sc ((n0 * n0) * g1) (-5) 1)
/-- 1 - g p² -/
def dfc (g p : A) : A := s1 (cst 1 0) g (p * p)

/-! ## the untrusted guess p -/
def rtS (n x : Nat) : Nat := Nat.div (Nat.add x (Nat.div n x)) 2
def rt4 (n x : Nat) : Nat := rtS n (rtS n (rtS n (rtS n x)))
def nwP (g2 p : F) : F := F.strip (t2 p (F.cst 3 1) (F.neg (t1 (t1 g2 p) p)) p)
def guessP (g : F) : F :=
  let g := g.strip
  let n := (g.c0 L3).toNat
  let p0 : F := F.cst (Nat.div (2 ^ 60) (rt4 n (rt4 n (rt4 n (rt4 n (2 ^ 31))))) : Nat) 40
  let g2 := t1 g (F.cst 1 1)
  nwP g2 (nwP g2 (nwP g2 p0))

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
def dgt (T i : Nat) : Int := Int.sub (Int.ofNat (Nat.mod (Nat.shiftRight T (Nat.mul 128 i)) (2 ^ 128))) (2 ^ 114)
/-- 315 times the integral over [-1,1]² of the part with σ^k; 1260 = 4·315 -/
def intK (T i : Nat) : Int :=
  Int.add (Int.mul 1260 (dgt T i)) (Int.add (Int.mul 420 (Int.add (dgt T (Nat.add i 2)) (dgt T (Nat.add i 26)))) (Int.add (Int.mul 252 (Int.add (dgt T (Nat.add i 4)) (dgt T (Nat.add i 52))))
    (Int.add (Int.mul 180 (Int.add (dgt T (Nat.add i 6)) (dgt T (Nat.add i 78)))) (Int.add (Int.mul 140 (dgt T (Nat.add i 28))) (Int.mul 84 (Int.add (dgt T (Nat.add i 30)) (dgt T (Nat.add i 54))))))))
def upI (a b : Int) : Int := a * b / 2 ^ 40 + 1
def powI (iv : Int) : Nat → Int
  | 0 => iv
  | n + 1 => upI (powI iv n) iv
/-- 2^40 (c^(n+1) - 1), c = 1/(1-d) rounded up -/
def kapp (d : Int) (n : Nat) : Int := powI (2 ^ 80 / (2 ^ 40 - d) + 1) n - 2 ^ 40
def F.sup (a : F) : Nat := Nat.add a.m a.e
/-- s = (m + σ h)/2^20 -/
def sMod (m h : Int) : F := ⟨m * 2 ^ 20 + h * 2 ^ 20 * 2 ^ 21632, (m.natAbs + h.natAbs) * 2 ^ 20, 0⟩
/-- one accepted patch: everything that has to be checked, and the enclosure of 315·2^60 times the integral.
    d bounds 2^40 |1 - g p²|; r are the two parts of the derivative -/
def cell3 (kx ky : Nat) (p : F) (d : Nat) (r : F × F) : Option Out :=
  bif Nat.blt p.m (2 ^ 114) && Nat.blt d (2 ^ 38) && decide ((p.m : Int) < Int.mul 2 (F.c0 L3 p)) && Nat.blt (Nat.add r.1.m r.2.m) (2 ^ 114) && Nat.ble (Nat.add kx ky) 20 then
    let tot : F := F.add r.1 r.2
    let T := (Int.add tot.c (Int.ofNat L3.H)).toNat
    let z : Int := 2 ^ (Nat.sub 20 (Nat.add kx ky))
    let er := Int.add (Int.add (upI (F.sup r.1) (kapp d 2)) (upI (F.sup r.2) (kapp d 3))) tot.e
    some ⟨Int.mul (intK T 0) z, Int.mul (intK T 169) z, Int.mul (intK T 338) z, Int.mul (intK T 507) z, Int.mul (intK T 676) z, Int.mul (Int.mul er 1260) z⟩
  else none
def cell2 (kx ky : Nat) (t : GM G) (p : F) : Option Out := cell3 kx ky p (F.sup (dfc (A := G) t.g p)) (parts (A := G) t p)
def cellG (kx ky : Nat) (t : GM G) : Option Out := cell2 kx ky t (guessP t.g)
def cellQ (m h : Int) (c : Cell) (q : T3 F) : Option Out := cellG c.kx c.ky (gm (A := G) (sMod m h) q)
def bindO {β γ : Type} (a : Option β) (f : β → Option γ) : Option γ := match a with | none => none | some q => f q
def cell1 (m h : Int) (c : Cell) : Option Out := bindO (cellCubO c) (cellQ m h c)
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
def ev6s (p : Pw A) (f : D5 A → A) : List (D5 A) → A
  | [_, _, c, d, e, g] => d4 (f c) (cst 2 0) (f d) (sc p.s1 6 0) (f e) (sc p.s2 12 0) (f g) (sc p.s3 20 0)
  | _ => zr
def vecs (p : Pw A) (f : D5 A → A) (q : T3 A) : V3 A := ⟨ev6s p f q.1, ev6s p f q.2.1, ev6s p f q.2.2⟩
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
/-- the three parts of the second derivative of M² g^(-5/2) -/
def pq3 (p n0 n1 n2 g1 g2 : A) : A × A × A :=
  (p * sc (d2 n1 n1 n0 n2) 2 0, p * d2 (n0 * n1) (sc g1 (-10) 0) (n0 * n0) (sc g2 (-5) 1), p * sc ((n0 * n0) * (g1 * g1)) 35 2)
def pt3' (t : GM A) (r : A × A) (p p2 : A) : A × A × A := pq3 p (t.M * p2) (t.M' * p2) (r.2 * p2) (t.g' * p2) (r.1 * p2)
def pt3 (t : GM A) (r : A × A) (p : A) : A × A × A := pt3' t r p (p * p)
/-- only g and M -/
def g0V (t : V5 A) (n : V3 A) : A × A := (dot n n, d3 (dot t.a t.a) (dot t.w n) (-(sc (dot t.a t.b) 2 0)) (dot t.v n) (dot t.b t.b) (dot t.u n))
def g0W (t : V5 A) : A × A := g0V t (crs t.a t.b)
def gm0 (s : A) (q : T3 A) : A × A := g0W (v5 (pws s) q)
def p0F (p n : A) : A := p * (n * n)
/-- M² g^(-5/2) with p for g^(-1/2) -/
def part0 (M p : A) : A := p0F p (M * (p * p))
end
/-! ## the checks and the result for one patch -/
/-- what has to be checked, and the enclosure of 315·2^60 times the integral, from the model `tot` and the bound U of the other errors -/
def outE (kx ky : Nat) (tot : F) (U : Int) : Out :=
  let T := (Int.add tot.c (Int.ofNat L3.H)).toNat
  let z : Int := 2 ^ (Nat.sub 20 (Nat.add kx ky))
  ⟨Int.mul (intK T 0) z, Int.mul (intK T 169) z, Int.mul (intK T 338) z, Int.mul (intK T 507) z, Int.mul (intK T 676) z, Int.mul (Int.mul (Int.add U tot.e) 1260) z⟩
def okP (kx ky : Nat) (p : F) (d : Nat) (m : Nat) : Bool :=
  Nat.blt p.m (2 ^ 114) && Nat.blt d (2 ^ 38) && decide ((p.m : Int) < Int.mul 2 (F.c0 L3 p)) && Nat.blt m (2 ^ 114) && Nat.ble (Nat.add kx ky) 20
def c2A (kx ky : Nat) (p : F) (d : Nat) (r : F × F × F) : Option Out :=
  bif okP kx ky p d (Nat.add (Nat.add r.1.m r.2.1.m) r.2.2.m) then
    some (outE kx ky (F.add (F.add r.1 r.2.1) r.2.2) (Int.add (Int.add (upI (F.sup r.1) (kapp d 2)) (upI (F.sup r.2.1) (kapp d 3))) (upI (F.sup r.2.2) (kapp d 4))))
  else none
def c2B (kx ky : Nat) (t : GM G) (r : G × G) (p : F) : Option Out := c2A kx ky p (F.sup (dfc (A := G) t.g p)) (pt3 (A := G) t r p)
def c2C (kx ky : Nat) (t : GM G) (r : G × G) : Option Out := c2B kx ky t r (guessP t.g)
def c2Q (m h : Int) (c : Cell) (q : T3 F) : Option Out := c2C c.kx c.ky (gm (A := G) (sMod m h) q) (gms (A := G) (sMod m h) q)
/-- second derivative -/
def cellS (m h : Int) (c : Cell) : Option Out := bindO (cellCubO c) (c2Q m h c)
def c0A (kx ky : Nat) (p : F) (d : Nat) (r : F) : Option Out :=
  bif okP kx ky p d r.m then some (outE kx ky r (upI (F.sup r) (kapp d 2))) else none
def c0B (kx ky : Nat) (t : G × G) (p : F) : Option Out := c0A kx ky p (F.sup (dfc (A := G) t.1 p)) (part0 (A := G) t.2 p)
def c0C (kx ky : Nat) (t : G × G) : Option Out := c0B kx ky t (guessP t.1)
def c0Q (m h : Int) (c : Cell) (q : T3 F) : Option Out := c0C c.kx c.ky (gm0 (A := G) (sMod m h) q)
/-- the energy itself -/
def cellZ (m h : Int) (c : Cell) : Option Out := bindO (cellCubO c) (c0Q m h c)
/-- the i-th derivative -/
def cellI (i : Nat) (m h : Int) (c : Cell) : Option Out := match i with | 0 => cellZ m h c | 1 => cell1 m h c | _ => cellS m h c
end Cert
end
section
namespace Cert
/-! ## what is asked of the totals -/
def Out.beq (a b : Out) : Bool := decide (a.a0 = b.a0) && decide (a.a1 = b.a1) && decide (a.a2 = b.a2) && decide (a.a3 = b.a3) && decide (a.a4 = b.a4) && decide (a.er = b.er)
/-- the total is negative for all |σ| ≤ 1 -/
def Out.neg (o : Out) : Bool := decide (o.a0 + (o.a1.natAbs + o.a2.natAbs + o.a3.natAbs + o.a4.natAbs : Nat) + o.er < 0)
/-- the total stays below 2 · 7.71 · 3.14159265 -/
def Out.low (o : Out) : Bool := decide ((o.a0 + (o.a1.natAbs + o.a2.natAbs + o.a3.natAbs + o.a4.natAbs : Nat) + o.er) * 10 ^ 10 ≤ 315 * 2 ^ 60 * (2 * 771 * 314159265))
/-! ## all stretches at once -/
/-- the part of a patch that depends on the stretch; q is the shape -/
def cQ (i : Nat) (m h : Int) (c : Cell) (q : T3 F) : Option Out := match i with | 0 => c0Q m h c q | 1 => cellQ m h c q | _ => c2Q m h c q
/-- a stretch: which derivative, centre and half width -/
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
