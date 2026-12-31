/- The formulas of the surface, written once for any arithmetic `Ar`, and one patch of the surface with models. -/
import Fst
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
