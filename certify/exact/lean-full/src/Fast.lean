/- Executable checker, phase 2: fast bivariate Taylor models `F` (37-bit coefficients) and the generic formulas. -/
import Cell
namespace Cert
/-! ## models -/
abbrev NDEG : Nat := 6       -- total degree kept in the two cell variables
abbrev SDEG : Nat := 6       -- powers sigma^0..sigma^(SDEG-1) kept as polynomials, higher ones only bounded
abbrev CB : Nat := 37        -- coefficient bits
/-- f(u,v) = 2^-s (Σ c_dj u^(d-j) v^j + error), |error| ≤ e; the coefficient c_dj is stored as c[d(d+1)/2+j] = c_dj + 2^40,
    a natural number below 2^63, which Lean keeps unboxed -/
structure F where
  deg : Nat
  c : Array Nat
  e : Nat
  s : Int
deriving Inhabited
abbrev bias : Int64 := 1099511627776
@[inline] def dec (x : Nat) : Int64 := x.toUInt64.toInt64 - bias
@[inline] def enc (x : Int64) : Nat := (x + bias).toUInt64.toNat
@[inline] def tri (d : Nat) : Nat := d * (d + 1) / 2
/-- |x| -/
@[inline] def abs64 (x : Int64) : Nat := if x < 0 then (-x).toUInt64.toNat else x.toUInt64.toNat
/-- largest |coefficient|, sum of the |coefficients| -/
def amaxG (a : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | n + 1, i, m => amaxG a n (i + 1) (max m (abs64 (dec a[i]!)))
def amax (a : Array Nat) : Nat := amaxG a a.size 0 0
/-- Σ of n |coefficients| from index i on -/
def rowSum (a : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | n + 1, i, x => rowSum a n (i + 1) (x + abs64 (dec a[i]!))
def asum (a : Array Nat) : Nat := rowSum a a.size 0 0
def max64G (a : Array Int64) : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | n + 1, i, m => max64G a n (i + 1) (max m (abs64 a[i]!))
def max64 (a : Array Int64) : Nat := max64G a a.size 0 0
def sum64G (a : Array Int64) : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | n + 1, i, m => sum64G a n (i + 1) (m + abs64 a[i]!)
def sum64 (a : Array Int64) : Nat := sum64G a a.size 0 0
def F.supI (a : F) : Nat := asum a.c + a.e
def F.isZ (a : F) : Bool := a.e == 0 && amax a.c == 0
/-- pure error: |f| ≤ x 2^-s -/
def F.pure (x : Nat) (s : Int) : F := ⟨0, #[2 ^ 40], x, s⟩
def F.zero : F := F.pure 0 0
def F.err (x : Nat) (s : Int) : F := let k := blen x - CB; if k = 0 then F.pure x s else F.pure (x / 2 ^ k + 1) (s - k)
def F.mulB (a b : F) : F := if a.isZ || b.isZ then F.zero else F.err (a.supI * b.supI) (a.s + b.s)
def F.crush (a : F) : F := if a.isZ then F.zero else F.err a.supI a.s

/-- floor (x y / 2^18) up to one unit -/
@[inline] def m18 (x y : Int64) : Int64 := (x >>> 18) * y + (((x &&& 262143) * y) >>> 18)
@[specialize] def dotG (a b : Array Nat) : Nat → Nat → Nat → Int64 → Int64
  | 0, _, _, acc => acc
  | n + 1, ia, ib, acc => dotG a b n (ia + 1) (ib - 1) (acc + m18 (dec a[ia]!) (dec b[ib]!))
/-- Σ over p = lo, lo+1, ... (cnt terms) of the row products -/
def coefG (a b : Array Nat) (d k : Nat) : Nat → Nat → Int64 → Int64
  | 0, _, acc => acc
  | n + 1, p, acc =>
    let q := d - p
    let i0 := k - q
    coefG a b d k n (p + 1) (dotG a b (min p k + 1 - i0) (tri p + i0) (tri q + (k - i0)) acc)
def rowG (a b : Array Nat) (da db d : Nat) : Nat → Nat → Array Int64 → Array Int64
  | 0, _, r => r
  | n + 1, k, r => rowG a b da db d n (k + 1) (r.push (coefG a b d k (min d da + 1 - (d - db)) (d - db) 0))
def mulG (a b : Array Nat) (da db : Nat) : Nat → Nat → Array Int64 → Array Int64
  | 0, _, r => r
  | n + 1, d, r => mulG a b da db n (d + 1) (rowG a b da db d (d + 1) 0 r)
/-- Σ_{p+q>N} (row sum p)(row sum q) -/
def tailG (a b : Array Nat) (db N : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | n + 1, p, x =>
    let q0 := min (N + 1 - p) (db + 1)
    let y := if q0 ≤ db then rowSum a (p + 1) (tri p) 0 * rowSum b (tri (db + 1) - tri q0) (tri q0) 0 else 0
    tailG a b db N n (p + 1) (x + y)
/-- rounding to nearest units of 2^k; second component = exact sum of the |rounding defects| -/
def rnd (a : Array Int64) (kk half : Int64) : Nat → Nat → Array Nat → Nat → Array Nat × Nat
  | 0, _, r, d => (r, d)
  | n + 1, i, r, d =>
    let x := a[i]!
    let y := (x + half) >>> kk
    rnd a kk half n (i + 1) (r.push (enc y)) (d + abs64 (x - (y <<< kk)))
/-- a·2^-s with error e, rounded to units of 2^(k-s) -/
def rshift (deg : Nat) (a : Array Int64) (e : Nat) (s : Int) (k : Nat) : F :=
  if k = 0 then ⟨deg, a.map enc, e, s⟩
  else if k ≤ 50 && max64 a < 2 ^ 62 then
    let r := rnd a (Int64.ofNat k) (Int64.ofNat (2 ^ (k - 1))) a.size 0 (Array.mkEmpty a.size) 0
    ⟨deg, r.1, (e + r.2) / 2 ^ k + 1, s - k⟩
  else F.pure ((sum64 a + e) / 2 ^ k + 1) (s - k)
/-- coefficients a·2^-s with error e, brought to CB bits -/
def pack (deg : Nat) (a : Array Int64) (e : Nat) (s : Int) : F :=
  rshift deg a e s (blen (max (max64 a) (e / 2 ^ 20)) - CB)
/-- the same function at the finer scale 2^-(s+k): all coefficients times 2^k, if that is possible without overflow -/
def F.lsh (t : F) (k : Nat) : F :=
  if amax t.c * 2 ^ k < 2 ^ 61 && k < 62 then
    let m := Int64.ofNat (2 ^ k); ⟨t.deg, t.c.map (fun x => enc (dec x * m)), t.e * 2 ^ k, t.s + k⟩
  else F.pure (t.supI * 2 ^ k) (t.s + k)
/-- exact left shift or rounding to scale s -/
def F.al (t : F) (s : Int) : F :=
  if t.s = s then t
  else if t.s ≤ s then t.lsh (s - t.s).toNat
  else rshift t.deg (t.c.map dec) t.e t.s (t.s - s).toNat
def F.nrm (a : F) : F := let k := blen (amax a.c); if k + 4 < CB then a.lsh (CB - k) else a
/-- the general case of `mul` -/
def F.mul1 (a b : F) : F :=
  if amax a.c ≤ 2 ^ 37 && amax b.c ≤ 2 ^ 37 && a.c.size == tri (a.deg + 1) && b.c.size == tri (b.deg + 1) then
    let dm := min NDEG (a.deg + b.deg)
    let r := mulG a.c b.c a.deg b.deg (dm + 1) 0 (Array.mkEmpty (tri (dm + 1)))
    let e := (asum a.c * b.e + asum b.c * a.e + a.e * b.e + tailG a.c b.c b.deg NDEG (a.deg + 1) 0 0) / 2 ^ 18 + 1 + 2048
    pack dm r e (a.s + b.s - 18)
  else F.mulB a b
def F.mul (a b : F) : F := if amax a.c = 0 || amax b.c = 0 then F.mulB a b else F.mul1 a.nrm b.nrm
@[specialize] def zipA (f : Int64 → Int64 → Int64) (a b : Array Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, r => r
  | n + 1, i, r => zipA f a b n (i + 1) (r.push (enc (f (dec (a.getD i (2 ^ 40))) (dec (b.getD i (2 ^ 40))))))
def F.bits (t : F) : Nat := blen (max (amax t.c) (t.e / 2 ^ 20))
def F.scale (a b : F) : Int :=
  min (min (a.s + (CB - 1 : Nat) - (a.bits : Int)) (b.s + (CB - 1 : Nat) - (b.bits : Int))) (max a.s b.s)
/-- f = + or - ; a, b of the same scale -/
@[inline] def F.zip (f : Int64 → Int64 → Int64) (a b : F) : F :=
  if amax a.c < 2 ^ 61 && amax b.c < 2 ^ 61 then
    let n := max a.c.size b.c.size
    ⟨max a.deg b.deg, zipA f a.c b.c n 0 (Array.mkEmpty n), a.e + b.e, a.s⟩
  else F.pure (a.supI + b.supI) a.s
def F.neg (t : F) : F := F.zip (· - ·) (F.pure 0 t.s) t
def F.add (a b : F) : F := if b.isZ then a else if a.isZ then b else let s := F.scale a b; F.zip (· + ·) (a.al s) (b.al s)
def F.sub (a b : F) : F := if b.isZ then a else if a.isZ then b.neg else let s := F.scale a b; F.zip (· - ·) (a.al s) (b.al s)
/-- exact factor k 2^-j -/
def F.sc (t : F) (k j : Int) : F :=
  if k = 0 then F.zero else if k = 1 then { t with s := t.s + j }
  else if amax t.c * k.natAbs < 2 ^ 62 && k.natAbs < 2 ^ 62 then
    let kk := Int64.ofInt k
    pack t.deg (t.c.map (fun x => dec x * kk)) (t.e * k.natAbs) (t.s + j)
  else F.err (t.supI * k.natAbs) (t.s + j)
/-- exact constant n 2^-s -/
def F.cst (n s : Int) : F := if n.natAbs < 2 ^ 62 then ⟨0, #[enc (Int64.ofInt n)], 0, s⟩ else F.err n.natAbs s
/-- a number ≥ x 2^k, x ≥ 0;  a number ≤ x 2^k, > x 2^k - 1 -/
def upT (x k : Int) : Int := if 0 ≤ k then x * 2 ^ k.toNat else x / 2 ^ (-k).toNat + 1
def dnT (x k : Int) : Int := if 0 ≤ k then x * 2 ^ k.toNat else x / 2 ^ (-k).toNat
def F.supQ (t : F) (q : Int) : Int := upT t.supI (q - t.s)
def F.strip (t : F) : F := { t with e := 0 }

/-! ## generic arithmetic -/
universe uA
class Ar (A : Type uA) extends Add A, Sub A, Mul A, Neg A where
  sc : A → Int → Int → A       -- x k 2^-j
  cst : Int → Int → A          -- n 2^-j
  mulB : A → A → A             -- product (only bounded in the models)
  crush : A → A                -- identity (keeps only a bound in the models)
  isZ : A → Bool
instance : Ar F := { add := F.add, sub := F.sub, mul := F.mul, neg := F.neg, sc := F.sc, cst := F.cst, mulB := F.mulB, crush := F.crush, isZ := F.isZ }
open Ar
variable {A : Type uA} [Ar A]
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
  ⟨a.v * b.v, a.x * b.v + a.v * b.x, a.y * b.v + a.v * b.y,
   a.xx * b.v + Ar.sc (a.x * b.x) 2 0 + a.v * b.xx,
   a.xy * b.v + a.x * b.y + a.y * b.x + a.v * b.xy,
   a.yy * b.v + Ar.sc (a.y * b.y) 2 0 + a.v * b.yy⟩
/-- a/c, i = 1/c.v -/
def J.div (a c : J A) (i : A) : J A :=
  let p := a.v * i
  let px := (a.x - p * c.x) * i
  let py := (a.y - p * c.y) * i
  ⟨p, px, py, (a.xx - Ar.sc (px * c.x) 2 0 - p * c.xx) * i, (a.xy - px * c.y - py * c.x - p * c.xy) * i,
   (a.yy - Ar.sc (py * c.y) 2 0 - p * c.yy) * i⟩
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
def lin (f : D5 A → A) : List Int → List (D5 A) → A
  | c :: cs, m :: ms => if c = 0 then lin f cs ms else sc (f m) c 16 + lin f cs ms
  | _, _ => zr
def linD (cs : List Int) (ms : List (D5 A)) : D5 A := ⟨lin D5.x cs ms, lin D5.y cs ms, lin D5.xx cs ms, lin D5.xy cs ms, lin D5.yy cs ms⟩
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

/-! ## polynomials in sigma: lists of A -/
def addL : List A → List A → List A
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: addL a b
def subL : List A → List A → List A
  | [], b => b.map (- ·)
  | a, [] => a
  | x :: a, y :: b => (x - y) :: subL a b
def scL (a : List A) (k j : Int) : List A := a.map (sc · k j)
@[inline] def mulD (k : Nat) (x y : A) : A := if k < SDEG then x * y else mulB x y
def mulx (x : A) : Nat → List A → List A
  | _, [] => []
  | k, y :: ys => mulD k x y :: mulx x (k + 1) ys
/-- product; k = degree offset -/
def mulL : Nat → List A → List A → List A
  | _, [], _ => []
  | k, x :: xs, ys =>
    match mulx x k ys with
    | [] => []
    | h :: t => h :: addL t (mulL (k + 1) xs ys)
def sqL : Nat → List A → List A
  | _, [] => []
  | k, x :: xs => mulD k x x :: addL (mulx (sc x 2 0) (k + 1) xs) (match xs with | [] => [] | _ => zr :: sqL (k + 2) xs)
/-- Horner with bounded products -/
def hornB (sg : A) : List A → A
  | [] => zr
  | c :: cs => crush c + mulB sg (hornB sg cs)
/-- merge the powers ≥ SDEG into one entry -/
def fold (sg : A) : Nat → List A → List A
  | _, [] => []
  | 0, l => [hornB sg l]
  | n + 1, c :: cs => c :: fold sg n cs
def fo (sg : A) (l : List A) : List A := fold sg SDEG l
/-- derivative with respect to sigma -/
def dfrom : Nat → List A → List A
  | _, [] => []
  | k, c :: cs => sc c k 0 :: dfrom (k + 1) cs
def dL (l : List A) : List A := dfrom 1 l.tail
/-- coefficients in sigma of q0 + s q1 + s² q2 + s³ q3, s = m/2^20 + sigma h/2^20 -/
def recen (m h : Int) (f : D5 A → A) (q : Cub A) : List A :=
  let p0 := f q.q0; let p1 := f q.q1; let p2 := f q.q2; let p3 := f q.q3
  [p0 + sc (p1 + sc (p2 + sc p3 m 20) m 20) m 20, sc (p1 + sc (sc p2 2 0 + sc p3 (3 * m) 20) m 20) h 20,
   sc (sc (p2 + sc p3 (3 * m) 20) h 20) h 20, sc (sc (sc p3 h 20) h 20) h 20]
structure V3 (A : Type uA) where
  x : List A
  y : List A
  z : List A
def V3.dot (a b : V3 A) : List A := addL (addL (mulL 0 a.x b.x) (mulL 0 a.y b.y)) (mulL 0 a.z b.z)
def V3.sq (a : V3 A) : List A := addL (addL (sqL 0 a.x) (sqL 0 a.y)) (sqL 0 a.z)
def V3.cross (a b : V3 A) : V3 A :=
  ⟨subL (mulL 0 a.y b.z) (mulL 0 a.z b.y), subL (mulL 0 a.z b.x) (mulL 0 a.x b.z), subL (mulL 0 a.x b.y) (mulL 0 a.y b.x)⟩
/-- g = |Px × Py|² and M = E Pyy·n - 2F Pxy·n + G Pxx·n as polynomials in sigma -/
def gM (m h : Int) (c : Cub A × Cub A × Cub A) : List A × List A :=
  let v := fun f => (⟨recen m h f c.1, recen m h f c.2.1, recen m h f c.2.2⟩ : V3 A)
  let px := v D5.x; let py := v D5.y
  let n := V3.cross px py
  (n.sq, addL (subL (mulL 0 px.sq ((v D5.yy).dot n)) (scL (mulL 0 (px.dot py) ((v D5.xy).dot n)) 2 0)) (mulL 0 py.sq ((v D5.xx).dot n)))
/-- 1 - g p² -/
def defect (g p2 : List A) : List A := subL [cst 1 0] (mulL 0 g p2)
/-- the pieces whose sum approximates 4 (d/dsigma)^i h, each to be multiplied by its own power of 1/(g p²) -/
def pieces (sg : A) (i : Nat) (g M p : List A) (p2 : List A) : List (List A) :=
  let f := fo sg
  let n0 := f (mulL 0 M p2)
  let n00 := f (sqL 0 n0)
  if i = 0 then [f (mulL 0 p n00)] else
  let g1 := dL g; let m1 := dL M
  let n1 := f (mulL 0 m1 p2); let G1 := f (mulL 0 g1 p2)
  if i = 1 then
    [f (mulL 0 p (scL (mulL 0 n0 n1) 2 0)), f (mulL 0 p (scL (mulL 0 n00 G1) (-5) 1))] else
  let n2 := f (mulL 0 (dL m1) p2); let G2 := f (mulL 0 (dL g1) p2)
  [f (mulL 0 p (scL (f (addL (sqL 0 n1) (mulL 0 n0 n2))) 2 0)),
   f (mulL 0 p (subL (scL (mulL 0 (f (mulL 0 n0 n1)) G1) (-10) 0) (scL (mulL 0 n00 G2) 5 1))),
   f (mulL 0 p (scL (mulL 0 n00 (f (sqL 0 G1))) 35 2))]

/-! ## untrusted guesses -/
def isq (n : Nat) : Nat := Id.run do
  if n = 0 then return 0
  let mut x := 2 ^ ((blen n + 1) / 2 + 1)
  for _ in [0:200] do
    let y := (x + n / x) / 2
    if y ≥ x then return x
    x := y
  return x
def F.c0 (f : F) : Int := (dec (f.c.getD 0 (2 ^ 40))).toInt
def guessInv (f : F) : F := Id.run do
  let c := f.c0
  if c = 0 then return F.zero
  let mut q := (F.cst ((2 ^ (blen c.natAbs + 35) : Int) / c) (blen c.natAbs + 35 - f.s)).strip
  let two := F.cst 2 0
  let f := f.strip
  for _ in [0:3] do q := (q * (two - (f * q).strip).strip).strip
  return q
def guessRsqrt (f : F) : F := Id.run do
  let c := f.c0
  if c ≤ 0 then return F.zero
  let (c, s) := if f.s % 2 = 1 then (2 * c, f.s + 1) else (c, f.s)
  let w := (blen c.toNat + 1) / 2 + 34     -- 2^w / sqrt c has about 35 bits
  let mut p := (F.cst (isq (2 ^ (2 * w) / c.toNat)) (w - s / 2)).strip
  let three := F.cst 3 0
  let f := f.strip
  for _ in [0:3] do p := ((p * (three - ((f * p).strip * p).strip).strip).strip.sc 1 1).strip
  return p
/-- extend p0 to p0 + p1 sigma + ... with g p² ≈ 1 -/
def guessP (g : List F) : List F := Id.run do
  let g := (g.take SDEG).toArray.map F.strip
  let p0 := guessRsqrt (g.getD 0 F.zero)
  let mut p := #[p0]
  let mut q := #[(p0 * p0).strip]
  for k in [1:SDEG] do
    let mut qk := F.zero
    for i in [1:k] do qk := (qk + p[i]! * p[k - i]!).strip
    let mut r := (g.getD 0 F.zero * qk).strip
    for j in [1:k+1] do r := (r + g.getD j F.zero * q[k - j]!).strip
    let pk := ((r * p0).strip.sc (-1) 1).strip
    p := p.push pk
    q := q.push (qk + (p0 * pk).sc 2 0).strip
  return p.toList

/-! ## one cell -/
structure Cell where
  ch : Nat
  x : Int            -- centre x/2^kx, half width 2^-kx
  y : Int
  kx : Nat
  ky : Nat
deriving Inhabited
/-- (n + u) 2^-k or (n + v) 2^-k -/
def F.affu (n k : Int) : F := if n.natAbs < 2 ^ 62 then ⟨1, #[enc (Int64.ofInt n), enc 1, enc 0], 0, k⟩ else F.err (n.natAbs + 1) k
def F.affv (n k : Int) : F := if n.natAbs < 2 ^ 62 then ⟨1, #[enc (Int64.ofInt n), enc 0, enc 1], 0, k⟩ else F.err (n.natAbs + 1) k
def inverse (f : F) : Option F :=
  let q := guessInv f
  let d := (F.cst 1 0 - f * q).supQ 40
  if d ≥ 2 ^ 38 then none
  else some (q + F.err (q.supI * (d.toNat * 2 ^ 40 / (2 ^ 40 - d.toNat) + 1)) (q.s + 40))
def r3F : F := ⟨0, #[enc 59512812588], 1, 35⟩
def cellCub (c : Cell) : Option (Cub F × Cub F × Cub F) := do
  let ab := chart c.ch (⟨F.affu c.x c.kx, cst 1 0, zr, zr, zr, zr⟩ : J F) ⟨F.affv c.y c.ky, zr, cst 1 0, zr, zr, zr⟩
  let (n, d) := psiND r3F ab
  let i ← inverse d.v
  let (m, e) := sphND ab
  let k ← inverse e.v
  return cubs (n.1.div d i, n.2.1.div d i, n.2.2.div d i) (m.1.div e k, m.2.1.div e k, m.2.2.div e k)
/-- 2^40 · bound of |Σ l_k σ^k|, |σ| ≤ 1 -/
def sumQL : List F → Int
  | [] => 0
  | f :: fs => f.supQ 40 + sumQL fs
/-- floor sums of 2^22 c/((d-j+1)(j+1)) over the coefficients with d-j and j even; (d,j) belongs to index i -/
def intG (a : Array Nat) : Nat → Nat → Nat → Nat → Int → Int
  | 0, _, _, _, x => x
  | n + 1, i, d, j, x =>
    let x := if d % 2 = 0 ∧ j % 2 = 0 then x + (dec a[i]!).toInt * 2 ^ 22 / (((d - j + 1) * (j + 1) : Nat) : Int) else x
    if j < d then intG a n (i + 1) d (j + 1) x else intG a n (i + 1) (d + 1) 0 x
/-- lower and upper bound, times 2^50, of the integral over [-1,1]² of the polynomial part times 2^-sh -/
def F.ilo (f : F) (sh : Int) : Int := dnT (intG f.c f.c.size 0 0 0 0) (30 - f.s - sh)
def F.ihi (f : F) (sh : Int) : Int := upT (intG f.c f.c.size 0 0 0 0 + f.c.size) (30 - f.s - sh)
/-- the same for the error part -/
def F.ier (f : F) (sh : Int) : Int := upT ((f.e : Int) * 2 ^ 22) (30 - f.s - sh)
def powI (iv : Int) : Nat → Int
  | 0 => iv
  | n + 1 => upI (powI iv n) iv
/-- 2^40 (c^(n+1) - 1), c = 1/(1-d) rounded up -/
def kapp (d : Int) (n : Nat) : Int := powI (2 ^ 80 / (2 ^ 40 - d) + 1) n - 2 ^ 40
def kSum (d : Int) : Nat → List (List F) → Int
  | _, [] => 0
  | j, a :: as => upI (sumQL a) (kapp d (2 + j)) + kSum d (j + 1) as
def totL : List (List F) → List F
  | [] => []
  | a :: as => addL a (totL as)
def ierL (sh : Int) : List F → Int
  | [] => 0
  | f :: fs => f.ier sh + ierL sh fs
/-- certificate for Σ p_k σ^k > 0: twice the constant term exceeds the sum of all absolute values -/
def posP (p : List F) : Bool :=
  match p with
  | [] => false
  | f :: _ => decide (0 < f.c.size) && decide (sumQL p < dnT (2 * (dec f.c[0]!).toInt) (40 - f.s))
structure Out where
  lo : List Int       -- per power of sigma, enclosure of 4·integral, times 2^50 (without error part)
  hi : List Int
  er : Int
  n : Nat
def addI : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: addI a b
def Out.add (a b : Out) : Out := ⟨addI a.lo b.lo, addI a.hi b.hi, a.er + b.er, a.n + b.n⟩
def dirOf (f : F) : Bool :=      -- true: split v
  let w := fun (h : Nat → Nat → Nat) => (List.range (f.deg + 1)).foldl (fun x d => (List.range (d + 1)).foldl (fun x j => x + (dec f.c[tri d + j]!).toInt.natAbs * h (d - j) j) x) 0
  w (fun _ j => j) > w (fun i _ => i)
/-- end of `cellOut`: g, M models, p guess -/
def cellTail (i : Nat) (tol : Int) (kx ky : Nat) (g M p : List F) : Option Out :=
  let p2 := sqL 0 p
  let d := sumQL (defect g p2)
  if d ≥ 2 ^ 38 || !posP p then none else
  let ps := pieces (F.pure 1 0) i g M p p2
  let sh : Int := (kx : Int) + ky
  let tot := totL ps
  let er := ierL sh tot + upT (kSum d 0 ps * 4) (10 - sh)
  if er ≤ tol then some ⟨tot.map (·.ilo sh), tot.map (·.ihi sh), er, 1⟩ else none
/-- i-th sigma derivative of the energy density on one cell; Except.error = split direction (untrusted) -/
def cellOut (i : Nat) (m h : Int) (tol : Int) (c : Cell) : Except Bool Out :=
  match cellCub c with
  | none => .error (c.kx > c.ky)
  | some q =>
    let gm := gM m h q
    let p := guessP gm.1
    match cellTail i tol c.kx c.ky gm.1 gm.2 p with
    | some o => .ok o
    | none => .error (dirOf (p.headD F.zero))
def split (c : Cell) (d : Bool) : Cell × Cell :=
  if d then ({ c with y := 2 * c.y - 1, ky := c.ky + 1 }, { c with y := 2 * c.y + 1, ky := c.ky + 1 })
  else ({ c with x := 2 * c.x - 1, kx := c.kx + 1 }, { c with x := 2 * c.x + 1, kx := c.kx + 1 })
def sweep (f : Cell → Except Bool Out) : Nat → Cell → Option Out
  | 0, _ => none
  | n + 1, c => match f c with
    | .ok o => some o
    | .error d => do
      let (a, b) := split c d
      let x ← sweep f n a; let y ← sweep f n b
      return x.add y
def roots : List Cell := [⟨0, 1, 0, 2, 1⟩, ⟨1, 1, 0, 2, 1⟩, ⟨2, 1, 0, 1, 0⟩, ⟨3, 1, 0, 1, 0⟩]
end Cert
