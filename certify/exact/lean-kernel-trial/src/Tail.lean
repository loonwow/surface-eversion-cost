/- One patch of the surface for a stretch of s: the change of the energy density. Models in u, v and σ (s = (m + σ h)/2^20). -/
import Gen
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
