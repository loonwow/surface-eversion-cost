/- The checker for the one-formula path F_s = (1 - s²) P_(3s/2) + 6 s⁵ (y, x, -ζ), 0 ≤ s ≤ 1.
   It uses the cell arithmetic of Fast.lean unchanged; only the surface and its polynomials in s are new. -/
import Line
namespace Cert
open Ar
universe uA
variable {A : Type uA} [Ar A]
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
/-- coefficients in sigma of Σ f(q_i) s^i, s = m/2^20 + sigma h/2^20 (Horner) -/
def recP (m h : Int) (f : D5 A → A) : List (D5 A) → List A
  | [] => []
  | q :: qs => let t := recP m h f qs; addL [f q] (addL (scL t m 20) (zr :: scL t h 20))
/-- `gM` for polynomials of any degree -/
def gMP (m h : Int) (c : T3 A) : List A × List A :=
  let v := fun f => (⟨recP m h f c.1, recP m h f c.2.1, recP m h f c.2.2⟩ : V3 A)
  let px := v D5.x; let py := v D5.y
  let n := V3.cross px py
  (n.sq, addL (subL (mulL 0 px.sq ((v D5.yy).dot n)) (scL (mulL 0 (px.dot py) ((v D5.xy).dot n)) 2 0)) (mulL 0 py.sq ((v D5.xx).dot n)))
def cellCubO (c : Cell) : Option (T3 F) := do
  let ab := chart c.ch (⟨F.affu c.x c.kx, cst 1 0, zr, zr, zr, zr⟩ : J F) ⟨F.affv c.y c.ky, zr, cst 1 0, zr, zr, zr⟩
  let (n, d) := psiND r3F ab
  let i ← inverse d.v
  let (m, e) := sphND ab
  let k ← inverse e.v
  return ocubs (n.1.div d i, n.2.1.div d i, n.2.2.div d i) (m.1.div e k, m.2.1.div e k, m.2.2.div e k)
/-- i-th derivative of the energy density with respect to sigma -/
def cellOutO (i : Nat) (m h : Int) (tol : Int) (c : Cell) : Except Bool Out :=
  match cellCubO c with
  | none => .error (c.kx > c.ky)
  | some q =>
    let gm := gMP m h q
    let p := guessP gm.1
    match cellTail i tol c.kx c.ky gm.1 gm.2 p with
    | some o => .ok o
    | none => .error (dirOf (p.headD F.zero))
def runOne (fuel : Nat) (j : Job) : Task (Option Out) × Task (Option Out) × Task (Option Out) × Task (Option Out) :=
  let t := fun r => Task.spawn fun _ => sweep (cellOutO j.i j.m j.h j.tol) fuel (roots.getD r default)
  (t 0, t 1, t 2, t 3)
/-- lower bound of Σ_k c_k σ^k - error over |σ| ≤ 1, times 2^50 -/
def Out.lower (o : Out) : Int := o.lo.headD 0 - maxAbs o.lo.tail o.hi.tail - o.er
end Cert
namespace Cert
/-- stretches s = (m + σ h)/2^20, |σ| ≤ 1: W'' < 0 on the first group, W' < 0 on the second, W ≤ 7.71 π on the third.
    The second group ends at 0.98875 and the third starts at 0.9775, so they overlap. Near s = 1 the sign of W' is not checked: W' tends to 0 there and its sign would be costly to compute. -/
def oneA : List Job := [
  ⟨2, 6991, 6991, 841235836⟩,
  ⟨2, 20972, 6990, 1029781453⟩,
  ⟨2, 34952, 6990, 1267748615⟩]
def oneB : List Job := [
  ⟨1, 48933, 6991, 8344390012⟩,
  ⟨1, 62915, 6991, 11467545430⟩,
  ⟨1, 76896, 6990, 11941839005⟩,
  ⟨1, 92624, 8738, 10782221463⟩,
  ⟨1, 110100, 8738, 34359738368⟩,
  ⟨1, 129324, 10486, 34359738368⟩,
  ⟨1, 150296, 10486, 137438953472⟩,
  ⟨1, 173015, 12233, 137438953472⟩,
  ⟨1, 191365, 6117, 68719476736⟩,
  ⟨1, 203598, 6116, 29527738327⟩,
  ⟨1, 216705, 6991, 22937652972⟩,
  ⟨1, 230687, 6991, 68719476736⟩,
  ⟨1, 251658, 13980, 137438953472⟩,
  ⟨1, 281367, 15729, 137438953472⟩,
  ⟨1, 312825, 15729, 137438953472⟩,
  ⟨1, 346030, 17476, 137438953472⟩,
  ⟨1, 380982, 17476, 137438953472⟩,
  ⟨1, 417682, 19224, 137438953472⟩,
  ⟨1, 456130, 19224, 137438953472⟩,
  ⟨1, 496326, 20972, 137438953472⟩,
  ⟨1, 538269, 20971, 137438953472⟩,
  ⟨1, 581959, 22719, 137438953472⟩,
  ⟨1, 627398, 22720, 137438953472⟩,
  ⟨1, 674584, 24466, 137438953472⟩,
  ⟨1, 715847, 16797, 137438953472⟩,
  ⟨1, 749440, 16796, 137438953472⟩,
  ⟨1, 783033, 16797, 137438953472⟩,
  ⟨1, 816627, 16797, 137438953472⟩,
  ⟨1, 850220, 16796, 137438953472⟩,
  ⟨1, 883813, 16797, 137438953472⟩,
  ⟨1, 917407, 16797, 137438953472⟩,
  ⟨1, 951000, 16796, 137438953472⟩,
  ⟨1, 984593, 16797, 137438953472⟩,
  ⟨1, 1007289, 5899, 34359738368⟩,
  ⟨1, 1019087, 5899, 34359738368⟩,
  ⟨1, 1030883, 5897, 17179869184⟩]
def oneC : List Job := [
  ⟨0, 1030883, 5897, 137438953472⟩,
  ⟨0, 1042678, 5898, 137438953472⟩]
/-- where the third group starts: 0.9775, below 98/100 -/
def startC : Int := 1024986
/-- the stretches of a group start at a, follow each other without gaps and end at b; all bound the i-th derivative -/
def frameR (i : Nat) (b : Int) : Int → List Job → Bool
  | _, [] => false
  | e, [j] => j.i == i && decide (0 < j.h) && j.m - j.h == e && j.m + j.h == b
  | e, j :: k :: js => j.i == i && decide (0 < j.h) && j.m - j.h == e && frameR i b (j.m + j.h) (k :: js)
def totO (t : Task (Option Out) × Task (Option Out) × Task (Option Out) × Task (Option Out)) : Option Out := do
  let a ← t.1.get; let b ← t.2.1.get; let c ← t.2.2.1.get; let d ← t.2.2.2.get
  return ((a.add b).add c).add d
def endOf (js : List Job) : Int := match js.getLast? with | some j => j.m + j.h | none => 0
def checkOne (fuel : Nat) : Bool :=
  let ta := oneA.map (runOne fuel); let tb := oneB.map (runOne fuel); let tc := oneC.map (runOne fuel)
  frameR 2 (endOf oneA) 0 oneA && frameR 1 (endOf oneB) (endOf oneA) oneB && frameR 0 (2 ^ 20) startC oneC && decide (0 ≤ startC ∧ 100 * startC ≤ 98 * 2 ^ 20 ∧ 98 * 2 ^ 20 ≤ 100 * endOf oneB ∧ endOf oneB ≤ 2 ^ 20) &&
  ta.all (fun t => (totO t).any (fun o => o.upper < 0)) && tb.all (fun t => (totO t).any (fun o => o.upper < 0)) &&
  tc.all (fun t => (totO t).any (fun o => endOK o.upper))
end Cert
