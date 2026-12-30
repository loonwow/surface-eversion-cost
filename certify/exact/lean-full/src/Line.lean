/- The checker for the straight line (1-t) P_1 + t Q from the end of the falling path to a round sphere.
   It uses the cell arithmetic of Fast.lean unchanged; only the surface is new. -/
import Check
namespace Cert
open Ar
universe uA
variable {A : Type uA} [Ar A]
/-- coefficients (times 2^16) of the three coordinate functions of Q on the 16 monomials of `monos` -/
def qM : List (List Int) := [
  [0, 0, 674250, 0, 0, 0, 0, 359600],
  [0, 0, -359600, 0, 0, 0, 0, 674250],
  [0, -764150]]
def D5.add (a b : D5 A) : D5 A := ⟨a.x + b.x, a.y + b.y, a.xx + b.xx, a.xy + b.xy, a.yy + b.yy⟩
def D5.sub (a b : D5 A) : D5 A := ⟨a.x - b.x, a.y - b.y, a.xx - b.xx, a.xy - b.xy, a.yy - b.yy⟩
def D5.zero : D5 A := ⟨zr, zr, zr, zr, zr⟩
/-- the value at s = 1 -/
def Cub.at1 (c : Cub A) : D5 A := ((c.q0.add c.q1).add c.q2).add c.q3
/-- the line as a polynomial in t: P_1 + t (Q - P_1) -/
def lineOf (c : Cub A) (q : D5 A) : Cub A := ⟨c.at1, q.sub c.at1, D5.zero, D5.zero⟩
def lcubs (psi XYZ : J A × J A × J A) : Cub A × Cub A × Cub A :=
  let c := cubs psi XYZ
  let ms := (monos XYZ.1 XYZ.2.1 XYZ.2.2).map J.d5
  (lineOf c.1 (linD (qM.getD 0 []) ms), lineOf c.2.1 (linD (qM.getD 1 []) ms), lineOf c.2.2 (linD (qM.getD 2 []) ms))
/-- `cellCub` with `lcubs` in place of `cubs` -/
def cellCubL (c : Cell) : Option (Cub F × Cub F × Cub F) := do
  let ab := chart c.ch (⟨F.affu c.x c.kx, cst 1 0, zr, zr, zr, zr⟩ : J F) ⟨F.affv c.y c.ky, zr, cst 1 0, zr, zr, zr⟩
  let (n, d) := psiND r3F ab
  let i ← inverse d.v
  let (m, e) := sphND ab
  let k ← inverse e.v
  return lcubs (n.1.div d i, n.2.1.div d i, n.2.2.div d i) (m.1.div e k, m.2.1.div e k, m.2.2.div e k)
/-- `cellOut` for the energy itself (no derivative) on the line -/
def cellOutL (m h : Int) (tol : Int) (c : Cell) : Except Bool Out :=
  match cellCubL c with
  | none => .error (c.kx > c.ky)
  | some q =>
    let gm := gM m h q
    let p := guessP gm.1
    match cellTail 0 tol c.kx c.ky gm.1 gm.2 p with
    | some o => .ok o
    | none => .error (dirOf (p.headD F.zero))
/-- stretches t = (m + σ h)/2^20, |σ| ≤ 1, covering [0,1] -/
def lineJobs : List Job := [
  ⟨0, 10486, 10486, 8589934592⟩,
  ⟨0, 36701, 15729, 34359738368⟩,
  ⟨0, 73402, 20972, 34359738368⟩,
  ⟨0, 120589, 26215, 34359738368⟩,
  ⟨0, 178262, 31458, 34359738368⟩,
  ⟨0, 262149, 52429, 34359738368⟩,
  ⟨0, 367008, 52430, 34359738368⟩,
  ⟨0, 471868, 52430, 34359738368⟩,
  ⟨0, 576727, 52429, 34359738368⟩,
  ⟨0, 681586, 52430, 34359738368⟩,
  ⟨0, 786445, 52429, 34359738368⟩,
  ⟨0, 891304, 52430, 34359738368⟩,
  ⟨0, 996155, 52421, 34359738368⟩]
def runLine (fuel : Nat) (j : Job) : Task (Option Out) × Task (Option Out) × Task (Option Out) × Task (Option Out) :=
  let t := fun r => Task.spawn fun _ => sweep (cellOutL j.m j.h j.tol) fuel (roots.getD r default)
  (t 0, t 1, t 2, t 3)
/-- the stretches start at e, follow each other without gaps and end at 1 -/
def frameL : Int → List Job → Bool
  | _, [] => false
  | e, [j] => decide (0 < j.h) && j.m - j.h == e && j.m + j.h == 2 ^ 20
  | e, j :: k :: js => decide (0 < j.h) && j.m - j.h == e && frameL (j.m + j.h) (k :: js)
/-- on every stretch the energy is at most 7.71 · 3.14159265 -/
def checkLine (fuel : Nat) : Bool :=
  let ts := lineJobs.map (runLine fuel)
  frameL 0 lineJobs && ts.all (fun t => (total t).any endOK)
end Cert
