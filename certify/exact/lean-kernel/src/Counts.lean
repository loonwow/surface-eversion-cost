import Grid
/- The statements that join the three parts of the last step. (AI-written, not read by a person.)
   Halve.lean: `2 ∣ G.T3`.   Slide.lean: `(∀ v, DlOdd v) → (∀ v, NxOk v) → 2 ∣ G.T3 - G.MM`.   Ends.lean: `DlOdd v`, `NxOk v`, `2 ∣ G.MM - 1`. -/
open Lean Lean.Grind Std Spec Energy
open Cert hiding dot lin
open Plane
universe w
namespace Sheets
open Coch hiding d
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
namespace Grid
variable (G : Grid α)
/-- T3 of 5.2 -/
noncomputable def T3 : Int := box (G.len 0) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] (fun u => G.mm u * G.f 10 u * (G.nr (Z u) (X u) * G.nr (W u) (Y u)) *
  wd ([8, 9, 0, 1, 2, 3, 4, 5, 6, 7].map G.f) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] u) (zb 0)
/-- the difference of the sheet at x and at the reflected point -/
def gr (c : Fin 3) (u : V) : α := G.F (u 8) 0 (X u) c - G.F (u 8) 0 (G.rf (X u)) c
noncomputable def r (c : Fin 3) : V → Int := sign (G.gr c) fun u => G.Ot (u 8) (X u) (G.rf (X u))
/-- [kx < K] -/
def lo (u : V) : Int := if u 0 < G.K then 1 else 0
noncomputable def MM : Int := box (G.len 0) [0, 2, 8] (fun u => G.mu (X u) (G.rf (X u)) * G.lo u * wd [G.r 0, G.r 1, G.r 2] [0, 2, 8] u) (zb 0)
/-- 5.6: the local degree at (x, t) -/
def gu (c : Fin 3) (u : V) : α := G.F (u 8) (G.bt (u 9)) (Z u) c - G.F (u 8) (-G.bt (u 9)) (X u) c
noncomputable def su (c : Fin 3) : V → Int := sign (G.gu c) fun _ => 0
noncomputable def Dl (v : V) : Int := box (G.len 0) [4, 6, 9] (fun u => G.nr (Z u) (X u) * wd [G.su 0, G.su 1, G.su 2] [4, 6, 9] u) v
/-- the sign of U2(x) - U2(y) -/
noncomputable def f2 : V → Int := sign (fun u => G.U (X u) 1 - G.U (Y u) 1) fun u => G.O (X u) (Y u)
noncomputable def nx (v : V) : Int := box (G.len 0) [1, 3] (fun u => G.mu (X u) (Y u) * G.f 10 u * wd [G.f 9, G.f2] [1, 3] u) v
def Rng (v : V) : Prop := (0 ≤ v 0 ∧ v 0 ≤ 2 * G.K) ∧ (0 ≤ v 2 ∧ v 2 ≤ 4 * G.n) ∧ (0 ≤ v 8 ∧ v 8 ≤ G.T)
/-- 5.7 -/
def DlOdd (v : V) : Prop := G.Rng v → v 1 = 0 → v 3 = 0 → v 4 = 0 → v 6 = 0 → v 9 = 0 → 2 ∣ G.Dl v - 1
/-- 5.8 -/
def NxOk (v : V) : Prop := G.Rng v → v 1 = 0 → v 3 = 0 → (∀ c, Bd (G.gr c v) (2 * G.a)) → 2 ∣ G.nx v - G.mu (X v) (G.rf (X v)) * G.lo v
end Grid
end Sheets
