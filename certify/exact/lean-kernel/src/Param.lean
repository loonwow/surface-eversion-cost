/- The sphere in the parameters (k, p), its two charts, and paths of surfaces in the coordinates in which they end in ± the round sphere. -/
import LiYau
import Smooth
import Faces
import Real
open Lean Lean.Grind Std Spec Energy
open Cert hiding dot lin
open Plane
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
namespace Plane
theorem Sm.V1 {Q : α → α → Vec α} (h : Sm Q) (x y : α) : VD (fun t => Q t y) (du Q x y) x := fun c => ((h c).d.2.2 x y).1
theorem Sm.V2 {Q : α → α → Vec α} (h : Sm Q) (x y : α) : VD (Q x) (dv Q x y) y := fun c => ((h c).d.2.2 x y).2
/-- (a, b) is not (0, 0) on the faces -/
theorem fc_point (i : Fin 6) (u v : α) : ((face i u v).1.re ≠ 0 ∨ (face i u v).1.im ≠ 0) ∨ (face i u v).2.re ≠ 0 ∨ (face i u v).2.im ≠ 0 := by
  have := OrderedRing.zero_lt_one (R := α)
  match i with | 0 | 1 | 2 | 3 | 4 | 5 => simp only [face]; grind
end Plane
namespace Sheets
theorem bdt {x y a b : α} (h : Bd x a) (e : y = x) (l : a ≤ b) : Bd y b := e ▸ h.mono l
theorem sq_bd {x : α} (h : x * x ≤ 1) : Bd x 1 := by
  have o := OrderedRing.zero_le_one (R := α); have := sq_le (a := x) (b := 1) (by grind) o; have := sq_le (a := -x) (b := 1) (by grind) o; constructor <;> grind
/-! ## The maximum norm -/
open Classical in
noncomputable def mx (a b : α) : α := if a ≤ b then b else a
theorem mx_le {a b r : α} : mx a b ≤ r ↔ a ≤ r ∧ b ≤ r := by unfold mx; split <;> grind
/-- the largest |v i| -/
noncomputable def nm (v : Vec α) : α := mx (mx (mx (v 0) (-v 0)) (mx (v 1) (-v 1))) (mx (v 2) (-v 2))
theorem all3 {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨a, b, c⟩ i => match i with | 0 => a | 1 => b | 2 => c⟩
theorem nm_le {v : Vec α} {r : α} : nm v ≤ r ↔ ∀ i, Bd (v i) r := by unfold nm; rw [all3]; simp only [mx_le, Bd]; grind
theorem nm_bd (v : Vec α) (i : Fin 3) : Bd (v i) (nm v) := nm_le.1 (Std.le_refl _) i
theorem nm_nn (v : Vec α) : 0 ≤ nm v := (nm_bd v 0).nonneg
/-- the triangle inequality, in the form in which it is used -/
theorem nm_add {u v x : Vec α} (h : ∀ i, x i = u i + v i) : nm x ≤ nm u + nm v := nm_le.2 fun i => h i ▸ (nm_bd u i).add (nm_bd v i)
theorem mx_sq {a b s : α} (h : a * a ≤ s) (k : b * b ≤ s) : mx a b * mx a b ≤ s := by unfold mx; split <;> assumption
theorem nm_sq (v : Vec α) : nm v * nm v ≤ dot v v := by
  have := sqs (v 0); have := sqs (v 1); have := sqs (v 2); unfold Spec.dot; refine mx_sq (mx_sq (mx_sq ?_ ?_) (mx_sq ?_ ?_)) (mx_sq ?_ ?_) <;> grind
/-- the vector (a, b, c) -/
def v3 (a b c : α) : Vec α | 0 => a | 1 => b | 2 => c
theorem v3_bd (a b c : α) : Bd a (nm (v3 a b c)) ∧ Bd b (nm (v3 a b c)) ∧ Bd c (nm (v3 a b c)) := ⟨nm_bd _ 0, nm_bd _ 1, nm_bd _ 2⟩
theorem v3_le {a b c r : α} : nm (v3 a b c) ≤ r ↔ Bd a r ∧ Bd b r ∧ Bd c r := by rw [nm_le, all3]; rfl
/-- the distance of two vectors -/
noncomputable def ds (u v : Vec α) : α := nm fun i => u i - v i
theorem ds_le {u v : Vec α} {r : α} : ds u v ≤ r ↔ ∀ i, Bd (u i - v i) r := nm_le
theorem ds_nn (u v : Vec α) : 0 ≤ ds u v := nm_nn _
theorem ds_comm (u v : Vec α) : ds u v = ds v u := by
  have k : ∀ u v : Vec α, ds u v ≤ ds v u := fun u v => ds_le.2 fun i => bdt (ds_le.1 (Std.le_refl (ds v u)) i).neg (by grind) (Std.le_refl _)
  have := k u v; have := k v u; grind
theorem ds_tri (u v x : Vec α) : ds u x ≤ ds u v + ds v x := nm_add fun i => by grind
theorem nm_tri (u v : Vec α) : nm u ≤ nm v + ds u v := nm_add (v := fun i => u i - v i) fun i => by grind
theorem ds_self (u : Vec α) : ds u u = 0 := by have := ds_nn u u; have := ds_le.2 fun i => Bd.z (x := u i) (Std.le_refl 0); grind
theorem ds_eq {u v : Vec α} (h : ds u v ≤ 0) : u = v := funext fun i => by have := ds_le.1 h i; grind [Bd]
/-! ## Compactness -/
/-- X is compact for the neighbourhoods B: a property Q y δ that is inherited by smaller δ and holds near each point for some δ > 0 holds everywhere for one δ -/
def Cpt {X : Type _} (B : X → α → X → Prop) : Prop := ∀ Q : X → α → Prop, (∀ x δ δ', 0 < δ' → δ' ≤ δ → Q x δ → Q x δ') →
  (∀ x, ∃ δ, 0 < δ ∧ ∀ y, B x δ y → Q y δ) → ∃ δ, 0 < δ ∧ ∀ y, Q y δ
theorem Cpt.prod {X Y : Type _} {B : X → α → X → Prop} {B' : Y → α → Y → Prop} (h : Cpt B) (k : Cpt B') (m : ∀ x δ δ' y, δ' ≤ δ → B x δ' y → B x δ y) :
    Cpt fun (x : X × Y) δ (y : X × Y) => B x.1 δ y.1 ∧ B' x.2 δ y.2 := fun Q mo loc => by
  obtain ⟨δ, d0, H⟩ := h (fun x δ => ∀ y, Q (x, y) δ) (fun x _ _ a b c y => mo _ _ _ a b (c y)) fun x => by
    obtain ⟨δ, d0, H⟩ := k (fun y δ => ∀ x', B x δ x' → Q (x', y) δ) (fun y _ _ a b c x' d => mo _ _ _ a b (c x' (m _ _ _ _ b d))) fun y => by
      obtain ⟨δ, d0, H⟩ := loc (x, y); exact ⟨δ, d0, fun y' a x' b => H (x', y') ⟨b, a⟩⟩
    exact ⟨δ, d0, fun x' a y => H y x' a⟩
  exact ⟨δ, d0, fun y => H y.1 y.2⟩
theorem Cpt.bool : Cpt fun (x : Bool) (_ : α) y => x = y := fun Q mo loc => by
  obtain ⟨a, a0, h⟩ := loc false; obtain ⟨b, b0, k⟩ := loc true; obtain ⟨d, d0, d1, d2⟩ := min2 a0 b0
  exact ⟨d, d0, fun y => match y with | false => mo _ _ _ d0 d1 (h _ rfl) | true => mo _ _ _ d0 d2 (k _ rfl)⟩
/-- the interval [-K, K] -/
abbrev I (K : α) := {x : α // Bd x K}
def BI (K : α) (x : I K) (δ : α) (y : I K) : Prop := Bd (y.1 - x.1) δ
theorem Cpt.int (H : Complete α) {K : α} (k0 : 0 ≤ K) : Cpt (BI K) := fun Q mo loc => by
  obtain ⟨δ, d0, h⟩ := cousin H (R := fun a b => ∃ δ, 0 < δ ∧ ∀ y : I K, a ≤ y.1 → y.1 ≤ b → Q y δ) (show -K ≤ K by grind)
    (fun x y z _ _ _ _ ⟨a, a0, h⟩ ⟨b, b0, k⟩ => by
      obtain ⟨d, d0, d1, d2⟩ := min2 a0 b0
      exact ⟨d, d0, fun t p q => by by_cases c : t.1 ≤ y; exact mo _ _ _ d0 d1 (h t p c); exact mo _ _ _ d0 d2 (k t (by grind) q)⟩) fun x a b => by
    obtain ⟨δ, d0, h⟩ := loc ⟨x, a, b⟩
    exact ⟨δ, d0, fun p q _ _ _ _ _ _ => ⟨δ, d0, fun y _ _ => h y ⟨by grind, by grind⟩⟩⟩
  exact ⟨δ, d0, fun y => h y y.2.1 y.2.2⟩
theorem BI.mono {K : α} (x : I K) (δ δ' : α) (y : I K) (h : δ' ≤ δ) (k : BI K x δ' y) : BI K x δ y := Bd.mono k h
/-! ## Continuity in (s, u, v) -/
/-- F is continuous on [-1,1] × ℝ² (`Cont` with ≤) -/
def Ct (F : α → α → α → α) : Prop := ∀ s u v ε, Bd s 1 → 0 < ε → ∃ δ, 0 < δ ∧ ∀ s' u' v', Bd s' 1 → Bd (s' - s) δ → Bd (u' - u) δ → Bd (v' - v) δ →
  Bd (F s' u' v' - F s u v) ε
theorem Ct.of {F : α → α → α → α} (h : Cont F) : Ct F := fun s u v ε hs he => by
  obtain ⟨δ, d0, h⟩ := h s u v ε hs.1 hs.2 he
  exact ⟨δ / 2, half_pos' d0, fun s' u' v' a b c d => by
    have := h s' u' v' a.1 a.2 (by grind [Bd]) (by grind [Bd]) (by grind [Bd]) (by grind [Bd]) (by grind [Bd]) (by grind [Bd]); exact ⟨lle this.1, lle this.2⟩⟩
section
variable {F G : α → α → α → α} (H : Complete α) (h : Ct F) (k : Ct G)
include H h k
theorem Ct.app {f : α → α → α} (e : Smooth f) : Ct fun s u v => f (F s u v) (G s u v) := fun s u v ε hs he => by
  obtain ⟨η, h0, e⟩ := e.pd.1.box (F s u v) (G s u v) he
  obtain ⟨a, a0, h⟩ := h s u v η hs h0; obtain ⟨b, b0, k⟩ := k s u v η hs h0; obtain ⟨d, d0, d1, d2⟩ := min2 a0 b0
  exact ⟨d, d0, fun s' u' v' x p q r => e _ _ (h _ _ _ x (p.mono d1) (q.mono d1) (r.mono d1)) (k _ _ _ x (p.mono d2) (q.mono d2) (r.mono d2))⟩
theorem Ct.add : Ct fun s u v => F s u v + G s u v := h.app H k ((Smooth.u H).add H (.v H))
theorem Ct.sub : Ct fun s u v => F s u v - G s u v := h.app H k ((Smooth.u H).sub H (.v H))
theorem Ct.mul : Ct fun s u v => F s u v * G s u v := h.app H k ((Smooth.u H).mul H (.v H))
end
theorem Ct.cst (c : α) : Ct fun _ _ _ => c := fun _ _ _ _ _ he => ⟨1, OrderedRing.zero_lt_one, fun _ _ _ _ _ _ _ => .z (lle he)⟩
theorem Ct.congr {F G : α → α → α → α} (h : Ct G) (e : ∀ s u v, Bd s 1 → F s u v = G s u v) : Ct F := fun s u v ε hs he => by
  obtain ⟨δ, d0, h⟩ := h s u v ε hs he; exact ⟨δ, d0, fun s' u' v' a b c d => by rw [e _ _ _ a, e _ _ _ hs]; exact h _ _ _ a b c d⟩
theorem Ct.smooth {f : α → α → α} (h : Smooth f) : Ct fun _ => f := .of (C0_iff.2 h.pd.1)
/-! ## The circle -/
/-- the half circle from (1, 0) through (0, 1) to (-1, 0), for 0 ≤ p ≤ 2 -/
def half (p : α) : α × α := (2 * (1 - p) * (1 + (1 - p) ^ 2)⁻¹, (1 - (1 - p) ^ 2) * (1 + (1 - p) ^ 2)⁻¹)
def sg (n : Int) : α := if n % 2 = 0 then 1 else -1
theorem sg_1 (n : Int) : sg (n + 1) = -(sg n : α) := by
  unfold sg; rcases Int.emod_two_eq n with h | h
  · rw [ite_eq_right (by omega), ite_eq_left h]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; grind
theorem int_1 (n : Int) : ((n + 1 : Int) : α) = n + 1 := by rw [Ring.intCast_add, Ring.intCast_one]
open Classical in
/-- the whole circle, with period 4: q(p + 2) = -q(p) -/
noncomputable def q (p : α) : α × α :=
  if h : ∃ n : Int, 2 * (n : α) ≤ p ∧ p < 2 * (n : α) + 2 then (sg h.choose * (half (p - 2 * h.choose)).1, sg h.choose * (half (p - 2 * h.choose)).2) else (1, 0)
theorem q_on (n : Int) {p : α} (a : 2 * (n : α) ≤ p) (b : p ≤ 2 * (n : α) + 2) : q p = (sg n * (half (p - 2 * n)).1, sg n * (half (p - 2 * n)).2) := by
  have c := int_1 (α := α) n
  have ex : ∃ n : Int, 2 * (n : α) ≤ p ∧ p < 2 * (n : α) + 2 := by
    by_cases h : p < 2 * (n : α) + 2
    · exact ⟨n, a, h⟩
    · exact ⟨n + 1, by grind, by have := OrderedRing.zero_lt_one (R := α); grind⟩
  unfold q; rw [dite_eq_left ex]; have ⟨k1, k2⟩ := ex.choose_spec; generalize ex.choose = m at *
  have c' := int_1 (α := α) m
  have l1 := OrderedRing.lt_of_intCast_lt_intCast (R := α) m (n + 1 + 1) (by rw [int_1, c]; have := OrderedRing.zero_lt_one (R := α); grind)
  have l2 := OrderedRing.lt_of_intCast_lt_intCast (R := α) n (m + 1) (by grind)
  obtain rfl | rfl : m = n ∨ m = n + 1 := by omega
  · rfl
  · obtain rfl : p = 2 * n + 2 := by grind
    have s := sg_1 (α := α) n
    have i := inv_eq (show (1 + 1 : α) * (1/2) = 1 by grind)
    rw [s, c]; unfold half; dsimp only
    rw [show 1 - (2 * (n:α) + 2 - 2 * (n + 1)) = 1 by grind, show 1 - (2 * (n:α) + 2 - 2 * n) = -1 by grind, show (1:α)^2 = 1 by grind, show (-1:α)^2 = 1 by grind, i]
    congr 1 <;> grind
/-- the two halves -/
theorem q_01 {p : α} (a : 0 ≤ p) (b : p ≤ 2) : q p = half p := by
  have := q_on 0 (p := p) (by rw [Ring.intCast_zero]; grind) (by rw [Ring.intCast_zero]; grind)
  rw [this, Ring.intCast_zero, show p - 2 * 0 = p by grind]; rw [show (sg 0 : α) = 1 from rfl]; refine Prod.ext ?_ ?_ <;> dsimp only <;> grind
theorem half_1 (p : α) : (half p).1 * (half p).1 + (half p).2 * (half p).2 = 1 := by
  have i := Field.mul_inv_cancel (show 1 + (1 - p) ^ 2 ≠ 0 by have := OrderedRing.zero_lt_one (R := α); have := OrderedRing.sq_nonneg (a := 1 - p); grind)
  unfold half; dsimp only; generalize (1 + (1 - p) ^ 2)⁻¹ = I at *; generalize 1 - p = m at *; grind
section
variable (H : Complete α)
include H
/-- this is so for p = 0, and the same for two numbers that differ by at most 1 -/
theorem floor (p : α) : ∃ n : Int, 2 * (n : α) ≤ p ∧ p < 2 * (n : α) + 2 := by
  have o := OrderedRing.zero_lt_one (R := α)
  let E := fun p : α => ∃ n : Int, 2 * (n : α) ≤ p ∧ p < 2 * (n : α) + 2
  have S : ∀ a b : α, a ≤ b → (E a ↔ E b) := fun a b l =>
    cousin H l (R := fun a b => E a ↔ E b) (fun _ _ _ _ _ _ _ h k => h.trans k) fun x _ _ => ⟨1, o, fun p q _ _ _ _ _ _ => by
      constructor <;> intro ⟨n, a, b⟩ <;> have c := int_1 (α := α) n <;> have c' := int_1 (α := α) (n - 1) <;> rw [show n - 1 + 1 = n by omega] at c'
      · by_cases k : q < 2 * (n : α) + 2
        · exact ⟨n, by grind, k⟩
        · exact ⟨n + 1, by grind, by grind⟩
      · by_cases k : 2 * (n : α) ≤ p
        · exact ⟨n, k, by grind⟩
        · exact ⟨n - 1, by grind, by grind⟩⟩
  have z : E 0 := ⟨0, by rw [Ring.intCast_zero]; grind, by rw [Ring.intCast_zero]; grind⟩
  by_cases c : 0 ≤ p
  · exact (S 0 p c).1 z
  · exact (S p 0 (by grind)).2 z
theorem q_1 (p : α) : (q p).1 * (q p).1 + (q p).2 * (q p).2 = 1 := by
  obtain ⟨n, a, b⟩ := floor H p; rw [q_on n a (lle b)]; have := half_1 (p - 2 * n); have s : (sg n : α) * sg n = 1 := by unfold sg; split <;> grind
  dsimp only; generalize half (p - 2 * n) = h at *; generalize (sg n : α) = s at *; grind
theorem q_2 (p : α) : q (p + 2) = (-(q p).1, -(q p).2) := by
  obtain ⟨n, a, b⟩ := floor H p
  have c := int_1 (α := α) n
  have s := sg_1 (α := α) n
  rw [q_on n a (lle b), q_on (n + 1) (p := p + 2) (by grind) (by grind), s, c, show p + 2 - 2 * ((n:α) + 1) = p - 2 * n by grind]; congr 1 <;> grind
theorem q_4 (p : α) : q (p + 4) = q p := by
  rw [show p + 4 = p + 2 + 2 by grind, q_2 H, q_2 H]; refine Prod.ext ?_ ?_ <;> grind
end
/-! ## The sphere -/
/-- the point (k, p) of the sphere, 0 ≤ k ≤ 1, p of period 4, as a/b (k = 0: the point 0, k = 1: ∞), and as a unit vector -/
noncomputable def sp (x : α × α) : Co α × Co α := (⟨x.1 * (q x.2).1, x.1 * (q x.2).2⟩, ⟨1 - x.1, 0⟩)
noncomputable def U (x : α × α) : Vec α := sph (sp x).1 (sp x).2
theorem den (k : α) : (k * k + (1 - k) * (1 - k)) * (k * k + (1 - k) * (1 - k))⁻¹ = 1 ∧ Bd (k * k + (1 - k) * (1 - k))⁻¹ 2 ∧ 0 < (k * k + (1 - k) * (1 - k))⁻¹ := by
  have o := OrderedRing.zero_lt_one (R := α); have := sqs (1 - 2 * k)
  have l : 1/2 ≤ k * k + (1 - k) * (1 - k) := by grind
  have := inv_le (show (0:α) < 1/2 by grind) l; rw [inv_eq (show (1/2 : α) * 2 = 1 by grind)] at this
  exact ⟨inv1 (by grind), this, inv_pos (by grind)⟩
section
variable (H : Complete α)
include H
theorem sp_pt (x : α × α) : IsPoint (sp x) := by
  have := q_1 H x.2; unfold IsPoint sp; dsimp only; refine Classical.byContradiction fun n => ?_
  obtain ⟨n, m⟩ : (x.1 * (q x.2).1 = 0 ∧ x.1 * (q x.2).2 = 0) ∧ 1 - x.1 = 0 := by grind
  have o := OrderedRing.zero_lt_one (R := α); grind
/-- the coordinates of U; the denominator is at least 1/2 -/
theorem U_eq (k p : α) : let D := (k * k + (1 - k) * (1 - k))⁻¹
    U (k, p) 0 = 2 * k * (1 - k) * D * (q p).1 ∧ U (k, p) 1 = 2 * k * (1 - k) * D * (q p).2 ∧ U (k, p) 2 = (1 - 2 * k) * D := by
  have e := q_1 H p; unfold U sp; simp only [sph, Co.reConj, Field.div_eq_mul_inv]
  rw [show k * (q p).1 * (k * (q p).1) + k * (q p).2 * (k * (q p).2) = k * k * ((q p).1 * (q p).1 + (q p).2 * (q p).2) by grind, e,
    show k * k * 1 + ((1 - k) * (1 - k) + 0 * 0) = k * k + (1 - k) * (1 - k) by grind]
  generalize (k * k + (1 - k) * (1 - k))⁻¹ = D; refine ⟨?_, ?_, ?_⟩ <;> grind
theorem U_1 (x : α × α) : dot (U x) (U x) = 1 := by
  obtain ⟨k, p⟩ := x; obtain ⟨a, b, c⟩ := U_eq H k p; have e := q_1 H p; have i := (den k).1; unfold Spec.dot; rw [a, b, c]
  rw [show ∀ r x y h : α, r * x * (r * x) + r * y * (r * y) + h = r * r * (x * x + y * y) + h by intros; grind, e]; clear a b c e
  generalize (k * k + (1 - k) * (1 - k))⁻¹ = D at *; grind
omit H in
theorem unit_bd {y : Vec α} (h : dot y y = 1) (i : Fin 3) : Bd (y i) 1 := by
  have := sqs (y 0); have := sqs (y 1); have := sqs (y 2); unfold Spec.dot at h; exact sq_bd (match i with | 0 | 1 | 2 => by grind)
theorem U_bd (x : α × α) (i : Fin 3) : Bd (U x i) 1 := unit_bd (U_1 H x) i
/-- k = 0 and k = 1 are the poles -/
theorem U_pole (p : α) : U (0, p) = (fun | 0 => 0 | 1 => 0 | 2 => 1) ∧ U (1, p) = (fun | 0 => 0 | 1 => 0 | 2 => -1) := by
  obtain ⟨a, b, c⟩ := U_eq H 0 p; obtain ⟨a', b', c'⟩ := U_eq H 1 p; have i := (den (0:α)).1; have j := (den (1:α)).1
  constructor <;> funext t <;> match t with | 0 | 1 | 2 => grind
/-- exchange of the hemispheres, the opposite point, the period -/
theorem U_ref (k p : α) : U (1 - k, p) = (fun | 0 => U (k, p) 0 | 1 => U (k, p) 1 | 2 => -U (k, p) 2) := by
  obtain ⟨a, b, c⟩ := U_eq H k p; obtain ⟨a', b', c'⟩ := U_eq H (1 - k) p
  rw [show (1 - k) * (1 - k) + (1 - (1 - k)) * (1 - (1 - k)) = k * k + (1 - k) * (1 - k) by grind] at a' b' c'
  funext t; match t with | 0 => rw [a']; dsimp only; rw [a]; grind | 1 => rw [b']; dsimp only; rw [b]; grind | 2 => rw [c']; dsimp only; rw [c]; grind
theorem U_anti (k p : α) (i : Fin 3) : U (1 - k, p + 2) i = -U (k, p) i := by
  rw [U_ref H]; obtain ⟨a, b, c⟩ := U_eq H k p; obtain ⟨a', b', c'⟩ := U_eq H k (p + 2); rw [q_2 H] at a' b'
  match i with | 0 => dsimp only; rw [a', a]; grind | 1 => dsimp only; rw [b', b]; grind | 2 => dsimp only; rw [c', c]
theorem U_per (k p : α) : U (k, p + 4) = U (k, p) := by unfold U sp; dsimp only; rw [q_4 H]
/-- the height is positive for k < 1/2 -/
theorem U_pos (k p : α) : 0 < U (k, p) 2 ↔ k < 1/2 := by
  rw [(U_eq H k p).2.2]; have := (den k).2.2; generalize (k * k + (1 - k) * (1 - k))⁻¹ = D at *
  constructor <;> intro h
  · refine Classical.byContradiction fun n => ?_; have := mul_nn (show 0 ≤ 2 * k - 1 by grind) (lle this); grind
  · exact OrderedRing.mul_pos (by grind) this
end
/-! ## Two charts: z = (u + iv)/2 and 1/z = (u + iv)/2 (the faces 0 and 1, for all u, v) -/
def ix : Bool → Fin 6 | false => 0 | true => 1
def si : Bool → α | false => 1 | true => -1
theorem si_2 (i : Bool) : (si i : α) * si i = 1 := by cases i <;> simp only [si] <;> grind
def wt (u v : α) : α := 1 + (1/2 * u) ^ 2 + (1/2 * v) ^ 2
theorem wt_1 (u v : α) : 1 ≤ wt u v := by unfold wt; have := OrderedRing.sq_nonneg (a := 1/2 * u); have := OrderedRing.sq_nonneg (a := 1/2 * v); grind
/-- the unit vector of the point (u, v) of a chart -/
theorem sph_fc (i : Bool) (u v : α) : fc sph (ix i) u v = v3 (u * (wt u v)⁻¹) (si i * (v * (wt u v)⁻¹)) (si i * (2 * (wt u v)⁻¹ - 1)) := by
  have o := OrderedRing.zero_lt_one (R := α); have j := inv1 (show 0 < wt u v by have := wt_1 u v; grind)
  have E : ∀ x y : α, 1/2 * x * (1/2 * x) + 1/2 * y * (1/2 * y) + (1 * 1 + 0 * 0) = wt x y ∧ 1 * 1 + 0 * 0 + (1/2 * x * (1/2 * x) + 1/2 * y * (1/2 * y)) = wt x y := fun x y => by
    unfold wt; constructor <;> grind
  have hw : wt u v = 1 + (1/2 * u) ^ 2 + (1/2 * v) ^ 2 := rfl
  funext c; unfold fc; cases i <;> simp only [ix, face, sph, Co.reConj, E] <;> rw [Field.div_eq_mul_inv] <;> generalize (wt u v)⁻¹ = w at * <;> generalize wt u v = m at * <;>
    (match c with | 0 | 1 | 2 => simp only [v3, si]; grind)
/-- the coordinates of a unit vector in a chart -/
def cu (i : Bool) (y : Vec α) : α := 2 * y 0 * (1 + si i * y 2)⁻¹
def cv (i : Bool) (y : Vec α) : α := si i * (2 * y 1 * (1 + si i * y 2)⁻¹)
/-- the unit vector of a point -/
abbrev uv (z : Co α × Co α) : Vec α := sph z.1 z.2
/-- a function of the points of the sphere -/
def Hg (f : Surf α) : Prop := ∀ c a b, (c.re ≠ 0 ∨ c.im ≠ 0) → f (c * a) (c * b) = f a b
theorem ptn {z : Co α × Co α} (h : IsPoint z) : 0 < Co.reConj z.1 z.1 + Co.reConj z.2 z.2 := by
  have a := sqs z.1.re; have b := sqs z.1.im; have c := sqs z.2.re; have d := sqs z.2.im
  rcases h with h | h <;> have := Geo.rc_pos _ h <;> unfold Co.reConj at * <;> grind
theorem sph_1 {z : Co α × Co α} (h : IsPoint z) : dot (sph z.1 z.2) (sph z.1 z.2) = 1 := by
  have i := inv1 (ptn h); simp only [Spec.dot, sph, Field.div_eq_mul_inv]; unfold Co.reConj at *
  generalize (z.1.re * z.1.re + z.1.im * z.1.im + (z.2.re * z.2.re + z.2.im * z.2.im))⁻¹ = n at *; grind
theorem rep {f : Surf α} (hf : Hg f) {z : Co α × Co α} (h : IsPoint z) (i : Bool) (n : 1 + si i * sph z.1 z.2 2 ≠ 0) :
    f z.1 z.2 = fc f (ix i) (cu i (sph z.1 z.2)) (cv i (sph z.1 z.2)) := by
  have e := inv1 (ptn h); have j := Field.mul_inv_cancel n
  have o : (1 : α) ≠ 0 := by have := OrderedRing.zero_lt_one (R := α); grind
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := z
  dsimp only at *; unfold fc cu cv; generalize (1 + si i * sph (⟨a, b⟩ : Co α) ⟨c, d⟩ 2)⁻¹ = J at *
  simp only [sph, Co.reConj, Field.div_eq_mul_inv] at *; generalize (a * a + b * b + (c * c + d * d))⁻¹ = n at *
  cases i <;> simp only [ix, si, face] at *
  · refine (congr (congrArg f (ce ?_ ?_)) (ce ?_ ?_)).trans (hf ⟨c, d⟩ _ _ ?_) <;> simp only [mre, mim] <;> grind
  · refine (congr (congrArg f (ce ?_ ?_)) (ce ?_ ?_)).trans (hf ⟨a, b⟩ _ _ ?_) <;> simp only [mre, mim] <;> grind
/-- different unit vectors belong to different points -/
theorem differ {z w : Co α × Co α} (h : IsPoint z) (k : IsPoint w) (n : uv z ≠ uv w) : Differ z w := fun e => n (by
  have i := inv1 (ptn h); have j := inv1 (ptn k); have e1 := congrArg Co.re e; have e2 := congrArg Co.im e; simp only [mre, mim] at e1 e2
  have key : ∀ {x y N M I J : α}, N * I = 1 → M * J = 1 → x * M = y * N → x * I = y * J := by intros; grind
  funext c; match c with | 0 | 1 | 2 => simp only [sph, Field.div_eq_mul_inv]; refine key i j ?_; simp only [Co.reConj]; clear i j n e; grind)
/-- the points of the two charts with |u|, |v| ≤ 4; neighbours lie in the same chart -/
abbrev Pt (α : Type w) [Field α] [LE α] := Bool × I (4 : α) × I (4 : α)
def BP (x : Pt α) (δ : α) (y : Pt α) : Prop := x.1 = y.1 ∧ BI 4 x.2.1 δ y.2.1 ∧ BI 4 x.2.2 δ y.2.2
theorem BP.mono (x : Pt α) (δ δ' : α) (y : Pt α) (h : δ' ≤ δ) (k : BP x δ' y) : BP x δ y := ⟨k.1, Bd.mono k.2.1 h, Bd.mono k.2.2 h⟩
theorem BP.rfl {x : Pt α} {δ : α} (h : 0 ≤ δ) : BP x δ x := ⟨Eq.refl _, .z h, .z h⟩
def at_ (f : Surf α) (x : Pt α) : Vec α := fc f (ix x.1) x.2.1.1 x.2.2.1
theorem at_pt (x : Pt α) : IsPoint (face (ix x.1) x.2.1.1 x.2.2.1) := fc_point ..
/-- two points at distance ≤ r ≤ 1/10 are points of one chart whose coordinates differ by at most 12 r -/
theorem pts {z z' : Co α × Co α} (h : IsPoint z) (h' : IsPoint z') {r : α} (d : ds (uv z) (uv z') ≤ r) (r1 : r ≤ 1/10) :
    ∃ x y : Pt α, BP x (12 * r) y ∧ (∀ f, Hg f → f z.1 z.2 = at_ f x) ∧ ∀ f, Hg f → f z'.1 z'.2 = at_ f y := by
  have o := OrderedRing.zero_lt_one (R := α); have D : ∀ i, Bd (sph z.1 z.2 i - sph z'.1 z'.2 i) r := ds_le.1 d; have ha := sph_1 h; have hb := sph_1 h'
  have R := fun f (hf : Hg f) => rep hf h; have R' := fun f (hf : Hg f) => rep hf h'
  generalize sph z.1 z.2 = y at *; generalize sph z'.1 z'.2 = y' at *
  obtain ⟨i, s1, s2⟩ : ∃ i : Bool, 0 ≤ si i * y 2 ∧ Bd (si i * y 2 - si i * y' 2) r := by
    have := D 2
    by_cases c : 0 ≤ y 2
    · exact ⟨false, by simp only [si]; grind [Bd]⟩
    · exact ⟨true, by simp only [si]; grind [Bd]⟩
  have r0 := s2.nonneg; have two : Bd (2:α) 2 := .self (by grind)
  have l : 1/2 ≤ 1 + si i * y' 2 := by grind [Bd]
  have hs : Bd (si i : α) 1 := by cases i <;> simp only [si] <;> grind [Bd]
  have a := inv_le (show (0:α) < 1/2 by grind) (show 1/2 ≤ 1 + si i * y 2 by grind); have b := inv_le (show (0:α) < 1/2 by grind) l
  rw [inv_eq (show (1/2 : α) * 2 = 1 by grind)] at a b
  have j := inv1 (show 0 < 1 + si i * y 2 by grind); have k := inv1 (show 0 < 1 + si i * y' 2 by grind)
  have R := fun f hf => R f hf i (by grind); have R' := fun f hf => R' f hf i (by grind); unfold cu cv at R R'
  generalize (1 + si i * y 2)⁻¹ = J at *; generalize (1 + si i * y' 2)⁻¹ = K at *
  have B : ∀ t : Fin 3, Bd (2 * y t * J) 4 ∧ Bd (2 * y' t * K) 4 := fun t =>
    ⟨((two.mul (unit_bd ha t)).mul a).mono (by grind), ((two.mul (unit_bd hb t)).mul b).mono (by grind)⟩
  have e : K - J = (si i * y 2 - si i * y' 2) * (J * K) := by grind
  have E : ∀ t : Fin 3, Bd (2 * y' t * K - 2 * y t * J) (12 * r) := fun t => by
    rw [show 2 * y' t * K - 2 * y t * J = 2 * (y' t * (K - J) + -(y t - y' t) * J) by grind, e]
    exact (two.mul (((unit_bd hb t).mul (s2.mul (a.mul b))).add ((D t).neg.mul a))).mono (by grind)
  have S : ∀ {x r : α}, Bd x r → Bd (si i * x) r := fun h => (hs.mul h).mono (by grind)
  exact ⟨(i, ⟨_, (B 0).1⟩, ⟨_, S (B 1).1⟩), (i, ⟨_, (B 0).2⟩, ⟨_, S (B 1).2⟩), ⟨rfl, E 0, bdt (S (E 1)) (by grind) (Std.le_refl _)⟩, R, R'⟩
theorem pt4 {z : Co α × Co α} (h : IsPoint z) : ∃ x : Pt α, ∀ f, Hg f → f z.1 z.2 = at_ f x := by
  have o := OrderedRing.zero_lt_one (R := α)
  obtain ⟨x, _, _, e, _⟩ := pts h h (r := 1/10) (by rw [ds_self]; grind) (Std.le_refl _); exact ⟨x, e⟩
/-- functions of the points are functions of the unit vectors -/
theorem Hg.eq {f : Surf α} (hf : Hg f) {z w : Co α × Co α} (h : IsPoint z) (k : IsPoint w) (e : uv z = uv w) : f z.1 z.2 = f w.1 w.2 := by
  have o := OrderedRing.zero_lt_one (R := α)
  obtain ⟨⟨i, u, v⟩, ⟨_, u', v'⟩, ⟨a, b, c⟩, e1, e2⟩ := pts h k (r := 0) (by rw [e, ds_self]; grind) (by grind)
  cases a; rw [e1 f hf, e2 f hf, show u' = u from Subtype.ext (by grind [BI, Bd]), show v' = v from Subtype.ext (by grind [BI, Bd])]
/-! ## A path in the coordinates given by its ends -/
/-- what is used of a path; P is continuous with its first derivatives, has no crease, and goes from -U to U -/
structure Hom (P : α → Surf α) : Prop where
  os : ∀ s, Bd s 1 → OnSphere (P s)
  ct : ∀ i c, Ct fun s u v => fc (P s) (ix i) u v c
  cu : ∀ i c, Ct fun s u v => du (fc (P s) (ix i)) u v c
  cv : ∀ i c, Ct fun s u v => dv (fc (P s) (ix i)) u v c
  im : ∀ s i u v, Bd s 1 → 0 < gg (du (fc (P s) (ix i)) u v) (dv (fc (P s) (ix i)) u v)
  e1 : P 1 = sph
  e0 : ∀ a b c, P (-1) a b c = -sph a b c
/-- 3.2: `Hom` holds for the coordinates dot(e_i, x)/r² of p, and points with the same coordinates are the same -/
theorem coords (H : Complete α) {p : α → Surf α} (rp : Regular p) (ep : OppositeEnds p) :
    ∃ P : α → Surf α, Hom P ∧ ∀ s a b a' b', P s a b = P s a' b' → p s a b = p s a' b' := by
  obtain ⟨r, e0, e1, e2, r0, h0, h1, h2, h3, h4, h5, l1, l2⟩ := ep
  have r2 := pow_ps r0 2; have i := inv1 r2
  generalize (r ^ 2)⁻¹ = R at i
  let L : Vec α → Vec α := fun x => v3 (R * dot e0 x) (R * dot e1 x) (R * dot e2 x)
  have E : ∀ c, ∃ e, ∀ x, L x c = R * dot e x := fun c => match c with | 0 => ⟨e0, fun _ => rfl⟩ | 1 => ⟨e1, fun _ => rfl⟩ | 2 => ⟨e2, fun _ => rfl⟩
  -- L and `frame` are inverse to each other
  have LF : ∀ x, L (frame e0 e1 e2 x) = x := fun x => funext fun c => by
    have f0 : dot e0 (frame e0 e1 e2 x) = x 0 * dot e0 e0 + x 1 * dot e0 e1 + x 2 * dot e0 e2 := by simp only [Spec.dot, frame]; grind
    have f1 : dot e1 (frame e0 e1 e2 x) = x 0 * dot e0 e1 + x 1 * dot e1 e1 + x 2 * dot e1 e2 := by simp only [Spec.dot, frame]; grind
    have f2 : dot e2 (frame e0 e1 e2 x) = x 0 * dot e0 e2 + x 1 * dot e1 e2 + x 2 * dot e2 e2 := by simp only [Spec.dot, frame]; grind
    match c with | 0 => show R * _ = _; grind | 1 => show R * _ = _; grind | 2 => show R * _ = _; grind
  have FL : ∀ x, frame e0 e1 e2 (L x) = x := fun x => funext fun c => by
    have g : dot e0 (cross e1 e2) ^ 2 = dot e0 e0 * (dot e1 e1 * dot e2 e2 - dot e1 e2 ^ 2) - dot e0 e1 * (dot e0 e1 * dot e2 e2 - dot e1 e2 * dot e0 e2) +
      dot e0 e2 * (dot e0 e1 * dot e1 e2 - dot e1 e1 * dot e0 e2) := by simp only [Spec.dot, cross]; grind
    have z : ∀ x : Vec α, dot e0 (cross e1 e2) * x c = dot e0 x * cross e1 e2 c + dot e1 x * cross e2 e0 c + dot e2 x * cross e0 e1 c := fun x => by
      match c with | 0 | 1 | 2 => simp only [Spec.dot, cross]; grind
    have a := z x; have a0 := z e0; have a1 := z e1; have a2 := z e2
    rw [dcomm e1, dcomm e2, h0, h3, h4] at a0; rw [dcomm e2, h3, h1, h5] at a1; rw [h2, h4, h5] at a2
    rw [h0, h1, h2, h3, h4, h5] at g; have r6 := pow_ps r0 6
    show R * dot e0 x * e0 c + R * dot e1 x * e1 c + R * dot e2 x * e2 c = x c
    generalize dot e0 (cross e1 e2) = d at *
    have d0 : d ≠ 0 := by grind
    have : d * (R * dot e0 x * e0 c + R * dot e1 x * e1 c + R * dot e2 x * e2 c - x c) = 0 := by clear g z l1 l2; grind
    have := (Field.of_mul_eq_zero this).resolve_left d0; grind
  have S : ∀ s i, Bd s 1 → Sm (fc (p s) i) := fun s i h c => rp.smooth s i c h.1 h.2
  have LC : ∀ {F : α → α → α → Vec α}, (∀ c, Ct fun s u v => F s u v c) → ∀ c, Ct fun s u v => L (F s u v) c := fun {F} h c => by
    obtain ⟨e, he⟩ := E c; have t := fun c => (Ct.cst (e c)).mul H (h c)
    simp only [he]; exact (Ct.cst R).mul H (((t 0).add H (t 1)).add H (t 2))
  have LD : ∀ {F : α → Vec α} {F' : Vec α} {s : α} c, VD F F' s → HasD (fun t => L (F t) c) (L F' c) s := fun {F F' s} c h => by
    obtain ⟨e, he⟩ := E c; simp only [he]
    exact (VD.dot (U := fun _ => e) (U' := fun _ => 0) (fun c => .cst (e c) s) h).smul R |>.congr (fun _ => rfl) (by simp only [Spec.dot]; grind)
  let P : α → Surf α := fun s a b => L (p s a b)
  have Du : ∀ s i u v, Bd s 1 → du (fc (P s) (ix i)) u v = L (du (fc (p s) (ix i)) u v) ∧ dv (fc (P s) (ix i)) u v = L (dv (fc (p s) (ix i)) u v) := fun s i u v h =>
    ⟨funext fun c => deriv_eq (LD c ((S s _ h).V1 u v)), funext fun c => deriv_eq (LD c ((S s _ h).V2 u v))⟩
  refine ⟨P, ⟨fun s hs => ⟨fun c a b n => congrArg L (rp.point s c a b hs.1 hs.2 n), fun i c => ?_⟩, fun i => LC fun c => .of (rp.cont (ix i) c).1,
    fun i c => (LC (fun c => .of (rp.cont (ix i) c).2.1) c).congr fun s u v h => congrFun (Du s i u v h).1 c,
    fun i c => (LC (fun c => .of (rp.cont (ix i) c).2.2) c).congr fun s u v h => congrFun (Du s i u v h).2 c, fun s i u v hs => ?_, ?_, fun a b c => ?_⟩,
    fun s a b a' b' e => by rw [← FL (p s a b), ← FL (p s a' b')]; exact congrArg _ e⟩
  · obtain ⟨e, he⟩ := E c; have t := fun c => (Smooth.cst H (e c)).mul H (S s i hs c)
    show Smooth fun u v => L _ c; simp only [he]; exact (Smooth.cst H R).mul H (((t 0).add H (t 1)).add H (t 2))
  · obtain ⟨o, m⟩ := of_regular rp hs.1 hs.2; obtain ⟨m0, m1⟩ := ch_imm H o m; obtain ⟨g0, g1, _⟩ := face_gg H o u v
    have g : 0 < gg (du (fc (p s) (ix i)) u v) (dv (fc (p s) (ix i)) u v) := by
      have q : (0:α) < (1/2 * (1/2)) ^ 2 := pow_ps (by grind) 2
      cases i <;> simp only [ix]
      · rw [g0]; exact OrderedRing.mul_pos q (m0 _ _)
      · rw [g1]; exact OrderedRing.mul_pos q (m1 _ _)
    have D : ∀ x y, dot (frame e0 e1 e2 x) (frame e0 e1 e2 y) = r ^ 2 * dot x y := fun x y => by
      have : dot (frame e0 e1 e2 x) (frame e0 e1 e2 y) = x 0 * y 0 * dot e0 e0 + x 1 * y 1 * dot e1 e1 + x 2 * y 2 * dot e2 e2 + (x 0 * y 1 + x 1 * y 0) * dot e0 e1 +
        (x 0 * y 2 + x 2 * y 0) * dot e0 e2 + (x 1 * y 2 + x 2 * y 1) * dot e1 e2 := by simp only [Spec.dot, frame]; grind
      rw [this, h0, h1, h2, h3, h4, h5]; unfold Spec.dot; grind
    rw [(Du s i u v hs).1, (Du s i u v hs).2]; rw [← FL (du _ u v), ← FL (dv _ u v)] at g
    refine pos_of (D := r ^ 2) ?_; unfold gg at g ⊢; rw [D, D, D] at g; grind
  · funext a b; exact (congrArg L (l1 a b)).trans (LF _)
  · have : ∀ x, L (fun c => -x c) c = -L x c := fun x => by obtain ⟨e, he⟩ := E c; rw [he, he]; simp only [Spec.dot]; grind
    show L (p (-1) a b) c = _; rw [show p (-1) a b = fun c => -frame e0 e1 e2 (sph a b) c from funext (l2 a b), this, LF]
end Sheets
