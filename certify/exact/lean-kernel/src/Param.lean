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
/-- near a point where a vector is not 0 all values have a positive product -/
theorem dot_near {c : Vec α} (n : 0 < dot c c) : ∃ ε, 0 < ε ∧ ∀ a b : Vec α, (∀ k, Bd (a k - c k) ε) → (∀ k, Bd (b k - c k) ε) → 0 < dot a b := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ k, Bd (c k) M := by
    obtain ⟨x, hx, _⟩ := abs_ex (c 0); obtain ⟨y, hy, _⟩ := abs_ex (c 1); obtain ⟨z, hz, _⟩ := abs_ex (c 2)
    have := hx.nonneg; have := hy.nonneg; have := hz.nonneg
    exact ⟨x + y + z, fun k => match k with | 0 => hx.mono (by grind) | 1 => hy.mono (by grind) | 2 => hz.mono (by grind)⟩
  have o := OrderedRing.zero_lt_one (R := α); have M0 := (hM 0).nonneg
  obtain ⟨e, e0, l⟩ := small (show 0 ≤ 6 * M + 3 by grind) (half_pos' n)
  obtain ⟨ε, h0, h1, h2⟩ := min2 e0 o
  refine ⟨ε, h0, fun a b ha hb => ?_⟩
  have := OrderedRing.mul_le_mul_of_nonneg_left h1 (show 0 ≤ 6 * M + 3 by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_left h2 (lle h0)
  have P := fun k => (((hM k).mul (hb k)).add ((ha k).mul (hM k))).add ((ha k).mul (hb k))
  have p0 := (P 0).1; have p1 := (P 1).1; have p2 := (P 2).1; clear P ha hb hM; unfold Spec.dot at *; grind
/-- a vector whose square is not positive is 0 -/
theorem dot_zero {x : Vec α} (h : ¬0 < dot x x) (c : Fin 3) : x c = 0 := by
  have := sqs (x 0); have := sqs (x 1); have := sqs (x 2); unfold Spec.dot at h
  have z : x c * x c = 0 := match c with | 0 | 1 | 2 => by grind
  exact (Field.of_mul_eq_zero z).elim id id
end Plane
namespace Sheets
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
theorem nm_neg {u v : Vec α} (h : ∀ i, u i = -v i) : nm u = nm v := by
  have a := nm_le.2 fun i => h i ▸ (nm_bd v i).neg
  have b : nm v ≤ nm u := nm_le.2 fun i => by have := (nm_bd u i).neg; rw [h i] at this; exact cast (by congr 1; grind) this
  grind
/-- the distance of two vectors -/
noncomputable def ds (u v : Vec α) : α := nm fun i => u i - v i
theorem ds_le {u v : Vec α} {r : α} : ds u v ≤ r ↔ ∀ i, Bd (u i - v i) r := nm_le
theorem ds_nn (u v : Vec α) : 0 ≤ ds u v := nm_nn _
theorem ds_comm (u v : Vec α) : ds u v = ds v u := nm_neg fun i => by grind
theorem ds_tri (u v x : Vec α) : ds u x ≤ ds u v + ds v x := nm_add fun i => by grind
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
theorem mul_near (a b : α) {ε : α} (he : 0 < ε) : ∃ η, 0 < η ∧ ∀ a' b', Bd (a' - a) η → Bd (b' - b) η → Bd (a' * b' - a * b) ε := by
  obtain ⟨A, hA, _⟩ := abs_ex a; obtain ⟨B, hB, _⟩ := abs_ex b
  have o := OrderedRing.zero_lt_one (R := α); have := hA.nonneg; have := hB.nonneg
  obtain ⟨e, e0, l⟩ := small (show 0 ≤ A + B + 1 by grind) he
  obtain ⟨η, h0, h1, h2⟩ := min2 e0 o
  refine ⟨η, h0, fun a' b' x y => ?_⟩
  have m1 := OrderedRing.mul_le_mul_of_nonneg_left h1 (show 0 ≤ A + B + 1 by grind)
  have m2 := OrderedRing.mul_le_mul_of_nonneg_left h2 (lle h0)
  rw [show a' * b' - a * b = (a' - a) * (b' - b) + (a' - a) * b + a * (b' - b) by grind]
  exact (((x.mul y).add (x.mul hB)).add (hA.mul y)).mono (by grind)
section
variable {F G : α → α → α → α} (h : Ct F) (k : Ct G)
include h k
theorem Ct.both {R : α → α → α → α} (e : ∀ s u v ε, 0 < ε → ∃ η, 0 < η ∧ ∀ s' u' v', Bd (F s' u' v' - F s u v) η → Bd (G s' u' v' - G s u v) η →
    Bd (R s' u' v' - R s u v) ε) : Ct R := fun s u v ε hs he => by
  obtain ⟨η, h0, e⟩ := e s u v ε he
  obtain ⟨a, a0, h⟩ := h s u v η hs h0; obtain ⟨b, b0, k⟩ := k s u v η hs h0; obtain ⟨d, d0, d1, d2⟩ := min2 a0 b0
  exact ⟨d, d0, fun s' u' v' x p q r => e _ _ _ (h _ _ _ x (p.mono d1) (q.mono d1) (r.mono d1)) (k _ _ _ x (p.mono d2) (q.mono d2) (r.mono d2))⟩
theorem Ct.add : Ct fun s u v => F s u v + G s u v := h.both k fun s u v ε he => ⟨ε / 2, half_pos' he, fun _ _ _ a b => by grind [Bd]⟩
theorem Ct.sub : Ct fun s u v => F s u v - G s u v := h.both k fun s u v ε he => ⟨ε / 2, half_pos' he, fun _ _ _ a b => by grind [Bd]⟩
theorem Ct.mul : Ct fun s u v => F s u v * G s u v := h.both k fun s u v ε he => by
  obtain ⟨η, h0, h⟩ := mul_near (F s u v) (G s u v) he; exact ⟨η, h0, fun _ _ _ => h _ _⟩
end
theorem Ct.cst (c : α) : Ct fun _ _ _ => c := fun _ _ _ _ _ he => ⟨1, OrderedRing.zero_lt_one, fun _ _ _ _ _ _ _ => .z (lle he)⟩
theorem Ct.smooth {f : α → α → α} (h : Smooth f) : Ct fun _ => f := .of (C0_iff.2 h.pd.1)
/-! ## The circle -/
/-- the half circle from (1, 0) through (0, 1) to (-1, 0), for 0 ≤ p ≤ 2 -/
def half (p : α) : α × α := (2 * (1 - p) * (1 + (1 - p) ^ 2)⁻¹, (1 - (1 - p) ^ 2) * (1 + (1 - p) ^ 2)⁻¹)
def sg (n : Int) : α := if n % 2 = 0 then 1 else -1
theorem sg_1 (n : Int) : sg (n + 1) = -(sg n : α) := by
  unfold sg; rcases Int.emod_two_eq n with h | h
  · rw [ite_eq_right (by omega), ite_eq_left h]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; grind
open Classical in
/-- the whole circle, with period 4: q(p + 2) = -q(p) -/
noncomputable def q (p : α) : α × α :=
  if h : ∃ n : Int, 2 * (n : α) ≤ p ∧ p < 2 * (n : α) + 2 then (sg h.choose * (half (p - 2 * h.choose)).1, sg h.choose * (half (p - 2 * h.choose)).2) else (1, 0)
theorem q_on (n : Int) {p : α} (a : 2 * (n : α) ≤ p) (b : p ≤ 2 * (n : α) + 2) : q p = (sg n * (half (p - 2 * n)).1, sg n * (half (p - 2 * n)).2) := by
  have c : ((n + 1 : Int) : α) = n + 1 := by rw [Ring.intCast_add, Ring.intCast_one]
  have ex : ∃ n : Int, 2 * (n : α) ≤ p ∧ p < 2 * (n : α) + 2 := by
    by_cases h : p < 2 * (n : α) + 2
    · exact ⟨n, a, h⟩
    · exact ⟨n + 1, by grind, by have := OrderedRing.zero_lt_one (R := α); grind⟩
  unfold q; rw [dite_eq_left ex]; have ⟨k1, k2⟩ := ex.choose_spec; generalize ex.choose = m at *
  have c' : ((m + 1 : Int) : α) = m + 1 := by rw [Ring.intCast_add, Ring.intCast_one]
  have l1 := OrderedRing.lt_of_intCast_lt_intCast (R := α) m (n + 1 + 1) (by rw [Ring.intCast_add, c, Ring.intCast_one]; have := OrderedRing.zero_lt_one (R := α); grind)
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
theorem half_lip {p p' r : α} (hp : Bd (1 - p) 1) (hp' : Bd (1 - p') 1) (h : Bd (p - p') r) : Bd ((half p).1 - (half p').1) (4 * r) ∧ Bd ((half p).2 - (half p').2) (4 * r) := by
  have o := OrderedRing.zero_lt_one (R := α)
  have B : ∀ m : α, (1 + m ^ 2) * (1 + m ^ 2)⁻¹ = 1 ∧ Bd (1 + m ^ 2)⁻¹ 1 := fun m => by
    have := OrderedRing.sq_nonneg (a := m)
    have k := inv_le o (show 1 ≤ 1 + m ^ 2 by grind); rw [Field.inv_one] at k; exact ⟨inv1 (by grind), k⟩
  obtain ⟨i, bi⟩ := B (1 - p); obtain ⟨j, bj⟩ := B (1 - p')
  have b := bi.mul bj; have m := hp.mul hp'
  unfold half; dsimp only; clear B bi bj
  generalize (1 + (1 - p) ^ 2)⁻¹ = I at *; generalize (1 + (1 - p') ^ 2)⁻¹ = J at *
  constructor
  · have := ((h.mul (show Bd (-(2 * (1 - (1 - p) * (1 - p')))) 4 by grind [Bd])).mul b); clear b m hp hp' h
    exact cast (by congr 1 <;> grind) this
  · have := ((h.mul (show Bd (2 * ((1 - p) + (1 - p'))) 4 by grind [Bd])).mul b); clear b m hp hp' h
    exact cast (by congr 1 <;> grind) this
section
variable (H : Complete α)
include H
theorem floor (p : α) : ∃ n : Int, 2 * (n : α) ≤ p ∧ p < 2 * (n : α) + 2 := by
  have o := OrderedRing.zero_lt_one (R := α)
  have c : ∀ n : Int, ((n + 1 : Int) : α) = n + 1 := fun n => by rw [Ring.intCast_add, Ring.intCast_one]
  have c0 : ((0 : Int) : α) = 0 := Ring.intCast_zero
  refine Classical.byContradiction fun no => ?_
  -- otherwise the half line of the numbers above some 2 n, or that of the others, has no end
  have up : ∀ m : Int, 2 * (m : α) ≤ p → ∀ n : Nat, 2 * ((m + n : Int) : α) ≤ p := fun m h n => by
    induction n with
    | zero => rw [show m + ((0 : Nat) : Int) = m by omega]; exact h
    | succ n i => rw [show m + ((n + 1 : Nat) : Int) = (m + n) + 1 by omega, c]; refine Classical.byContradiction fun k => no ⟨_, i, by grind⟩
  have arch : ∀ x : α, ∃ n : Nat, x < 2 * ((n : Int) : α) := fun x => Classical.byContradiction fun k => by
    have k : ∀ n : Nat, 2 * ((n : Int) : α) ≤ x := fun n => Classical.byContradiction fun l => k ⟨n, by grind⟩
    obtain ⟨s, a, b⟩ := H (fun y => ∃ n : Nat, y = 2 * ((n : Int) : α)) ⟨_, 0, rfl⟩ ⟨x, fun _ ⟨n, e⟩ => e ▸ k n⟩
    have := b (s - 2) fun _ ⟨n, e⟩ => by have := a _ ⟨n + 1, rfl⟩; rw [show ((n + 1 : Nat) : Int) = (n : Int) + 1 by omega, c] at this; grind
    grind
  obtain ⟨n, h⟩ := arch p; obtain ⟨m, k⟩ := arch (-p)
  have e : ((-(m : Int) : Int) : α) = -((m : Int) : α) := Ring.intCast_neg _
  have := up (-(m : Int)) (by rw [e]; grind) (m + n)
  rw [show -(m : Int) + ((m + n : Nat) : Int) = n by omega] at this; grind
theorem q_1 (p : α) : (q p).1 * (q p).1 + (q p).2 * (q p).2 = 1 := by
  obtain ⟨n, a, b⟩ := floor H p; rw [q_on n a (lle b)]; have := half_1 (p - 2 * n); have s : (sg n : α) * sg n = 1 := by unfold sg; split <;> grind
  dsimp only; generalize half (p - 2 * n) = h at *; generalize (sg n : α) = s at *; grind
theorem q_bd (p : α) : Bd (q p).1 1 ∧ Bd (q p).2 1 := by
  have := q_1 H p; have a := sqs (q p).1; have b := sqs (q p).2
  have B : ∀ x : α, x * x ≤ 1 → Bd x 1 := fun x h => by
    have o := OrderedRing.zero_lt_one (R := α)
    constructor <;> refine Classical.byContradiction fun k => ?_
    · have := OrderedRing.mul_pos (show 0 < -1 - x by grind) (show 0 < 1 - x by grind); grind
    · have := OrderedRing.mul_pos (show 0 < x - 1 by grind) (show 0 < 1 + x by grind); grind
  exact ⟨B _ (by grind), B _ (by grind)⟩
theorem q_2 (p : α) : q (p + 2) = (-(q p).1, -(q p).2) := by
  obtain ⟨n, a, b⟩ := floor H p
  have c : ((n + 1 : Int) : α) = n + 1 := by rw [Ring.intCast_add, Ring.intCast_one]
  have s := sg_1 (α := α) n
  rw [q_on n a (lle b), q_on (n + 1) (p := p + 2) (by grind) (by grind), s, c, show p + 2 - 2 * ((n:α) + 1) = p - 2 * n by grind]; congr 1 <;> grind
theorem q_4 (p : α) : q (p + 4) = q p := by
  rw [show p + 4 = p + 2 + 2 by grind, q_2 H, q_2 H]; refine Prod.ext ?_ ?_ <;> grind
theorem q_lip {p p' r : α} (h : Bd (p - p') r) : Bd ((q p).1 - (q p').1) (4 * r) ∧ Bd ((q p).2 - (q p').2) (4 * r) := by
  have E : ∀ (n : Int) (p p' r : α), 2 * (n : α) ≤ p → p ≤ 2 * n + 2 → 2 * (n : α) ≤ p' → p' ≤ 2 * n + 2 → Bd (p - p') r →
      Bd ((q p).1 - (q p').1) (4 * r) ∧ Bd ((q p).2 - (q p').2) (4 * r) := fun n p p' r a b a' b' h => by
    have := half_lip (p := p - 2 * n) (p' := p' - 2 * n) (r := r) ⟨by grind, by grind⟩ ⟨by grind, by grind⟩ (cast (by congr 1; grind) h)
    rw [q_on n a b, q_on n a' b']; unfold sg; clear h; dsimp only; split <;> grind [Bd]
  have W : ∀ p p' r : α, p ≤ p' → Bd (p - p') r → Bd ((q p).1 - (q p').1) (4 * r) ∧ Bd ((q p).2 - (q p').2) (4 * r) := fun p p' r l h => by
    obtain ⟨n, a, b⟩ := floor H p
    have c : ((n + 1 : Int) : α) = n + 1 := by rw [Ring.intCast_add, Ring.intCast_one]
    by_cases k : p' ≤ 2 * n + 2
    · exact E n p p' r a (lle b) (by grind) k h
    by_cases k' : p' ≤ 2 * n + 4
    · have x := E n p (2 * n + 2) (2 * n + 2 - p) a (lle b) (by grind) (Std.le_refl _) ⟨by grind, by grind⟩
      have y := E (n + 1) (2 * n + 2) p' (p' - (2 * n + 2)) (by grind) (by grind) (by grind) (by grind) ⟨by grind, by grind⟩
      clear E; grind [Bd]
    · have x := q_bd H p; have y := q_bd H p'; clear E; grind [Bd]
  by_cases c : p ≤ p'
  · exact W _ _ _ c h
  · have := W p' p r (by grind) (cast (by congr 1; grind) h.neg); clear W E; grind [Bd]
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
  have B : ∀ x : α, x * x ≤ 1 → Bd x 1 := fun x h => by
    have o := OrderedRing.zero_lt_one (R := α)
    constructor <;> refine Classical.byContradiction fun k => ?_
    · have := OrderedRing.mul_pos (show 0 < -1 - x by grind) (show 0 < 1 - x by grind); grind
    · have := OrderedRing.mul_pos (show 0 < x - 1 by grind) (show 0 < 1 + x by grind); grind
  have := sqs (y 0); have := sqs (y 1); have := sqs (y 2); unfold Spec.dot at h
  exact match i with | 0 => B _ (by grind) | 1 => B _ (by grind) | 2 => B _ (by grind)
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
/-- U changes by at most 16 times the change of (k, p) -/
theorem U_lip {x y : α × α} {r : α} (hx : 0 ≤ x.1 ∧ x.1 ≤ 1) (hy : 0 ≤ y.1 ∧ y.1 ≤ 1) (h : Bd (x.1 - y.1) r) (h' : Bd (x.2 - y.2) r) : ds (U x) (U y) ≤ 16 * r := by
  obtain ⟨k, p⟩ := x; obtain ⟨k', p'⟩ := y; dsimp only at *
  have o := OrderedRing.zero_lt_one (R := α); have r0 := h.nonneg
  obtain ⟨a, b, c⟩ := U_eq H k p; obtain ⟨a', b', c'⟩ := U_eq H k' p'; obtain ⟨i, bi, _⟩ := den k; obtain ⟨j, bj, _⟩ := den k'
  obtain ⟨q1, q2⟩ := q_lip H h'; obtain ⟨b1, b2⟩ := q_bd H p'
  generalize hD : (k * k + (1 - k) * (1 - k))⁻¹ = D at *; generalize hE : (k' * k' + (1 - k') * (1 - k'))⁻¹ = E at *
  have s : Bd (1 - (k + k')) 1 := ⟨by grind, by grind⟩
  have g : Bd (2 * k * (1 - k)) (1/2) := ⟨by have := mul_nn hx.1 (show 0 ≤ 1 - k by grind); grind, by have := sqs (1 - 2 * k); grind⟩
  have two : Bd (2 : α) 2 := .self (by grind)
  have e0 : D - E = (k - k') * (1 - (k + k')) * (D * E) * 2 := (show ∀ k k' D E : α, (k * k + (1 - k) * (1 - k)) * D = 1 →
    (k' * k' + (1 - k') * (1 - k')) * E = 1 → D - E = (k - k') * (1 - (k + k')) * (D * E) * 2 by intros; grind) _ _ _ _ i j
  have dd : Bd (D - E) (8 * r) := e0 ▸ (((h.mul s).mul (bi.mul bj)).mul two).mono (by grind)
  have e1 : ∀ k k' D E : α, (1 - 2 * k) * D - (1 - 2 * k') * E = (1 - 2 * k) * (D - E) + -(k - k') * E * 2 := by intros; grind
  have e2 : ∀ k k' D E : α, 2 * k * (1 - k) * D - 2 * k' * (1 - k') * E = 2 * k * (1 - k) * (D - E) + (k - k') * (1 - (k + k')) * E * 2 := by intros; grind
  have h1 : Bd ((1 - 2 * k) * D - (1 - 2 * k') * E) (12 * r) := e1 .. ▸
    (((show Bd (1 - 2 * k) 1 from ⟨by grind, by grind⟩).mul dd).add (((h.neg).mul bj).mul two)).mono (by grind)
  have h2 : Bd (2 * k * (1 - k) * D - 2 * k' * (1 - k') * E) (12 * r) := e2 .. ▸ ((g.mul dd).add (((h.mul s).mul bj).mul two)).mono (by grind)
  have gd : Bd (2 * k * (1 - k) * D) 1 := (g.mul bi).mono (by grind)
  refine ds_le.2 (all3.2 ⟨?_, ?_, ?_⟩)
  · rw [a, a']; exact cast (by congr 1; grind) (((gd.mul q1).add (h2.mul b1)).mono (show _ ≤ 16 * r by grind))
  · rw [b, b']; exact cast (by congr 1; grind) (((gd.mul q2).add (h2.mul b2)).mono (show _ ≤ 16 * r by grind))
  · rw [c, c']; exact h1.mono (by grind)
end
/-- two unit vectors that differ little in the coordinates 0 and 1 have nearly the same or nearly opposite heights -/
theorem near_ref {x y : Vec α} (hx : dot x x = 1) (hy : dot y y = 1) {s τ : α} (h : Bd (x 0 - y 0) s) (k : Bd (x 1 - y 1) s) (t0 : 0 ≤ τ) (hs : 4 * s ≤ τ ^ 2) :
    Bd (x 2 - y 2) τ ∨ Bd (x 2 + y 2) τ := by
  have a := h.mul ((unit_bd hx 0).add (unit_bd hy 0)); have b := k.mul ((unit_bd hx 1).add (unit_bd hy 1))
  have c : Bd ((x 2 - y 2) * (x 2 + y 2)) (τ ^ 2) := ((a.add b).neg.mono (show _ ≤ τ ^ 2 by grind)) |> cast (by congr 1; unfold Spec.dot at hx hy; grind)
  obtain ⟨u, hu, eu⟩ := abs_ex (x 2 - y 2); obtain ⟨v, hv, ev⟩ := abs_ex (x 2 + y 2); have := hu.nonneg; have := hv.nonneg
  by_cases l : u ≤ τ
  · exact .inl (hu.mono l)
  by_cases m : v ≤ τ
  · exact .inr (hv.mono m)
  · have := OrderedRing.mul_pos (show 0 < u - τ by grind) (show 0 < v - τ by grind); have := mul_nn t0 (show 0 ≤ u - τ by grind)
    have := mul_nn t0 (show 0 ≤ v - τ by grind)
    have e : u * v = (x 2 - y 2) * (x 2 + y 2) ∨ u * v = -((x 2 - y 2) * (x 2 + y 2)) := by clear a b hx hy; rcases eu with e | e <;> rcases ev with e' | e' <;> rw [e, e'] <;> grind
    have sqn : 0 < (u - τ) * (v - τ) := by assumption
    clear a b hx hy hu hv eu ev; by_cases z : τ = 0
    · subst z; grind [Bd]
    · grind [Bd]
/-! ## Two charts: z = (u + iv)/2 and 1/z = (u + iv)/2 (the faces 0 and 1, for all u, v) -/
def ix : Bool → Fin 6 | false => 0 | true => 1
def si : Bool → α | false => 1 | true => -1
theorem si_2 (i : Bool) : (si i : α) * si i = 1 := by cases i <;> simp only [si] <;> grind
/-- the unit vector of the point (u, v) of a chart -/
theorem sph_fc (i : Bool) (u v : α) : let w := (1 + (1/2 * u) ^ 2 + (1/2 * v) ^ 2)⁻¹
    fc sph (ix i) u v = (fun | 0 => u * w | 1 => si i * (v * w) | 2 => si i * (2 * w - 1) : Vec α) := by
  have j := inv1 (show 0 < 1 + (1/2 * u) ^ 2 + (1/2 * v) ^ 2 by
    have := OrderedRing.sq_nonneg (a := 1/2 * u); have := OrderedRing.sq_nonneg (a := 1/2 * v); have := OrderedRing.zero_lt_one (R := α); grind)
  funext c; unfold fc
  cases i <;> simp only [ix, si, face, sph, Co.reConj, Field.div_eq_mul_inv]
  · rw [show 1 * 2⁻¹ * u * (1 * 2⁻¹ * u) + 1 * 2⁻¹ * v * (1 * 2⁻¹ * v) + (1 * 1 + 0 * 0) = 1 + (1 * 2⁻¹ * u) ^ 2 + (1 * 2⁻¹ * v) ^ 2 by grind]
    simp only [Field.div_eq_mul_inv] at j; generalize (1 + (1 * 2⁻¹ * u) ^ 2 + (1 * 2⁻¹ * v) ^ 2)⁻¹ = w at *; match c with | 0 | 1 | 2 => dsimp only; grind
  · rw [show 1 * 1 + 0 * 0 + (1 * 2⁻¹ * u * (1 * 2⁻¹ * u) + 1 * 2⁻¹ * v * (1 * 2⁻¹ * v)) = 1 + (1 * 2⁻¹ * u) ^ 2 + (1 * 2⁻¹ * v) ^ 2 by grind]
    simp only [Field.div_eq_mul_inv] at j; generalize (1 + (1 * 2⁻¹ * u) ^ 2 + (1 * 2⁻¹ * v) ^ 2)⁻¹ = w at *; match c with | 0 | 1 | 2 => dsimp only; grind
/-- the coordinates of a unit vector in a chart -/
def cu (i : Bool) (y : Vec α) : α := 2 * y 0 * (1 + si i * y 2)⁻¹
def cv (i : Bool) (y : Vec α) : α := si i * (2 * y 1 * (1 + si i * y 2)⁻¹)
/-- a function of the points of the sphere -/
def Hg (f : Surf α) : Prop := ∀ c a b, (c.re ≠ 0 ∨ c.im ≠ 0) → f (c * a) (c * b) = f a b
theorem mulc (a b : Co α) : a * b = b * a := by apply ce <;> simp only [mre, mim] <;> grind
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
/-- functions of the points are functions of the unit vectors -/
theorem Hg.eq {f : Surf α} (hf : Hg f) {z w : Co α × Co α} (h : IsPoint z) (k : IsPoint w) (e : sph z.1 z.2 = sph w.1 w.2) : f z.1 z.2 = f w.1 w.2 := by
  have : ∃ i : Bool, 1 + si i * sph z.1 z.2 2 ≠ 0 := by
    have o := OrderedRing.zero_lt_one (R := α)
    by_cases c : 1 + 1 * sph z.1 z.2 2 = 0
    · exact ⟨true, by simp only [si]; grind⟩
    · exact ⟨false, c⟩
  obtain ⟨i, n⟩ := this; rw [rep hf h i n, rep hf k i (e ▸ n), e]
/-- different unit vectors belong to different points -/
theorem differ {z w : Co α × Co α} (h : IsPoint z) (k : IsPoint w) (n : sph z.1 z.2 ≠ sph w.1 w.2) : Differ z w := fun e => n (by
  have z0 : ∀ {a b : Co α}, (a.re ≠ 0 ∨ a.im ≠ 0) → a * b = ⟨0, 0⟩ → ¬(b.re ≠ 0 ∨ b.im ≠ 0) := fun {a b} n e m => by
    have := Geo.rc_pos _ n; have := Geo.rc_pos _ m; have := OrderedRing.mul_pos (Geo.rc_pos _ n) (Geo.rc_pos _ m)
    have e1 := congrArg Co.re e; have e2 := congrArg Co.im e; simp only [mre, mim, Co.reConj] at *
    have : (a.re * a.re + a.im * a.im) * (b.re * b.re + b.im * b.im) = (a.re * b.re - a.im * b.im) ^ 2 + (a.re * b.im + a.im * b.re) ^ 2 := by grind
    rw [e1, e2] at this; grind
  have zz : ∀ {b : Co α}, ¬(b.re ≠ 0 ∨ b.im ≠ 0) → b = ⟨0, 0⟩ := fun h => ce (by grind) (by grind)
  have zm : ∀ b : Co α, b * ⟨0, 0⟩ = ⟨0, 0⟩ := fun b => by apply ce <;> simp only [mre, mim] <;> grind
  by_cases a : z.2.re ≠ 0 ∨ z.2.im ≠ 0
  · have b : w.2.re ≠ 0 ∨ w.2.im ≠ 0 := Classical.byContradiction fun b => by
      rw [zz b, zm, mulc] at e; exact (z0 a e.symm) (k.resolve_right b)
    rw [← Geo.sph_scale w.2 z.1 z.2 b, ← Geo.sph_scale z.2 w.1 w.2 a, mulc w.2 z.1, e, mulc w.1, mulc w.2]
  · have a' := h.resolve_right a
    have b := z0 a' (by rw [e, zz a, zm]); have b' := k.resolve_right b
    rw [← Geo.sph_scale w.1 z.1 z.2 b', ← Geo.sph_scale z.1 w.1 w.2 a', mulc w.1 z.1, zz a, zz b, zm, zm])
/-- two unit vectors at distance ≤ r ≤ 1/10 lie in one chart, in the square of half width 4, and their coordinates differ by at most 12 r -/
theorem chart {y y' : Vec α} (h : dot y y = 1) (h' : dot y' y' = 1) {r : α} (d : ds y y' ≤ r) (r1 : r ≤ 1/10) : ∃ i : Bool,
    (1 + si i * y 2 ≠ 0 ∧ 1 + si i * y' 2 ≠ 0) ∧ (Bd (cu i y) 4 ∧ Bd (cv i y) 4 ∧ Bd (cu i y') 4 ∧ Bd (cv i y') 4) ∧
    Bd (cu i y' - cu i y) (12 * r) ∧ Bd (cv i y' - cv i y) (12 * r) := by
  have o := OrderedRing.zero_lt_one (R := α); have D := ds_le.1 d
  obtain ⟨i, s1, s2⟩ : ∃ i : Bool, 0 ≤ si i * y 2 ∧ Bd (si i * y 2 - si i * y' 2) r := by
    have := D 2
    by_cases c : 0 ≤ y 2
    · exact ⟨false, by simp only [si]; grind [Bd]⟩
    · exact ⟨true, by simp only [si]; grind [Bd]⟩
  have r0 := s2.nonneg; have two : Bd (2:α) 2 := .self (by grind)
  have n : 0 < 1 + si i * y 2 := by grind
  have l : 1/2 ≤ 1 + si i * y' 2 := by grind [Bd]
  have hs : Bd (si i : α) 1 := by cases i <;> simp only [si] <;> grind [Bd]
  refine ⟨i, ⟨by grind, by grind⟩, ?_⟩; unfold cu cv
  have a := inv_le (show (0:α) < 1/2 by grind) (show 1/2 ≤ 1 + si i * y 2 by grind); have b := inv_le (show (0:α) < 1/2 by grind) l
  rw [inv_eq (show (1/2 : α) * 2 = 1 by grind)] at a b
  have j := inv1 n; have k := inv1 (show 0 < 1 + si i * y' 2 by grind)
  generalize (1 + si i * y 2)⁻¹ = J at *; generalize (1 + si i * y' 2)⁻¹ = K at *
  have B : ∀ t : Fin 3, Bd (2 * y t * J) 4 ∧ Bd (2 * y' t * K) 4 := fun t =>
    ⟨((two.mul (unit_bd h t)).mul a).mono (by grind), ((two.mul (unit_bd h' t)).mul b).mono (by grind)⟩
  have e : K - J = (si i * y 2 - si i * y' 2) * (J * K) := by grind
  have E : ∀ t : Fin 3, Bd (2 * y' t * K - 2 * y t * J) (12 * r) := fun t => by
    rw [show 2 * y' t * K - 2 * y t * J = 2 * (y' t * (K - J) + -(y t - y' t) * J) by grind, e]
    exact (two.mul (((unit_bd h' t).mul (s2.mul (a.mul b))).add ((D t).neg.mul a))).mono (by grind)
  have S : ∀ {x r : α}, Bd x r → Bd (si i * x) r := fun h => (hs.mul h).mono (by grind)
  exact ⟨⟨(B 0).1, S (B 1).1, (B 0).2, S (B 1).2⟩, E 0, cast (by congr 1; grind) (S (E 1))⟩
/-! ## A path in the coordinates given by its ends -/
/-- what is used of a path; P is continuous with its first derivatives, has no crease, and goes from -U to U -/
structure Hom (P : α → Surf α) : Prop where
  hg : ∀ s, Bd s 1 → Hg (P s)
  sm : ∀ s i, Bd s 1 → Sm (fc (P s) (ix i))
  ct : ∀ i c, Ct fun s u v => fc (P s) (ix i) u v c
  cu : ∀ i c, Ct fun s u v => du (fc (P s) (ix i)) u v c
  cv : ∀ i c, Ct fun s u v => dv (fc (P s) (ix i)) u v c
  im : ∀ s i u v, Bd s 1 → 0 < gg (du (fc (P s) (ix i)) u v) (dv (fc (P s) (ix i)) u v)
  e1 : P 1 = sph
  e0 : ∀ a b c, P (-1) a b c = -sph a b c
/-- the coordinates dot(e_i, x)/r² -/
def co (E : Fin 3 → Vec α) (R : α) (x : Vec α) : Vec α := fun i => R * dot (E i) x
/-- 3.2: `Hom` holds for the coordinates of p, and points with the same coordinates are the same -/
theorem coords (H : Complete α) {p : α → Surf α} (rp : Regular p) (ep : OppositeEnds p) :
    ∃ P : α → Surf α, Hom P ∧ ∀ s a b a' b', P s a b = P s a' b' → p s a b = p s a' b' := by
  obtain ⟨r, e0, e1, e2, r0, h0, h1, h2, h3, h4, h5, l1, l2⟩ := ep
  let E : Fin 3 → Vec α := fun | 0 => e0 | 1 => e1 | 2 => e2
  have r2 := pow_ps r0 2; have i := inv1 r2; have ip := inv_pos r2
  generalize (r ^ 2)⁻¹ = R at i ip
  have d0 : dot e0 (cross e1 e2) ≠ 0 := fun k => by
    have g : dot e0 (cross e1 e2) ^ 2 = dot e0 e0 * (dot e1 e1 * dot e2 e2 - dot e1 e2 ^ 2) - dot e0 e1 * (dot e0 e1 * dot e2 e2 - dot e1 e2 * dot e0 e2) +
      dot e0 e2 * (dot e0 e1 * dot e1 e2 - dot e1 e1 * dot e0 e2) := by simp only [Spec.dot, cross]; grind
    rw [k, h0, h1, h2, h3, h4, h5] at g; have := pow_ps r0 6; clear l1 l2; grind
  -- a vector is known by its coordinates, and by its products with the e_i × e_j
  have z1 : ∀ x : Vec α, dot e0 x = 0 → dot e1 x = 0 → dot e2 x = 0 → ∀ c, x c = 0 := fun x a b d c => by
    have : dot e0 (cross e1 e2) * x c = dot e0 x * cross e1 e2 c + dot e1 x * cross e2 e0 c + dot e2 x * cross e0 e1 c := by
      match c with | 0 | 1 | 2 => simp only [Spec.dot, cross]; grind
    rw [a, b, d] at this; exact (Field.of_mul_eq_zero (show _ = 0 by rw [this]; grind)).resolve_left d0
  have z2 : ∀ x : Vec α, dot (cross e1 e2) x = 0 → dot (cross e2 e0) x = 0 → dot (cross e0 e1) x = 0 → ∀ c, x c = 0 := fun x a b d c => by
    have : dot e0 (cross e1 e2) * x c = dot (cross e1 e2) x * e0 c + dot (cross e2 e0) x * e1 c + dot (cross e0 e1) x * e2 c := by
      match c with | 0 | 1 | 2 => simp only [Spec.dot, cross]; grind
    rw [a, b, d] at this; exact (Field.of_mul_eq_zero (show _ = 0 by rw [this]; grind)).resolve_left d0
  have R0 : ∀ {x : α}, R * x = 0 → x = 0 := fun h => (Field.of_mul_eq_zero h).resolve_left (by grind)
  have sub : ∀ e x y : Vec α, dot e (fun c => x c - y c) = dot e x - dot e y := fun e x y => by simp only [Spec.dot]; grind
  let P : α → Surf α := fun s a b => co E R (p s a b)
  have S : ∀ s i, Bd s 1 → Sm (fc (p s) (ix i)) := fun s i h c => rp.smooth s _ c h.1 h.2
  have LS : ∀ {F : α → α → Vec α} (e : Vec α), Sm F → Smooth fun u v => R * dot e (F u v) := fun {F} e h => by
    have t := fun c => (Smooth.cst H (e c)).mul H (h c)
    exact (Smooth.cst H R).mul H (((t 0).add H (t 1)).add H (t 2))
  have LC : ∀ {F : α → α → α → Vec α} (e : Vec α), (∀ c, Ct fun s u v => F s u v c) → Ct fun s u v => R * dot e (F s u v) := fun {F} e h => by
    have t := fun c => (Ct.cst (e c)).mul (h c); exact (Ct.cst R).mul (((t 0).add (t 1)).add (t 2))
  have LD : ∀ {F : α → Vec α} {F' : Vec α} {s : α} (e : Vec α), VD F F' s → HasD (fun t => R * dot e (F t)) (R * dot e F') s := fun {F F' s} e h =>
    (VD.dot (U := fun _ => e) (U' := fun _ => 0) (fun c => .cst (e c) s) h).smul R |>.congr (fun _ => rfl) (by simp only [Spec.dot]; grind)
  have Du : ∀ s i u v, Bd s 1 → du (fc (P s) (ix i)) u v = co E R (du (fc (p s) (ix i)) u v) := fun s i u v h => funext fun c => deriv_eq (LD (E c) ((S s i h).V1 u v))
  have Dv : ∀ s i u v, Bd s 1 → dv (fc (P s) (ix i)) u v = co E R (dv (fc (p s) (ix i)) u v) := fun s i u v h => funext fun c => deriv_eq (LD (E c) ((S s i h).V2 u v))
  have cg : ∀ {F G : α → α → α → α}, (∀ s u v, Bd s 1 → F s u v = G s u v) → Ct G → Ct F := fun e h s u v ε hs he => by
    obtain ⟨δ, d0, h⟩ := h s u v ε hs he; exact ⟨δ, d0, fun s' u' v' a b c d => by rw [e _ _ _ a, e _ _ _ hs]; exact h _ _ _ a b c d⟩
  have RR : ∀ x : α, R * (r ^ 2 * x) = x := fun x => by grind
  refine ⟨P, ⟨fun s hs c a b n => ?_, fun s i hs c => LS (E c) (S s i hs), fun i c => LC (E c) fun c => .of (rp.cont (ix i) c).1,
    fun i c => cg (fun s u v h => congrFun (Du s i u v h) c) (LC (E c) fun c => .of (rp.cont (ix i) c).2.1),
    fun i c => cg (fun s u v h => congrFun (Dv s i u v h) c) (LC (E c) fun c => .of (rp.cont (ix i) c).2.2), fun s i u v hs => ?_, ?_, fun a b c => ?_⟩,
    fun s a b a' b' e => ?_⟩
  · show co E R _ = co E R _; rw [rp.point s c a b hs.1 hs.2 n]
  · rw [Du s i u v hs, Dv s i u v hs]
    have g0 : 0 < gg (du (fc (p s) (ix i)) u v) (dv (fc (p s) (ix i)) u v) := by
      obtain ⟨o, m⟩ := of_regular rp hs.1 hs.2; obtain ⟨m0, m1⟩ := ch_imm H o m; obtain ⟨g0, g1, _⟩ := face_gg H o u v
      have q : (0:α) < (1/2 * (1/2)) ^ 2 := pow_ps (by grind) 2
      cases i <;> simp only [ix]
      · rw [g0]; exact OrderedRing.mul_pos q (m0 _ _)
      · rw [g1]; exact OrderedRing.mul_pos q (m1 _ _)
    generalize du (fc (p s) (ix i)) u v = a at *; generalize dv (fc (p s) (ix i)) u v = b at *
    have L : ∀ a b : Vec α, gg a b = dot (cross a b) (cross a b) := fun a b => by simp only [gg, Spec.dot, cross]; grind
    rw [L] at g0 ⊢; refine Classical.byContradiction fun k => ?_
    have k := dot_zero k
    have m : ∀ e f : Vec α, R * (R * dot (cross e f) (cross a b)) = R * dot e a * (R * dot f b) - R * dot f a * (R * dot e b) := fun e f => by
      simp only [Spec.dot, cross]; grind
    have := z2 (cross a b) (R0 (R0 ((m e1 e2).trans (k 0)))) (R0 (R0 ((m e2 e0).trans (k 1)))) (R0 (R0 ((m e0 e1).trans (k 2))))
    unfold Spec.dot at g0; rw [this 0, this 1, this 2] at g0; grind
  · funext a b c; show R * dot (E c) (p 1 a b) = _; rw [l1]
    have m : ∀ e x : Vec α, dot e (frame e0 e1 e2 x) = x 0 * dot e0 e + x 1 * dot e1 e + x 2 * dot e2 e := fun e x => by simp only [Spec.dot, frame]; grind
    rw [m]; generalize sph a b = x
    match c with
    | 0 => show R * (x 0 * dot e0 e0 + x 1 * dot e1 e0 + x 2 * dot e2 e0) = _; rw [dcomm e1, dcomm e2, h0, h3, h4]; grind
    | 1 => show R * (x 0 * dot e0 e1 + x 1 * dot e1 e1 + x 2 * dot e2 e1) = _; rw [dcomm e2, h1, h3, h5]; grind
    | 2 => show R * (x 0 * dot e0 e2 + x 1 * dot e1 e2 + x 2 * dot e2 e2) = _; rw [h2, h4, h5]; grind
  · show R * dot (E c) (p (-1) a b) = _; rw [show p (-1) a b = fun c => -frame e0 e1 e2 (sph a b) c from funext (l2 a b)]
    have m : ∀ e x : Vec α, dot e (fun c => -frame e0 e1 e2 x c) = -(x 0 * dot e0 e + x 1 * dot e1 e + x 2 * dot e2 e) := fun e x => by simp only [Spec.dot, frame]; grind
    rw [m]; generalize sph a b = x
    match c with
    | 0 => show R * -(x 0 * dot e0 e0 + x 1 * dot e1 e0 + x 2 * dot e2 e0) = _; rw [dcomm e1, dcomm e2, h0, h3, h4]; grind
    | 1 => show R * -(x 0 * dot e0 e1 + x 1 * dot e1 e1 + x 2 * dot e2 e1) = _; rw [dcomm e2, h1, h3, h5]; grind
    | 2 => show R * -(x 0 * dot e0 e2 + x 1 * dot e1 e2 + x 2 * dot e2 e2) = _; rw [h2, h4, h5]; grind
  · have k : ∀ c, dot (E c) (fun t => p s a b t - p s a' b' t) = 0 := fun c => by
      rw [sub]; have := congrFun e c; exact R0 (show R * _ = 0 by have : R * dot (E c) (p s a b) = R * dot (E c) (p s a' b') := this; grind)
    funext c; have := z1 _ (k 0) (k 1) (k 2) c; grind
end Sheets
