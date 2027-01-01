/- The logarithm: the function with the derivative 1/x and lg 1 = 0. It tends to -∞ at 0. -/
import Wei
open Lean Lean.Grind Std Spec Cert
universe w
namespace Hand
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
open Classical in
/-- log x for x > 0 -/
noncomputable def lg (x : α) : α := if 1 ≤ x then integral 1 x (fun t => t⁻¹) else -integral x 1 fun t => t⁻¹
/-- the derivative at x depends only on the function near x -/
theorem _root_.Spec.HasD.loc {f g : α → α} {a x : α} (h : HasD f a x) (e : Nr fun t => g (x + t) = f (x + t)) : HasD g a x := by
  obtain ⟨φ, k, l⟩ := HasD_iff.mp h
  have e0 : g x = f x := by
    obtain ⟨d, d0, e⟩ := e; have := e 0 (by grind) d0; dsimp only at this; rw [show x + 0 = x by grind] at this; exact this
  exact HasD_iff.mpr ⟨φ, e.and k fun t a b => by rw [a, e0]; exact b, l⟩
theorem lg_D (H : Complete α) {x : α} (hx : 0 < x) : HasD lg x⁻¹ x := by
  have o := OrderedRing.zero_lt_one (R := α)
  obtain ⟨m, m0, m1, m2⟩ := min2 o (half_pos' hx)
  have mi := inv_pos m0
  obtain ⟨F, hF⟩ : Prm m (x + 1) fun t : α => t⁻¹ := prim H (L := m⁻¹ * m⁻¹) (mul_nn (lle mi) (lle mi)) fun p q h1 h2 _ => by
    have p0 : 0 < p := by grind
    have q0 : 0 < q := by grind
    have a := inv_le m0 h1; have b := inv_le m0 (show m ≤ q by grind)
    have := ((a.mul b).mul (Bd.self (show 0 ≤ q - p by grind))).neg
    have i := inv1 p0; have j := inv1 q0
    exact cast (by congr 1; grind) this
  have e : ∀ y, m ≤ y → y ≤ x + 1 → lg y = F y - F 1 := fun y h1 h2 => by
    unfold lg; split
    · exact integral_eq H (by assumption) fun z _ _ => hF z (by grind) (by grind)
    · rw [integral_eq H (F := F) (by grind) fun z _ _ => hF z (by grind) (by grind)]; grind
  obtain ⟨d, d0, d1, d2⟩ := min2 o (half_pos' hx)
  exact ((hF x (by grind) (by grind)).sub (.cst (F 1) x)).congr (g := fun t => F t - F 1) (fun _ => rfl) (by grind) |>.loc
    ⟨d, d0, fun t _ _ => e _ (by grind) (by grind)⟩
theorem lg_1 : lg (1 : α) = 0 := by
  have : lg (1 : α) = integral 1 1 fun t => t⁻¹ := by unfold lg; rw [ite_eq_left (by grind)]
  rw [this]; unfold integral; split <;> grind
/-- a function with the derivative 0 is constant -/
theorem const (H : Complete α) {f : α → α} {a b : α} (ab : a ≤ b) (h : ∀ x, a ≤ x → x ≤ b → HasD f 0 x) : f b = f a := by
  have := not_up H ab fun x p q => ⟨h x p q, by grind⟩
  have := not_up H ab fun x p q => ⟨((h x p q).neg).congr (b := 0) (fun _ => rfl) (by grind), by grind⟩
  grind
/-- log(c x) = log c + log x -/
theorem lg_mul (H : Complete α) {c x : α} (hc : 0 < c) (hx : 0 < x) : lg (c * x) = lg c + lg x := by
  have D : ∀ y, 0 < y → HasD (fun t => lg (c * t) - lg t) 0 y := fun y hy => by
    have := inv1 hc; have i := inv1 hy; have j := inv1 (OrderedRing.mul_pos hc hy)
    exact (((lg_D H (OrderedRing.mul_pos hc hy)).comp (φ := fun t => c * t) ((HasD.id y).smul c)).sub (lg_D H hy)).congr (fun _ => rfl) (by grind)
  have o := OrderedRing.zero_lt_one (R := α)
  have e : lg (c * x) - lg x = lg (c * 1) - lg 1 := by
    by_cases k : x ≤ 1
    · exact (const H k fun y _ _ => D y (by grind)).symm
    · exact const H (show 1 ≤ x by grind) fun y _ _ => D y (by grind)
  rw [show c * 1 = c by grind, lg_1] at e; grind
theorem lg_lt (H : Complete α) {x y : α} (hx : 0 < x) (h : x < y) : lg x < lg y := by
  have := falls H h (fun s _ _ => ⟨(lg_D H (show 0 < s by grind)).neg, by have := inv_pos (show 0 < s by grind); grind⟩) (by
    have := inv_pos (show 0 < y by grind); grind)
  grind
/-- log x → -∞ for x → 0 -/
theorem lg_bot (H : Complete α) (K : α) : ∃ d, 0 < d ∧ ∀ x, 0 < x → x ≤ d → lg x ≤ K := Classical.byContradiction fun n => by
  have o := OrderedRing.zero_lt_one (R := α)
  have n : ∀ d, 0 < d → K ≤ lg d := fun d d0 => Classical.byContradiction fun c => n ⟨d, d0, fun x x0 h => by
    by_cases e : x = d
    · subst e; grind
    · have := lg_lt H x0 (show x < d by grind); grind⟩
  obtain ⟨m, U, L⟩ := H (fun y => ∃ x, 0 < x ∧ y = -lg x) ⟨_, 1, o, rfl⟩ ⟨-K, fun _ ⟨x, x0, e⟩ => by have := n x x0; grind⟩
  have h2 : lg (1/2 : α) < 0 := lg_1 (α := α) ▸ lg_lt H (by grind) (by grind)
  have := L (m + lg (1/2)) fun _ ⟨x, x0, e⟩ => by
    have := U _ ⟨1/2 * x, by grind, rfl⟩; rw [lg_mul H (by grind) x0] at this; grind
  grind
end Hand
