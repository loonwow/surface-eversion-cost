/- The one fact about π that the proof uses: 0 < π. -/
import Bounds
open Lean Lean.Grind Std Spec
universe w
namespace Cert
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- 1/(1+x²) is the inverse of 1+x² and lies between 0 and 1 -/
theorem inv_u (x : α) : (1 + x ^ 2) * (1 + x ^ 2)⁻¹ = 1 ∧ Bd (1 + x ^ 2)⁻¹ 1 ∧ 0 ≤ (1 + x ^ 2)⁻¹ := by
  have := OrderedRing.sq_nonneg (a := x)
  exact ⟨Field.mul_inv_cancel (by grind), by have := inv_le OrderedRing.zero_lt_one (show 1 ≤ 1 + x ^ 2 by grind); grind, lle (inv_pos (by grind))⟩
/-- the integral π exists -/
theorem pi_prm (H : Complete α) : Prm (-1) 1 fun x : α => 2 / (1 + x ^ 2) := by
  simp only [Field.div_eq_mul_inv]
  exact ((Near.cst 2).mul (((Near.cst 1).add (Near.v.pow 2)).inv H fun u v _ _ => by
    have := OrderedRing.sq_nonneg (a := v); have := OrderedRing.zero_lt_one (R := α); grind)).prm (s0 := 0) H
/-- 0 < π: on [-1, 1] the integrand 2/(1+x²) is at least 1, so π ≥ 2. -/
theorem pi_pos (H : Complete α) : 0 < (pi : α) := by
  have ab : (-1 : α) ≤ 1 := by grind
  obtain ⟨F, hF⟩ := pi_prm H
  have := not_up' H ab (fun x _ _ => HasD.id x) hF fun x _ _ => by
    have ⟨h, _, i⟩ := inv_u x
    have := mul_nn (mul_nn (show (0 : α) ≤ 1 + x by grind) (show (0 : α) ≤ 1 - x by grind)) i
    grind
  have := OrderedRing.zero_lt_one (R := α)
  rw [pi, integral_eq H ab hF]; clear hF; grind
end Cert
