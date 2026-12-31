/- The bound for π that the proof uses: 3.14159265 ≤ π. -/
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
/-- 3.14159265 ≤ π: T(x²)² = 25797² - (1+x²) p(x) for the T and p below, of degree 6 in x² and 22 in x. So p(x) ≤ 25797²/(1+x²). -/
theorem pi_low (H : Complete α) : 314159265 / 100000000 ≤ (pi : α) := by
  have ab : (-1 : α) ≤ 1 := by grind
  obtain ⟨F, hF⟩ := pi_prm H
  have := not_up' H ab (fun x _ _ => have D (c : α) (n : Nat) := pow_D (c / (n + 1)) x n
    (D 665485208 0).add <| (D (-665485052) 2).add <| (D 665477018 4).add <| (D (-665316078) 6).add <|
    (D 663657937 8).add <| (D (-653618453) 10).add <| (D 615220011 12).add <| (D (-518844979) 14).add <|
    (D 357935005 16).add <| (D (-180929917) 18).add <| (D 57729221 20).add (D (-8567329) 22))
    (fun x h k => (hF x h k).smul (25797 ^ 2 / 2 : α)) fun x _ _ => by
    have ⟨h, _, i⟩ := inv_u x
    have := mul_nn (OrderedRing.sq_nonneg (a := 1 - 78 * x ^ 2 + 975 * x ^ 4 - 4420 * x ^ 6 + 8998 * x ^ 8 - 8398 * x ^ 10 + 2927 * x ^ 12)) i
    refine OrderedAdd.sub_nonneg_iff.mp (cast (congrArg _ ?_) this); clear hF this; grind
  rw [pi, integral_eq H ab hF]; clear hF; grind
end Cert
