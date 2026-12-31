import S22
open Lean Lean.Grind Std Spec
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
namespace Cert
theorem in_job {m h : Int} (hh : 0 < h) {s : α} (h1 : ((m - h : Int) : α) * P 20 ≤ s) (h2 : s ≤ ((m + h : Int) : α) * P 20) :
    ∃ σ : α, Bd σ 1 ∧ s = sOf m h σ := by
  have p := hw_pos (α := α) hh
  have i : hw h * (hw h : α)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have ip := inv_pos p
  rw [Ring.intCast_sub] at h1; rw [Ring.intCast_add] at h2
  refine ⟨(s - (m : α) * P 20) * (hw h)⁻¹, ?_, ?_⟩
  · have a1 := OrderedRing.mul_le_mul_of_nonneg_right (show -(hw h) ≤ s - (m : α) * P 20 by unfold hw; grind) (lle ip)
    have a2 := OrderedRing.mul_le_mul_of_nonneg_right (show s - (m : α) * P 20 ≤ hw h by unfold hw; grind) (lle ip)
    exact ⟨by grind, by grind⟩
  · have : sOf m h ((s - (m : α) * P 20) * (hw h)⁻¹) = (m : α) * P 20 + (s - (m : α) * P 20) * (hw h * (hw h)⁻¹) := by unfold sOf hw; grind
    rw [this, i]; grind
end Cert
/-- ONE STRETCH OF THE FLIP, |s - 581959/2^20| ≤ 22719/2^20, checked by the kernel alone. -/
theorem stretch22 {r3 : α} (h3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (d : PartialsOf r3 (O r3)) {rt : α → α} (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    {K : (α → α → α) → Prop} {J : (α → α → α) → α} (hJ : IsInt K J) (s : α)
    (s1 : ((581959 - 22719 : Int) : α) * Cert.P 20 ≤ s) (s2 : s ≤ ((581959 + 22719 : Int) : α) * Cert.P 20) :
    Immersed d s ∧ ∀ h1 : Fin 4 → α → α → α, (∀ k x y, InRect k x y → HasD (fun t => Spec.h d k t x y rt) (h1 k x y) s) →
      (∀ k, K (pull k (h1 k))) → total J h1 < 0 := by
  obtain ⟨σ, a, e⟩ := Cert.in_job (m := 581959) (h := 22719) (by decide) s1 s2
  rw [e]; exact Cert.stretch_ok h3.1 h3.2 Cert.S22.all a Cert.S22.neg d hrt hJ
#print axioms stretch22
