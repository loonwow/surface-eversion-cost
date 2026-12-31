/- What is used about the real numbers beyond the axioms of an ordered field, proved from the least upper bound property. -/
import Calculus
open Lean Lean.Grind Std Spec
universe w
namespace Cert
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
theorem root (H : Complete α) {x : α} (hx : 0 < x) : ∃ y, 0 < y ∧ y ^ 2 = x := by
  have o := OrderedRing.zero_lt_one (R := α)
  have mp : ∀ {a b : α}, 0 < a → 0 < b → 0 < a * b := OrderedRing.mul_pos
  have big : ∀ y : α, 0 ≤ y → y ^ 2 ≤ x → y ≤ x + 1 := fun y h k => by
    by_cases c : y ≤ x + 1
    · exact c
    · have := mp (show 0 < y - (x + 1) by grind) (show 0 < y + (x + 1) by grind); have := sqs x; grind
  obtain ⟨m, U, L⟩ := H (fun y => 0 ≤ y ∧ y ^ 2 ≤ x) ⟨0, by grind, by grind⟩ ⟨x + 1, fun y h => big y h.1 h.2⟩
  have m0 : 0 ≤ m := U 0 ⟨by grind, by grind⟩
  have q : 0 < 2 * m + 2 := by grind
  have e : (2 * m + 2) * (2 * m + 2)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have i := inv_pos q
  generalize (2 * m + 2)⁻¹ = I at e i
  -- not smaller: a small step up stays in the set
  have a1 : ¬ m ^ 2 < x := fun h => by
    obtain ⟨d, d0, d1, d2⟩ := min2 (mp (show 0 < x - m ^ 2 by grind) i) o
    have b1 := OrderedRing.mul_le_mul_of_nonneg_left d1 (lle q)
    have b2 := OrderedRing.mul_le_mul_of_nonneg_left d2 (lle d0)
    have b3 : (2 * m + 2) * ((x - m ^ 2) * I) = x - m ^ 2 := by clear b1 b2; grind
    rw [b3] at b1; clear b3 e
    have := U (m + d) ⟨by grind, by grind⟩; grind
  -- not larger: a small step down is still an upper bound
  have a2 : ¬ x < m ^ 2 := fun h => by
    have d0 := mp (show 0 < m ^ 2 - x by grind) i
    have dq : (2 * m + 2) * ((m ^ 2 - x) * I) = m ^ 2 - x := by grind
    generalize (m ^ 2 - x) * I = d at *
    have := L (m - d) fun y h => by
      by_cases c : y ≤ m - d
      · exact c
      · by_cases k : 0 ≤ m - d
        · have := mp (show 0 < y - (m - d) by grind) (show 0 < y + (m - d) by grind); have := sqs d; grind
        · have := mp (show 0 < d - m by grind) d0; have := mul_nn m0 (lle d0); have := sqs m; grind
    grind
  have k : m ^ 2 = x := by grind
  exact ⟨m, by grind, k⟩
theorem sqrt_ok (H : Complete α) {x : α} (hx : 0 < x) : 0 < sqrt x ∧ sqrt x ^ 2 = x := by
  have h := root H hx; unfold sqrt; rw [dite_eq_left h]; exact h.choose_spec
theorem pow52_ok (H : Complete α) (t : α) (ht : 0 < t) : 0 < pow52 t ∧ pow52 t ^ 2 * t ^ 5 = 1 := by
  have t2 := OrderedRing.mul_pos ht ht
  obtain ⟨a, b⟩ := sqrt_ok H (show 0 < t ^ 5 by have := OrderedRing.mul_pos (OrderedRing.mul_pos t2 t2) ht; grind)
  have i : sqrt (t ^ 5) * (sqrt (t ^ 5))⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  refine ⟨inv_pos a, ?_⟩
  unfold pow52; generalize (sqrt (t ^ 5))⁻¹ = I at *; rw [← b]; grind
/-- a function whose derivative is at most 0 on [a,b] does not rise -/
theorem not_up (H : Complete α) {f f' : α → α} {a b : α} (ab : a ≤ b) (D : ∀ s, a ≤ s → s ≤ b → HasD f (f' s) s ∧ f' s ≤ 0) : f b ≤ f a := by
  have weak : ∀ ε, 0 < ε → f b ≤ f a + ε * (b - a) := fun ε he => by
    obtain ⟨m, U, L⟩ := H (fun x => a ≤ x ∧ x ≤ b ∧ f x ≤ f a + ε * (x - a)) ⟨a, by grind, ab, by grind⟩ ⟨b, fun x h => h.2.1⟩
    have m0 := U a ⟨by grind, ab, by grind⟩
    have m1 := L b fun x h => h.2.1
    obtain ⟨h, n⟩ := D m m0 m1
    obtain ⟨δ, d0, F⟩ := h ε he
    -- near m the function is below the line of slope ε through each earlier point
    have F' : ∀ t, 0 ≤ t → t < δ → f (m + t) ≤ f m + ε * t ∧ f m ≤ f (m - t) + ε * t := fun t t0 t1 => by
      have a1 := F t t (by grind) t1 (by grind) (by grind); have a2 := F (-t) t (by grind) (by grind) (by grind) (by grind)
      have := mul_nn t0 (show 0 ≤ -f' m by grind)
      rw [show m + -t = m - t by grind] at a2; constructor <;> grind
    have fm : f m ≤ f a + ε * (m - a) := by
      by_cases c : f m ≤ f a + ε * (m - a)
      · exact c
      · have := L (m - δ) fun x h => by
          by_cases k : x ≤ m - δ
          · exact k
          · have := U x h; have := (F' (m - x) (by grind) (by grind)).2
            rw [show m - (m - x) = x by grind] at this; have := h.2.2; grind
        grind
    by_cases c : m = b
    · exact c ▸ fm
    · obtain ⟨t, t0, t1, t2⟩ := min2 (half_pos' d0) (show 0 < b - m by grind)
      have := (F' t (lle t0) (by grind)).1
      have := U (m + t) ⟨by grind, by grind, by grind⟩; grind
  by_cases c : f b ≤ f a
  · exact c
  · have w := weak ((f b - f a) / 2 * (b - a + 1)⁻¹) (OrderedRing.mul_pos (by grind) (inv_pos (by have := OrderedRing.zero_lt_one (R := α); grind)))
    have i := inv_pos (show 0 < b - a + 1 by have := OrderedRing.zero_lt_one (R := α); grind)
    have e : (b - a + 1) * (b - a + 1)⁻¹ = 1 := Field.mul_inv_cancel (by have := OrderedRing.zero_lt_one (R := α); grind)
    generalize (b - a + 1)⁻¹ = I at *
    generalize f b = B at *; generalize f a = A at *; clear weak D
    have j := OrderedRing.mul_pos (show 0 < B - A by grind) i
    have : (B - A) / 2 * I * (b - a) = (B - A) / 2 - (B - A) * I / 2 := by clear w j; grind
    rw [this] at w; clear this e; grind
/-- and it falls if the derivative at b is negative -/
theorem falls (H : Complete α) {f f' : α → α} {a b : α} (ab : a < b) (D : ∀ s, a ≤ s → s ≤ b → HasD f (f' s) s ∧ f' s ≤ 0) (n : f' b < 0) : f b < f a := by
  obtain ⟨δ, d0, F⟩ := (D b (lle ab) (by grind)).1 (-f' b / 2) (by grind)
  obtain ⟨t, t0, t1, t2⟩ := min2 (half_pos' d0) (show 0 < b - a by grind)
  have a2 := F (-t) t (by grind) (by grind) (by grind) (by grind)
  have := OrderedRing.mul_pos t0 (show 0 < -f' b by grind)
  have := not_up H (show a ≤ b - t by grind) fun s h k => D s h (by grind)
  rw [show b + -t = b - t by grind] at a2; grind
/-- the derivative of an even function at 0 is 0 -/
theorem even_0 {f : α → α} {p : α} (e : ∀ s, f (-s) = f s) (h : HasD f p 0) : p = 0 := by
  by_cases c : p = 0
  · exact c
  obtain ⟨r, hr, k⟩ := abs_ex p
  have r0 := hr.nonneg
  obtain ⟨δ, d0, F⟩ := h (r / 2) (by grind)
  have a := F (δ / 2) (δ / 2) (by grind) (by grind) (by grind) (by grind); have b := F (-(δ / 2)) (δ / 2) (by grind) (by grind) (by grind) (by grind)
  rw [show 0 + -(δ / 2) = -(0 + δ / 2) by grind, e] at b
  have := OrderedRing.mul_pos d0 (show 0 < r by grind)
  generalize f (0 + δ / 2) = y at *; clear h F hr; rcases k with rfl | rfl <;> grind
end Cert
