/- What is used about the real numbers beyond the axioms of an ordered field, proved from the least upper bound property. -/
import Calculus
open Lean Lean.Grind Std Spec
universe w
namespace Cert
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- what gives 1 with a is the inverse of a -/
theorem inv_eq {a b : α} (h : a * b = 1) : a⁻¹ = b := by
  have := Field.mul_inv_cancel (show a ≠ 0 by intro e; rw [e] at h; grind); grind
/-- some d > 0 has K d ≤ e -/
theorem small {K e : α} (k0 : 0 ≤ K) (e0 : 0 < e) : ∃ d, 0 < d ∧ K * d ≤ e := by
  have o := OrderedRing.zero_lt_one (R := α)
  have i := inv1 (show 0 < K + 1 by grind); have j := OrderedRing.mul_pos e0 (inv_pos (show 0 < K + 1 by grind))
  exact ⟨_, j, by have : (K + 1) * (e * (K + 1)⁻¹) = e := (by grind); grind⟩
/-- What holds for all short intervals around each point of [a,b], and for [x,z] if it holds for [x,y] and [y,z], holds for [a,b]. -/
theorem cousin (H : Complete α) {R : α → α → Prop} {a b : α} (ab : a ≤ b) (T : ∀ x y z, a ≤ x → x ≤ y → y ≤ z → z ≤ b → R x y → R y z → R x z)
    (loc : ∀ x, a ≤ x → x ≤ b → ∃ d, 0 < d ∧ ∀ p q, a ≤ p → p ≤ x → x ≤ q → q ≤ b → x - d < p → q < x + d → R p q) : R a b := by
  obtain ⟨d0, h0, D0⟩ := loc a (by grind) ab
  have ha := D0 a a (by grind) (by grind) (by grind) ab (by grind) (by grind)
  obtain ⟨c, U, L⟩ := H (fun x => a ≤ x ∧ x ≤ b ∧ R a x) ⟨a, by grind, ab, ha⟩ ⟨b, fun x h => h.2.1⟩
  have c0 := U a ⟨by grind, ab, ha⟩; have c1 := L b fun x h => h.2.1
  obtain ⟨d, d0, D⟩ := loc c c0 c1
  obtain ⟨p, ⟨p0, p1, hp⟩, pc⟩ : ∃ p, (a ≤ p ∧ p ≤ b ∧ R a p) ∧ c - d < p := Classical.byContradiction fun n => by
    have := L (c - d) fun x h => Classical.byContradiction fun k => n ⟨x, h, by grind⟩
    grind
  have up : ∀ q, c ≤ q → q ≤ b → q < c + d → R a q := fun q h k l =>
    T a p q (by grind) p0 (by grind [U p ⟨p0, p1, hp⟩]) k hp (D p q p0 (U p ⟨p0, p1, hp⟩) h k pc l)
  by_cases e : b < c + d
  · exact up b c1 (by grind) e
  · have := U (c + d / 2) ⟨by grind, by grind, up _ (by grind) (by grind) (by grind)⟩; grind
/-- positive numbers have a positive square root: else y² < x would not change along [0, x+1] -/
theorem root (H : Complete α) {x : α} (hx : 0 < x) : ∃ y, 0 < y ∧ y ^ 2 = x := Classical.byContradiction fun n => by
  have o := OrderedRing.zero_lt_one (R := α)
  have := cousin H (R := fun p q => p * p < x → q * q < x) (show 0 ≤ x + 1 by grind) (fun _ _ _ _ _ _ _ h k l => k (h l)) fun y y0 _ => by
    have e : y * y ≠ x := fun e => n ⟨y, by grind, by grind⟩
    -- y² - x and (y+t)² - x have the same sign for small t
    obtain ⟨d, d0, h⟩ : Nr fun t => 0 < (y * y - x) * ((y + t) * (y + t) - x) :=
      ((((HasD.id y).mul (.id y)).sub (.cst x y)).smul (y * y - x)).cont.near (by have := sqs (y * y - x); have : (y * y - x) ^ 2 ≠ 0 := (by grind); grind)
    have h : ∀ p, y - d < p → p < y + d → (p * p < x ↔ y * y < x) := fun p a b => by
      have := h (p - y) (by grind) (by grind); dsimp only at this; rw [show y + (p - y) = p by grind] at this
      constructor <;> intro k <;> refine Classical.byContradiction fun l => ?_
      · have := mul_nn (show 0 ≤ y * y - x by grind) (show 0 ≤ x - p * p by grind); grind
      · have := mul_nn (show 0 ≤ x - y * y by grind) (show 0 ≤ p * p - x by grind); grind
    exact ⟨d, d0, fun p q _ _ _ _ a b l => (h q (by grind) b).2 ((h p a (by grind)).1 l)⟩
  have := sqs x; grind
/-- `sqrt` is the positive square root -/
theorem sqrt_ok (H : Complete α) {x : α} (hx : 0 < x) : 0 < sqrt x ∧ sqrt x ^ 2 = x := by
  have h := root H hx; unfold sqrt; rw [dite_eq_left h]; exact h.choose_spec
/-- `pow52` is t^(-5/2) -/
theorem pow52_ok (H : Complete α) (t : α) (ht : 0 < t) : 0 < pow52 t ∧ pow52 t ^ 2 * t ^ 5 = 1 := by
  obtain ⟨a, b⟩ := sqrt_ok H (pow_ps ht 5)
  have i := inv1 a
  refine ⟨inv_pos a, ?_⟩
  unfold pow52; generalize (sqrt (t ^ 5))⁻¹ = I at *; rw [← b]; grind
/-- a function whose derivative is at most 0 on [a,b] does not rise -/
theorem not_up (H : Complete α) {f f' : α → α} {a b : α} (ab : a ≤ b) (D : ∀ s, a ≤ s → s ≤ b → HasD f (f' s) s ∧ f' s ≤ 0) : f b ≤ f a :=
  Classical.byContradiction fun n => by
  obtain ⟨ε, he, e⟩ := small (show 0 ≤ b - a by grind) (show 0 < (f b - f a) / 2 by grind)
  have := cousin H (R := fun x y => f y ≤ f x + ε * (y - x)) ab (fun _ _ _ _ _ _ _ _ _ => by grind) fun x h k => by
    obtain ⟨h, m⟩ := D x h k
    obtain ⟨δ, d0, F⟩ := h ε he
    refine ⟨δ, d0, fun p q _ p1 q1 _ p2 q2 => ?_⟩
    have a1 := F (q - x) (q - x) (by grind) (by grind) (by grind) (by grind); have a2 := F (p - x) (x - p) (by grind) (by grind) (by grind) (by grind)
    have := mul_nn (show 0 ≤ q - p by grind) (show 0 ≤ -f' x by grind)
    rw [show x + (q - x) = q by grind] at a1; rw [show x + (p - x) = p by grind] at a2; grind
  grind
/-- and it falls if the derivative at b is negative -/
theorem falls (H : Complete α) {f f' : α → α} {a b : α} (ab : a < b) (D : ∀ s, a ≤ s → s ≤ b → HasD f (f' s) s ∧ f' s ≤ 0) (n : f' b < 0) : f b < f a := by
  obtain ⟨δ, d0, F⟩ := (D b (lle ab) (by grind)).1 (-f' b / 2) (by grind)
  obtain ⟨t, t0, t1, t2⟩ := min2 (half_pos' d0) (show 0 < b - a by grind)
  have a2 := F (-t) t (by grind) (by grind) (by grind) (by grind)
  have := OrderedRing.mul_pos t0 (show 0 < -f' b by grind)
  have := not_up H (show a ≤ b - t by grind) fun s h k => D s h (by grind)
  rw [show b + -t = b - t by grind] at a2; grind
/-- the derivative of an even function at 0 is 0 -/
theorem even_0 {f : α → α} {p : α} (e : Nr fun s => f (-s) = f s) (h : HasD f p 0) : p = 0 := by
  by_cases c : p = 0
  · exact c
  obtain ⟨r, hr, k⟩ := abs_ex p
  have r0 := hr.nonneg
  obtain ⟨a, a0, F⟩ := h (r / 2) (by grind); obtain ⟨b, b0, e⟩ := e; obtain ⟨δ, d0, _, _⟩ := min2 a0 b0
  have a := F (δ / 2) (δ / 2) (by grind) (by grind) (by grind) (by grind); have b := F (-(δ / 2)) (δ / 2) (by grind) (by grind) (by grind) (by grind)
  rw [show 0 + -(δ / 2) = -(0 + δ / 2) by grind, e _ (by grind) (by grind)] at b
  have := OrderedRing.mul_pos d0 (show 0 < r by grind)
  generalize f (0 + δ / 2) = y at *; clear h F hr; rcases k with rfl | rfl <;> grind
end Cert
