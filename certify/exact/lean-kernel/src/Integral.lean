/- The integral over an interval and over the square [-1,1]², and its rules. -/
import Reals
open Lean Lean.Grind Std Spec
universe w
namespace Cert
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- the function with the larger derivative rises more -/
theorem not_up' (H : Complete α) {F G f g : α → α} {a b : α} (ab : a ≤ b) (hF : ∀ x, a ≤ x → x ≤ b → HasD F (f x) x) (hG : ∀ x, a ≤ x → x ≤ b → HasD G (g x) x)
    (l : ∀ x, a ≤ x → x ≤ b → f x ≤ g x) : F b - F a ≤ G b - G a := by
  have := not_up H ab fun s h k => ⟨(hF s h k).sub (hG s h k), by have := l s h k; grind⟩; grind
/-- the integral is computed with any primitive -/
theorem integral_eq (H : Complete α) {f F : α → α} {a b : α} (ab : a ≤ b) (hF : ∀ x, a ≤ x → x ≤ b → HasD F (f x) x) : integral a b f = F b - F a := by
  have h : ∃ F : α → α, ∀ x, a ≤ x → x ≤ b → HasD F (f x) x := ⟨F, hF⟩
  unfold integral; rw [dite_eq_left h]
  have := not_up' H ab hF h.choose_spec fun _ _ _ => by grind
  have := not_up' H ab h.choose_spec hF fun _ _ _ => by grind
  grind
/-- f has a primitive on [a,b] -/
def Prm (a b : α) (f : α → α) : Prop := ∃ F : α → α, ∀ x, a ≤ x → x ≤ b → HasD F (f x) x
/-! ## A function with |f(y) - f(x)| ≤ L|y - x| has a primitive -/
/-- f changes by at most L times the distance on [a,b] -/
def Lip (a b L : α) (f : α → α) : Prop := ∀ x y, a ≤ x → x ≤ y → y ≤ b → Bd (f y - f x) (L * (y - x))
/-- y is the integral from a to t of a step function below f -/
inductive Low (f : α → α) (a : α) : α → α → Prop
  | nil : Low f a a 0
  | step {t t' y w} : Low f a t y → t < t' → (∀ x, t ≤ x → x ≤ t' → w ≤ f x) → Low f a t' (y + w * (t' - t))
/-- the steps go upwards -/
theorem Low.le {f : α → α} {a t y : α} (h : Low f a t y) : a ≤ t := by induction h <;> grind
/-- a bound for all such y at c gives one at a later t -/
theorem Low.up {f : α → α} {a c t y m w : α} (h : Low f a t y) : c ≤ t → a ≤ c → (∀ y, Low f a c y → y ≤ m) → (∀ x, c ≤ x → x ≤ t → f x ≤ w) → y ≤ m + w * (t - c) := by
  induction h with
  | nil => intro h1 h2 M _; cases (show c = a by grind); have := M 0 .nil; grind
  | @step t t' y v h l b ih =>
    intro h1 h2 M W
    have vw := Std.le_trans (b t' (lle l) (by grind)) (W t' h1 (by grind))
    by_cases k : c ≤ t
    · have := ih k h2 M fun x p q => W x p (by grind)
      have := mul_nn (show 0 ≤ w - v by grind) (show 0 ≤ t' - t by grind); grind
    · have := M _ (h.step (show t < c by grind) fun x p q => b x p (by grind))
      have := mul_nn (show 0 ≤ w - v by grind) (show 0 ≤ t' - c by grind); grind
/-- the nearest point of [a,b] -/
theorem clamp {a b : α} (ab : a ≤ b) : ∃ c : α → α, (∀ x, a ≤ x → x ≤ b → c x = x) ∧ ∀ x y, x ≤ y → a ≤ c x ∧ c x ≤ c y ∧ c y ≤ b ∧ c y - c x ≤ y - x := by
  classical
  refine ⟨fun x => if x ≤ a then a else if x ≤ b then x else b, fun x _ _ => ?_, fun x y _ => ?_⟩ <;> dsimp only <;> grind
/-- a primitive of f is the least upper bound of the integrals of step functions below f -/
theorem prim (H : Complete α) {f : α → α} {a b L : α} (l0 : 0 ≤ L) (h : Lip a b L f) : Prm a b f := by
  by_cases ab : a ≤ b
  case neg => exact ⟨fun _ => 0, fun x _ _ => by grind⟩
  -- g is f on [a,b] and constant outside, |g| ≤ B
  obtain ⟨c, e, hc⟩ := clamp ab
  obtain ⟨g, hg⟩ : ∃ g, g = fun x => f (c x) := ⟨_, rfl⟩
  have k : ∀ x y, x ≤ y → Bd (g y - g x) (L * (y - x)) := fun x y h2 => by
    obtain ⟨p, q, r, t⟩ := hc x y h2
    exact hg ▸ (h _ _ p q r).mono (OrderedRing.mul_le_mul_of_nonneg_left t l0)
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, Bd (g x) B := by
    obtain ⟨A, hA, _⟩ := abs_ex (f a)
    refine ⟨A + L * (b - a), fun x => ?_⟩
    obtain ⟨p, _, r, _⟩ := hc x x (by grind)
    have := hA.add ((h a (c x) (by grind) p r).mono (OrderedRing.mul_le_mul_of_nonneg_left (show c x - a ≤ b - a by grind) l0))
    rw [hg]; exact cast (by congr 1; grind) this
  obtain ⟨F, F1⟩ := Classical.skolem.1 fun t => Classical.byCases (p := a - 1 < t) (fun h1 =>
    (H (Low g (a - 1) t) ⟨_, .step .nil h1 fun x _ _ => (hB x).1⟩ ⟨_, fun y h => h.up (m := 0) (lle h1) (by grind)
      (fun y h => by cases h with | nil => grind | step h l => have := h.le; grind) fun x _ _ => (hB x).2⟩).imp fun _ k (_ : a - 1 < t) => k)
    fun h => ⟨0, fun k => (h k).elim⟩
  have S : ∀ p q v w, a - 1 < p → p ≤ q → (∀ x, p ≤ x → x ≤ q → v ≤ g x ∧ g x ≤ w) → v * (q - p) ≤ F q - F p ∧ F q - F p ≤ w * (q - p) := fun p q v w h l b => by
    by_cases c : p = q
    · subst c; constructor <;> grind
    have A := (F1 p h).2 (F q - v * (q - p)) fun y hy => by have := (F1 q (by grind)).1 _ (hy.step (by grind) fun x c d => (b x c d).1); grind
    have B := (F1 q (by grind)).2 _ fun y hy => hy.up l (lle h) (F1 p h).1 fun x c d => (b x c d).2
    constructor <;> grind
  refine ⟨F, fun x h1 h2 ε he => ?_⟩
  rw [show f x = g x by subst hg; dsimp only; rw [e x h1 h2]]
  obtain ⟨d, d0, l⟩ := small l0 he
  obtain ⟨d, k0, k1, k2⟩ := min2 d0 (OrderedRing.zero_lt_one (R := α))
  refine ⟨d, k0, fun t r t1 t2 c1 c2 => ?_⟩
  clear F1 k0 hB
  have near : ∀ z, Bd (z - x) d → g x - ε ≤ g z ∧ g z ≤ g x + ε := fun z hz => by
    have := OrderedRing.mul_le_mul_of_nonneg_left k1 l0
    by_cases c : x ≤ z
    · have A := k x z c; have := OrderedRing.mul_le_mul_of_nonneg_left hz.2 l0; grind [Bd]
    · have A := k z x (by grind); have := OrderedRing.mul_le_mul_of_nonneg_left hz.1 l0; grind [Bd]
  by_cases p : 0 ≤ t
  · have A := S x (x + t) _ _ (by grind) (by grind) fun z a b => near z (by constructor <;> grind)
    have := OrderedRing.mul_le_mul_of_nonneg_left c2 (lle he); grind
  · have A := S (x + t) x _ _ (by grind) (by grind) fun z a b => near z (by constructor <;> grind)
    have := OrderedRing.mul_le_mul_of_nonneg_left c1 (lle he); grind
/-- the chain rule for p + q t -/
theorem _root_.Spec.HasD.aff {F : α → α} {a x : α} (p q : α) (hq : 0 < q) (h : HasD F a (p + q * x)) : HasD (fun t => F (p + q * t)) (q * a) x := by
  obtain ⟨φ, ⟨δ, d0, e⟩, l⟩ := HasD_iff.mp h
  have i := Field.mul_inv_cancel (show q ≠ 0 by grind)
  have sc : ∀ {P : α → Prop}, Nr P → Nr fun t => P (q * t) := fun ⟨δ, d0, h⟩ => ⟨δ * q⁻¹, OrderedRing.mul_pos d0 (inv_pos hq), fun t t1 t2 => by
    have a := OrderedRing.mul_lt_mul_of_pos_left t1 hq; have b := OrderedRing.mul_lt_mul_of_pos_left t2 hq
    exact h _ (by grind) (by grind)⟩
  exact HasD_iff.mpr ⟨fun t => q * φ (q * t), (sc ⟨δ, d0, e⟩).imp fun t h => by rw [show p + q * (x + t) = p + q * x + q * t by grind]; grind,
    (Lim.cst q).mul fun ε he => sc (l ε he)⟩
section
variable {a b : α} {f g : α → α}
/-- then so has c f + d g -/
theorem Prm.lin (hf : Prm a b f) (hg : Prm a b g) (c d : α) : Prm a b fun x => c * f x + d * g x := by
  obtain ⟨F, hF⟩ := hf; obtain ⟨G, hG⟩ := hg
  exact ⟨_, fun x h k => ((hF x h k).smul c).add ((hG x h k).smul d)⟩
/-- the mean value inequality -/
theorem mean (H : Complete α) {F f : α → α} {a b e : α} (ab : a ≤ b) (h : ∀ s, a ≤ s → s ≤ b → HasD F (f s) s ∧ Bd (f s) e) : Bd (F b - F a) (e * (b - a)) := by
  have E := fun (c x : α) => (((HasD.id x).smul c).congr (b := c) (fun _ => rfl) (by grind) : HasD _ _ _)
  have A := not_up' H ab (fun s a b => (h s a b).1) (fun s _ _ => E e s) fun s a b => (h s a b).2.2
  have B := not_up' H ab (fun s _ _ => E (-e) s) (fun s a b => (h s a b).1) fun s a b => (h s a b).2.1
  constructor <;> grind
/-- the same for x and x + t with t of either sign -/
theorem mean' (H : Complete α) {F f : α → α} {x t r e : α} (ht : Bd t r) (h : ∀ s, Bd (s - x) r → HasD F (f s) s ∧ Bd (f s) e) : Bd (F (x + t) - F x) (e * r) := by
  have := (h x (by have := ht.nonneg; grind [Bd])).2.nonneg
  by_cases c : 0 ≤ t
  · exact (mean H (show x ≤ x + t by grind) fun s _ _ => h s (by grind [Bd])).mono (OrderedRing.mul_le_mul_of_nonneg_left (by grind [Bd]) this)
  · exact cast (by congr 1; grind) ((mean H (show x + t ≤ x by grind) fun s _ _ => h s (by grind [Bd])).mono
      (OrderedRing.mul_le_mul_of_nonneg_left (by grind [Bd]) this)).neg
variable (H : Complete α) (ab : a ≤ b)
include H ab
/-- the integral of c f + d g -/
theorem int_lin (hf : Prm a b f) (hg : Prm a b g) (c d : α) {k : α → α} (e : ∀ x, a ≤ x → x ≤ b → k x = c * f x + d * g x) :
    integral a b k = c * integral a b f + d * integral a b g := by
  obtain ⟨F, hF⟩ := hf; obtain ⟨G, hG⟩ := hg
  rw [integral_eq H ab hF, integral_eq H ab hG, integral_eq H ab fun x h k => e x h k ▸ ((hF x h k).smul c).add ((hG x h k).smul d)]; grind
/-- the larger function has the larger integral -/
theorem int_mono (hf : Prm a b f) (hg : Prm a b g) (h : ∀ x, a ≤ x → x ≤ b → f x ≤ g x) : integral a b f ≤ integral a b g := by
  obtain ⟨F, hF⟩ := hf; obtain ⟨G, hG⟩ := hg
  rw [integral_eq H ab hF, integral_eq H ab hG]; exact not_up' H ab hF hG h
/-- the integrals of two functions that differ by at most e -/
theorem int_sub (hf : Prm a b f) (hg : Prm a b g) {e : α} (h : ∀ x, a ≤ x → x ≤ b → Bd (f x - g x) e) : Bd (integral a b f - integral a b g) (e * (b - a)) := by
  obtain ⟨F, hF⟩ := hf; obtain ⟨G, hG⟩ := hg
  rw [integral_eq H ab hF, integral_eq H ab hG]
  exact cast (by congr 1; grind) (mean H ab fun x p q => ⟨(hF x p q).sub (hG x p q), h x p q⟩)
end
/-- the derivative of c x^(n+1) -/
theorem pow_D (c x : α) (n : Nat) : HasD (fun t => c * t ^ (n + 1)) (c * ((n : α) + 1) * x ^ n) x := by
  induction n with
  | zero => exact ((HasD.id x).smul c).congr (fun _ => by grind) (by grind)
  | succ n h => exact (h.mul (HasD.id x)).congr (fun _ => by grind) (by grind)
/-- ∫ u^n over [-1,1] -/
def mom (n : Nat) : α := (if n % 2 = 0 then 2 else 0) / ((n + 1 : Nat) : α)
/-- the integral of c x^n over [-1,1] -/
theorem int_pow (H : Complete α) (c : α) (n : Nat) : integral (-1) 1 (fun x => c * x ^ n) = c * mom n := by
  have n0 : ((n : α) + 1) * ((n : α) + 1)⁻¹ = 1 := Field.mul_inv_cancel (by have := OrderedRing.natCast_nonneg (R := α) (a := n); grind)
  rw [integral_eq H (by grind) fun x _ _ => (pow_D (c * ((n : α) + 1)⁻¹) x n).congr (fun _ => rfl) (by grind)]
  have e : (-1 : α) ^ (n + 1) = if n % 2 = 0 then -1 else 1 := by
    clear n0; induction n with
    | zero => grind
    | succ n i => rw [Semiring.pow_succ, i]; split <;> split <;> grind
  rw [e, Semiring.one_pow, mom, Field.div_eq_mul_inv, show ((n + 1 : Nat) : α) = (n : α) + 1 by grind]; clear n0 e; split <;> grind
/-- substitution of p + q x, r = 1/q -/
theorem int_aff (H : Complete α) {f F k : α → α} {p q r : α} (q0 : 0 < q) (hr : r * q = 1) (hF : ∀ x, p - q ≤ x → x ≤ p + q → HasD F (f x) x)
    (e : ∀ x, k x = f (p + q * x)) : integral (-1) 1 k = r * (F (p + q) - F (p - q)) := by
  rw [integral_eq H (F := fun x => r * F (p + q * x)) (by grind) fun x h k => ?_]
  · rw [show p + q * 1 = p + q by grind, show p + q * -1 = p - q by grind]; grind
  · have := mul_nn (lle q0) (show 0 ≤ 1 - x by grind); have := mul_nn (lle q0) (show 0 ≤ 1 + x by grind)
    exact (((hF (p + q * x) (by grind) (by grind)).aff p q q0).smul r).congr (fun _ => rfl) (by rw [e]; grind)
/-- the integral over [-1,1] as the sum over the two halves -/
theorem int_half (H : Complete α) {f : α → α} (hf : Prm (-1) 1 f) :
    integral (-1) 1 f = 1/2 * (integral (-1) 1 fun x => f ((x - 1) / 2)) + 1/2 * integral (-1) 1 fun x => f ((x + 1) / 2) := by
  obtain ⟨F, hF⟩ := hf
  rw [integral_eq H (by grind) hF, int_aff H (p := -1/2) (q := 1/2) (r := 2) (by grind) (by grind) (fun x _ _ => hF x (by grind) (by grind)) fun x => by congr 1; grind,
    int_aff H (p := 1/2) (q := 1/2) (r := 2) (by grind) (by grind) (fun x _ _ => hF x (by grind) (by grind)) fun x => by congr 1; grind,
    show (-1:α)/2 + 1/2 = 0 by grind, show (-1:α)/2 - 1/2 = -1 by grind, show (1:α)/2 + 1/2 = 1 by grind, show (1:α)/2 - 1/2 = 0 by grind]; grind
end Cert
