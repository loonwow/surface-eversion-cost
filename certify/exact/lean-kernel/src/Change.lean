/- Change of variables for the integral over the square [-1,1]². -/
import Bounds
open Lean Lean.Grind Std Spec
universe w
namespace Cert
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- only the values on [a,b] matter -/
theorem int_congr {a b : α} {f g : α → α} (e : ∀ x, a ≤ x → x ≤ b → f x = g x) : integral a b f = integral a b g := by
  have : (fun F => ∀ x, a ≤ x → x ≤ b → HasD F (f x) x) = fun F => ∀ x, a ≤ x → x ≤ b → HasD F (g x) x := funext fun F => propext
    ⟨fun h x p q => e x p q ▸ h x p q, fun h x p q => e x p q ▸ h x p q⟩
  unfold integral; rw [this]
variable (H : Complete α) {f : α → α → α}
include H
/-- substitution of φ, which runs from 1 down to -1 -/
theorem int_sub1 {f φ d : α → α} (h : Prm (-1) 1 f) (e : φ (-1) = 1 ∧ φ 1 = -1) (b : ∀ u, Bd u 1 → Bd (φ u) 1 ∧ HasD φ (-d u) u) :
    integral (-1) 1 (fun u => d u * f (φ u)) = integral (-1) 1 f := by
  obtain ⟨F, hF⟩ := h
  rw [integral_eq H (by grind) hF, integral_eq H (F := fun u => -F (φ u)) (by grind) fun u p q => ?_, e.1, e.2]
  · grind
  · obtain ⟨c, k⟩ := b u ⟨p, q⟩; exact ((hF _ c.1 c.2).comp k).neg.congr (fun _ => rfl) (by grind)
omit H in
theorem Sq.swap (h : Sq f) : Sq fun u v => f v u := let ⟨δ, K, d, h⟩ := h; ⟨δ, K, d, h.swap⟩
omit H in
theorem half1 {x p : α} (h : Bd x 1) (k : Bd p 1) : Bd ((x + p) / 2) 1 := by grind [Bd]
omit H in
theorem half2 {x y p r : α} (h : Bd (y - x) r) : Bd ((y + p) / 2 - (x + p) / 2) (r / 2) := by grind [Bd]
/-- the difference of the two orders of integration -/
noncomputable def Df (f : α → α → α) : α := integral2 f - integral2 fun u v => f v u
/-- it is the mean of its values for f on the four quarters of the square -/
theorem Df_quart (h : Sq f) {b : α} (B : ∀ p q : α, Bd p 1 → Bd q 1 → Sq (fun u v => f ((u + p) / 2) ((v + q) / 2)) → Df (fun u v => f ((u + p) / 2) ((v + q) / 2)) ≤ b) :
    Df f ≤ b := by
  have R := rules H
  obtain ⟨p, q, e⟩ := R.halfu f h; obtain ⟨p1, p2, e1⟩ := R.halfv _ p; obtain ⟨q1, q2, e2⟩ := R.halfv _ q
  obtain ⟨p', q', e'⟩ := R.halfv _ h.swap; obtain ⟨_, _, e1'⟩ := R.halfu _ p'; obtain ⟨_, _, e2'⟩ := R.halfu _ q'
  clear p q p' q'; simp only [Ring.sub_eq_add_neg] at *
  have o : Bd (1 : α) 1 := .self (by grind)
  have a := B _ _ o.neg o.neg p1; have b := B _ _ o.neg o p2; have c := B _ _ o o.neg q1; have d := B _ _ o o q2
  clear B R p1 p2 q1 q2 o; unfold Df at *; rw [e, e', e1, e2, e1', e2']; clear e e' e1 e2 e1' e2'; grind
/-- The order of integration does not matter: let m be the supremum of Df f over all f with Lipschitz constant 1. On a quarter of the square
    f has the constant 1/2, so Df f ≤ m/2 and m ≤ m/2. -/
theorem int2_swap (h : Sq f) : integral2 (fun u v => f v u) = integral2 f := by
  have R := rules H
  let L := fun f : α → α → α => Sq f ∧ ∀ u v u' v' r, Bd u 1 → Bd v 1 → Bd u' 1 → Bd v' 1 → Bd (u' - u) r → Bd (v' - v) r → Bd (f u' v' - f u v) r
  have sm : ∀ c f, Sq f → Df (fun u v => c * f u v) = c * Df f := fun c f h => by
    unfold Df; rw [(R.smul c f h).2, (R.smul c _ h.swap).2]; exact (show ∀ a b : α, c * a - c * b = c * (a - b) by intros; grind) _ _
  obtain ⟨m, U, l⟩ := H (fun x => ∃ f, L f ∧ Df f = x) ⟨_, fun _ _ => 0, ⟨.cst 0, fun _ _ _ _ _ _ _ _ _ a _ => .z a.nonneg⟩, rfl⟩
    ⟨2 * (mom 0 * mom 0), fun x ⟨f, k, e⟩ => by
      have o := OrderedRing.zero_lt_one (R := α)
      have B := fun u v (a : -1 ≤ u) (b : u ≤ 1) (c : -1 ≤ v) (d : v ≤ 1) => k.2 0 0 u v 1 (Bd.zero.mono (lle o)) (Bd.zero.mono (lle o)) ⟨a, b⟩ ⟨c, d⟩ ⟨by grind, by grind⟩ ⟨by grind, by grind⟩
      have E := fun c : α => R.smul c _ (R.mon 0 0).1; simp only [(R.mon 0 0).2] at E
      have a := R.mono _ _ k.1 (E (f 0 0 + 1)).1 fun u v a b c d => by have := (B u v a b c d).2; clear B E R k; grind
      have b := R.mono _ _ (E (f 0 0 - 1)).1 k.1.swap fun u v a b c d => by have := (B v u c d a b).1; clear B E R k; grind
      rw [(E _).2] at a b; unfold Df at e; clear B E R k; grind⟩
  have Q : ∀ f, L f → Df f ≤ m / 2 := fun f k => Df_quart H k.1 fun p q hp hq s => by
    have := U _ ⟨_, ⟨(R.smul 2 _ s).1, fun u v u' v' r a b c d i j => ?_⟩, rfl⟩
    · rw [sm 2 _ s] at this; exact (show ∀ a : α, 2 * a ≤ m → a ≤ m / 2 by intros; grind) _ this
    have := k.2 _ _ _ _ _ (half1 a hp) (half1 b hq) (half1 c hp) (half1 d hq) (half2 i) (half2 j)
    exact cast (by congr 1 <;> grind) (this.add this)
  have m0 : m ≤ m / 2 := l _ fun x ⟨f, k, e⟩ => e ▸ Q f k
  -- f/K and -f/K have the constant 1
  obtain ⟨δ, K, d0, k⟩ := id h
  have K0 : 0 < K + 1 := by have := k.1; grind
  have i := inv1 K0
  have Z : ∀ c, c = 1 ∨ c = -1 → c * (K + 1)⁻¹ * Df f ≤ 0 := fun c hc => by
    have := Q _ ⟨(R.smul (c * (K + 1)⁻¹) f h).1, fun u v u' v' r a b c' d x y => ?_⟩
    · rw [sm _ f h] at this; grind
    have := (Bd.self (lle (inv_pos K0))).mul ((k.uv (.z (lle d0)) a b c' d x y).mono (show _ ≤ (K + 1) * r by have := x.nonneg; grind))
    rw [show (K + 1)⁻¹ * ((K + 1) * r) = r by grind] at this
    rcases hc with rfl | rfl <;> grind [Bd]
  have := Z 1 (.inl rfl); have := Z (-1) (.inr rfl)
  have : (K + 1)⁻¹ * Df f = 0 := by grind
  have : Df f = 0 := by grind
  unfold Df at this; grind
/-- the substitution u ↦ -u -/
theorem int_neg {f : α → α} (h : Prm (-1) 1 f) : Prm (-1) 1 (fun u => f (-u)) ∧ integral (-1) 1 (fun u => f (-u)) = integral (-1) 1 f := by
  have a := int_sub1 H h (φ := fun u => -u) (d := fun _ => 1) (by grind) fun u a => ⟨a.neg, (HasD.id u).neg⟩
  simp only [Semiring.one_mul] at a; obtain ⟨F, hF⟩ := h
  exact ⟨⟨_, fun x p q => ((hF (-x) (by grind) (by grind)).comp (HasD.id x).neg).neg.congr (fun _ => rfl) (by grind)⟩, a⟩
theorem int2_refl (h : Sq f) : integral2 (fun u v => f (-u) (-v)) = integral2 f :=
  (int_congr fun u _ _ => (int_neg H ((h.prm H).1 (-u) (by grind [Bd]))).2).trans (int_neg H (h.prm H).2).2
/-- if f(-u,-v) = f(u,v), half of the square gives half of the integral -/
theorem int2_half (h : Sq f) (e : ∀ u v, f (-u) (-v) = f u v) : integral2 (fun u v => f ((1 + u) / 2) v) = integral2 f := by
  obtain ⟨_, b, i⟩ := (rules H).halfu f h
  have := int2_refl H b
  rw [show (fun u v => f ((-u + 1) / 2) (-v)) = fun u v => f ((u - 1) / 2) v by funext u v; rw [← e]; congr 1 <;> grind] at this
  rw [i, this, show (fun u v => f ((1 + u) / 2) v) = fun u v => f ((u + 1) / 2) v by funext u v; congr 1; grind]; grind
/-- substitution of φ(·, v), which runs from 1 down to -1, for u -/
theorem int2_sub {φ d : α → α → α} (h : Sq f) (h' : Sq fun u v => d u v * f (φ u v) v) (e : ∀ v, Bd v 1 → φ (-1) v = 1 ∧ φ 1 v = -1)
    (b : ∀ u v, Bd u 1 → Bd v 1 → Bd (φ u v) 1 ∧ HasD (fun t => φ t v) (-d u v) u) : integral2 (fun u v => d u v * f (φ u v) v) = integral2 f := by
  rw [← int2_swap H h, ← int2_swap H h']
  exact int_congr fun v p q => int_sub1 H ((h.swap.prm H).1 v ⟨p, q⟩) (e v ⟨p, q⟩) fun u a => b u v a ⟨p, q⟩
end Cert
