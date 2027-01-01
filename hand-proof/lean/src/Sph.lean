/- A piece of a round sphere has (H² - K)dA = 0, in every parametrisation. -/
import Dens
open Lean Lean.Grind Std Spec Cert
open Cert hiding dot
universe w
namespace Hand
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- P is the position seen from the centre of the sphere, d the partial derivatives there; the hypotheses are |P|² = s² and its first and second derivatives (`sphere_jets`) -/
theorem sphere_0 (d : Parts α) (P : Vec α) {s : α} (s0 : 0 < s) (e : Spec.dot P P = s ^ 2) (x : Spec.dot P d.x = 0) (y : Spec.dot P d.y = 0) (xx : Spec.dot P d.xx = -Spec.dot d.x d.x)
    (xy : Spec.dot P d.xy = -Spec.dot d.x d.y) (yy : Spec.dot P d.yy = -Spec.dot d.y d.y) : dens d = 0 := by
  have E : ∀ i : Fin 3, s ^ 2 * normal d i = Spec.dot P (normal d) * P i := by
    simp only [Spec.dot] at e x y ⊢; clear xx xy yy s0
    intro i; match i with
    | 0 => simp only [normal, cross]; rw [← e]; grind
    | 1 => simp only [normal, cross]; rw [← e]; grind
    | 2 => simp only [normal, cross]; rw [← e]; grind
  have G : g d = Spec.dot (normal d) (normal d) := by simp only [g, E1, F1, G1, normal, cross, Spec.dot]; grind
  have n : ∀ v : Vec α, s ^ 2 * Spec.dot v (normal d) = Spec.dot P (normal d) * Spec.dot P v := fun v => by
    have a := E 0; have b := E 1; have c := E 2; generalize Spec.dot P (normal d) = m at *; simp only [Spec.dot]; clear E G e x y xx xy yy s0; grind
  have m2 : Spec.dot P (normal d) ^ 2 = g d * s ^ 2 := by have := n (normal d); rw [← G] at this; grind
  have L := n d.xx; have M' := n d.xy; have N := n d.yy; rw [xx] at L; rw [xy] at M'; rw [yy] at N
  have g1 : g d = Spec.dot d.x d.x * Spec.dot d.y d.y - Spec.dot d.x d.y ^ 2 := rfl
  have j := Field.mul_inv_cancel (show s ^ 2 ≠ 0 by have := pow_ps s0 2; grind)
  simp only [dens, Spec.h, KdA, M, E1, F1, G1]
  generalize pow52 (g d) = r; generalize Spec.dot P (normal d) = m at *; generalize Spec.dot d.xx (normal d) = l at *; generalize Spec.dot d.xy (normal d) = k at *; generalize Spec.dot d.yy (normal d) = o at *
  generalize g d = G' at *; generalize Spec.dot d.x d.x = E' at *; generalize Spec.dot d.x d.y = F' at *; generalize Spec.dot d.y d.y = H' at *
  have l' : l = -(m * E' * (s ^ 2)⁻¹) := by grind
  have k' : k = -(m * F' * (s ^ 2)⁻¹) := by grind
  have o' : o = -(m * H' * (s ^ 2)⁻¹) := by grind
  have z : (m * (s ^ 2)⁻¹) ^ 2 = G' * (s ^ 2)⁻¹ := by grind
  generalize (s ^ 2)⁻¹ = J at *; clear E n e x y xx xy yy L M' N j m2 G s0
  have a : E' * o - 2 * F' * k + H' * l = -2 * (m * J) * G' := by rw [l', k', o', g1]; grind
  have b : l * o - k ^ 2 = (m * J) ^ 2 * G' := by rw [l', k', o', g1]; grind
  rw [a, b, z]; clear l' k' o' a b g1; grind
/-- a function has only one derivative -/
theorem HasD_unique {f : α → α} {a b x : α} (h : HasD f a x) (k : HasD f b x) : a = b := by
  have h := h.sub k; obtain ⟨r, hr, c⟩ := abs_ex (a - b); by_cases z : a - b = 0
  · grind
  obtain ⟨δ, d0, h⟩ := h (r / 2) (by have := hr.nonneg; grind)
  have := h (δ / 2) (δ / 2) (by grind) (by grind) (by grind) (by grind)
  have := OrderedRing.mul_pos d0 (show 0 < r by have := hr.nonneg; grind)
  clear h hr k; rcases c with rfl | rfl <;> grind
/-- the derivatives of |P|² = s² -/
theorem sphere_jets {P Pu Pv Puu Puv Pvv : α → α → Vec α} {s : α} (e : ∀ u v, Spec.dot (P u v) (P u v) = s ^ 2)
    (Du : ∀ u v c, HasD (fun t => P t v c) (Pu u v c) u) (Dv : ∀ u v c, HasD (fun t => P u t c) (Pv u v c) v)
    (Duu : ∀ u v c, HasD (fun t => Pu t v c) (Puu u v c) u) (Duv : ∀ u v c, HasD (fun t => Pu u t c) (Puv u v c) v) (Dvv : ∀ u v c, HasD (fun t => Pv u t c) (Pvv u v c) v) (u v : α) :
    Spec.dot (P u v) (Pu u v) = 0 ∧ Spec.dot (P u v) (Pv u v) = 0 ∧ Spec.dot (P u v) (Puu u v) = -Spec.dot (Pu u v) (Pu u v) ∧ Spec.dot (P u v) (Puv u v) = -Spec.dot (Pu u v) (Pv u v) ∧
    Spec.dot (P u v) (Pvv u v) = -Spec.dot (Pv u v) (Pv u v) := by
  have D : ∀ {A B A' B' : α → Vec α} {t : α}, (∀ c, HasD (fun t => A t c) (A' t c) t) → (∀ c, HasD (fun t => B t c) (B' t c) t) →
      HasD (fun t => Spec.dot (A t) (B t)) (Spec.dot (A' t) (B t) + Spec.dot (A t) (B' t)) t := fun a b =>
    ((((a 0).mul (b 0)).add ((a 1).mul (b 1))).add ((a 2).mul (b 2))).congr (fun _ => rfl) (by simp only [Spec.dot]; grind)
  have U : ∀ u v, Spec.dot (P u v) (Pu u v) = 0 := fun u v => by
    have := HasD_unique (D (A' := fun t => Pu t v) (B' := fun t => Pu t v) (fun c => Du u v c) (fun c => Du u v c)) ((HasD.cst (s ^ 2) u).congr (fun t => e t v) rfl); simp only [Spec.dot] at *; grind
  have V : ∀ u v, Spec.dot (P u v) (Pv u v) = 0 := fun u v => by
    have := HasD_unique (D (fun c => Dv u v c) (fun c => Dv u v c)) ((HasD.cst (s ^ 2) v).congr (fun t => e u t) rfl); simp only [Spec.dot] at *; grind
  refine ⟨U u v, V u v, ?_, ?_, ?_⟩
  · have := HasD_unique (D (A' := fun t => Pu t v) (B' := fun t => Puu t v) (fun c => Du u v c) (fun c => Duu u v c)) ((HasD.cst 0 u).congr (fun t => U t v) rfl); grind
  · have := HasD_unique (D (fun c => Dv u v c) (fun c => Duv u v c)) ((HasD.cst 0 v).congr (fun t => U u t) rfl); simp only [Spec.dot] at *; grind
  · have := HasD_unique (D (fun c => Dv u v c) (fun c => Dvv u v c)) ((HasD.cst 0 v).congr (fun t => V u t) rfl); grind
end Hand
