/- The integrand h and its sigma derivatives in the balanced form, with relative error bounds. -/
import SE
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-- 4 d^i/dσ^i (M² y/4) in terms of M, g, y and derivatives; I = 1/g -/
def Wi (i : Nat) (M M1 M2 g1 g2 y I : α) : α :=
  if i = 0 then M * M * y
  else if i = 1 then 2 * M * M1 * y - 5 / 2 * (M * M) * y * g1 * I
  else 2 * (M1 * M1 + M * M2) * y - 10 * M * M1 * y * g1 * I - 5 / 2 * (M * M) * y * g2 * I + 35 / 4 * (M * M) * y * (g1 * g1) * (I * I)
theorem W_d1 {rt : α → α} (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1) {M g : α → α} {M1 g1 σ : α}
    (hM : HasD M M1 σ) (hg : HasD g g1 σ) (h0 : 0 < g σ) :
    HasD (fun t => M t * M t * rt (g t)) (Wi 1 (M σ) M1 0 g1 0 (rt (g σ)) (g σ)⁻¹) σ :=
  ((hM.mul hM).mul (hg.rt hrt h0)).congr (fun _ => rfl) (by unfold Wi; rw [ite_eq_right (by decide), ite_eq_left (by decide)]; grind)
theorem W_d2 {rt : α → α} (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1) {M g M1 g1 : α → α} {M2 g2 σ : α}
    (hM : HasD M (M1 σ) σ) (hg : HasD g (g1 σ) σ) (hM1 : HasD M1 M2 σ) (hg1 : HasD g1 g2 σ) (h0 : 0 < g σ) :
    HasD (fun t => Wi 1 (M t) (M1 t) 0 (g1 t) 0 (rt (g t)) (g t)⁻¹) (Wi 2 (M σ) (M1 σ) M2 (g1 σ) g2 (rt (g σ)) (g σ)⁻¹) σ := by
  have hy := hg.rt hrt h0
  have hi := hg.inv (by grind)
  have a := ((hM.mul hM1).mul hy).smul 2
  have b := ((((hM.mul hM).mul hy).mul hg1).mul hi).smul (5 / 2)
  refine (a.sub b).congr (fun t => ?_) ?_
  · unfold Wi; rw [ite_eq_right (by decide), ite_eq_left (by decide)]; grind
  · unfold Wi; rw [ite_eq_right (by decide), ite_eq_right (by decide)]; 
    generalize rt (g σ) = y; generalize (g σ)⁻¹ = I; generalize g σ = G; generalize M σ = m; generalize M1 σ = m1; generalize g1 σ = n1
    grind

theorem rel_mul {a b A B : α} (h : Bd (a - 1) (A - 1)) (k : Bd (b - 1) (B - 1)) : Bd (a * b - 1) (A * B - 1) := by
  have := ((h.mul k).add h).add k
  rw [show (a - 1) * (b - 1) + (a - 1) + (b - 1) = a * b - 1 by grind, show (A - 1) * (B - 1) + (A - 1) + (B - 1) = A * B - 1 by grind] at this
  exact this
/-- products of θ and powers of w = 1/(1-t) -/
def wp (θ w : α) : Nat → α
  | 0 => θ
  | n + 1 => wp θ w n * w
def cp (c : α) : Nat → α
  | 0 => c
  | n + 1 => cp c n * c
theorem wp_bd {θ w c : α} (h : Bd (θ - 1) (c * c * c - 1)) (k : Bd (w - 1) (c - 1)) : ∀ j, Bd (wp θ w j - 1) (cp c (2 + j) - 1)
  | 0 => h
  | j + 1 => rel_mul (wp_bd h k j) k
/-- Σ_j evL a_j · θ w^j -/
def sumP (σ θ w : α) : Nat → List (List α) → α
  | _, [] => 0
  | j, a :: as => evL σ a * wp θ w j + sumP σ θ w (j + 1) as
/-- pieces of the balanced form sum up to W_i -/
theorem pieces_ev (i : Nat) (hi : i ≤ 2) (σ : α) (g M p p2 : List α) {y θ w I : α} (e2 : evL σ p2 = evL σ p * evL σ p)
    (hy : y = evL σ p * evL σ p * (evL σ p * evL σ p) * evL σ p * θ) (hI : I = evL σ p * evL σ p * w) :
    sumP σ θ w 0 (@pieces α arA σ i g M p p2) =
      Wi i (evL σ M) (evL σ (@dL α arA M)) (evL σ (@dL α arA (@dL α arA M))) (evL σ (@dL α arA g)) (evL σ (@dL α arA (@dL α arA g))) y I := by
  subst hy hI
  have half5 : ∀ x : α, x * ((-5:Int):α) * P 1 = -(5 / 2) * x := by intro x; rw [Ring.intCast_neg, show ((5:Int):α) = 5 from Ring.intCast_ofNat 5, P1]; grind
  have half5' : ∀ x : α, x * ((5:Int):α) * P 1 = (5 / 2) * x := by intro x; rw [show ((5:Int):α) = 5 from Ring.intCast_ofNat 5, P1]; grind
  have m10 : ∀ x : α, x * ((-10:Int):α) * P 0 = -10 * x := by intro x; rw [Ring.intCast_neg, show ((10:Int):α) = 10 from Ring.intCast_ofNat 10, P_zero]; grind
  have q35 : ∀ x : α, x * ((35:Int):α) * P 2 = 35 / 4 * x := by intro x; rw [show ((35:Int):α) = 35 from Ring.intCast_ofNat 35, P2]; grind
  have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases3 with rfl | rfl | rfl
  · unfold pieces Wi; simp only [ite_true, sumP, wp, ev_fo, ev_mul, ev_sq, e2]; grind
  · unfold pieces Wi; simp only [show ((1:Nat) = 0) = False by decide, ite_false, ite_true, sumP, wp, ev_fo, ev_mul, ev_sq, ev_sc, e2, dbl0, half5]
    generalize evL σ (@dL α arA M) = m1; generalize evL σ (@dL α arA g) = n1; generalize evL σ M = m; generalize evL σ p = q
    grind
  · unfold pieces Wi; simp only [show ((2:Nat) = 0) = False by decide, show ((2:Nat) = 1) = False by decide, ite_false, sumP, wp, ev_fo, ev_mul, ev_sq, evl_add, ev_sub, ev_sc, e2, dbl0, half5', m10, q35]
    generalize evL σ (@dL α arA (@dL α arA M)) = m2; generalize evL σ (@dL α arA (@dL α arA g)) = n2
    generalize evL σ (@dL α arA M) = m1; generalize evL σ (@dL α arA g) = n1; generalize evL σ M = m; generalize evL σ p = q
    grind
/-- the root of g⁵ in terms of the guess p -/
theorem root_rel {g p y d c : α} (hp : 0 < p) (h : Bd (1 - g * (p * p)) d) (hd : d < 1) (hc : 1 ≤ c * (1 - d)) (hy : 0 < y) (hy2 : y ^ 2 * g ^ 5 = 1) :
    0 < g ∧ ∃ θ w, y = p * p * (p * p) * p * θ ∧ g⁻¹ = p * p * w ∧ Bd (θ - 1) (c * c * c - 1) ∧ Bd (w - 1) (c - 1) := by
  obtain ⟨hg, _⟩ := g_pos h hd
  refine ⟨hg, ?_⟩
  have ip : p * p⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have ig : g * g⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have p5 : 0 < p * p * (p * p) * p := OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos hp hp) (OrderedRing.mul_pos hp hp)) hp
  have i5 := inv_pos hp
  have q5 : 0 < p⁻¹ * p⁻¹ * (p⁻¹ * p⁻¹) * p⁻¹ := OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos i5 i5) (OrderedRing.mul_pos i5 i5)) i5
  refine ⟨y * (p⁻¹ * p⁻¹ * (p⁻¹ * p⁻¹) * p⁻¹), g⁻¹ * (p⁻¹ * p⁻¹), ?_, ?_, ?_, ?_⟩
  · generalize p⁻¹ = P at *; grind
  · generalize p⁻¹ = P at *; grind
  · refine rel_bound (t := 1 - g * (p * p)) h hd hc (OrderedRing.mul_pos hy q5) ?_
    generalize p⁻¹ = Q at *
    have e : (1 - (1 - g * (p * p))) = g * (p * p) := by grind
    rw [e]
    have : y * (Q * Q * (Q * Q) * Q) * (y * (Q * Q * (Q * Q) * Q)) * (g * (p * p)) ^ 5 = (y ^ 2 * g ^ 5) * (p * Q) ^ 10 := by grind
    rw [this, hy2, ip]; grind
  · -- w (1-t) = 1
    have hw : g⁻¹ * (p⁻¹ * p⁻¹) * (1 - (1 - g * (p * p))) = 1 := by
      have : g⁻¹ * (p⁻¹ * p⁻¹) * (1 - (1 - g * (p * p))) = (g * g⁻¹) * ((p * p⁻¹) * (p * p⁻¹)) := by grind
      rw [this, ip, ig]; grind
    have wpos : 0 < g⁻¹ * (p⁻¹ * p⁻¹) := OrderedRing.mul_pos (inv_pos hg) (OrderedRing.mul_pos i5 i5)
    generalize g⁻¹ * (p⁻¹ * p⁻¹) = W at *
    generalize 1 - g * (p * p) = t at *
    have hd0 := h.nonneg
    obtain ⟨t1, t2⟩ := h
    have c0 : 1 + d ≤ c := by
      have h1 : (1 + d) * (1 - d) ≤ c * (1 - d) := by have := mul_nn hd0 hd0; grind
      exact le_of_mul_le h1 (by grind)
    constructor
    · -- W ≥ 1 - d ≥ 2 - c
      have : (1 - d) * (1 - t) ≤ W * (1 - t) := by
        have a1 := mul_nn (show 0 ≤ 1 - d by grind) (show 0 ≤ (1 + d) - (1 - t) by grind)
        have := mul_nn hd0 hd0; grind
      have := le_of_mul_le this (by grind); grind
    · have a1 := OrderedRing.mul_le_mul_of_nonneg_left (show 1 - d ≤ 1 - t by grind) (show 0 ≤ c by grind)
      have : W * (1 - t) ≤ c * (1 - t) := by grind
      have := le_of_mul_le this (by grind); grind
end Cert
