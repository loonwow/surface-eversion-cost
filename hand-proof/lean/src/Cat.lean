/- Lemma 2.3 of the proof by hand: the exact catenoid end as a graph. -/
import Glue
open Lean Lean.Grind Std Spec Cert
open Cert hiding dot
universe w
namespace Hand
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- 1 - 1/x ≤ log x ≤ 0 for 0 < x ≤ 1 -/
theorem lg_lo (H : Complete α) {x : α} (h0 : 0 < x) (h1 : x ≤ 1) : 1 - x⁻¹ ≤ lg x ∧ lg x ≤ 0 := by
  have a := not_up' H h1 (fun s a _ => lg_D H (show 0 < s by grind)) (fun s a _ => (((HasD.cst 1 s).sub ((HasD.id s).invP (show 0 < s by grind))).congr (fun _ => rfl) rfl)) fun s a b => by
    have i := inv1 (show 0 < s by grind); have p := inv_pos (show 0 < s by grind); have := mul_nn (mul_nn (lle p) (lle p)) (show 0 ≤ 1 - s by grind); generalize s⁻¹ = S at *; clear p; have e : S * S * (1 - s) = S * S - S := (by grind); rw [e] at this; grind
  have i1 : (1 : α)⁻¹ = 1 := inv_eq (by grind)
  rw [lg_1, i1] at a; refine ⟨by grind, ?_⟩
  by_cases c : x = 1
  · rw [c, lg_1]; grind
  · have := lg_lt H h0 (show x < 1 by grind); rw [lg_1] at this; grind
/-- the square root, and its inverse, made from s^(-5/2) -/
noncomputable def q1 (s : α) : α := s ^ 3 * pow52 s
noncomputable def q2 (s : α) : α := s ^ 2 * pow52 s
theorem q_ok (H : Complete α) {s : α} (h : 0 < s) : 0 < q1 s ∧ q1 s ^ 2 = s ∧ q1 s * q2 s = 1 := by
  obtain ⟨a, b⟩ := pow52_ok H s h
  have := OrderedRing.mul_pos (pow_ps h 3) a; unfold q1 q2; generalize pow52 s = y at *; exact ⟨this, by grind, by grind⟩
theorem q_D (H : Complete α) {f : α → α} {p t : α} (h : HasD f p t) (n : 0 < f t) : HasD (fun t => q1 (f t)) (p * q2 (f t) / 2) t ∧ HasD (fun t => q2 (f t)) (-(p * q2 (f t) ^ 3 / 2)) t := by
  have D := h.rt (pow52_ok H) n; have b := (pow52_ok H _ n).2; have i := inv1 n
  have h2 := h.mul h; have h3 := h2.mul h
  constructor
  · refine (h3.mul D).congr (fun _ => by unfold q1; grind) ?_
    unfold q2; generalize pow52 (f t) = y at *; generalize f t = s at *; clear h D h2 h3; grind
  · refine (h2.mul D).congr (fun _ => by unfold q2; grind) ?_
    unfold q2; generalize pow52 (f t) = y at *; generalize f t = s at *; clear h D h2 h3; grind
/-- the end of a catenoid of waist w around the axis ρ = 0 that is asymptotic to w log ρ + d: its height is w log ((ρ + √(ρ² - w²))/2) + d -/
noncomputable def jcat (w d x y : α) : Jt α := let n := x ^ 2 + y ^ 2; let s := 1 - w ^ 2 * n⁻¹; let Q := q2 s
  ⟨w * lg n / 2 + d + w * lg ((1 + q1 s) / 2), w * x * n⁻¹ * Q, w * y * n⁻¹ * Q, w * n⁻¹ * Q - w * x ^ 2 * n⁻¹ ^ 2 * (Q + Q ^ 3), -(w * x * y * n⁻¹ ^ 2 * (Q + Q ^ 3)),
    w * n⁻¹ * Q - w * y ^ 2 * n⁻¹ ^ 2 * (Q + Q ^ 3)⟩
/-- it is a catenoid: ρ = w cosh t, height w t + constant, m = e^t -/
theorem jcat_cat (H : Complete α) {w d x y m : α} (w0 : 0 < w) (m1 : 1 < m) (e : x ^ 2 + y ^ 2 = (w * (m + m⁻¹) / 2) ^ 2) : (jcat w d x y).v = w * lg m + (d + w * lg (w / 2)) := by
  have m0 : 0 < m := by grind
  have i := inv1 m0; have ip := inv_pos m0; have P := OrderedRing.mul_pos w0 (show 0 < (m + m⁻¹) / 2 by grind)
  have N := pow_ps P 2; rw [show w * ((m + m⁻¹) / 2) = w * (m + m⁻¹) / 2 by grind, ← e] at N
  have j := inv1 N; have mp := inv_pos (show 0 < m ^ 2 + 1 by have := pow_ps m0 2; grind)
  have l := inv1 (show 0 < m ^ 2 + 1 by have := pow_ps m0 2; grind)
  have m2 := OrderedRing.mul_pos (show 0 < m - 1 by grind) (show 0 < m + 1 by grind)
  have es : 1 - w ^ 2 * (x ^ 2 + y ^ 2)⁻¹ = ((m ^ 2 - 1) * (m ^ 2 + 1)⁻¹) ^ 2 := by
    have : (x ^ 2 + y ^ 2)⁻¹ = (w⁻¹ * (2 * m * (m ^ 2 + 1)⁻¹)) ^ 2 := by
      rw [e]; refine inv_eq ?_; have := inv1 w0; generalize w⁻¹ = W at *; generalize m⁻¹ = I at *; generalize (m ^ 2 + 1)⁻¹ = L at *
      have a : m * I * (m ^ 2 + 1) = m ^ 2 + 1 := by grind
      have b : (m + I) * m = m ^ 2 + 1 := by grind
      have c : w * (m + I) / 2 * (W * (2 * m * L)) = 1 := by grind
      grind
    rw [this]; have := inv1 w0; generalize w⁻¹ = W at *; generalize (m ^ 2 + 1)⁻¹ = L at *; clear e j N i ip P; grind
  have sp := OrderedRing.mul_pos (show 0 < m ^ 2 - 1 by grind) mp
  have eq : q1 (1 - w ^ 2 * (x ^ 2 + y ^ 2)⁻¹) = (m ^ 2 - 1) * (m ^ 2 + 1)⁻¹ := by
    obtain ⟨a, b, _⟩ := q_ok (α := α) H (s := 1 - w ^ 2 * (x ^ 2 + y ^ 2)⁻¹) (by rw [es]; exact pow_ps sp 2)
    rw [es] at a b ⊢; generalize q1 (α := α) _ = q at *; generalize (m ^ 2 - 1) * (m ^ 2 + 1)⁻¹ = z at *
    have : (q - z) * (q + z) = 0 := by grind
    rcases Field.of_mul_eq_zero this with h | h <;> grind
  have hp := show 0 < (m + m⁻¹) / 2 by grind
  have hq := OrderedRing.mul_pos (pow_ps m0 2) mp
  have e1 : (1 + (m ^ 2 - 1) * (m ^ 2 + 1)⁻¹) / 2 = m ^ 2 * (m ^ 2 + 1)⁻¹ := by grind
  have e2 : w * (m + m⁻¹) / 2 * (m ^ 2 * (m ^ 2 + 1)⁻¹) = w / 2 * m := by generalize m⁻¹ = I at *; generalize (m ^ 2 + 1)⁻¹ = L at *; clear e es eq e1 N j P sp; grind
  have P' : 0 < w * (m + m⁻¹) / 2 := by grind
  have A := lg_mul H P' hq; rw [e2, lg_mul H (show 0 < w / 2 by grind) m0] at A
  have B := lg_mul H P' P'; rw [show w * (m + m⁻¹) / 2 * (w * (m + m⁻¹) / 2) = (w * (m + m⁻¹) / 2) ^ 2 by grind] at B
  simp only [jcat]; rw [eq, e1, e, B]; clear e es eq e1 e2 B N j P sp; grind
theorem jcat_jet (H : Complete α) (w d : α) {x y : α} (n : 0 < x ^ 2 + y ^ 2) (s0 : 0 < 1 - w ^ 2 * (x ^ 2 + y ^ 2)⁻¹) : IsJet (jcat w d) x y := fun X Y p q s e e' a b => by
  subst e e'
  have N := (((a.mul a).add (b.mul b)).congr (g := fun t => X t ^ 2 + Y t ^ 2) (fun _ => by grind) rfl)
  have I := N.invP n; have i := inv1 n
  have L := (lg_D H n).comp (φ := fun t => X t ^ 2 + Y t ^ 2) N
  have S := ((HasD.cst 1 s).sub (I.smul (w ^ 2))); obtain ⟨Q1, Q2⟩ := q_D H S s0; obtain ⟨o1, o2, o3⟩ := q_ok H s0
  have l0 : 0 < (1 + q1 (1 - w ^ 2 * (X s ^ 2 + Y s ^ 2)⁻¹)) / 2 := by grind
  have L2 := (lg_D H l0).comp (φ := fun t => (1 + q1 (1 - w ^ 2 * (X t ^ 2 + Y t ^ 2)⁻¹)) / 2) (((HasD.cst 1 s).add Q1).smul (1 / 2) |>.congr (fun _ => by grind) rfl)
  have l1 := inv1 l0; have Q3 := (Q2.mul Q2).mul Q2
  refine ⟨(((L.smul (w / 2)).add (.cst d s)).add (L2.smul w)).congr (fun _ => by simp only [jcat]; grind) ?_, (((a.smul w).mul I).mul Q2).congr (fun _ => by simp only [jcat]) ?_,
    (((b.smul w).mul I).mul Q2).congr (fun _ => by simp only [jcat]) ?_⟩ <;>
    clear L N I a b n L2 Q1 Q2 Q3 S l0 s0 o1 i <;> simp only [jcat] <;> generalize (X s ^ 2 + Y s ^ 2)⁻¹ = J at * <;> generalize q2 (1 - w ^ 2 * J) = Q at * <;>
    generalize q1 (1 - w ^ 2 * J) = z at * <;> generalize ((1 + z) / 2)⁻¹ = K at * <;> have h : w ^ 2 * J * Q ^ 3 = Q ^ 3 - Q := (by grind) <;> have k : K * (w ^ 2 * J) = 2 * (1 - z) := (by grind)
  · have h1 : K * (w ^ 2 * J) * Q = 2 * (Q - 1) := by grind
    clear h k o2 o3 l1; grind
  · clear k o2 o3 l1; grind
  · clear k o2 o3 l1; grind
end Hand
