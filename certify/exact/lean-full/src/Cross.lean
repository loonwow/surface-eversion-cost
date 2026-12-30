/- The four-sheet point of the halfway surface: exact numbers for the lower bound.
   At s = 0 the four sheets through the origin belong to the four zeros of D. Lean checks where they are, their normals,
   the speeds with which they move, and that the four normals in space-time are linearly independent. -/
import Spec
import Cover
import SV
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-- the vectors Re N(z) and Im N(z), which span the tangent plane of Psi at a zero of D (paper, proof that Psi is an immersion) -/
def reN (z : Co α) : Vec α := fun c => (N z (Co.real 1) c).re
def imN (z : Co α) : Vec α := fun c => (N z (Co.real 1) c).im

/-- real zeros: z = t with t² = 2 - √3. The point of the sphere is p = (X, 0, √3/3) with X² = 2/3, and p itself is normal to the sheet. -/
theorem zero_real (r3 t : α) (h3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (ht : t ^ 2 = 2 - r3) :
    D r3 ⟨t, 0⟩ (Co.real 1) = ⟨0, 0⟩ ∧ (sph ⟨t, 0⟩ (Co.real 1) 0) ^ 2 = 2/3 ∧ sph ⟨t, 0⟩ (Co.real 1) 1 = 0 ∧ sph ⟨t, 0⟩ (Co.real 1) 2 = r3 / 3 ∧
    dot (sph ⟨t, 0⟩ (Co.real 1)) (reN ⟨t, 0⟩) = 0 ∧ dot (sph ⟨t, 0⟩ (Co.real 1)) (imN ⟨t, 0⟩) = 0 := by
  obtain ⟨_, h3⟩ := h3
  have k : (3 - r3) * ((3 + r3) / 6) = 1 := by grind
  have d : t * t + 0 * 0 + (1 * 1 + 0 * 0) = 3 - r3 := by grind
  have i : (3 - r3)⁻¹ = (3 + r3) / 6 := by
    have : (3 - r3) ≠ 0 := by intro e; rw [e] at k; grind
    have := Field.mul_inv_cancel this; grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Cert.co_ext <;> simp only [D, Cert.mul_re, Cert.mul_im, Cert.add_re, Cert.add_im, Cert.sub_re, Cert.sub_im, Co.real] <;> grind
  all_goals simp only [dot, sph, reN, imN, N, Co.reConj, Co.real, Co.i, Cert.mul_re, Cert.mul_im, Cert.add_re, Cert.add_im, Cert.sub_re, Cert.sub_im, d, Field.div_eq_mul_inv, i]
  all_goals grind

/-- imaginary zeros: z = i t with t² = 2 + √3. The point is p = (0, Y, -√3/3) with Y² = 2/3, and (0, Y, √3/3) is normal to the sheet. -/
theorem zero_imag (r3 t : α) (h3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (ht : t ^ 2 = 2 + r3) :
    D r3 ⟨0, t⟩ (Co.real 1) = ⟨0, 0⟩ ∧ sph ⟨0, t⟩ (Co.real 1) 0 = 0 ∧ (sph ⟨0, t⟩ (Co.real 1) 1) ^ 2 = 2/3 ∧ sph ⟨0, t⟩ (Co.real 1) 2 = -(r3 / 3) ∧
    (sph ⟨0, t⟩ (Co.real 1) 1) * reN ⟨0, t⟩ 1 + r3 / 3 * reN ⟨0, t⟩ 2 = 0 ∧ (sph ⟨0, t⟩ (Co.real 1) 1) * imN ⟨0, t⟩ 1 + r3 / 3 * imN ⟨0, t⟩ 2 = 0 := by
  obtain ⟨_, h3⟩ := h3
  have k : (3 + r3) * ((3 - r3) / 6) = 1 := by grind
  have d : 0 * 0 + t * t + (1 * 1 + 0 * 0) = 3 + r3 := by grind
  have i : (3 + r3)⁻¹ = (3 - r3) / 6 := by
    have : (3 + r3) ≠ 0 := by intro e; rw [e] at k; grind
    have := Field.mul_inv_cancel this; grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Cert.co_ext <;> simp only [D, Cert.mul_re, Cert.mul_im, Cert.add_re, Cert.add_im, Cert.sub_re, Cert.sub_im, Co.real] <;> grind
  all_goals simp only [dot, sph, reN, imN, N, Co.reConj, Co.real, Co.i, Cert.mul_re, Cert.mul_im, Cert.add_re, Cert.add_im, Cert.sub_re, Cert.sub_im, d, Field.div_eq_mul_inv, i]
  all_goals grind

/-- the speed v = (3/2)(1129471/9 + 85784/√3)/65536 = 4.0059… (1/√3 is written √3/3) -/
def speed (r3 : α) : α := 3/2 * ((1129471/9 + 85784 * (r3 / 3)) / 65536)
theorem speed_big (r3 : α) (h3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) : 4 < speed r3 := by
  have : 173/100 < r3 := by
    by_cases h : 173/100 < r3
    · exact h
    · have a : r3 ≤ 173/100 := by grind
      have b := OrderedRing.mul_le_mul_of_nonneg_left a h3.1
      grind
  unfold speed; grind
/-- d/ds F_s = (3/2) C1 at s = 0. At the two real zeros its normal component is +v, at the two imaginary ones -v. -/
theorem speed_real (r3 : α) (h3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (p : Vec α) (h0 : p 0 ^ 2 = 2/3) (h1 : p 1 = 0) (h2 : p 2 = r3 / 3) :
    3/2 * (corr 1 p 0 * p 0 + corr 1 p 1 * p 1 + corr 1 p 2 * (r3 / 3)) = speed r3 := by
  obtain ⟨_, h3⟩ := h3
  obtain ⟨⟨a0, a1, a2⟩, _⟩ := Cert.corr_v p
  have z0 : ((0:Int):α) = 0 := Ring.intCast_zero
  rw [← a0, ← a1, ← a2]; unfold speed
  simp only [Cert.corrM, List.getD_cons_zero, List.getD_cons_succ, Cert.monV, Cert.linV, z0, Cert.c1', Cert.P_zero, Cert.P16, reduceIte, Int.reduceEq, Int.reduceNeg, Ring.intCast_neg, Ring.intCast_ofNat, h1, h2]
  generalize p 0 = X at *
  grind
theorem speed_imag (r3 : α) (h3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (p : Vec α) (h0 : p 0 = 0) (h1 : p 1 ^ 2 = 2/3) (h2 : p 2 = -(r3 / 3)) :
    3/2 * (corr 1 p 0 * p 0 + corr 1 p 1 * p 1 + corr 1 p 2 * (r3 / 3)) = - speed r3 := by
  obtain ⟨_, h3⟩ := h3
  obtain ⟨⟨a0, a1, a2⟩, _⟩ := Cert.corr_v p
  have z0 : ((0:Int):α) = 0 := Ring.intCast_zero
  rw [← a0, ← a1, ← a2]; unfold speed
  simp only [Cert.corrM, List.getD_cons_zero, List.getD_cons_succ, Cert.monV, Cert.linV, z0, Cert.c1', Cert.P_zero, Cert.P16, reduceIte, Int.reduceEq, Int.reduceNeg, Ring.intCast_neg, Ring.intCast_ofNat, h0, h2]
  generalize p 1 = Y at *
  grind
/-- The four sheets of the track in space-time have normals (n_j, -v_j) with n = (±q, 0, r), (0, ±q, r) and v = (v, v, -v, -v).
    They are linearly independent: the crossing is clean. This is the statement that the 4×4 determinant is not 0. -/
theorem clean_crossing (q r v : α) (hq : q ≠ 0) (hr : r ≠ 0) (hv : v ≠ 0) (a b c d : α)
    (e0 : a * q + b * (-q) + c * 0 + d * 0 = 0) (e1 : a * 0 + b * 0 + c * q + d * (-q) = 0)
    (e2 : a * r + b * r + c * r + d * r = 0) (e3 : a * (-v) + b * (-v) + c * v + d * v = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have f0 : (a - b) * q = 0 := by grind
  have f1 : (c - d) * q = 0 := by grind
  have f2 : (a + b + c + d) * r = 0 := by grind
  have f3 : (c + d - a - b) * v = 0 := by grind
  have g0 := (Field.of_mul_eq_zero f0).resolve_right hq
  have g1 := (Field.of_mul_eq_zero f1).resolve_right hq
  have g2 := (Field.of_mul_eq_zero f2).resolve_right hr
  have g3 := (Field.of_mul_eq_zero f3).resolve_right hv
  refine ⟨by grind, by grind, by grind, by grind⟩
