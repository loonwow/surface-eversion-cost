/- The bridge from geometry to the formula that is integrated.
   `Spec.h` is M²/(4 g^(5/2)). Here Lean checks that this is H² times the area element, with H the average of the two principal curvatures. -/
import Spec
import Cover
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-- EG - F² is the squared length of P_x × P_y (Lagrange) -/
theorem area_is_cross {r3 : α} {F : Fin 4 → α → α → α → Vec α} (d : PartialsOf r3 F) (k : Fin 4) (s x y : α) :
    g d k s x y = dot (normal d k s x y) (normal d k s x y) := by
  simp only [g, E1, F1, G1, normal, dot, cross]; grind

/-- Let w > 0 be the area element (w² = EG - F²), ν = (P_x × P_y)/w the unit normal, and k1, k2 the principal curvatures: the two numbers for which
    det(II - k I) = (EG - F²)(k - k1)(k - k2) for all k, where I = (E, F, G) and II = (P_xx·ν, P_xy·ν, P_yy·ν) are the two fundamental forms.
    Then ((k1 + k2)/2)² w, that is H² dA, is the integrand `h`. -/
theorem integrand_is_H2dA {r3 : α} {F : Fin 4 → α → α → α → Vec α} (d : PartialsOf r3 F) (k : Fin 4) (s x y : α)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (w : α) (hw : 0 < w) (hg : w ^ 2 = g d k s x y) (ν : Vec α) (hν : ∀ c, ν c = normal d k s x y c / w)
    (k1 k2 : α)
    (hk : ∀ κ : α, (dot (d.xx k s x y) ν - κ * E1 d k s x y) * (dot (d.yy k s x y) ν - κ * G1 d k s x y)
        - (dot (d.xy k s x y) ν - κ * F1 d k s x y) ^ 2 = g d k s x y * (κ - k1) * (κ - k2)) :
    ((k1 + k2) / 2) ^ 2 * w = h d k s x y rt := by
  have hgpos : 0 < g d k s x y := by rw [← hg]; have := OrderedRing.mul_pos hw hw; grind
  obtain ⟨r0, r1⟩ := hrt _ hgpos
  rw [← hg] at r1
  have dv : ∀ u : Vec α, dot u ν * w = dot u (normal d k s x y) := fun u => by
    simp only [dot, hν]; have : w ≠ 0 := by grind
    grind
  have e := dv (d.xx k s x y); have f := dv (d.xy k s x y); have g' := dv (d.yy k s x y)
  have a := hk 1; have b := hk (-1)
  -- the middle coefficient: (k1 + k2) (EG - F²) = e G - 2 f F + g E
  have c : 2 * (g d k s x y * (k1 + k2)) = 2 * (E1 d k s x y * dot (d.yy k s x y) ν - 2 * F1 d k s x y * dot (d.xy k s x y) ν + G1 d k s x y * dot (d.xx k s x y) ν) := by grind
  have m : (k1 + k2) * w ^ 3 = M d k s x y := by
    simp only [M]; rw [← e, ← f, ← g']; rw [← hg] at c; grind
  have p5 : 0 < rt (w ^ 2) * w ^ 5 := by
    have h2 := OrderedRing.mul_pos hw hw; have h4 := OrderedRing.mul_pos h2 h2; have h5 := OrderedRing.mul_pos h4 hw
    rw [← hg] at r0; have := OrderedRing.mul_pos r0 h5; grind
  have one : rt (w ^ 2) * w ^ 5 = 1 := by
    generalize rt (w ^ 2) = q at p5 r1
    have sq : (q * w ^ 5) * (q * w ^ 5) = 1 := by grind
    generalize q * w ^ 5 = z at p5 sq
    have : (z - 1) * (z + 1) = 0 := by grind
    have hz : z + 1 ≠ 0 := by grind
    grind
  simp only [h]; rw [← m, ← hg]; generalize rt (w ^ 2) = q at one ⊢; generalize k1 + k2 = T; grind

/-- the half turn: F_s(-z) = diag(-1,-1,1) F_s(z), for every s. So the four rectangles, which contain one of each pair z, -z, give half of the energy. -/
theorem flip_half (r3 : α) (a b : Co α) (s : α) (c : Fin 3) :
    Flip r3 (Cert.neg a) b s c = Cert.turn c * Flip r3 a b s c := by
  match c with
  | 0 | 1 | 2 => simp only [Flip]; rw [Cert.P_neg, Cert.sph_neg]; simp only [Cert.turn]; grind
/-! F_s depends only on the point z = a/b of the sphere: multiplying a and b by the same complex number c ≠ 0 changes nothing. -/
namespace Cert
def four (c : Co α) : Co α := c*c*c*c
theorem D_scale (r3 : α) (c a b : Co α) : D r3 (c*a) (c*b) = four c * D r3 a b := by
  apply co_ext <;> simp only [D, four, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real] <;> grind
theorem Dst_scale (r3 : α) (c a b : Co α) : Dst r3 (c*a) (c*b) = four c * Dst r3 a b := by
  apply co_ext <;> simp only [Dst, four, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real] <;> grind
theorem N_scale (c a b : Co α) (j : Fin 3) : N (c*a) (c*b) j = four c * N a b j := by
  match j with
  | 0 | 1 | 2 => apply co_ext <;> simp only [N, four, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real, Co.i] <;> grind
theorem rc_scale (p u v : Co α) : Co.reConj (p*u) (p*v) = Co.reConj p p * Co.reConj u v := by
  simp only [Co.reConj, mul_re, mul_im]; grind
theorem rc_pos (c : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) : Co.reConj c c ≠ 0 := by
  have q : ∀ x : α, 0 ≤ x * x := fun x => by have := OrderedRing.sq_nonneg (a := x); grind
  have p : ∀ x : α, x ≠ 0 → 0 < x * x := fun x hx => by
    have : x * x ≠ 0 := by intro e; have := Field.of_mul_eq_zero e; grind
    have := q x; grind
  simp only [Co.reConj]
  have := q c.re; have := q c.im
  rcases h with h | h <;> have := p _ h <;> grind
theorem four_ne (c : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) : Co.reConj (four c) (four c) ≠ 0 := by
  have n := rc_pos c h
  have : Co.reConj (four c) (four c) = Co.reConj c c ^ 4 := by simp only [four, Co.reConj, mul_re, mul_im]; grind
  rw [this]; generalize Co.reConj c c = x at n; intro e
  have e' : (x*x)*(x*x) = 0 := by grind
  rcases Field.of_mul_eq_zero e' with e | e <;> rcases Field.of_mul_eq_zero e with e | e <;> exact n e
theorem cancel {l x y : α} (h : l ≠ 0) : l * x / (l * y) = x / y := by
  by_cases hy : y = 0
  · rw [hy]; simp only [Field.div_eq_mul_inv, Semiring.mul_zero, Field.inv_zero]
  · grind
theorem Psi_scale (r3 : α) (c a b : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) (j : Fin 3) : Psi r3 (c*a) (c*b) j = Psi r3 a b j := by
  have l := four_ne c h
  have eC : C r3 (c*a) (c*b) = Co.reConj (four c) (four c) * C r3 a b := by
    unfold C; simp only [N_scale, D_scale, Dst_scale, rc_scale]; grind
  have eA : A r3 (c*a) (c*b) j = Co.reConj (four c) (four c) * A r3 a b j := by
    match j with
    | 0 | 1 | 2 => simp only [A, N_scale, D_scale, rc_scale]; try grind
  unfold Psi; rw [eC, eA, cancel l]
theorem sph_scale (c a b : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) : sph (c*a) (c*b) = sph a b := by
  have l := rc_pos c h
  funext j
  match j with
  | 0 => simp only [sph, rc_scale]; rw [← cancel l (x := 2 * Co.reConj a b)]; congr 1 <;> grind
  | 1 => simp only [sph, rc_scale]; rw [← cancel l (x := 2 * (a.im * b.re - a.re * b.im))]; congr 1
         · simp only [mul_re, mul_im, Co.reConj]; grind
         · grind
  | 2 => simp only [sph, rc_scale]; rw [← cancel l (x := Co.reConj b b - Co.reConj a a)]; congr 1 <;> grind
end Cert
theorem flip_depends_on_z (r3 : α) (c a b : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) (s : α) : Flip r3 (c*a) (c*b) s = Flip r3 a b s := by
  funext j
  match j with
  | 0 | 1 | 2 => simp only [Flip, Spec.P]; rw [Cert.Psi_scale r3 c a b h, Cert.sph_scale c a b h]
