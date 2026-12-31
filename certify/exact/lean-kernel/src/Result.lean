/- THE FINAL THEOREMS. Every bit of arithmetic is checked by Lean's kernel (no compiled code). -/
import Join
import Part1
import Part2
import Part3
import Part4
section
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
namespace Cert
def neg (a : Co α) : Co α := ⟨-a.re, -a.im⟩
/-- the diagonal of the half turn about the third axis -/
def turn : Fin 3 → α
  | 0 => -1 | 1 => -1 | 2 => 1
theorem mul_re (a b : Co α) : (a*b).re = a.re*b.re - a.im*b.im := rfl
theorem mul_im (a b : Co α) : (a*b).im = a.re*b.im + a.im*b.re := rfl
theorem add_re (a b : Co α) : (a+b).re = a.re+b.re := rfl
theorem add_im (a b : Co α) : (a+b).im = a.im+b.im := rfl
theorem sub_re (a b : Co α) : (a-b).re = a.re-b.re := rfl
theorem sub_im (a b : Co α) : (a-b).im = a.im-b.im := rfl
theorem co_ext {a b : Co α} (h : a.re = b.re) (k : a.im = b.im) : a = b := by cases a; cases b; simp only at h k; rw [h, k]
/-! ## the ends and the middle, and the symmetry that gives the other half -/
def conj (a : Co α) : Co α := ⟨a.re, -a.im⟩
def imul (a : Co α) : Co α := ⟨-a.im, a.re⟩
/-- the quarter turn R(x1,x2,x3) = (-x2, x1, x3) -/
def quart (p : Vec α) : Vec α
  | 0 => - p 1
  | 1 => p 0
  | 2 => p 2
/-- σ(z) = i/z̄ : (a,b) ↦ (i b̄, ā); on the sphere (X,Y,Z) ↦ (-Y, X, -Z) -/
theorem sph_sig (a b : Co α) : sph (imul (conj b)) (conj a) 0 = - sph a b 1 ∧ sph (imul (conj b)) (conj a) 1 = sph a b 0 ∧ sph (imul (conj b)) (conj a) 2 = - sph a b 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [sph, imul, conj, Co.reConj, Field.div_eq_mul_inv]
    rw [show - -b.im * - -b.im + b.re * b.re + (a.re * a.re + -a.im * -a.im) = a.re * a.re + a.im * a.im + (b.re * b.re + b.im * b.im) by grind]; grind
theorem D_sig (r3 : α) (a b : Co α) : D r3 (imul (conj b)) (conj a) = neg (conj (D r3 a b)) := by
  apply co_ext <;> simp only [D, neg, imul, conj, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real] <;> grind
theorem Dst_sig (r3 : α) (a b : Co α) : Dst r3 (imul (conj b)) (conj a) = neg (conj (Dst r3 a b)) := by
  apply co_ext <;> simp only [Dst, neg, imul, conj, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real] <;> grind
theorem N_sig (a b : Co α) : N (imul (conj b)) (conj a) 0 = conj (N a b 1) ∧ N (imul (conj b)) (conj a) 1 = neg (conj (N a b 0)) ∧
    N (imul (conj b)) (conj a) 2 = neg (conj (N a b 2)) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply co_ext <;> simp only [N, neg, imul, conj, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real, Co.i] <;> grind
theorem C_sig (r3 : α) (a b : Co α) : C r3 (imul (conj b)) (conj a) = C r3 a b := by
  obtain ⟨n0, n1, n2⟩ := N_sig a b
  unfold C; rw [n0, n1, n2, D_sig, Dst_sig]; simp only [neg, conj, Co.reConj]; grind
theorem Psi_sig (r3 : α) (a b : Co α) (c : Fin 3) : Psi r3 (imul (conj b)) (conj a) c = quart (Psi r3 a b) c := by
  obtain ⟨n0, n1, n2⟩ := N_sig a b
  match c with
  | 0 => simp only [quart]; unfold Psi; rw [C_sig]; simp only [Field.div_eq_mul_inv, A]; rw [n0, D_sig]; simp only [neg, conj, Co.reConj]; grind
  | 1 => simp only [quart]; unfold Psi; rw [C_sig]; simp only [Field.div_eq_mul_inv, A]; rw [n1, D_sig]; simp only [neg, conj, Co.reConj]; grind
  | 2 => simp only [quart]; unfold Psi; rw [C_sig]; simp only [Field.div_eq_mul_inv, A]; rw [n2, D_sig]; simp only [neg, conj, Co.reConj]; grind
theorem corr_sig {p p' : Vec α} (h0 : p' 0 = - p 1) (h1 : p' 1 = p 0) (h2 : p' 2 = - p 2) (c : Fin 3) :
    U1 p' c = - quart (U1 p) c ∧ U2 p' c = quart (U2 p) c ∧ U3 p' c = - quart (U3 p) c := by
  match c with
  | 0 | 1 | 2 => refine ⟨?_, ?_, ?_⟩ <;> simp only [quart, U1, U2, U3, h0, h1, h2] <;> grind
end Cert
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
end
section
set_option maxRecDepth 100000
join_patches
namespace Cert
/-- second derivative of the energy < 0 at (1,s), 0 ≤ s ≤ 126000/2^20 -/
theorem chainA : Chain 2 Out.neg 0 126000 := chain_ok piece_0 piece_1 piece_2 piece_3 (by decide +kernel)
/-- energy ≤ 15.999 π at (1,s), 124000/2^20 ≤ s ≤ 1 -/
theorem chainB : Chain 0 Out.low 124000 1048576 := chain_ok piece_0 piece_1 piece_2 piece_3 (by decide +kernel)
/-- energy ≤ 15.999 π at (s,1), 0 ≤ s ≤ 1 -/
theorem chainC : Chain 1 Out.low 0 1048576 := chain_ok piece_0 piece_1 piece_2 piece_3 (by decide +kernel)
end Cert
end
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-- From the halfway surface (1,0) to (1,1), and from there to the round sphere (0,1): all surfaces are immersions, and the energy is below that of
    the halfway surface or at most 15.999 π. W s and V s are the energies of the surfaces at (1,s) and (s,1). -/
theorem path_energy
    (r3 pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : PartialsOf r3 (O r3 0)) (e : PartialsOf r3 (O r3 1)) (W V W1 W2 : α → α)
    (mvt : NegDeriv α)
    (energy : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s ∧ Immersed e s) → Energy d rt J K W ∧ Energy e rt J K V ∧ Nonempty (Analysis d rt J K W W1 W2)) :
    (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s ∧ Immersed e s) ∧
    (∀ s, 0 < s → s ≤ 1 → W s < W 0 ∨ W s ≤ 15999 / 1000 * pi) ∧
    (∀ s, 0 ≤ s → s ≤ 1 → V s ≤ 15999 / 1000 * pi) :=
  Cert.path_core Cert.chainA Cert.chainB Cert.chainC (by decide) (by decide) (by decide) r3 pi hr3 hpi rt hrt K J hJ d e W V W1 W2 mvt energy

/-- (1,0) is the halfway surface, (0,1) the round sphere (Y, X, -Z), and (0,-1) the same sphere with every point sent to its opposite -/
theorem path_ends (r3 : α) (a b : Co α) (c : Fin 3) :
    Path r3 1 0 a b c = Psi r3 a b c ∧ Path r3 0 1 a b c = U3 (sph a b) c ∧ Path r3 0 (-1) a b c = - U3 (sph a b) c := by
  unfold Path; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- negative times: the surface at (u,-v) at the point i/conj(z) is the surface at (u,v) at z, turned by 90 degrees about the axis:
    quart (x,y,z) = (-y,x,z); conj and imul are conjugation and multiplication by i -/
theorem path_mirror (r3 u v : α) (a b : Co α) (c : Fin 3) :
    Path r3 u (-v) (Cert.imul (Cert.conj b)) (Cert.conj a) c = Cert.quart (Path r3 u v a b) c := by
  obtain ⟨s0, s1, s2⟩ := Cert.sph_sig a b
  obtain ⟨k1, k2, k3⟩ := Cert.corr_sig s0 s1 s2 c
  unfold Path; rw [Cert.Psi_sig, k1, k2, k3]
  match c with
  | 0 | 1 | 2 => simp only [Cert.quart]; grind

/-- a map of the sphere to space, written in homogeneous coordinates z = a/b -/
abbrev Surf (α : Type w) := Co α → Co α → Vec α
open Classical in
/-- (u,v) for -1 ≤ s ≤ 1: from (0,-1) to (1,-1), then to (1,1), then to (0,1); s = 0 is (1,0) -/
noncomputable def corner (s : α) : α × α := if 2 * s < -1 then (2 + 2 * s, -1) else if 2 * s ≤ 1 then (1, 2 * s) else (2 - 2 * s, 1)
/-- the whole flip, -1 ≤ s ≤ 1 -/
noncomputable def flipAt (r3 s : α) : Surf α := Path r3 (corner s).1 (corner s).2
theorem corner_neg {s : α} (h : 0 ≤ s) : corner (-s) = ((corner s).1, -(corner s).2) := by
  have := OrderedRing.zero_lt_one (R := α)
  unfold corner
  by_cases c : 2 * s ≤ 1
  · rw [ite_eq_right (by grind), ite_eq_left (by grind), ite_eq_right (by grind), ite_eq_left c]; simp only [Prod.mk.injEq]; exact ⟨trivial, by grind⟩
  · rw [ite_eq_left (by grind), ite_eq_right (by grind), ite_eq_right c]; simp only [Prod.mk.injEq]; exact ⟨by grind, trivial⟩
theorem corner_0 : corner (0 : α) = (1, 0) := by
  have := OrderedRing.zero_lt_one (R := α)
  unfold corner; rw [ite_eq_right (by grind), ite_eq_left (by grind)]; simp only [Prod.mk.injEq]; exact ⟨trivial, by grind⟩
theorem corner_1 : corner (1 : α) = (0, 1) := by
  have := OrderedRing.zero_lt_one (R := α)
  unfold corner; rw [ite_eq_right (by grind), ite_eq_right (by grind)]; simp only [Prod.mk.injEq]; exact ⟨by grind, trivial⟩
/-- a/b and c/d are different points of the sphere (this also excludes the meaningless pair a = b = 0) -/
def Differ (z w : Co α × Co α) : Prop := z.1 * w.2 ≠ w.1 * z.2
/-- four different points of the sphere are sent to the same point of space -/
def FourSheets (f : Surf α) : Prop :=
  ∃ z1 z2 z3 z4 : Co α × Co α, Differ z1 z2 ∧ Differ z1 z3 ∧ Differ z1 z4 ∧ Differ z2 z3 ∧ Differ z2 z4 ∧ Differ z3 z4 ∧
    f z1.1 z1.2 = f z2.1 z2.2 ∧ f z1.1 z1.2 = f z3.1 z3.2 ∧ f z1.1 z1.2 = f z4.1 z4.2
/-- the linear map with columns e0, e1, e2 -/
def lin (e0 e1 e2 : Vec α) (p : Vec α) : Vec α := fun c => p 0 * e0 c + p 1 * e1 c + p 2 * e2 c
/-- at time 1 the path is a round sphere (the standard one, enlarged by r and rotated or reflected), at time -1 the same with every point at the opposite place -/
def OppositeEnds (p : α → Surf α) : Prop :=
  ∃ (r : α) (e0 e1 e2 : Vec α), 0 < r ∧ dot e0 e0 = r^2 ∧ dot e1 e1 = r^2 ∧ dot e2 e2 = r^2 ∧ dot e0 e1 = 0 ∧ dot e0 e2 = 0 ∧ dot e1 e2 = 0 ∧
    (∀ a b, p 1 a b = lin e0 e1 e2 (sph a b)) ∧ (∀ a b c, p (-1) a b c = - lin e0 e1 e2 (sph a b) c)

theorem flip_opposite_ends (r3 : α) : OppositeEnds (flipAt r3) := by
  have o := OrderedRing.zero_lt_one (R := α)
  refine ⟨1, (fun | 0 => 0 | 1 => 1 | 2 => 0), (fun | 0 => 1 | 1 => 0 | 2 => 0), (fun | 0 => 0 | 1 => 0 | 2 => -1), o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp only [dot]; grind)
  · intro a b; funext c; unfold flipAt; rw [corner_1]; refine (path_ends r3 a b c).2.1.trans ?_
    match c with | 0 | 1 | 2 => simp only [lin, U3]; grind
  · intro a b c; unfold flipAt; rw [corner_neg (by grind), corner_1]; refine (path_ends r3 a b c).2.2.trans ?_
    match c with | 0 | 1 | 2 => simp only [lin, U3]; grind

/-- where D = 0 the halfway surface passes through the origin -/
theorem psi_origin (r3 : α) (a b : Co α) (h : D r3 a b = ⟨0, 0⟩) : flipAt r3 0 a b = fun _ => 0 := by
  funext c
  unfold flipAt; rw [corner_0]; refine (path_ends r3 a b c).1.trans ?_
  match c with | 0 | 1 | 2 => simp only [Psi, A, h, Co.reConj, Field.div_eq_mul_inv]; grind

/-- At s = 0 four sheets of the flip pass through the origin. t and u are the square roots of 2 - √3 and 2 + √3. -/
theorem flip_four_sheets (r3 t u : α) (h3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (ht : t ^ 2 = 2 - r3) (hu : u ^ 2 = 2 + r3) :
    FourSheets (flipAt r3 0) := by
  have pr : t ^ 2 * u ^ 2 = 1 := by have := h3.2; grind
  have t0 : t ≠ 0 := by intro e; rw [e] at pr; grind
  have u0 : u ≠ 0 := by intro e; rw [e] at pr; grind
  have a := psi_origin r3 _ _ (zero_real r3 t h3 ht).1
  have b := psi_origin r3 _ _ (zero_real r3 (-t) h3 (by grind)).1
  have c := psi_origin r3 _ _ (zero_imag r3 u h3 hu).1
  have d := psi_origin r3 _ _ (zero_imag r3 (-u) h3 (by grind)).1
  refine ⟨(⟨t, 0⟩, Co.real 1), (⟨-t, 0⟩, Co.real 1), (⟨0, u⟩, Co.real 1), (⟨0, -u⟩, Co.real 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_7 => exact a.trans b.symm
  case refine_8 => exact a.trans c.symm
  case refine_9 => exact a.trans d.symm
  all_goals
    intro e
    have e1 := congrArg Co.re e
    have e2 := congrArg Co.im e
    simp only [Cert.mul_re, Cert.mul_im, Co.real] at e1 e2
    grind

/-- THE CLAIM. E f is the energy of the surface f; `Regular p`: p is a regular homotopy (a C¹-continuous path of smooth immersions of the sphere).
    Hypotheses about the energy: `turn`, `relabel` (it ignores a quarter turn of space and the relabelling z ↦ i/conj z of the sphere),
    `half` (the halfway surface costs 16π; paper, Section 3), `energy` (calculus, as in `path_energy`).
    Hypotheses from topology and geometry: `reg` (Lean's immersion statement gives a regular homotopy), `hughes` (every eversion has four sheets
    meeting at some time; paper, Section 5), `liYau` (that costs 16π; Li and Yau 1982).
    Conclusions: the flip is an eversion; it costs at most 16π, and 16π only at s = 0, where four sheets meet; no eversion has a lower peak. -/
theorem price_is_16pi
    (r3 t u pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (ht : t ^ 2 = 2 - r3) (hu : u ^ 2 = 2 + r3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : PartialsOf r3 (O r3 0)) (e : PartialsOf r3 (O r3 1)) (E : Surf α → α) (W1 W2 : α → α)
    (mvt : NegDeriv α)
    (energy : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s ∧ Immersed e s) →
      Energy d rt J K (fun s => E (Path r3 1 s)) ∧ Energy e rt J K (fun s => E (Path r3 s 1)) ∧ Nonempty (Analysis d rt J K (fun s => E (Path r3 1 s)) W1 W2))
    (turn : ∀ f, E (fun a b => Cert.quart (f a b)) = E f)
    (relabel : ∀ f, E (fun a b => f (Cert.imul (Cert.conj b)) (Cert.conj a)) = E f)
    (half : E (fun a b => Psi r3 a b) = 16 * pi)
    (Regular : (α → Surf α) → Prop)
    (reg : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s ∧ Immersed e s) → Regular (flipAt r3))
    (hughes : ∀ p, Regular p → OppositeEnds p → ∃ s, -1 ≤ s ∧ s ≤ 1 ∧ FourSheets (p s))
    (liYau : ∀ p s, Regular p → -1 ≤ s → s ≤ 1 → FourSheets (p s) → 16 * pi ≤ E (p s)) :
    (Regular (flipAt r3) ∧ OppositeEnds (flipAt r3)) ∧
    (∀ s, -1 ≤ s → s ≤ 1 → E (flipAt r3 s) ≤ 16 * pi ∧ (E (flipAt r3 s) = 16 * pi ↔ s = 0)) ∧
    FourSheets (flipAt r3 0) ∧
    (∀ p, Regular p → OppositeEnds p → ∀ b, (∀ s, -1 ≤ s → s ≤ 1 → E (p s) ≤ b) → 16 * pi ≤ b) := by
  have o := OrderedRing.zero_lt_one (R := α)
  have mirror : ∀ u v, E (Path r3 u (-v)) = E (Path r3 u v) := fun u v => by
    rw [← relabel (Path r3 u (-v)), ← turn (Path r3 u v)]
    congr 1; funext a b c; exact path_mirror r3 u v a b c
  have h0 : E (Path r3 1 0) = 16 * pi := by
    rw [← half]; congr 1; funext a b c; exact (path_ends r3 a b c).1
  obtain ⟨imm, low, last⟩ := path_energy r3 pi hr3 hpi rt hrt K J hJ d e _ _ W1 W2 mvt energy
  have key : ∀ s, 0 ≤ s → s ≤ 1 → E (flipAt r3 s) ≤ 16 * pi ∧ (E (flipAt r3 s) = 16 * pi ↔ s = 0) := fun s s0 s1 => by
    by_cases z : s = 0
    · subst z; unfold flipAt; rw [corner_0]; exact ⟨by grind, by grind⟩
    · unfold flipAt corner; rw [ite_eq_right (by grind)]
      by_cases c : 2 * s ≤ 1
      · rw [ite_eq_left c]; have := low (2 * s) (by grind) c; constructor <;> grind
      · rw [ite_eq_right c]; have := last (2 - 2 * s) (by grind) (by grind); constructor <;> grind
  refine ⟨⟨reg imm, flip_opposite_ends r3⟩, fun s a b => ?_, flip_four_sheets r3 t u hr3 ht hu, fun p rp ep b hb => ?_⟩
  · by_cases c : 0 ≤ s
    · exact key s c b
    · obtain ⟨k1, k2⟩ := key (-s) (by grind) (by grind)
      have q : E (flipAt r3 s) = E (flipAt r3 (-s)) := by
        have := corner_neg (s := -s) (by grind)
        rw [show - -s = s by grind] at this
        unfold flipAt; rw [this]; exact mirror _ _
      rw [q]; exact ⟨k1, k2.trans ⟨by grind, by grind⟩⟩
  · obtain ⟨s, a, c, q⟩ := hughes p rp ep
    exact Std.le_trans (liYau p s rp a c q) (hb s a c)
#print axioms path_energy
#print axioms price_is_16pi
