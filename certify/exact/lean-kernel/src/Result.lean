/- THE FINAL THEOREM. Every bit of arithmetic is checked by Lean's kernel (no compiled code). -/
import Join
import Flux
import Part1
import Part2
import Part3
import Part4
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
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- a map of the sphere to space, written in homogeneous coordinates z = a/b -/
abbrev Surf (α : Type w) := Co α → Co α → Vec α
open Classical in
/-- (u,v) for -1 ≤ s ≤ 1: from (0,-1) to (1,-1), then to (1,1), then to (0,1); s = 0 is (1,0) -/
noncomputable def corner (s : α) : α × α := if 2 * s < -1 then (2 + 2 * s, -1) else if 2 * s ≤ 1 then (1, 2 * s) else (2 - 2 * s, 1)
/-- the whole flip, -1 ≤ s ≤ 1 -/
noncomputable def flipAt (r3 s : α) : Surf α := Path r3 (corner s).1 (corner s).2
/-- the corner path at -s, at 0 and at 1 -/
theorem corner_neg {s : α} (h : 0 ≤ s) : corner (-s) = ((corner s).1, -(corner s).2) := by
  have := OrderedRing.zero_lt_one (R := α); unfold corner; grind
theorem corner_0 : corner (0 : α) = (1, 0) := by
  have := OrderedRing.zero_lt_one (R := α); unfold corner; grind
theorem corner_1 : corner (1 : α) = (0, 1) := by
  have := OrderedRing.zero_lt_one (R := α); unfold corner; grind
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
/-- the flip ends in the round sphere and in the same sphere with opposite places -/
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
/-- At s = 0 four sheets of the flip pass through the origin: z = ±t and z = ±iu, where t and u are the square roots of 2 - √3 and 2 + √3. -/
theorem flip_four_sheets (r3 t u : α) (h3 : r3 ^ 2 = 3) (ht : t ^ 2 = 2 - r3) (hu : u ^ 2 = 2 + r3) : FourSheets (flipAt r3 0) := by
  have pr : t ^ 2 * u ^ 2 = 1 := by grind
  have t0 : t ≠ 0 := by intro e; rw [e] at pr; grind
  have u0 : u ≠ 0 := by intro e; rw [e] at pr; grind
  have O : ∀ p q : α, p ^ 2 = 2 - r3 ∧ q = 0 ∨ p = 0 ∧ q ^ 2 = 2 + r3 → flipAt r3 0 ⟨p, q⟩ (Co.real 1) = fun _ => 0 := fun p q h => psi_origin r3 _ _ (by
    apply Cert.ce <;> simp only [D, Cert.mre, Cert.mim, Cert.are, Cert.aim, Cert.sre, Cert.sim, Co.real] <;> grind)
  have a := O t 0 (by grind)
  refine ⟨(⟨t, 0⟩, Co.real 1), (⟨-t, 0⟩, Co.real 1), (⟨0, u⟩, Co.real 1), (⟨0, -u⟩, Co.real 1), ?_, ?_, ?_, ?_, ?_, ?_,
    a.trans (O _ _ (by grind)).symm, a.trans (O _ _ (by grind)).symm, a.trans (O _ _ (by grind)).symm⟩
  all_goals
    intro e
    have e1 := congrArg Co.re e
    have e2 := congrArg Co.im e
    simp only [Cert.mre, Cert.mim, Co.real] at e1 e2
    grind
/-- THE CLAIM. α is the field of real numbers: `H` says that bounded sets have least upper bounds. E f is the energy of the surface f, and `Regular p` says
    that p is a regular homotopy (a C¹-continuous path of smooth immersions of the sphere). Neither is defined here; what is used about them is in the hypotheses.
    `Cert.parts r3 j` are the partial derivatives of the two halves of the path, (1, s) and (s, 1); that they are the derivatives is part of their type.
    About the energy: `energy` (while the surface has no crease, its energy is the integral of H² dA over the sphere), `plane` (at s = 0 the sphere
    without one point serves as well), `turn`, `relabel` (it ignores a quarter turn of space and the relabelling z ↦ i/conj z of the sphere).
    From topology and geometry: `reg` (Lean's immersion statement gives a regular homotopy), `hughes` (every eversion has four sheets meeting at some time;
    paper, Section 5), `liYau` (that costs 16π; Li and Yau 1982).
    Conclusions: the flip is an eversion; it costs at most 16π, and 16π only at s = 0, where four sheets meet; no eversion has a lower peak. -/
theorem price_is_16pi (H : Complete α) (r3 : α) (hr3 : r3 = sqrt 3) (E : Surf α → α)
    (energy : ∀ s, (Immersed (Cert.parts r3 0) s → E (Path r3 1 s) = total fun k x y => h (Cert.parts r3 0 k s) x y pow52) ∧
      (Immersed (Cert.parts r3 1) s → E (Path r3 s 1) = total fun k x y => h (Cert.parts r3 1 k s) x y pow52))
    (plane : (∀ x y, C r3 ⟨x, y⟩ ⟨1, 0⟩ ≠ 0 ∧ 0 < g (Cert.parts r3 0 0 0) x y) →
      ∀ I, PlaneInt (fun x y => h (Cert.parts r3 0 0 0) x y pow52) I → E (Path r3 1 0) = I)
    (turn : ∀ f, E (fun a b => Geo.quart (f a b)) = E f)
    (relabel : ∀ f, E (fun a b => f (Geo.imul (Geo.conj b)) (Geo.conj a)) = E f)
    (Regular : (α → Surf α) → Prop)
    (reg : (∀ s, 0 ≤ s → s ≤ 1 → Immersed (Cert.parts r3 0) s ∧ Immersed (Cert.parts r3 1) s) → Regular (flipAt r3))
    (hughes : ∀ p, Regular p → OppositeEnds p → ∃ s, -1 ≤ s ∧ s ≤ 1 ∧ FourSheets (p s))
    (liYau : ∀ p s, Regular p → -1 ≤ s → s ≤ 1 → FourSheets (p s) → 16 * pi ≤ E (p s)) :
    (Regular (flipAt r3) ∧ OppositeEnds (flipAt r3)) ∧
    (∀ s, -1 ≤ s → s ≤ 1 → E (flipAt r3 s) ≤ 16 * pi ∧ (E (flipAt r3 s) = 16 * pi ↔ s = 0)) ∧
    FourSheets (flipAt r3 0) ∧
    (∀ p, Regular p → OppositeEnds p → ∀ b, (∀ s, -1 ≤ s → s ≤ 1 → E (p s) ≤ b) → 16 * pi ≤ b) := by
  have o := OrderedRing.zero_lt_one (R := α)
  obtain ⟨r0, r1⟩ : 0 < r3 ∧ r3 ^ 2 = 3 := hr3 ▸ Cert.sqrt_ok H (by grind)
  have r2 : 0 < 2 - r3 := Classical.byContradiction fun c => by
    have := Cert.mul_nn (show 0 ≤ r3 - 2 by grind) (show 0 ≤ r3 + 2 by grind); grind
  have rt := Cert.pow52_ok H
  have h0 : E (Path r3 1 0) = 16 * pi := Half.halfway_16pi H r3 r1 pow52 rt _ plane
  have mirror : ∀ u v, E (Path r3 u (-v)) = E (Path r3 u v) := fun u v => by
    rw [← relabel (Path r3 u (-v)), ← turn (Path r3 u v)]
    congr 1; funext a b c; exact path_mirror r3 u v a b c
  obtain ⟨imm, low, last⟩ := Cert.path_core Cert.chainA Cert.chainB Cert.chainC (by decide) (by decide) (by decide)
    H r3 pi ⟨Cert.lle r0, r1⟩ (Cert.pi_low H) pow52 rt (fun s => E (Path r3 1 s)) (fun s => E (Path r3 s 1))
    (fun s => mirror 1 s) (fun s => (energy s).1) (fun s => (energy s).2)
  have hpi := Cert.pi_low H
  generalize (pi : α) = pi at *
  have key : ∀ s, 0 ≤ s → s ≤ 1 → E (flipAt r3 s) ≤ 16 * pi ∧ (E (flipAt r3 s) = 16 * pi ↔ s = 0) := fun s s0 s1 => by
    by_cases z : s = 0
    · subst z; unfold flipAt; rw [corner_0]; exact ⟨by grind, by grind⟩
    · unfold flipAt corner; rw [ite_eq_right (by grind)]
      by_cases c : 2 * s ≤ 1
      · rw [ite_eq_left c]; have := low (2 * s) (by grind) c; constructor <;> grind
      · rw [ite_eq_right c]; have := last (2 - 2 * s) (by grind) (by grind); constructor <;> grind
  refine ⟨⟨reg imm, flip_opposite_ends r3⟩, fun s a b => ?_,
    flip_four_sheets r3 (sqrt (2 - r3)) (sqrt (2 + r3)) r1 (Cert.sqrt_ok H r2).2 (Cert.sqrt_ok H (by grind)).2, fun p rp ep b hb => ?_⟩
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
#print axioms price_is_16pi
