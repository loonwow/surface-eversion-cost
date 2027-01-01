/- THE FINAL THEOREM. Every bit of arithmetic is checked by Lean's kernel (no compiled code). -/
import Join
import Round
import Smooth
import LiYau
import Four
import Real
import Part1
import Part2
import Part3
import Part4
section
set_option maxRecDepth 100000
join_patches
namespace Cert
/-- second derivative of the energy < 0 at (1,s), 0 ≤ s ≤ 1/16 -/
theorem chainA : Chain 2 Out.neg 0 65536 := chain_ok piece_0 piece_1 piece_2 piece_3 (by decide +kernel)
/-- slope of the energy < 0 at (1,s), 1/16 ≤ s ≤ 1 -/
theorem chainB : Chain 0 Out.neg 65536 1048576 := chain_ok piece_0 piece_1 piece_2 piece_3 (by decide +kernel)
/-- second derivative > 0 at (s,1), 0 ≤ s ≤ 1/32 -/
theorem chainC : Chain 3 Out.pos 0 32768 := chain_ok piece_0 piece_1 piece_2 piece_3 (by decide +kernel)
/-- slope > 0 at (s,1), 1/32 ≤ s ≤ 1 -/
theorem chainD : Chain 1 Out.pos 32768 1048576 := chain_ok piece_0 piece_1 piece_2 piece_3 (by decide +kernel)
end Cert
end
open Lean Lean.Grind Std Spec
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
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
/-- the flip ends in the round sphere and in the same sphere with opposite places -/
theorem flip_opposite_ends (r3 : α) : OppositeEnds (flipAt r3) := by
  have o := OrderedRing.zero_lt_one (R := α)
  refine ⟨1, (fun | 0 => 0 | 1 => 1 | 2 => 0), (fun | 0 => 1 | 1 => 0 | 2 => 0), (fun | 0 => 0 | 1 => 0 | 2 => -1), o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp only [dot]; grind)
  · intro a b; funext c; unfold flipAt; rw [corner_1]; refine (path_ends r3 a b c).2.1.trans ?_
    match c with | 0 | 1 | 2 => simp only [frame, U3]; grind
  · intro a b c; unfold flipAt; rw [corner_neg (by grind), corner_1]; refine (path_ends r3 a b c).2.2.trans ?_
    match c with | 0 | 1 | 2 => simp only [frame, U3]; grind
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
/-- the corner path is Lipschitz with constant 2 -/
theorem corner_near (s0 : α) : (Cert.Near s0 fun p : Cert.X3 α => (corner p.1).1) ∧ Cert.Near s0 fun p : Cert.X3 α => (corner p.1).2 := by
  have o := OrderedRing.zero_lt_one (R := α)
  obtain ⟨K, k, _⟩ := Cert.abs_ex s0; have k0 := k.nonneg
  have L : ∀ x y r : α, Cert.Bd (y - x) r → Cert.Bd ((corner y).1 - (corner x).1) (2 * r) ∧ Cert.Bd ((corner y).2 - (corner x).2) (2 * r) := fun x y r h => by
    unfold corner; unfold Cert.Bd at *; grind
  have B : ∀ x : α, Cert.Bd (x - s0) 1 → Cert.Bd (corner x).1 (4 + 2 * K) ∧ Cert.Bd (corner x).2 (4 + 2 * K) := fun x h => by
    unfold corner; unfold Cert.Bd at *; grind
  constructor <;> refine ⟨1, 4 + 2 * K, o, by grind, fun p q r t => ?_⟩
  · exact ⟨(B _ t.p1).1, (B _ t.q1).1, (L _ _ _ t.d1).1.mono (by have := t.d1.nonneg; have := Cert.mul_nn k0 this; grind)⟩
  · exact ⟨(B _ t.p1).2, (B _ t.q1).2, (L _ _ _ t.d1).2.mono (by have := t.d1.nonneg; have := Cert.mul_nn k0 this; grind)⟩
/-- the flip over any ordered field with least upper bounds, r = √3 -/
theorem flip_over (H : Complete α) {r3 : α} (hr3 : r3 = sqrt 3) : Regular (flipAt r3) ∧ OppositeEnds (flipAt r3) ∧ FourSheets (flipAt r3 0) ∧
    energy (flipAt r3 0) = 16 * pi ∧ energy (flipAt r3 1) = 4 * pi ∧ (∀ s, 0 ≤ s → s ≤ 1 → energy (flipAt r3 (-s)) = energy (flipAt r3 s)) ∧
    ∀ s t, 0 ≤ s → s < t → t ≤ 1 → energy (flipAt r3 t) < energy (flipAt r3 s) := by
  have o := OrderedRing.zero_lt_one (R := α)
  obtain ⟨r0, r1⟩ : 0 < r3 ∧ r3 ^ 2 = 3 := hr3 ▸ Cert.sqrt_ok H (by grind)
  have r2 : 0 < 2 - r3 := Classical.byContradiction fun c => by
    have := Cert.mul_nn (show 0 ≤ r3 - 2 by grind) (show 0 ≤ r3 + 2 by grind); grind
  have F := fun j s h => Energy.all_faces (j := j) (s := s) H r1 h
  obtain ⟨i0, d0⟩ := Cert.side_core (c := 1) (fun hs n k => by have := Cert.neg_ok hs n k; grind) (by decide) (by decide) (by decide) Cert.chainA Cert.chainB
    H ⟨Cert.lle r0, r1⟩ (Cert.pow52_ok H) (W := fun s => energy (Path r3 1 s)) (fun s h => (F 0 s h).2.2) (fun s h => (F 0 s h).2.1)
  obtain ⟨i1, d1⟩ := Cert.side_core (c := -1) (fun hs n k => by have := Cert.pos_of hs n k; grind) (by decide) (by decide) (by decide) Cert.chainC Cert.chainD
    H ⟨Cert.lle r0, r1⟩ (Cert.pow52_ok H) (W := fun s => energy (Path r3 s 1)) (fun s h => (Energy.energy_minus r3 s 1).trans (F 1 s h).2.2) (fun s h => (F 1 s h).2.1)
  have c0 : ∀ s : α, 0 ≤ s → 2 * s ≤ 1 → corner s = (1, 2 * s) := fun s a b => by unfold corner; rw [ite_eq_right (by grind), ite_eq_left b]
  have c1 : ∀ s : α, 1 ≤ 2 * s → corner s = (2 - 2 * s, 1) := fun s a => by unfold corner; rw [ite_eq_right (by grind)]; split <;> grind
  have h0 : energy (Path r3 1 0) = 16 * pi := Energy.energy_half H r1 (Energy.F_sq H 0 0 (Energy.all_pos H r1 (i0 0 (by grind) (by grind))) 0 r1)
  -- the times s ≥ 0, and -s
  have key : ∀ s, 0 ≤ s → s ≤ 1 → (Immersed (flipAt r3 s) ∧ Immersed (flipAt r3 (-s))) ∧ energy (flipAt r3 (-s)) = energy (flipAt r3 s) := fun s s0 s1 => by
    unfold flipAt; rw [corner_neg s0]
    by_cases c : 2 * s ≤ 1
    · obtain ⟨a, _, b⟩ := F 0 _ (i0 (2 * s) (by grind) c); rw [c0 s s0 c]; exact ⟨a, b⟩
    · obtain ⟨a, _, b⟩ := F 1 _ (i1 (2 - 2 * s) (by grind) (by grind)); rw [c1 s (by grind)]; exact ⟨a, b⟩
  have imm : ∀ s, -1 ≤ s → s ≤ 1 → Immersed (flipAt r3 s) := fun s a b => by
    by_cases c : 0 ≤ s
    · exact (key s c b).1.1
    · have := (key (-s) (by grind) (by grind)).1.2; rwa [show - -s = s by grind] at this
  refine ⟨Smooth.regular H r1 (fun s => (corner_near s).1) (fun s => (corner_near s).2) imm, flip_opposite_ends r3,
    flip_four_sheets r3 (sqrt (2 - r3)) (sqrt (2 + r3)) r1 (Cert.sqrt_ok H r2).2 (Cert.sqrt_ok H (by grind)).2, by unfold flipAt; rw [corner_0]; exact h0,
    by unfold flipAt; rw [corner_1]; exact Energy.energy_round H r1, fun s a b => (key s a b).2, fun s t s0 st t1 => ?_⟩
  have L : 2 * t ≤ 1 → energy (flipAt r3 t) < energy (flipAt r3 s) := fun h => by
    unfold flipAt; rw [c0 s s0 (by grind), c0 t (by grind) h]; have := d0 (2 * s) (2 * t) (by grind) (by grind) h; dsimp only at *; grind
  have R : ∀ s, 1 ≤ 2 * s → s < t → energy (flipAt r3 t) < energy (flipAt r3 s) := fun s h st => by
    unfold flipAt; rw [c1 s h, c1 t (by grind)]; have := d1 (2 - 2 * t) (2 - 2 * s) (by grind) (by grind) (by grind); dsimp only at *; grind
  by_cases a : 2 * t ≤ 1
  · exact L a
  by_cases b : 1 ≤ 2 * s
  · exact R s b st
  have m := R (1 / 2) (by grind) (by grind)
  have n : energy (flipAt r3 (1 / 2)) < energy (flipAt r3 s) := by
    unfold flipAt; rw [c0 s s0 (by grind), c0 (1 / 2) (by grind) (by grind)]; have := d0 (2 * s) (2 * (1 / 2)) (by grind) (by grind) (by grind); dsimp only at *; grind
  grind
/-- CLAIM 1, without any assumption. `Real` is the field of real numbers (Real.lean), `energy` the integral of H² dA over the sphere, and `Regular p` says that p is
    a regular homotopy (a C¹-continuous path of smooth immersions of the sphere); all definitions are in Spec.lean and above.
    The flip is an eversion. Its energy is 16π at s = 0, where four sheets meet, and falls strictly from there to each end, where it is 4π, the energy of a round sphere. -/
theorem flip_falls : let F : Real → Surf Real := flipAt (sqrt 3)
    Regular F ∧ OppositeEnds F ∧ FourSheets (F 0) ∧ energy (F 0) = 16 * pi ∧ energy (F 1) = 4 * pi ∧ (∀ s, 0 ≤ s → s ≤ 1 → energy (F (-s)) = energy (F s)) ∧
    ∀ s t, 0 ≤ s → s < t → t ≤ 1 → energy (F t) < energy (F s) := flip_over Real.complete rfl
/-- So it costs at most 16π, and 16π only at s = 0. -/
theorem flip_costs_16pi : let F : Real → Surf Real := flipAt (sqrt 3)
    Regular F ∧ OppositeEnds F ∧ (∀ s, -1 ≤ s → s ≤ 1 → energy (F s) ≤ 16 * pi ∧ (energy (F s) = 16 * pi ↔ s = 0)) ∧ FourSheets (F 0) := by
  obtain ⟨a, b, c, d, _, e, f⟩ := flip_falls
  have k : ∀ s : Real, 0 ≤ s → s ≤ 1 → energy (flipAt (sqrt 3) s) ≤ 16 * pi ∧ (energy (flipAt (sqrt 3) s) = 16 * pi ↔ s = 0) := fun s s0 s1 => by
    by_cases z : s = 0
    · subst z; exact ⟨Std.le_of_eq d, by simp [d]⟩
    · have := f 0 s (by grind) (by grind) s1; rw [d] at this; exact ⟨Cert.lle this, by grind⟩
  refine ⟨a, b, fun s s0 s1 => ?_, c⟩
  by_cases z : 0 ≤ s
  · exact k s z s1
  · have h := k (-s) (by grind) (by grind); rw [← e (-s) (by grind) (by grind), show - -s = s by grind] at h; exact ⟨h.1, h.2.trans ⟨by grind, by grind⟩⟩
/-- CLAIM 2, also without any assumption. An eversion here is a regular homotopy from the round sphere to the same sphere with
    every point at the opposite place (`OppositeEnds`). It has a time at which four sheets meet, and at that time it costs at least 16π. So 16π is the lowest possible peak.
    The four sheets: Four.lean, after Hughes 1985 but with a different argument. That four sheets through a point cost 16π (Li and Yau 1982): LiYau.lean. -/
theorem price_is_16pi (p : Real → Surf Real) (rp : Regular p) (ep : OppositeEnds p) : ∃ s, -1 ≤ s ∧ s ≤ 1 ∧ FourSheets (p s) ∧ 16 * pi ≤ energy (p s) := by
  obtain ⟨s, a, c, q⟩ := Sheets.four_sheets Real.complete rp ep
  exact ⟨s, a, c, q, Plane.four_sheets Real.complete p s rp a c q⟩
#print axioms flip_falls
#print axioms flip_costs_16pi
#print axioms price_is_16pi
