import Spec
import Real
/- The three final statements, copied word for word from Result.lean. Proofs are left out: the judge compares these statements with the ones proved there. -/
open Lean Lean.Grind Std Spec
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
open Classical in
/-- (u,v) for -1 ≤ s ≤ 1: from (0,-1) to (1,-1), then to (1,1), then to (0,1); s = 0 is (1,0) -/
noncomputable def corner (s : α) : α × α := if 2 * s < -1 then (2 + 2 * s, -1) else if 2 * s ≤ 1 then (1, 2 * s) else (2 - 2 * s, 1)
/-- the whole flip, -1 ≤ s ≤ 1 -/
noncomputable def flipAt (r3 s : α) : Surf α := Path r3 (corner s).1 (corner s).2
/-- CLAIM 1, without any assumption. `Real` is the field of real numbers (Real.lean), `energy` the integral of H² dA over the sphere, and `Regular p` says that p is
    a regular homotopy (a C¹-continuous path of smooth immersions of the sphere); all definitions are in Spec.lean and above.
    The flip is an eversion. Its energy is 16π at s = 0, where four sheets meet, and falls strictly from there to each end, where it is 4π, the energy of a round sphere. -/
theorem flip_falls : let F : Real → Surf Real := flipAt (sqrt 3)
    Regular F ∧ OppositeEnds F ∧ FourSheets (F 0) ∧ energy (F 0) = 16 * pi ∧ energy (F 1) = 4 * pi ∧ (∀ s, 0 ≤ s → s ≤ 1 → energy (F (-s)) = energy (F s)) ∧
    ∀ s t, 0 ≤ s → s < t → t ≤ 1 → energy (F t) < energy (F s) := sorry
/-- So it costs at most 16π, and 16π only at s = 0. -/
theorem flip_costs_16pi : let F : Real → Surf Real := flipAt (sqrt 3)
    Regular F ∧ OppositeEnds F ∧ (∀ s, -1 ≤ s → s ≤ 1 → energy (F s) ≤ 16 * pi ∧ (energy (F s) = 16 * pi ↔ s = 0)) ∧ FourSheets (F 0) := sorry
/-- CLAIM 2, also without any assumption. An eversion here is a regular homotopy from the round sphere to the same sphere with
    every point at the opposite place (`OppositeEnds`). It has a time at which four sheets meet, and at that time it costs at least 16π. So 16π is the lowest possible peak.
    The four sheets: Four.lean, after Hughes 1985 but with a different argument. That four sheets through a point cost 16π (Li and Yau 1982): LiYau.lean. -/
theorem price_is_16pi (p : Real → Surf Real) (rp : Regular p) (ep : OppositeEnds p) : ∃ s, -1 ≤ s ∧ s ≤ 1 ∧ FourSheets (p s) ∧ 16 * pi ≤ energy (p s) := sorry
