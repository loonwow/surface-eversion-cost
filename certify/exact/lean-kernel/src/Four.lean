import Halve
import Slide
import Ends
/- The end: every eversion of the sphere has a time at which four sheets meet, because the count T3 would be both even (Halve.lean) and odd (Slide.lean, Ends.lean). The argument on paper is FOUR-SHEETS.md. (AI-written, not read by a person.) -/
open Lean Lean.Grind Std Spec Energy
open Cert hiding dot lin
universe w
namespace Sheets
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- every eversion has a time with four sheets meeting -/
theorem four_sheets (H : Complete α) {p : α → Surf α} (rp : Regular p) (ep : OppositeEnds p) : ∃ s, -1 ≤ s ∧ s ≤ 1 ∧ FourSheets (p s) := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨D⟩ := data H rp ep fun s a b f => no ⟨s, a, b, f⟩
  obtain ⟨G⟩ := grid H D
  have := G.t3_even; have := G.t3_mm G.dl_odd G.nx_ok; have := G.mm_odd
  omega
end Sheets
