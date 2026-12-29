import Statement
open Lean Lean.Grind Std Spec
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- the one computation done by compiled code -/
theorem computed : Cert.checkAll 30 = true := by native_decide
/-- the theorem with the computation plugged in; the hypotheses are those of `willmore_path` -/
theorem result (r3 pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : Partials r3) (W W1 W2 : α → α)
    (mvt : NegDeriv α)
    (paper : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s) → Analysis d rt J K W W1 W2) :
    (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s) ∧ (∀ s, 0 < s → s ≤ 1 → W1 s < 0) ∧
    (∀ a b, 0 ≤ a → a < b → b ≤ 1 → W b < W a) ∧ W 1 ≤ 771 / 100 * pi :=
  willmore_path computed r3 pi hr3 hpi rt hrt K J hJ d W W1 W2 mvt paper
#print axioms willmore_path
#print axioms computed
#print axioms result
