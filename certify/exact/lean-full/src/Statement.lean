/- THE THEOREM ABOUT THE CUBIC PATH P_s (an earlier version of the route; the present one is `flip_path` in Statement2.lean). Hypotheses: the Boolean `checkAll` (one computation), an ordered field with √3, a lower bound for π,
   the function t ↦ t^(-5/2), an integral, the mean value theorem, and the paper analysis listed in `Spec.Analysis`. Proof in FI.lean and the files it imports. -/
import Spec
import Check
import FI
open Lean Lean.Grind Std Spec
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

theorem willmore_path
    (check : Cert.checkAll 30 = true)
    (r3 pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : Partials r3) (W W1 W2 : α → α)
    (mvt : NegDeriv α)
    (paper : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s) → Analysis d rt J K W W1 W2) :
    (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s) ∧     -- (I)
    (∀ s, 0 < s → s ≤ 1 → W1 s < 0) ∧          -- (M)
    (∀ a b, 0 ≤ a → a < b → b ≤ 1 → W b < W a) ∧  -- (D) W is strictly decreasing on [0,1]; a = 0: W b < W 0
    W 1 ≤ 771 / 100 * pi := by                  -- (E)
  exact Cert.willmore_path' check r3 pi hr3 hpi rt hrt K J hJ d W W1 W2 mvt paper
