import Main
open Lean Lean.Grind Std Spec
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- The computation for the one-formula path, done by compiled code. The tactic below evaluates the instance
    `instDecidableEqBool (Cert.checkOne 30) true`, that is, it runs `checkOne 30` and compares the answer with `true`. -/
theorem computedFlip : Cert.checkOne 30 = true := by native_decide
/-- `whole_flip` with the computation plugged in: the final statement -/
theorem result_flip
    (r3 pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : PartialsOf r3 (O r3)) (V W1 W2 : α → α)
    (mvt : NegDeriv α)
    (paper : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s) → Analysis d rt J K V W1 W2)
    (mirror : ∀ s, V (-s) = V s) (half : V 0 = 16 * pi) :
    ∀ s, -1 ≤ s → s ≤ 1 → V s ≤ 16 * pi ∧ (V s = 16 * pi → s = 0) :=
  whole_flip computedFlip r3 pi hr3 hpi rt hrt K J hJ d V W1 W2 mvt paper mirror half
#print axioms whole_flip
#print axioms computedFlip
#print axioms result_flip
