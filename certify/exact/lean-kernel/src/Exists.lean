/- The energies in the two final theorems are genuine integrals. `integral` is 0 for a function without an antiderivative;
   here it is proved that this case does not occur, at any time of any regular homotopy. Nothing else depends on this file. -/
import Simon
open Lean Lean.Grind Std Spec
open Cert hiding dot
universe w
namespace Plane
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- On each of the six faces the inner integrals of H² dA and the outer one have an antiderivative `F` on [-1,1]. -/
theorem energy_exists (H : Complete α) {p : α → Surf α} (rp : Regular p) {s : α} (a : -1 ≤ s) (b : s ≤ 1) (i : Fin 6) :
    (∀ u, -1 ≤ u → u ≤ 1 → ∃ F : α → α, ∀ v, -1 ≤ v → v ≤ 1 → HasD F (h (on (p s) i u v) pow52) v) ∧
    ∃ F : α → α, ∀ u, -1 ≤ u → u ≤ 1 → HasD F (integral (-1) 1 fun v => h (on (p s) i u v) pow52) u := by
  obtain ⟨hf, im⟩ := of_regular rp a b
  have S : Sq fun u v => h (on (p s) i u v) pow52 := by
    have P : Sm (fc (p s) i) := hf.smooth i
    have x : Near 0 fun p : X3 α => p.2.1 := .u
    have y : Near 0 fun p : X3 α => p.2.2 := .v
    have a : NV 0 fun q => (on (p s) i q.2.1 q.2.2).x := P.d.1.near H x y
    have b : NV 0 fun q => (on (p s) i q.2.1 q.2.2).y := P.d.2.near H x y
    have xx : NV 0 fun q => (on (p s) i q.2.1 q.2.2).xx := P.d.1.d.1.near H x y
    have xy : NV 0 fun q => (on (p s) i q.2.1 q.2.2).xy := P.d.1.d.2.near H x y
    have yy : NV 0 fun q => (on (p s) i q.2.1 q.2.2).yy := P.d.2.d.2.near H x y
    have n := a.cross b
    have := a.dot a; have := a.dot b; have := b.dot b; have := xx.dot n; have := xy.dot n; have := yy.dot n
    have G : Near 0 fun q => g (on (p s) i q.2.1 q.2.2) := by unfold g E1 F1 G1; near
    have r := G.rt H (pow52_ok H) fun u v a b => im i u v a.1 a.2 b.1 b.2
    unfold Sq h M E1 F1 G1 normal; simp only [Field.div_eq_mul_inv]; near
  obtain ⟨I, O⟩ := S.prm H
  exact ⟨fun u a b => I u ⟨a, b⟩, O⟩
end Plane
#print axioms Plane.energy_exists
