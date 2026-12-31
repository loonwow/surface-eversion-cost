/- Soundness of the checker for the one-formula path (One.lean): the same steps as SP, SE, SW, JB and FI, with the new surface. -/
import OP2
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {σ : α}

theorem dvec_eqO {r : α} (d : PartialsOf r (O r)) (k : Fin 4) (hC : ∀ x y, InRect k x y → C r (za k x y) (zb k x y) ≠ 0) (s : α) {x y : α} (h : InRect k x y) :
    g d k s x y = gSO (cubO r k.val x y) s ∧ M d k s x y = MSO (cubO r k.val x y) s := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := partials_eqO d k hC s x y h
  unfold g M E1 F1 G1 normal; rw [e1, e2, e3, e4, e5]; exact ⟨rfl, rfl⟩
end Cert
