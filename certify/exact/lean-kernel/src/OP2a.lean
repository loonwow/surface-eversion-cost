/- Soundness of the checker for the one-formula path (One.lean): the same steps as SP, SE, SW, JB and FI, with the new surface. -/
import OP1
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {σ : α}

/-! ## one cell -/
section
variable {u v : α} (hu : Bd u 1) (hv : Bd v 1)
attribute [local instance] arA
attribute [local irreducible] F.add F.sub F.mul F.neg F.sc F.cst En F.affu F.affv inverse
structure TR (u v : α) (a : T3 F) (b : T3 α) : Prop where
  h1 : LL (DR u v) a.1 b.1
  h2 : LL (DR u v) a.2.1 b.2.1
  h3 : LL (DR u v) a.2.2 b.2.2
include hu hv
theorem subDR {a b : D5 F} {x y : D5 α} (h : DR u v a x) (k : DR u v b y) : DR u v (a.sub b) (x.sub y) :=
  ⟨Esub hu hv h.ex k.ex, Esub hu hv h.ey k.ey, Esub hu hv h.exx k.exx, Esub hu hv h.exy k.exy, Esub hu hv h.eyy k.eyy⟩
theorem scDR {a : D5 F} {x : D5 α} (h : DR u v a x) (k j : Int) : DR u v (a.sc k j) (x.sc k j) :=
  ⟨Esc hu hv h.ex k j, Esc hu hv h.ey k j, Esc hu hv h.exx k j, Esc hu hv h.exy k j, Esc hu hv h.eyy k j⟩
theorem oneR {a : Cub F} {b : Cub α} {q : D5 F} {q' : D5 α} (h : QR u v a b) (k : DR u v q q') : LL (DR u v) (oneOf a q) (oneOf b q') := by
  have a1 := scDR hu hv h.h1 3 1; have a2 := scDR hu hv h.h2 9 2; have a3 := scDR hu hv h.h3 27 3
  exact .cons h.h0 (.cons a1 (.cons (subDR hu hv a2 h.h0) (.cons (subDR hu hv a3 a1) (.cons (scDR hu hv a2 (-1) 0) (.cons (subDR hu hv k a3) .nil)))))
theorem ocubsR {p q : J F × J F × J F} {p' q' : J α × J α × J α} (h : R3 u v p p') (k : R3 u v q q') : TR u v (ocubs p q) (ocubs p' q') := by
  have m := mapD5 hu hv (monosR hu hv k.h1 k.h2 k.h3)
  have c := cubsR hu hv h k
  exact ⟨oneR hu hv c.h1 (linDR hu hv _ m), oneR hu hv c.h2 (linDR hu hv _ m), oneR hu hv c.h3 (linDR hu hv _ m)⟩
end
end Cert
