/- Parametricity for the lists: corrections and polynomials in sigma. -/
import GR
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v : α}
attribute [local instance] arA
attribute [local irreducible] F.add F.sub F.mul F.neg F.sc F.cst En q1 q2 q3 q4 q5 q6
universe a1 a2
inductive LL {A : Type a1} {B : Type a2} (R : A → B → Prop) : List A → List B → Prop
  | nil : LL R [] []
  | cons {a b as bs} : R a b → LL R as bs → LL R (a :: as) (b :: bs)
structure DR (u v : α) (a : D5 F) (b : D5 α) : Prop where
  ex : En u v a.x b.x
  ey : En u v a.y b.y
  exx : En u v a.xx b.xx
  exy : En u v a.xy b.xy
  eyy : En u v a.yy b.yy
theorem JR.d5 {a : J F} {b : J α} (h : JR u v a b) : DR u v a.d5 b.d5 := ⟨h.ex, h.ey, h.exx, h.exy, h.eyy⟩
structure QR (u v : α) (a : Cub F) (b : Cub α) : Prop where
  h0 : DR u v a.q0 b.q0
  h1 : DR u v a.q1 b.q1
  h2 : DR u v a.q2 b.q2
  h3 : DR u v a.q3 b.q3
/-- a selector of one of the five derivatives -/
def Sel (fF : D5 F → F) (fα : D5 α → α) : Prop := ∀ (u v : α) a b, DR u v a b → En u v (fF a) (fα b)
theorem sx : Sel (α := α) D5.x D5.x := fun _ _ _ _ h => h.ex
theorem sy : Sel (α := α) D5.y D5.y := fun _ _ _ _ h => h.ey
theorem sxx : Sel (α := α) D5.xx D5.xx := fun _ _ _ _ h => h.exx
theorem sxy : Sel (α := α) D5.xy D5.xy := fun _ _ _ _ h => h.exy
theorem syy : Sel (α := α) D5.yy D5.yy := fun _ _ _ _ h => h.eyy
abbrev LR (u v : α) := LL (En u v)
section
variable (hu : Bd u 1) (hv : Bd v 1)
include hu hv
theorem lin0R {fF : D5 F → F} {fα : D5 α → α} (hf : Sel fF fα) : ∀ (cs : List Int) {ms : List (D5 F)} {ns : List (D5 α)},
    LL (DR u v) ms ns → En u v (lin0 fF cs ms) (lin0 fα cs ns)
  | [], _, _, _ => by unfold lin0; exact Ezr
  | c :: cs, _, _, .nil => by unfold lin0; exact Ezr
  | c :: cs, _, _, .cons h hs => by
    unfold lin0; by_cases c0 : c = 0
    · rw [decide_eq_true c0]; exact lin0R hf cs hs
    · rw [decide_eq_false c0]; exact Eadd hu hv (Esc hu hv (hf _ _ _ _ h) _ _) (lin0R hf cs hs)
theorem linR {fF : D5 F → F} {fα : D5 α → α} (hf : Sel fF fα) (cs : List Int) {ms : List (D5 F)} {ns : List (D5 α)}
    (h : LL (DR u v) ms ns) : En u v (lin fF cs ms) (lin fα cs ns) := Esc hu hv (lin0R hu hv hf cs h) 1 16
theorem linDR (cs : List Int) {ms : List (D5 F)} {ns : List (D5 α)} (h : LL (DR u v) ms ns) : DR u v (linD cs ms) (linD cs ns) :=
  ⟨linR hu hv sx cs h, linR hu hv sy cs h, linR hu hv sxx cs h, linR hu hv sxy cs h, linR hu hv syy cs h⟩
theorem monosR {X Y Z : J F} {x y z : J α} (hx : JR u v X x) (hy : JR u v Y y) (hz : JR u v Z z) :
    LL (JR u v) (monos X Y Z) (monos x y z) := by
  have o : JR u v (J.cst (Ar.cst 1 0 : F)) (J.cst (Ar.cst 1 0 : α)) := JR.cst (Ecst 1 0)
  have yz := hy.mul hu hv hz; have yy := hy.mul hu hv hy; have xz := hx.mul hu hv hz; have xy := hx.mul hu hv hy; have xx := hx.mul hu hv hx
  exact .cons o (.cons hz (.cons hy (.cons yz (.cons yy (.cons (yy.mul hu hv hz) (.cons (yy.mul hu hv hy) (.cons hx (.cons xz (.cons xy
    (.cons (xy.mul hu hv hz) (.cons (xy.mul hu hv hy) (.cons xx (.cons (xx.mul hu hv hz) (.cons (xx.mul hu hv hy) (.cons (xx.mul hu hv hx) .nil)))))))))))))))
theorem mapD5 : ∀ {a : List (J F)} {b : List (J α)}, LL (JR u v) a b → LL (DR u v) (a.map J.d5) (b.map J.d5)
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h.d5 (mapD5 hs)
structure QQs (u v : α) (a : Cub F × Cub F × Cub F) (b : Cub α × Cub α × Cub α) : Prop where
  h1 : QR u v a.1 b.1
  h2 : QR u v a.2.1 b.2.1
  h3 : QR u v a.2.2 b.2.2
theorem cubsR {p q : J F × J F × J F} {p' q' : J α × J α × J α} (h : R3 u v p p') (k : R3 u v q q') : QQs u v (cubs p q) (cubs p' q') := by
  have m := mapD5 hu hv (monosR hu hv k.h1 k.h2 k.h3)
  exact ⟨⟨h.h1.d5, linDR hu hv _ m, linDR hu hv _ m, linDR hu hv _ m⟩, ⟨h.h2.d5, linDR hu hv _ m, linDR hu hv _ m, linDR hu hv _ m⟩,
    ⟨h.h3.d5, linDR hu hv _ m, linDR hu hv _ m, linDR hu hv _ m⟩⟩

end
end Cert
