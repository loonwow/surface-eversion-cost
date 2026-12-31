/- Parametricity: every generic formula maps enclosures to enclosures. -/
import Rel
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v : α}
attribute [local instance] arA
attribute [local irreducible] F.add F.sub F.mul F.neg F.sc F.cst En q1 q2 q3 q4 q5 q6
theorem Ecst (n j : Int) : En u v (Ar.cst n j : F) (Ar.cst n j : α) := En.cst n j
theorem Ezr : En u v (zr : F) (zr : α) := Ecst 0 0
structure JR (u v : α) (a : J F) (b : J α) : Prop where
  e : En u v a.v b.v
  ex : En u v a.x b.x
  ey : En u v a.y b.y
  exx : En u v a.xx b.xx
  exy : En u v a.xy b.xy
  eyy : En u v a.yy b.yy
structure CR (u v : α) (a : C2 F) (b : C2 α) : Prop where
  re : JR u v a.re b.re
  im : JR u v a.im b.im
/-- closes goals built from enclosures in the context -/
macro "rel" : tactic => `(tactic| repeat (first | assumption | exact Ezr | apply Ecst | apply Eadd | apply Esub | apply Emul | apply Eneg | apply Esc | apply Ed2 | apply Ed3 | apply Ed4 | apply Ed5 | apply Ed6 | apply Es1 | apply Es2 | apply Es3))
section
variable (hu : Bd u 1) (hv : Bd v 1)
theorem JR.cst {t : F} {x : α} (h : En u v t x) : JR u v (J.cst t) (J.cst x) := ⟨h, Ezr, Ezr, Ezr, Ezr, Ezr⟩
include hu hv
theorem JR.add {a b : J F} {x y : J α} (h : JR u v a x) (k : JR u v b y) : JR u v (a + b) (x + y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rel
theorem JR.sub {a b : J F} {x y : J α} (h : JR u v a x) (k : JR u v b y) : JR u v (a - b) (x - y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rel
theorem JR.neg {a : J F} {x : J α} (h : JR u v a x) : JR u v (-a) (-x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rel
theorem JR.sc {a : J F} {x : J α} (h : JR u v a x) (k j : Int) : JR u v (a.sc k j) (x.sc k j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rel
theorem JR.mul {a b : J F} {x y : J α} (h : JR u v a x) (k : JR u v b y) : JR u v (a * b) (x * y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rel
theorem JR.div {a b : J F} {x y : J α} {i : F} {t : α} (h : JR u v a x) (k : JR u v b y) (hi : En u v i t) :
    JR u v (a.div b i) (x.div y t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rel
end
macro "relJ" : tactic => `(tactic| repeat (first | assumption | exact JR.cst (by rel) | apply JR.add | apply JR.sub | apply JR.neg | apply JR.mul | apply JR.sc | apply JR.cst))
section
variable (hu : Bd u 1) (hv : Bd v 1)
include hu hv
theorem CR.add {a b : C2 F} {x y : C2 α} (h : CR u v a x) (k : CR u v b y) : CR u v (a + b) (x + y) :=
  ⟨h.re.add hu hv k.re, h.im.add hu hv k.im⟩
theorem CR.sub {a b : C2 F} {x y : C2 α} (h : CR u v a x) (k : CR u v b y) : CR u v (a - b) (x - y) :=
  ⟨h.re.sub hu hv k.re, h.im.sub hu hv k.im⟩
theorem CR.mul {a b : C2 F} {x y : C2 α} (h : CR u v a x) (k : CR u v b y) : CR u v (a * b) (x * y) := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨k1, k2⟩ := k; constructor <;> relJ
theorem CR.mi {a : C2 F} {x : C2 α} (h : CR u v a x) : CR u v a.mi x.mi := by
  obtain ⟨h1, h2⟩ := h; constructor <;> relJ
theorem CR.half {a : C2 F} {x : C2 α} (h : CR u v a x) : CR u v a.half x.half := by
  obtain ⟨h1, h2⟩ := h; constructor <;> relJ
theorem dotR {a b : C2 F} {x y : C2 α} (h : CR u v a x) (k : CR u v b y) : JR u v (dotC a b) (dotC x y) := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨k1, k2⟩ := k; unfold dotC; relJ
theorem chartR (k : Nat) {a b : J F} {x y : J α} (h : JR u v a x) (h' : JR u v b y) :
    CR u v (chart k a b).1 (chart k x y).1 ∧ CR u v (chart k a b).2 (chart k x y).2 := by
  have o : JR u v (J.cst (Ar.cst 1 0 : F)) (J.cst (Ar.cst 1 0 : α)) := JR.cst (Ecst 1 0)
  have z' : JR u v (J.cst (zr : F)) (J.cst (zr : α)) := JR.cst Ezr
  unfold chart; simp only
  split
  · exact ⟨⟨h, h'⟩, ⟨o, z'⟩⟩
  split
  · exact ⟨⟨o, z'⟩, ⟨h, h'⟩⟩
  split <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> relJ
structure R3 (u v : α) (a : J F × J F × J F) (b : J α × J α × J α) : Prop where
  h1 : JR u v a.1 b.1
  h2 : JR u v a.2.1 b.2.1
  h3 : JR u v a.2.2 b.2.2
theorem psiR {r : F} {ρ : α} (hr : En u v r ρ) {ab : C2 F × C2 F} {xy : C2 α × C2 α} (h1 : CR u v ab.1 xy.1) (h2 : CR u v ab.2 xy.2) :
    R3 u v (psiND r ab).1 (psiND ρ xy).1 ∧ JR u v (psiND r ab).2 (psiND ρ xy).2 := by
  have a2 := h1.mul hu hv h1; have b2 := h2.mul hu hv h2; have p := h1.mul hu hv h2
  have a4 := a2.mul hu hv a2; have b4 := b2.mul hu hv b2; have q := p.mul hu hv p
  have r2 : JR u v (J.cst (Ar.sc r 2 0)) (J.cst (Ar.sc ρ 2 0)) := JR.cst (Esc hu hv hr 2 0)
  have m : CR u v ⟨(ab.1 * ab.2 * (ab.1 * ab.2)).re * J.cst (Ar.sc r 2 0), (ab.1 * ab.2 * (ab.1 * ab.2)).im * J.cst (Ar.sc r 2 0)⟩
      ⟨(xy.1 * xy.2 * (xy.1 * xy.2)).re * J.cst (Ar.sc ρ 2 0), (xy.1 * xy.2 * (xy.1 * xy.2)).im * J.cst (Ar.sc ρ 2 0)⟩ :=
    ⟨q.re.mul hu hv r2, q.im.mul hu hv r2⟩
  have df := a4.sub hu hv b4
  have d := df.add hu hv m; have ds := df.sub hu hv m
  have n1 := (p.mul hu hv (a2.sub hu hv b2)).mi hu hv
  have n2 := p.mul hu hv (a2.add hu hv b2)
  have n3 := ((a4.add hu hv b4).mi hu hv).half hu hv
  have dd := dotR hu hv d d; have nd := dotR hu hv n3 d
  have x1 := dotR hu hv n1 d; have x2 := dotR hu hv n2 d
  have y1 := dotR hu hv n1 n1; have y2 := dotR hu hv n2 n2; have y3 := dotR hu hv n3 n3; have y4 := dotR hu hv ds d
  refine ⟨⟨x1, x2, nd.add hu hv (dd.sc hu hv 1 1)⟩, ?_⟩
  exact ((((y1.add hu hv y2).add hu hv y3).sc hu hv 1 1).sub hu hv (y4.sc hu hv 1 3)).add hu hv nd |>.add hu hv (dd.sc hu hv 1 2)
theorem sphR {ab : C2 F × C2 F} {xy : C2 α × C2 α} (h1 : CR u v ab.1 xy.1) (h2 : CR u v ab.2 xy.2) :
    R3 u v (sphND ab).1 (sphND xy).1 ∧ JR u v (sphND ab).2 (sphND xy).2 := by
  have aa := dotR hu hv h1 h1; have bb := dotR hu hv h2 h2; have ab' := dotR hu hv h1 h2
  exact ⟨⟨ab'.sc hu hv 2 0, ((h1.im.mul hu hv h2.re).sub hu hv (h1.re.mul hu hv h2.im)).sc hu hv 2 0, bb.sub hu hv aa⟩, aa.add hu hv bb⟩
end
end Cert
