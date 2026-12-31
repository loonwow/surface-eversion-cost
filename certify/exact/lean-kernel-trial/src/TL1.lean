/- The formulas of Tail.lean with models in three variables enclose the exact ones. -/
import OP3
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v σ : α}
attribute [local instance] arA
attribute [local irreducible] F.add F.sub F.neg F.sc G.sc F.cst E3 t1 t2 t3 t4 t5 t6
theorem Tcst (n j : Int) : E3 u v σ (@Ar.cst G _ n j) (Ar.cst n j : α) := E3.cst n j
theorem Tzr : E3 u v σ (@zr G _) (zr : α) := Tcst 0 0
macro "relG" : tactic => `(tactic| repeat (first | assumption | exact Tzr | apply Tcst | apply Tadd | apply Tsub | apply Tmul | apply Tneg | apply Tsc | apply Td2 | apply Td3 | apply Td4 | apply Td5 | apply Td6 | apply Ts1 | apply Ts2 | apply Ts3))
structure WR (u v σ : α) (a : V3 G) (b : V3 α) : Prop where
  h1 : E3 u v σ a.x b.x
  h2 : E3 u v σ a.y b.y
  h3 : E3 u v σ a.z b.z
structure PWR (u v σ : α) (a : Pw G) (b : Pw α) : Prop where
  h1 : E3 u v σ a.s1 b.s1
  h2 : E3 u v σ a.s2 b.s2
  h3 : E3 u v σ a.s3 b.s3
  h4 : E3 u v σ a.s4 b.s4
  h5 : E3 u v σ a.s5 b.s5
structure GMR (u v σ : α) (a : GM G) (b : GM α) : Prop where
  h1 : E3 u v σ a.g b.g
  h2 : E3 u v σ a.g' b.g'
  h3 : E3 u v σ a.M b.M
  h4 : E3 u v σ a.M' b.M'
section
variable (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1)
include hu hv hs
theorem WR.dot {a b : V3 G} {x y : V3 α} (h : WR u v σ a x) (k : WR u v σ b y) : E3 u v σ (Cert.dot (A := G) a b) (Cert.dot x y) := by
  obtain ⟨a1, a2, a3⟩ := h; obtain ⟨b1, b2, b3⟩ := k; exact Td3 hu hv hs a1 b1 a2 b2 a3 b3
theorem WR.dot' {a b a' b' : V3 G} {x y x' y' : V3 α} (h : WR u v σ a x) (k : WR u v σ b y) (h' : WR u v σ a' x') (k' : WR u v σ b' y') :
    E3 u v σ (Cert.dot' (A := G) a b a' b') (Cert.dot' x y x' y') := by
  obtain ⟨a1, a2, a3⟩ := h; obtain ⟨b1, b2, b3⟩ := k; obtain ⟨c1, c2, c3⟩ := h'; obtain ⟨d1, d2, d3⟩ := k'; exact Td6 hu hv hs a1 d1 a2 d2 a3 d3 c1 b1 c2 b2 c3 b3
theorem WR.crs {a b : V3 G} {x y : V3 α} (h : WR u v σ a x) (k : WR u v σ b y) : WR u v σ (Cert.crs (A := G) a b) (Cert.crs x y) := by
  obtain ⟨a1, a2, a3⟩ := h; obtain ⟨b1, b2, b3⟩ := k; refine ⟨?_, ?_, ?_⟩ <;> unfold Cert.crs <;> relG
theorem WR.crs' {a b a' b' : V3 G} {x y x' y' : V3 α} (h : WR u v σ a x) (k : WR u v σ b y) (h' : WR u v σ a' x') (k' : WR u v σ b' y') :
    WR u v σ (Cert.crs' (A := G) a b a' b') (Cert.crs' x y x' y') := by
  obtain ⟨a1, a2, a3⟩ := h; obtain ⟨b1, b2, b3⟩ := k; obtain ⟨c1, c2, c3⟩ := h'; obtain ⟨d1, d2, d3⟩ := k'; refine ⟨?_, ?_, ?_⟩ <;> unfold Cert.crs' <;> relG
theorem pwR {s : G} {t : α} (h : E3 u v σ s t) : PWR u v σ (pws (A := G) s) (pws t) := by
  have h2 := Tmul hu hv hs h h; have h4 := Tmul hu hv hs h2 h2
  exact ⟨h, h2, Tmul hu hv hs h2 h, h4, Tmul hu hv hs h4 h⟩
omit hu hv hs in
theorem Sel3 {fF : D5 F → F} {fα : D5 α → α} (hf : Sel fF fα) {a b} (h : DR u v a b) : E3 u v σ (fF a) (fα b) := (hf u v a b h).to3 σ
theorem ev6R {p : Pw G} {q : Pw α} (hp : PWR u v σ p q) {fF : D5 F → F} {fα : D5 α → α} (hf : Sel fF fα) {l : List (D5 F)} {m : List (D5 α)}
    (h : LL (DR u v) l m) : E3 u v σ (ev6 (A := G) p fF l) (ev6 q fα m) ∧ E3 u v σ (ev6' (A := G) p fF l) (ev6' q fα m) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := hp
  cases h with
  | nil => exact ⟨Tzr, Tzr⟩
  | cons a h => cases h with
  | nil => exact ⟨Tzr, Tzr⟩
  | cons b h => cases h with
  | nil => exact ⟨Tzr, Tzr⟩
  | cons c h => cases h with
  | nil => exact ⟨Tzr, Tzr⟩
  | cons d h => cases h with
  | nil => exact ⟨Tzr, Tzr⟩
  | cons e h => cases h with
  | nil => exact ⟨Tzr, Tzr⟩
  | cons g h => cases h with
  | cons _ _ => exact ⟨Tzr, Tzr⟩
  | nil =>
    have a := Sel3 (σ := σ) hf a; have b := Sel3 (σ := σ) hf b; have c := Sel3 (σ := σ) hf c; have d := Sel3 (σ := σ) hf d; have e := Sel3 (σ := σ) hf e; have g := Sel3 (σ := σ) hf g
    exact ⟨Td6 hu hv hs a (Tcst 1 0) b p1 c p2 d p3 e p4 g p5,
      Td5 hu hv hs b (Tcst 1 0) c (Tsc hu hv hs p1 2 0) d (Tsc hu hv hs p2 3 0) e (Tsc hu hv hs p3 4 0) g (Tsc hu hv hs p4 5 0)⟩
theorem vecR {p : Pw G} {q : Pw α} (hp : PWR u v σ p q) {fF : D5 F → F} {fα : D5 α → α} (hf : Sel fF fα) {c : T3 F} {d : T3 α} (h : TR u v c d) :
    WR u v σ (vec (A := G) p fF c) (vec q fα d) ∧ WR u v σ (vec' (A := G) p fF c) (vec' q fα d) := by
  have a := ev6R hu hv hs hp hf h.h1; have b := ev6R hu hv hs hp hf h.h2; have c := ev6R hu hv hs hp hf h.h3
  exact ⟨⟨a.1, b.1, c.1⟩, ⟨a.2, b.2, c.2⟩⟩
theorem gmR {s : G} {t : α} (hs' : E3 u v σ s t) {c : T3 F} {d : T3 α} (h : TR u v c d) : GMR u v σ (gm (A := G) s c) (gm t d) := by
  have p := pwR hu hv hs hs'
  obtain ⟨a, a'⟩ := vecR hu hv hs p sx h; obtain ⟨b, b'⟩ := vecR hu hv hs p sy h
  obtain ⟨U, U'⟩ := vecR hu hv hs p sxx h; obtain ⟨V, V'⟩ := vecR hu hv hs p sxy h; obtain ⟨X, X'⟩ := vecR hu hv hs p syy h
  have n := a.crs hu hv hs b; have n' := a.crs' hu hv hs b a' b'
  have E := a.dot hu hv hs a; have E' := Tsc hu hv hs (a.dot hu hv hs a') 2 0
  have F2 := Tsc hu hv hs (a.dot hu hv hs b) 2 0; have F2' := Tsc hu hv hs (a.dot' hu hv hs b a' b') 2 0
  have G' := b.dot hu hv hs b; have G2 := Tsc hu hv hs (b.dot hu hv hs b') 2 0
  have l := X.dot hu hv hs n; have m := V.dot hu hv hs n; have k := U.dot hu hv hs n
  have l' := X.dot' hu hv hs n X' n'; have m' := V.dot' hu hv hs n V' n'; have k' := U.dot' hu hv hs n U' n'
  exact ⟨n.dot hu hv hs n, Tsc hu hv hs (n.dot hu hv hs n') 2 0, Td3 hu hv hs E l (Tneg hu hv hs F2) m G' k,
    Td6 hu hv hs E' l E l' (Tneg hu hv hs F2') m (Tneg hu hv hs F2) m' G2 k G' k'⟩
theorem partsR {t : GM G} {t' : GM α} (h : GMR u v σ t t') {p : G} {q : α} (hp : E3 u v σ p q) :
    E3 u v σ (parts t p).1 (parts t' q).1 ∧ E3 u v σ (parts t p).2 (parts t' q).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have p2 := Tmul hu hv hs hp hp; have n0 := Tmul hu hv hs h3 p2; have n1 := Tmul hu hv hs h4 p2; have g1 := Tmul hu hv hs h2 p2
  exact ⟨Tmul hu hv hs hp (Tsc hu hv hs (Tmul hu hv hs n0 n1) 2 0), Tmul hu hv hs hp (Tsc hu hv hs (Tmul hu hv hs (Tmul hu hv hs n0 n0) g1) (-5) 1)⟩
theorem dfcR {g p : G} {x q : α} (h : E3 u v σ g x) (hp : E3 u v σ p q) : E3 u v σ (dfc (A := G) g p) (dfc x q) :=
  Ts1 hu hv hs (Tcst 1 0) h (Tmul hu hv hs hp hp)
end
end Cert
