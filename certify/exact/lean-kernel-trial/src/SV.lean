/- The whole surface: value and parameter derivatives as produced by `cubs`. -/
import SK
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
attribute [local instance] arA

section noar
attribute [-instance] arA
theorem two_l (x : α) : x * ((2:Int):α) * P 0 = 2 * x := dbl0 x
theorem mdiv (a b : α) : a * b⁻¹ = a / b := (Field.div_eq_mul_inv _ _).symm
theorem qv (x y : α) : x * ((2:Int):α) * P 0 + (((1:Int):α) * P 0 - x) * (((1:Int):α) * P 0 + y * y) * ((1:Int):α) * P 1 = 2 * x + (1 - x) * (1 + y ^ 2) / 2 := by
  rw [c2, c1', P_zero, P1]; grind
end noar
theorem ch_v (k : Fin 4) (x y : α) : vC (ch k.val x y).1 = za k x y ∧ vC (ch k.val x y).2 = zb k x y := by
  have e0 : (zr : α) = 0 := zr0
  have e1 : (Ar.cst 1 0 : α) = 1 := cst1
  match k with
  | 0 => exact ⟨rfl, ce e1 e0⟩
  | 1 => exact ⟨ce e1 e0, rfl⟩
  | 2 => exact ⟨ce (qv x y) e0, ce e1 rfl⟩
  | 3 => exact ⟨ce e0 (qv x y), ce e1 rfl⟩

/-- numerators/denominators at a point of piece k, and the coordinate jets -/
def nd (r : α) (k : Nat) (x y : α) := psiND r (ch k x y)
def me (k : Nat) (x y : α) : (J α × J α × J α) × J α := sphND (ch k x y)
def pj (r : α) (k : Nat) (x y : α) : J α × J α × J α :=
  ((nd r k x y).1.1.div (nd r k x y).2 (rI (nd r k x y).2), (nd r k x y).1.2.1.div (nd r k x y).2 (rI (nd r k x y).2), (nd r k x y).1.2.2.div (nd r k x y).2 (rI (nd r k x y).2))
def sj (k : Nat) (x y : α) : J α × J α × J α :=
  ((me k x y).1.1.div (me k x y).2 (rI (me k x y).2), (me k x y).1.2.1.div (me k x y).2 (rI (me k x y).2), (me k x y).1.2.2.div (me k x y).2 (rI (me k x y).2))
def cubA (r : α) (k : Nat) (x y : α) : Cub α × Cub α × Cub α := cubs (pj r k x y) (sj k x y)
theorem pj_v (r : α) (k : Fin 4) (x y : α) : (pj r k.val x y).1.v = Psi r (za k x y) (zb k x y) 0 ∧
    (pj r k.val x y).2.1.v = Psi r (za k x y) (zb k x y) 1 ∧ (pj r k.val x y).2.2.v = Psi r (za k x y) (zb k x y) 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := psi_v r (ch k.val x y)
  obtain ⟨c1, c2⟩ := ch_v k x y
  rw [c1, c2] at h1 h2 h3 h4
  unfold Psi; rw [← h1, ← h2, ← h3, ← h4, ← mdiv, ← mdiv, ← mdiv]; exact ⟨rfl, rfl, rfl⟩
theorem sj_v (k : Fin 4) (x y : α) : (sj k.val x y).1.v = sph (za k x y) (zb k x y) 0 ∧
    (sj k.val x y).2.1.v = sph (za k x y) (zb k x y) 1 ∧ (sj k.val x y).2.2.v = sph (za k x y) (zb k x y) 2 := by
  obtain ⟨c1, c2⟩ := ch_v k x y
  unfold sph; simp only; rw [← c1, ← c2, ← mdiv, ← mdiv, ← mdiv, ← two_l, ← two_l]; exact ⟨rfl, rfl, rfl⟩

/-! ## corrections -/
def linJ0 : List Int → List (J α) → J α
  | c :: cs, m :: ms => if c = 0 then linJ0 cs ms else m.sc c 0 + linJ0 cs ms
  | _, _ => J.cst zr
def linJ (cs : List Int) (ms : List (J α)) : J α := (linJ0 cs ms).sc 1 16
theorem linJ0_d5 (f : D5 α → α) (g : J α → α) (hg : ∀ j, f j.d5 = g j) (h1 : ∀ (j : J α) k i, g (j.sc k i) = Ar.sc (g j) k i) (h2 : ∀ a b : J α, g (a + b) = Ar.toAdd.add (g a) (g b))
    (h3 : g (J.cst zr) = zr) : ∀ (cs : List Int) (ms : List (J α)), lin0 f cs (ms.map J.d5) = g (linJ0 cs ms)
  | [], _ => by unfold linJ0 lin0; exact h3.symm
  | c :: cs, [] => by unfold linJ0 lin0; exact h3.symm
  | c :: cs, m :: ms => by
    have ih := linJ0_d5 f g hg h1 h2 h3 cs ms
    unfold linJ0; simp only [List.map_cons]; unfold lin0
    by_cases c0 : c = 0
    · rw [decide_eq_true c0, if_pos c0]; exact ih
    · rw [decide_eq_false c0, if_neg c0, h2, h1, ← ih, hg]; rfl
theorem linJ_d5 (cs : List Int) (ms : List (J α)) : linD cs (ms.map J.d5) = (linJ cs ms).d5 := by
  unfold linD lin linJ
  rw [linJ0_d5 D5.x J.x (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) rfl, linJ0_d5 D5.y J.y (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) rfl,
    linJ0_d5 D5.xx J.xx (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) rfl, linJ0_d5 D5.xy J.xy (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) rfl,
    linJ0_d5 D5.yy J.yy (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) rfl]
  rfl
theorem linJ0_D (cs : List Int) {fs : List (α → α → J α)} {x y : α} (h : ∀ f, f ∈ fs → JD f x y) :
    JD (fun x y => linJ0 cs (fs.map (fun f => f x y))) x y := by
  induction cs generalizing fs with
  | nil => unfold linJ0; exact JD.cst _
  | cons c cs ih =>
    cases fs with
    | nil => simp only [List.map_nil]; unfold linJ0; exact JD.cst _
    | cons f fs =>
      simp only [List.map_cons]; unfold linJ0
      split
      · exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
      · exact ((h f (List.mem_cons_self ..)).sc c 0).add (ih (fun g hg => h g (List.mem_cons_of_mem _ hg)))
theorem linJ_D (cs : List Int) {fs : List (α → α → J α)} {x y : α} (h : ∀ f, f ∈ fs → JD f x y) :
    JD (fun x y => linJ cs (fs.map (fun f => f x y))) x y := (linJ0_D cs h).sc 1 16
def monF (X Y Z : α → α → J α) : List (α → α → J α) :=
  [fun _ _ => J.cst (Ar.cst 1 0), Z, Y, fun x y => Y x y * Z x y, fun x y => Y x y * Y x y, fun x y => Y x y * Y x y * Z x y, fun x y => Y x y * Y x y * Y x y,
   X, fun x y => X x y * Z x y, fun x y => X x y * Y x y, fun x y => X x y * Y x y * Z x y, fun x y => X x y * Y x y * Y x y,
   fun x y => X x y * X x y, fun x y => X x y * X x y * Z x y, fun x y => X x y * X x y * Y x y, fun x y => X x y * X x y * X x y]
theorem monF_D {X Y Z : α → α → J α} {x y : α} (hx : JD X x y) (hy : JD Y x y) (hz : JD Z x y) : ∀ f, f ∈ monF X Y Z → JD f x y := by
  intro f hf
  unfold monF at hf
  have yy := hy.mul hy; have xy := hx.mul hy; have xx := hx.mul hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact JD.cst _
  · exact hz
  · exact hy
  · exact hy.mul hz
  · exact yy
  · exact yy.mul hz
  · exact yy.mul hy
  · exact hx
  · exact hx.mul hz
  · exact xy
  · exact xy.mul hz
  · exact xy.mul hy
  · exact xx
  · exact xx.mul hz
  · exact xx.mul hy
  · exact xx.mul hx
/-- values of the monomials -/
def monV (X Y Z : α) : List α :=
  [((1:Int):α) * P 0, Z, Y, Y*Z, Y*Y, Y*Y*Z, Y*Y*Y, X, X*Z, X*Y, X*Y*Z, X*Y*Y, X*X, X*X*Z, X*X*Y, X*X*X]
section noar
attribute [-instance] arA
def linV0 : List Int → List α → α
  | c :: cs, m :: ms => if c = 0 then linV0 cs ms else m * (c : α) * P 0 + linV0 cs ms
  | _, _ => ((0:Int):α) * P 0
def linV (cs : List Int) (ms : List α) : α := linV0 cs ms * ((1:Int):α) * P 16
theorem corr_v (p : Vec α) :
    (linV (corrM.getD 0 []) (monV (p 0) (p 1) (p 2)) = corr 1 p 0 ∧ linV (corrM.getD 1 []) (monV (p 0) (p 1) (p 2)) = corr 1 p 1 ∧ linV (corrM.getD 2 []) (monV (p 0) (p 1) (p 2)) = corr 1 p 2) ∧
    (linV (corrM.getD 3 []) (monV (p 0) (p 1) (p 2)) = corr 2 p 0 ∧ linV (corrM.getD 4 []) (monV (p 0) (p 1) (p 2)) = corr 2 p 1 ∧ linV (corrM.getD 5 []) (monV (p 0) (p 1) (p 2)) = corr 2 p 2) ∧
    (linV (corrM.getD 6 []) (monV (p 0) (p 1) (p 2)) = corr 3 p 0 ∧ linV (corrM.getD 7 []) (monV (p 0) (p 1) (p 2)) = corr 3 p 1 ∧ linV (corrM.getD 8 []) (monV (p 0) (p 1) (p 2)) = corr 3 p 2) := by
  have z0 : ((0:Int):α) = 0 := Ring.intCast_zero
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
  · unfold corr
    simp only [corrM, coeffs, List.getD_cons_zero, List.getD_cons_succ, monV, linV, linV0, List.foldr, sel, z0, c1', P_zero, P16,
      show ((1:Nat) = 1) = True by decide, show ((2:Nat) = 1) = False by decide, show ((3:Nat) = 1) = False by decide,
      show ((1:Nat) = 2) = False by decide, show ((2:Nat) = 2) = True by decide, show ((3:Nat) = 2) = False by decide,
      show ((1:Nat) = 3) = False by decide, show ((2:Nat) = 3) = False by decide, show ((3:Nat) = 3) = True by decide, ite_true, ite_false]
    simp only [reduceIte, Int.reduceEq, Int.reduceNeg, Ring.intCast_neg, Ring.intCast_ofNat]
    generalize p 0 = X; generalize p 1 = Y; generalize p 2 = Z
    grind
end noar
end Cert
