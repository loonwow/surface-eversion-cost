/- The partial derivatives of the surfaces are the jet entries computed by the checker's formulas. -/
import SV
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
section noar
def cub3 (s a b c d : α) : α := a + s * b + s ^ 2 * c + s ^ 3 * d
theorem cub3D (s : α) {a b c d : α → α} {a' b' c' d' x : α} (h1 : HasD a a' x) (h2 : HasD b b' x) (h3 : HasD c c' x) (h4 : HasD d d' x) :
    HasD (fun t => cub3 s (a t) (b t) (c t) (d t)) (cub3 s a' b' c' d') x := by
  unfold cub3; exact ((h1.add (h2.smul s)).add (h3.smul (s ^ 2))).add (h4.smul (s ^ 3))
end noar
attribute [local instance] arA
def totJ (s : α) (a b c d : J α) : J α :=
  ⟨cub3 s a.v b.v c.v d.v, cub3 s a.x b.x c.x d.x, cub3 s a.y b.y c.y d.y, cub3 s a.xx b.xx c.xx d.xx, cub3 s a.xy b.xy c.xy d.xy, cub3 s a.yy b.yy c.yy d.yy⟩
theorem totD (s : α) {a b c d : α → α → J α} {x y : α} (h1 : JD a x y) (h2 : JD b x y) (h3 : JD c x y) (h4 : JD d x y) :
    JD (fun x y => totJ s (a x y) (b x y) (c x y) (d x y)) x y :=
  ⟨cub3D s h1.dx h2.dx h3.dx h4.dx, cub3D s h1.dy h2.dy h3.dy h4.dy, cub3D s h1.dxx h2.dxx h3.dxx h4.dxx, cub3D s h1.dxy h2.dxy h3.dxy h4.dxy, cub3D s h1.dyy h2.dyy h3.dyy h4.dyy⟩
/-- value at s of one entry -/
def ev5 (s : α) (f : D5 α → α) (q : Cub α) : α := cub3 s (f q.q0) (f q.q1) (f q.q2) (f q.q3)
def cq (c : Fin 3) (q : Cub α × Cub α × Cub α) : Cub α := match c with | 0 => q.1 | 1 => q.2.1 | 2 => q.2.2
def pc (c : Fin 3) (q : J α × J α × J α) : J α := match c with | 0 => q.1 | 1 => q.2.1 | 2 => q.2.2
def lj (i k : Nat) (x y : α) : J α := linJ (corrM.getD i []) (monos (sj k x y).1 (sj k x y).2.1 (sj k x y).2.2)
/-- the jet of coordinate c -/
def SJ (r : α) (k : Nat) (s : α) (c : Fin 3) (x y : α) : J α :=
  totJ s (pc c (pj r k x y)) (lj c.val k x y) (lj (c.val + 3) k x y) (lj (c.val + 6) k x y)
theorem sph_den (k : Fin 4) (x y : α) : (me k.val x y).2.v ≠ 0 := by
  obtain ⟨c1, c2⟩ := ch_v k x y
  have e : (me k.val x y).2.v = Co.reConj (za k x y) (za k x y) + Co.reConj (zb k x y) (zb k x y) := by rw [← c1, ← c2]; rfl
  rw [e]
  have h : ∀ a b : α, 0 < 1 * 1 + b * b + (a * a) := by intro a b; have := sqs a; have := sqs b; have : (0:α) < 1 := OrderedRing.zero_lt_one; grind
  match k with
  | 0 => have := sqs x; have := sqs y; have := OrderedRing.zero_lt_one (R := α); simp only [Co.reConj, za, zb]; grind
  | 1 => have := sqs x; have := sqs y; have := OrderedRing.zero_lt_one (R := α); simp only [Co.reConj, za, zb]; grind
  | 2 => have := sqs (2*x + (1 - x) * (1 + y^2) / 2); have := sqs y; have := OrderedRing.zero_lt_one (R := α); simp only [Co.reConj, za, zb]; grind
  | 3 => have := sqs (2*x + (1 - x) * (1 + y^2) / 2); have := sqs y; have := OrderedRing.zero_lt_one (R := α); simp only [Co.reConj, za, zb]; grind
theorem nd_den (r : α) (k : Fin 4) (x y : α) : (nd r k.val x y).2.v = C r (za k x y) (zb k x y) := by
  obtain ⟨c1, c2⟩ := ch_v k x y
  have := (psi_v r (ch k.val x y)).2.2.2; rw [c1, c2] at this; exact this
theorem SJ_D (r : α) (k : Fin 4) (s : α) (c : Fin 3) {x y : α} (hC : C r (za k x y) (zb k x y) ≠ 0) : JD (SJ r k.val s c) x y := by
  obtain ⟨h1, h2⟩ := chD k.val x y
  obtain ⟨⟨p1, p2, p3⟩, p4⟩ := psiD r (ab := ch k.val) h1 h2
  obtain ⟨⟨s1, s2, s3⟩, s4⟩ := sphD (ab := ch k.val) h1 h2
  have hC' : (nd r k.val x y).2.v ≠ 0 := by rw [nd_den]; exact hC
  have hS := sph_den k x y
  have M := monF_D (s1.div s4 hS) (s2.div s4 hS) (s3.div s4 hS)
  have L : ∀ i, JD (lj i k.val) x y := fun i => linJ_D (corrM.getD i []) M
  refine totD s ?_ (L _) (L _) (L _)
  match c with
  | 0 => exact p1.div p4 hC'
  | 1 => exact p2.div p4 hC'
  | 2 => exact p3.div p4 hC'
theorem linJ0_v : ∀ (cs : List Int) (ms : List (J α)), (linJ0 cs ms).v = linV0 cs (ms.map J.v)
  | [], _ => by unfold linJ0 linV0; rfl
  | c :: cs, [] => by unfold linJ0 linV0; rfl
  | c :: cs, m :: ms => by
    have ih := linJ0_v cs ms
    unfold linJ0; simp only [List.map_cons]; unfold linV0
    split
    · exact ih
    · rw [← ih]; rfl
theorem linJ_v (cs : List Int) (ms : List (J α)) : (linJ cs ms).v = linV cs (ms.map J.v) := by unfold linV; rw [← linJ0_v]; rfl
theorem SJ_v (r : α) (k : Fin 4) (s : α) (c : Fin 3) (x y : α) : (SJ r k.val s c x y).v = Spec.S r k s x y c := by
  obtain ⟨p1, p2, p3⟩ := pj_v r k x y
  obtain ⟨s1, s2, s3⟩ := sj_v k x y
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩⟩ := corr_v (sph (za k x y) (zb k x y))
  have L : ∀ i, (lj i k.val x y).v = linV (corrM.getD i []) (monV (sph (za k x y) (zb k x y) 0) (sph (za k x y) (zb k x y) 1) (sph (za k x y) (zb k x y) 2)) := by
    intro i; unfold lj; rw [linJ_v, ← s1, ← s2, ← s3]; rfl
  unfold SJ totJ Spec.S Spec.P cub3; simp only [L]
  match c with
  | 0 => rw [← p1, ← a1, ← b1, ← c1]; rfl
  | 1 => rw [← p2, ← a2, ← b2, ← c2]; rfl
  | 2 => rw [← p3, ← a3, ← b3, ← c3]; rfl
/-- the entries of SJ are the entries of `cubs`, combined with powers of s -/
theorem SJ_cub (r : α) (k : Nat) (s : α) (c : Fin 3) (x y : α) :
    (SJ r k s c x y).d5 = ⟨ev5 s D5.x (cq c (cubA r k x y)), ev5 s D5.y (cq c (cubA r k x y)), ev5 s D5.xx (cq c (cubA r k x y)),
      ev5 s D5.xy (cq c (cubA r k x y)), ev5 s D5.yy (cq c (cubA r k x y))⟩ := by
  have L : ∀ i, linD (corrM.getD i []) ((monos (sj k x y).1 (sj k x y).2.1 (sj k x y).2.2).map J.d5) = (lj i k x y).d5 := fun i => linJ_d5 _ _
  match c with
  | 0 => unfold cubA cubs cq ev5; simp only [L]; rfl
  | 1 => unfold cubA cubs cq ev5; simp only [L]; rfl
  | 2 => unfold cubA cubs cq ev5; simp only [L]; rfl

theorem hx_pos (k : Fin 4) : (0:α) < hx k := by
  match k with
  | 0 => show (0:α) < 1/4; grind
  | 1 => show (0:α) < 1/4; grind
  | 2 => show (0:α) < 1/2; grind
  | 3 => show (0:α) < 1/2; grind
theorem hy_pos (k : Fin 4) : (0:α) < hy k := by
  match k with
  | 0 => show (0:α) < 1/2; grind
  | 1 => show (0:α) < 1/2; grind
  | 2 => show (0:α) < 1; grind
  | 3 => show (0:α) < 1; grind
/-- Spec's partial derivatives are the computed ones, if C has no zero on the rectangle -/
theorem partials_eq {r : α} (d : Partials r) (k : Fin 4) (hC : ∀ x y, InRect k x y → C r (za k x y) (zb k x y) ≠ 0) (s : α) :
    ∀ x y, InRect k x y → ∀ c, d.x k s x y c = ev5 s D5.x (cq c (cubA r k.val x y)) ∧ d.y k s x y c = ev5 s D5.y (cq c (cubA r k.val x y)) ∧
      d.xx k s x y c = ev5 s D5.xx (cq c (cubA r k.val x y)) ∧ d.xy k s x y c = ev5 s D5.xy (cq c (cubA r k.val x y)) ∧
      d.yy k s x y c = ev5 s D5.yy (cq c (cubA r k.val x y)) := by
  have px := hx_pos (α := α) k; have py := hy_pos (α := α) k
  have ex : ∀ x y, InRect k x y → ∀ c, d.x k s x y c = (SJ r k.val s c x y).x := by
    intro x y h c
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact HasD_inj (lo := cx k - hx k) (hi := cx k + hx k) (by grind) h1 h2 (fun t _ _ => (SJ_v r k s c t y).symm) (d.hx k s x y c ⟨h1, h2, h3, h4⟩ (hC _ _ ⟨h1, h2, h3, h4⟩)) (SJ_D r k s c (hC _ _ ⟨h1, h2, h3, h4⟩)).dx
  have ey : ∀ x y, InRect k x y → ∀ c, d.y k s x y c = (SJ r k.val s c x y).y := by
    intro x y h c
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact HasD_inj (lo := -hy k) (hi := hy k) (by grind) h3 h4 (fun t _ _ => (SJ_v r k s c x t).symm) (d.hy k s x y c ⟨h1, h2, h3, h4⟩ (hC _ _ ⟨h1, h2, h3, h4⟩)) (SJ_D r k s c (hC _ _ ⟨h1, h2, h3, h4⟩)).dy
  intro x y h c
  have cb := SJ_cub r k.val s c x y
  have q1 := congrArg D5.x cb; have q2 := congrArg D5.y cb; have q3 := congrArg D5.xx cb; have q4 := congrArg D5.xy cb; have q5 := congrArg D5.yy cb
  have J := SJ_D r k s c (hC _ _ h)
  have H1 := d.hxx k s x y c h (hC _ _ h); have H2 := d.hxy k s x y c h (hC _ _ h); have H3 := d.hyy k s x y c h (hC _ _ h)
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨(ex x y ⟨h1, h2, h3, h4⟩ c).trans q1, (ey x y ⟨h1, h2, h3, h4⟩ c).trans q2, Eq.trans ?_ q3, Eq.trans ?_ q4, Eq.trans ?_ q5⟩
  · exact HasD_inj (lo := cx k - hx k) (hi := cx k + hx k) (by grind) h1 h2 (fun t a b => ex t y ⟨a, b, h3, h4⟩ c) H1 J.dxx
  · exact HasD_inj (lo := -hy k) (hi := hy k) (by grind) h3 h4 (fun t a b => ex x t ⟨h1, h2, a, b⟩ c) H2 J.dxy
  · exact HasD_inj (lo := -hy k) (hi := hy k) (by grind) h3 h4 (fun t a b => ey x t ⟨h1, h2, a, b⟩ c) H3 J.dyy
end Cert
