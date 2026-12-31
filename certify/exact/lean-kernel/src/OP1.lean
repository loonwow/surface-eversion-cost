/- Soundness of the checker for the one-formula path (One.lean): the same steps as SP, SE, SW, JB and FI, with the new surface. -/
import SP
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {σ : α}

/-! ## the surface -/
/-- 6 (Y, X, -Z) -/
def B6 (p : Vec α) : Vec α
  | 0 => 6 * p 1
  | 1 => 6 * p 0
  | 2 => -6 * p 2
theorem b_v (p : Vec α) : linV (bM.getD 0 []) (monV (p 0) (p 1) (p 2)) = B6 p 0 ∧ linV (bM.getD 1 []) (monV (p 0) (p 1) (p 2)) = B6 p 1 ∧
    linV (bM.getD 2 []) (monV (p 0) (p 1) (p 2)) = B6 p 2 := by
  have z0 : ((0:Int):α) = 0 := Ring.intCast_zero
  refine ⟨?_, ?_, ?_⟩ <;>
  · unfold B6
    simp only [bM, List.getD_cons_zero, List.getD_cons_succ, monV, linV, linV0, z0, c1', P_zero, P16, reduceIte, Int.reduceEq, Int.reduceNeg, Ring.intCast_neg, Ring.intCast_ofNat]
    generalize p 0 = X; generalize p 1 = Y; generalize p 2 = Z
    grind
theorem O_eq (r3 : α) (k : Fin 4) (s x y : α) (c : Fin 3) :
    O r3 k s x y c = (1 - s^2) * Spec.S r3 k (3/2 * s) x y c + s^5 * B6 (sph (za k x y) (zb k x y)) c := by
  unfold O Spec.S
  match c with
  | 0 | 1 | 2 => simp only [Flip, B6]; grind
/-- value at s of a polynomial with coefficients f(q_i) -/
def evD (s : α) (f : D5 α → α) : List (D5 α) → α
  | [] => 0
  | q :: qs => f q + s * evD s f qs
section
attribute [local instance] arA
def cubO (r : α) (k : Nat) (x y : α) : T3 α := ocubs (pj r k x y) (sj k x y)
def bj (i k : Nat) (x y : α) : J α := linJ (bM.getD i []) (monos (sj k x y).1 (sj k x y).2.1 (sj k x y).2.2)
def lc (p q a b : α) : α := p * a + q * b
def lcJ (p q : α) (a b : J α) : J α := ⟨lc p q a.v b.v, lc p q a.x b.x, lc p q a.y b.y, lc p q a.xx b.xx, lc p q a.xy b.xy, lc p q a.yy b.yy⟩
def OJ (r : α) (k : Nat) (s : α) (c : Fin 3) (x y : α) : J α := lcJ (1 - s^2) (s^5) (SJ r k (3/2 * s) c x y) (bj c.val k x y)
end
theorem lcD (p q : α) {a b : α → α} {a' b' x : α} (h1 : HasD a a' x) (h2 : HasD b b' x) : HasD (fun s => lc p q (a s) (b s)) (lc p q a' b') x := by
  unfold lc; exact (h1.smul p).add (h2.smul q)
theorem lcJD (p q : α) {a b : α → α → J α} {x y : α} (h1 : JD a x y) (h2 : JD b x y) : JD (fun x y => lcJ p q (a x y) (b x y)) x y :=
  ⟨lcD p q h1.dx h2.dx, lcD p q h1.dy h2.dy, lcD p q h1.dxx h2.dxx, lcD p q h1.dxy h2.dxy, lcD p q h1.dyy h2.dyy⟩
theorem OJ_D (r : α) (k : Fin 4) (s : α) (c : Fin 3) {x y : α} (hC : C r (za k x y) (zb k x y) ≠ 0) : JD (OJ r k.val s c) x y := by
  obtain ⟨h1, h2⟩ := chD k.val x y
  obtain ⟨⟨s1, s2, s3⟩, s4⟩ := sphD (ab := ch k.val) h1 h2
  have hS := sph_den k x y
  have M := monF_D (s1.div s4 hS) (s2.div s4 hS) (s3.div s4 hS)
  exact lcJD _ _ (SJ_D r k (3/2 * s) c hC) (linJ_D (bM.getD c.val []) M)
theorem OJ_v (r : α) (k : Fin 4) (s : α) (c : Fin 3) (x y : α) : (OJ r k.val s c x y).v = Spec.O r k s x y c := by
  obtain ⟨s1, s2, s3⟩ := sj_v k x y
  obtain ⟨a1, a2, a3⟩ := b_v (sph (za k x y) (zb k x y))
  have L : ∀ i, (bj i k.val x y).v = linV (bM.getD i []) (monV (sph (za k x y) (zb k x y) 0) (sph (za k x y) (zb k x y) 1) (sph (za k x y) (zb k x y) 2)) := by
    intro i; unfold bj; rw [linJ_v, ← s1, ← s2, ← s3]; rfl
  show lc _ _ (SJ r k.val (3/2 * s) c x y).v (bj c.val k.val x y).v = _
  rw [O_eq]; unfold lc; rw [SJ_v, L]
  match c with
  | 0 => rw [← a1]; rfl
  | 1 => rw [← a2]; rfl
  | 2 => rw [← a3]; rfl
theorem one_ev (s a b c d q : α) :
    a + s * (b * ((3:Int):α) * P 1 + s * ((c * ((9:Int):α) * P 2 - a) + s * ((d * ((27:Int):α) * P 3 - b * ((3:Int):α) * P 1) +
      s * (c * ((9:Int):α) * P 2 * ((-1:Int):α) * P 0 + s * ((q - d * ((27:Int):α) * P 3) + s * 0))))) = lc (1 - s^2) (s^5) (cub3 (3/2 * s) a b c d) q := by
  rw [show ((3:Int):α) = 3 from Ring.intCast_ofNat 3, show ((9:Int):α) = 9 from Ring.intCast_ofNat 9, show ((27:Int):α) = 27 from Ring.intCast_ofNat 27,
    show ((-1:Int):α) = -1 by rw [Ring.intCast_neg, Ring.intCast_one], P_zero, P1, P2, P3]
  unfold cub3 lc; grind
theorem OJ_cub (r : α) (k : Nat) (s : α) (c : Fin 3) (x y : α) :
    (OJ r k s c x y).d5 = (match c with
      | 0 => ⟨evD s D5.x (cubO r k x y).1, evD s D5.y (cubO r k x y).1, evD s D5.xx (cubO r k x y).1, evD s D5.xy (cubO r k x y).1, evD s D5.yy (cubO r k x y).1⟩
      | 1 => ⟨evD s D5.x (cubO r k x y).2.1, evD s D5.y (cubO r k x y).2.1, evD s D5.xx (cubO r k x y).2.1, evD s D5.xy (cubO r k x y).2.1, evD s D5.yy (cubO r k x y).2.1⟩
      | 2 => ⟨evD s D5.x (cubO r k x y).2.2, evD s D5.y (cubO r k x y).2.2, evD s D5.xx (cubO r k x y).2.2, evD s D5.xy (cubO r k x y).2.2, evD s D5.yy (cubO r k x y).2.2⟩) := by
  have L : ∀ i, @linD α arA (bM.getD i []) ((@monos α arA (sj k x y).1 (sj k x y).2.1 (sj k x y).2.2).map J.d5) = (bj i k x y).d5 := fun i => linJ_d5 _ _
  have H : ∀ (c0 : Cub α) (qq : J α) (s1 : J α), s1.d5 = ⟨ev5 (3/2 * s) D5.x c0, ev5 (3/2 * s) D5.y c0, ev5 (3/2 * s) D5.xx c0, ev5 (3/2 * s) D5.xy c0, ev5 (3/2 * s) D5.yy c0⟩ →
      (lcJ (1 - s^2) (s^5) s1 qq).d5 = ⟨evD s D5.x (@oneOf α arA c0 qq.d5), evD s D5.y (@oneOf α arA c0 qq.d5), evD s D5.xx (@oneOf α arA c0 qq.d5),
        evD s D5.xy (@oneOf α arA c0 qq.d5), evD s D5.yy (@oneOf α arA c0 qq.d5)⟩ := by
    intro c0 qq s1 h
    have q1 := congrArg D5.x h; have q2 := congrArg D5.y h; have q3 := congrArg D5.xx h; have q4 := congrArg D5.xy h; have q5 := congrArg D5.yy h
    show D5.mk _ _ _ _ _ = _
    refine (D5.mk.injEq ..).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (congrArg (fun z => lc (1 - s^2) (s^5) z qq.x) q1).trans (one_ev s _ _ _ _ _).symm
    · exact (congrArg (fun z => lc (1 - s^2) (s^5) z qq.y) q2).trans (one_ev s _ _ _ _ _).symm
    · exact (congrArg (fun z => lc (1 - s^2) (s^5) z qq.xx) q3).trans (one_ev s _ _ _ _ _).symm
    · exact (congrArg (fun z => lc (1 - s^2) (s^5) z qq.xy) q4).trans (one_ev s _ _ _ _ _).symm
    · exact (congrArg (fun z => lc (1 - s^2) (s^5) z qq.yy) q5).trans (one_ev s _ _ _ _ _).symm
  have h := H _ (bj c.val k x y) _ (SJ_cub r k (3/2 * s) c x y)
  match c with
  | 0 => unfold cubO ocubs; simp only [L]; exact h
  | 1 => unfold cubO ocubs; simp only [L]; exact h
  | 2 => unfold cubO ocubs; simp only [L]; exact h
/-- the derivative vectors computed from the polynomials in s -/
def dvecO (f : D5 α → α) (q : T3 α) (s : α) : Vec α
  | 0 => evD s f q.1
  | 1 => evD s f q.2.1
  | 2 => evD s f q.2.2
theorem partials_eqO {r : α} (d : PartialsOf r (O r)) (k : Fin 4) (hC : ∀ x y, InRect k x y → C r (za k x y) (zb k x y) ≠ 0) (s : α) :
    ∀ x y, InRect k x y → d.x k s x y = dvecO D5.x (cubO r k.val x y) s ∧ d.y k s x y = dvecO D5.y (cubO r k.val x y) s ∧
      d.xx k s x y = dvecO D5.xx (cubO r k.val x y) s ∧ d.xy k s x y = dvecO D5.xy (cubO r k.val x y) s ∧ d.yy k s x y = dvecO D5.yy (cubO r k.val x y) s := by
  have px := hx_pos (α := α) k; have py := hy_pos (α := α) k
  have ex : ∀ x y, InRect k x y → ∀ c, d.x k s x y c = (OJ r k.val s c x y).x := by
    intro x y h c
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact HasD_inj (lo := cx k - hx k) (hi := cx k + hx k) (by grind) h1 h2 (fun t _ _ => (OJ_v r k s c t y).symm) (d.hx k s x y c ⟨h1, h2, h3, h4⟩ (hC _ _ ⟨h1, h2, h3, h4⟩)) (OJ_D r k s c (hC _ _ ⟨h1, h2, h3, h4⟩)).dx
  have ey : ∀ x y, InRect k x y → ∀ c, d.y k s x y c = (OJ r k.val s c x y).y := by
    intro x y h c
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact HasD_inj (lo := -hy k) (hi := hy k) (by grind) h3 h4 (fun t _ _ => (OJ_v r k s c x t).symm) (d.hy k s x y c ⟨h1, h2, h3, h4⟩ (hC _ _ ⟨h1, h2, h3, h4⟩)) (OJ_D r k s c (hC _ _ ⟨h1, h2, h3, h4⟩)).dy
  intro x y h
  have h0 := h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have exx : ∀ c, d.xx k s x y c = (OJ r k.val s c x y).xx := fun c =>
    HasD_inj (lo := cx k - hx k) (hi := cx k + hx k) (by grind) h1 h2 (fun t a b => ex t y ⟨a, b, h3, h4⟩ c) (d.hxx k s x y c h0 (hC _ _ h0)) (OJ_D r k s c (hC _ _ h0)).dxx
  have exy : ∀ c, d.xy k s x y c = (OJ r k.val s c x y).xy := fun c =>
    HasD_inj (lo := -hy k) (hi := hy k) (by grind) h3 h4 (fun t a b => ex x t ⟨h1, h2, a, b⟩ c) (d.hxy k s x y c h0 (hC _ _ h0)) (OJ_D r k s c (hC _ _ h0)).dxy
  have eyy : ∀ c, d.yy k s x y c = (OJ r k.val s c x y).yy := fun c =>
    HasD_inj (lo := -hy k) (hi := hy k) (by grind) h3 h4 (fun t a b => ey x t ⟨h1, h2, a, b⟩ c) (d.hyy k s x y c h0 (hC _ _ h0)) (OJ_D r k s c (hC _ _ h0)).dyy
  refine ⟨funext fun c => (ex x y h0 c).trans ?_, funext fun c => (ey x y h0 c).trans ?_, funext fun c => (exx c).trans ?_, funext fun c => (exy c).trans ?_, funext fun c => (eyy c).trans ?_⟩
  · have := congrArg D5.x (OJ_cub r k.val s c x y); match c with | 0 | 1 | 2 => exact this
  · have := congrArg D5.y (OJ_cub r k.val s c x y); match c with | 0 | 1 | 2 => exact this
  · have := congrArg D5.xx (OJ_cub r k.val s c x y); match c with | 0 | 1 | 2 => exact this
  · have := congrArg D5.xy (OJ_cub r k.val s c x y); match c with | 0 | 1 | 2 => exact this
  · have := congrArg D5.yy (OJ_cub r k.val s c x y); match c with | 0 | 1 | 2 => exact this

def gSO (q : T3 α) (s : α) : α :=
  let px := dvecO D5.x q s; let py := dvecO D5.y q s
  Spec.dot px px * Spec.dot py py - Spec.dot px py ^ 2
def MSO (q : T3 α) (s : α) : α :=
  let px := dvecO D5.x q s; let py := dvecO D5.y q s; let n := Spec.cross px py
  Spec.dot px px * Spec.dot (dvecO D5.yy q s) n - 2 * Spec.dot px py * Spec.dot (dvecO D5.xy q s) n + Spec.dot py py * Spec.dot (dvecO D5.xx q s) n
def cX (c : Cell) (u : α) : α := ((c.x : α) + u) * P c.kx
def cY (c : Cell) (v : α) : α := ((c.y : α) + v) * P c.ky
end Cert
