/- Soundness of the checker for the one-formula path (One.lean): the same steps as SP, SE, SW, JB and FI, with the new surface. -/
import LP
import One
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
    simp only [bM, List.getD_cons_zero, List.getD_cons_succ, monV, linV, z0, c1', P_zero, P16, reduceIte, Int.reduceEq, Int.reduceNeg, Ring.intCast_neg, Ring.intCast_ofNat]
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

/-! ## polynomials in sigma -/
theorem recP_ev (m h : Int) (σ : α) (f : D5 α → α) : ∀ l : List (D5 α), evL σ (@recP α arA m h f l) = evD (sOf m h σ) f l
  | [] => by unfold recP evD; rfl
  | q :: qs => by
    unfold recP evD; simp only
    rw [evl_add, evl_add, ev_sc]
    have e1 : evL σ [f q] = f q := by show f q + σ * 0 = f q; grind
    have e2 : evL σ (@zr α arA :: @scL α arA (@recP α arA m h f qs) h 20) = σ * (evL σ (@recP α arA m h f qs) * (h:α) * P 20) := by
      show @zr α arA + σ * evL σ (@scL α arA _ h 20) = _; rw [zr0, ev_sc]; grind
    rw [e1, e2, recP_ev m h σ f qs]; unfold sOf; grind
def gSO (q : T3 α) (s : α) : α :=
  let px := dvecO D5.x q s; let py := dvecO D5.y q s
  Spec.dot px px * Spec.dot py py - Spec.dot px py ^ 2
def MSO (q : T3 α) (s : α) : α :=
  let px := dvecO D5.x q s; let py := dvecO D5.y q s; let n := Spec.cross px py
  Spec.dot px px * Spec.dot (dvecO D5.yy q s) n - 2 * Spec.dot px py * Spec.dot (dvecO D5.xy q s) n + Spec.dot py py * Spec.dot (dvecO D5.xx q s) n
theorem gMP_ev (m h : Int) (σ : α) (q : T3 α) : evL σ (@gMP α arA m h q).1 = gSO q (sOf m h σ) ∧ evL σ (@gMP α arA m h q).2 = MSO q (sOf m h σ) := by
  have V : ∀ f, vecL ⟨@recP α arA m h f q.1, @recP α arA m h f q.2.1, @recP α arA m h f q.2.2⟩ σ = dvecO f q (sOf m h σ) := by
    intro f; funext c
    match c with
    | 0 => exact recP_ev m h σ f _
    | 1 => exact recP_ev m h σ f _
    | 2 => exact recP_ev m h σ f _
  unfold gMP; simp only
  constructor
  · rw [sq_ev, cross_ev, V, V, lag]; rfl
  · rw [evl_add, ev_sub, ev_sc, ev_mul, ev_mul, ev_mul, sq_ev, sq_ev, dot_ev, dot_ev, dot_ev, dot_ev, cross_ev, V, V, V, V, V]
    show _ - _ * ((2:Int):α) * P 0 + _ = _
    rw [dbl0]; unfold MSO; simp only; grind

/-! ## one cell -/
section
variable {u v : α} (hu : Bd u 1) (hv : Bd v 1)
attribute [local instance] arA
attribute [local irreducible] F.add F.sub F.mul F.mulB F.neg F.sc F.cst F.crush En F.affu F.affv inverse
structure TR (u v : α) (a : T3 F) (b : T3 α) : Prop where
  h1 : L2 (DR u v) a.1 b.1
  h2 : L2 (DR u v) a.2.1 b.2.1
  h3 : L2 (DR u v) a.2.2 b.2.2
include hu hv
theorem scDR {a : D5 F} {x : D5 α} (h : DR u v a x) (k j : Int) : DR u v (a.sc k j) (x.sc k j) :=
  ⟨Esc hu hv h.ex k j, Esc hu hv h.ey k j, Esc hu hv h.exx k j, Esc hu hv h.exy k j, Esc hu hv h.eyy k j⟩
theorem oneR {a : Cub F} {b : Cub α} {q : D5 F} {q' : D5 α} (h : QR u v a b) (k : DR u v q q') : L2 (DR u v) (oneOf a q) (oneOf b q') := by
  have a1 := scDR hu hv h.h1 3 1; have a2 := scDR hu hv h.h2 9 2; have a3 := scDR hu hv h.h3 27 3
  exact .cons h.h0 (.cons a1 (.cons (subDR hu hv a2 h.h0) (.cons (subDR hu hv a3 a1) (.cons (scDR hu hv a2 (-1) 0) (.cons (subDR hu hv k a3) .nil)))))
theorem ocubsR {p q : J F × J F × J F} {p' q' : J α × J α × J α} (h : R3 u v p p') (k : R3 u v q q') : TR u v (ocubs p q) (ocubs p' q') := by
  have m := mapD5 hu hv (monosR hu hv k.h1 k.h2 k.h3)
  have c := cubsR hu hv h k
  exact ⟨oneR hu hv c.h1 (linDR hu hv _ m), oneR hu hv c.h2 (linDR hu hv _ m), oneR hu hv c.h3 (linDR hu hv _ m)⟩
theorem recPR (m h : Int) {fF : D5 F → F} {fα : D5 α → α} (hf : Sel fF fα) : ∀ {q : List (D5 F)} {c : List (D5 α)}, L2 (DR u v) q c → LR u v (recP m h fF q) (recP m h fα c)
  | _, _, .nil => by unfold recP; exact .nil
  | _, _, .cons h1 hs => by
    have ih := recPR m h hf hs
    unfold recP; simp only
    exact addLR hu hv (.cons (hf _ _ _ _ h1) .nil) (addLR hu hv (scLR hu hv m 20 ih) (.cons Ezr (scLR hu hv h 20 ih)))
theorem gMPR (m h : Int) {c : T3 F} {d : T3 α} (hc : TR u v c d) : LR u v (gMP m h c).1 (gMP m h d).1 ∧ LR u v (gMP m h c).2 (gMP m h d).2 := by
  have V : ∀ {fF : D5 F → F} {fα : D5 α → α}, Sel fF fα → VR u v ⟨recP m h fF c.1, recP m h fF c.2.1, recP m h fF c.2.2⟩
      ⟨recP m h fα d.1, recP m h fα d.2.1, recP m h fα d.2.2⟩ := fun hf =>
    ⟨recPR hu hv m h hf hc.h1, recPR hu hv m h hf hc.h2, recPR hu hv m h hf hc.h3⟩
  have px := V sx; have py := V sy; have pxx := V sxx; have pxy := V sxy; have pyy := V syy
  have n := crossVR hu hv px py
  exact ⟨sqVR hu hv n, addLR hu hv (subLR hu hv (mulLR hu hv 0 (sqVR hu hv px) (dotVR hu hv pyy n))
    (scLR hu hv 2 0 (mulLR hu hv 0 (dotVR hu hv px py) (dotVR hu hv pxy n)))) (mulLR hu hv 0 (sqVR hu hv py) (dotVR hu hv pxx n))⟩
omit hu hv in
attribute [-instance] arA in
theorem cellCubO_sound {u v r : α} (hu : Bd u 1) (hv : Bd v 1) (hr : 0 ≤ r) (hr2 : r ^ 2 = 3) {c : Cell} {q : T3 F}
    (h : cellCubO c = some q) : (nd r c.ch (cX c u) (cY c v)).2.v ≠ 0 ∧ TR u v q (cubO r c.ch (cX c u) (cY c v)) := by
  have c1 : En u v (Ar.cst 1 0 : F) (@Ar.cst α arA 1 0) := Ecst 1 0
  have z1 : En u v (zr : F) (@zr α arA) := Ezr
  have X : JR u v ⟨F.affu c.x c.kx, Ar.cst 1 0, zr, zr, zr, zr⟩ (bx (cX c u)) := ⟨affu_sound hu c.x c.kx, c1, z1, z1, z1, z1⟩
  have Y : JR u v ⟨F.affv c.y c.ky, zr, Ar.cst 1 0, zr, zr, zr⟩ (by' (cY c v)) := ⟨affv_sound hv c.y c.ky, z1, c1, z1, z1, z1⟩
  obtain ⟨a1, a2⟩ := chartR hu hv c.ch X Y
  obtain ⟨p1, p2⟩ := psiR hu hv (r3_sound hr hr2) a1 a2
  obtain ⟨s1, s2⟩ := sphR hu hv a1 a2
  unfold cellCubO at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨i, hi, k, hk, h⟩ := h
  have i1 := inverse_sound hu hv p2.e hi
  have k1 := inverse_sound hu hv s2.e hk
  cases h
  refine ⟨i1.1, ?_⟩
  exact ocubsR hu hv ⟨p1.h1.div hu hv p2 i1.2, p1.h2.div hu hv p2 i1.2, p1.h3.div hu hv p2 i1.2⟩
    ⟨s1.h1.div hu hv s2 k1.2, s1.h2.div hu hv s2 k1.2, s1.h3.div hu hv s2 k1.2⟩
end
theorem cellOutO_ok {i : Nat} {m h tol : Int} {c : Cell} {o : Out} (e : cellOutO i m h tol c = .ok o) :
    ∃ q p, cellCubO c = some q ∧ cellTail i tol c.kx c.ky (gMP m h q).1 (gMP m h q).2 p = some o := by
  unfold cellOutO at e; split at e
  · cases e
  · rename_i q hq; simp only at e; split at e
    · rename_i o' ho; cases e; exact ⟨q, _, hq, ho⟩
    · cases e

/-! ## one stretch -/
def AccO (i : Nat) (m h tol : Int) (n : Nat) (o : Fin 4 → Out) : Prop := ∀ k : Fin 4, sweep (cellOutO i m h tol) n (roots.getD k.val default) = some (o k)
section
variable {r : α} (hr : 0 ≤ r) (hr2 : r ^ 2 = 3)
include hr hr2
theorem pt_okO {i : Nat} (hi : i ≤ 2) {m h tol : Int} {n : Nat} {o : Fin 4 → Out} (H : AccO i m h tol n o) (hs : Bd σ 1) (k : Fin 4) (x y : α) (hR : InRect k x y) :
    C r (za k x y) (zb k x y) ≠ 0 ∧ 0 < gSO (cubO r k.val x y) (sOf m h σ) := by
  obtain ⟨u, v, hu, hv, e1, e2⟩ := root_surj k hR
  have := sweep_pt (α := α) (f := cellOutO i m h tol) (k := k) (Q := fun x y => C r (za k x y) (zb k x y) ≠ 0 ∧ 0 < gSO (cubO r k.val x y) (sOf m h σ))
    (fun c o hc ho u v hu hv => by
      obtain ⟨q, p, hq, ht⟩ := cellOutO_ok ho
      obtain ⟨a1, a2⟩ := cellCubO_sound hu hv hr hr2 hq
      rw [hc.1] at a1 a2
      obtain ⟨b1, b2⟩ := gMPR hu hv m h a2
      obtain ⟨t1, t2, _⟩ := cellTail_some ht
      have G := (cell_pt hu hv hs hi b1 b2 t1 t2 c.kx c.ky).1
      rw [(gMP_ev m h σ _).1] at G
      rw [nd_den] at a1
      exact ⟨a1, G⟩) n _ _ (root_in k) (H k) u v hu hv
  rw [e1, e2] at this; exact this
end
theorem dvec_eqO {r : α} (d : PartialsOf r (O r)) (k : Fin 4) (hC : ∀ x y, InRect k x y → C r (za k x y) (zb k x y) ≠ 0) (s : α) {x y : α} (h : InRect k x y) :
    g d k s x y = gSO (cubO r k.val x y) s ∧ M d k s x y = MSO (cubO r k.val x y) s := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := partials_eqO d k hC s x y h
  unfold g M E1 F1 G1 normal; rw [e1, e2, e3, e4, e5]; exact ⟨rfl, rfl⟩
/-- sigma polynomials of g and M at a point -/
def glO (r : α) (k : Nat) (m h : Int) (x y : α) : List α := (@gMP α arA m h (cubO r k x y)).1
def MlO (r : α) (k : Nat) (m h : Int) (x y : α) : List α := (@gMP α arA m h (cubO r k x y)).2
def WatO (rt : α → α) (i : Nat) (r : α) (k : Nat) (m h : Int) (x y σ : α) : α :=
  Wi i (evL σ (MlO r k m h x y)) (evL σ (@dL α arA (MlO r k m h x y))) (evL σ (@dL α arA (@dL α arA (MlO r k m h x y))))
    (evL σ (@dL α arA (glO r k m h x y))) (evL σ (@dL α arA (@dL α arA (glO r k m h x y)))) (rt (evL σ (glO r k m h x y))) (evL σ (glO r k m h x y))⁻¹
section
variable {r : α} (d : PartialsOf r (O r)) {rt : α → α} (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1) (k : Fin 4)
  (hC : ∀ x y, InRect k x y → C r (za k x y) (zb k x y) ≠ 0) (m h : Int) {x y : α} (hR : InRect k x y)
include hrt hC hR
theorem w0O : 4 * Spec.h d k (sOf m h σ) x y rt = WatO rt 0 r k.val m h x y σ := by
  obtain ⟨e1, e2⟩ := dvec_eqO d k hC (sOf m h σ) hR
  unfold WatO Wi glO MlO Spec.h; rw [ite_eq_left (show (0:Nat) = 0 from rfl), (gMP_ev m h σ _).1, (gMP_ev m h σ _).2, e1, e2]; grind
theorem w1O (hh : 0 < h) (h0 : 0 < gSO (cubO r k.val x y) (sOf m h σ)) {a : α} (H : HasD (fun t => Spec.h d k t x y rt) a (sOf m h σ)) :
    4 * hw h * a = WatO rt 1 r k.val m h x y σ := by
  have A := (chain hh H).smul 4
  have B := W_d1 hrt (dL_D σ (MlO r k.val m h x y)) (dL_D σ (glO r k.val m h x y)) (by unfold glO; rw [(gMP_ev m h σ _).1]; exact h0)
  have E := HasD_inj (lo := σ) (hi := σ + 1) (by have := OrderedRing.zero_lt_one (R := α); grind) (by grind) (by have := OrderedRing.zero_lt_one (R := α); grind)
    (fun t _ _ => (w0O (σ := t) d hrt k hC m h hR).trans (by unfold WatO Wi; rw [ite_eq_left (show (0:Nat) = 0 from rfl)])) A B
  unfold WatO; rw [Wi1, ← E]; grind
theorem w2O (hh : 0 < h) (h0 : ∀ τ : α, Bd τ 1 → 0 < gSO (cubO r k.val x y) (sOf m h τ)) {h1 : α → α} {b : α}
    (H : ∀ τ : α, Bd τ 1 → HasD (fun t => Spec.h d k t x y rt) (h1 (sOf m h τ)) (sOf m h τ)) (hs : Bd σ 1) (H2 : HasD h1 b (sOf m h σ)) :
    4 * (hw h * hw h) * b = WatO rt 2 r k.val m h x y σ := by
  have A := (chain hh H2).smul (4 * hw h)
  have B := W_d2 hrt (M := fun t => evL t (MlO r k.val m h x y)) (g := fun t => evL t (glO r k.val m h x y))
    (M1 := fun t => evL t (@dL α arA (MlO r k.val m h x y))) (g1 := fun t => evL t (@dL α arA (glO r k.val m h x y)))
    (dL_D σ (MlO r k.val m h x y)) (dL_D σ (glO r k.val m h x y)) (dL_D σ _) (dL_D σ _) (by show 0 < evL σ _; unfold glO; rw [(gMP_ev m h σ _).1]; exact h0 σ hs)
  have E := HasD_inj (lo := -1) (hi := 1) (by have := OrderedRing.zero_lt_one (R := α); grind) hs.1 hs.2
    (fun t t1 t2 => (w1O (σ := t) d hrt k hC m h hR hh (h0 t ⟨t1, t2⟩) (H t ⟨t1, t2⟩)).trans (by unfold WatO; rw [Wi1])) A B
  unfold WatO; try simp only at E
  rw [← E]; grind
end
theorem lower_sound (hs : Bd σ 1) {o : Out} {X : α} (H : OutOK σ o X) : P 50 * (o.lower : α) ≤ X := by
  obtain ⟨ps, w, b⟩ := H
  have T : ∀ {l h : List Int} {p : List α}, Wn l h p → Bd (evL σ p) (P 50 * (maxAbs l h : α)) := by
    intro l h p w
    induction w with
    | nil => unfold evL maxAbs; rw [Ring.intCast_zero]; exact Bd.zero.mono (by grind)
    | @cons l h p ls hs' ps a b c ih =>
      unfold evL maxAbs; rw [Ring.intCast_add]
      have m1 := cast_le (α := α) (show (h : Int) ≤ ((max l.natAbs h.natAbs : Nat) : Int) by omega)
      have m2 := cast_le (α := α) (show -((max l.natAbs h.natAbs : Nat) : Int) ≤ l by omega)
      rw [Ring.intCast_neg] at m2
      have n1 := OrderedRing.mul_le_mul_of_nonneg_left m1 (Pn (α := α) 50); have n2 := OrderedRing.mul_le_mul_of_nonneg_left m2 (Pn (α := α) 50)
      have H : Bd p (P 50 * (((max l.natAbs h.natAbs : Nat) : Int) : α)) := ⟨by grind, by grind⟩
      exact (H.add (hs.mul ih)).mono (by grind)
  unfold Out.lower; rw [Ring.intCast_sub, Ring.intCast_sub]
  obtain ⟨b2, _⟩ := b
  revert w b2
  generalize o.lo = lo; generalize o.hi = hi
  intro w b2
  cases w with
  | nil => have e : evL σ ([] : List α) = 0 := rfl
           rw [e] at b2
           have : ((List.headD [] 0 : Int) : α) = 0 := Ring.intCast_zero
           have : ((maxAbs [] [] : Int) : α) = 0 := Ring.intCast_zero
           simp only [List.headD, List.tail]; grind
  | @cons l h p ls hs' ps a b c =>
    have := T c
    obtain ⟨t1, t2⟩ := hs.mul this
    have e : evL σ (p :: ps) = p + σ * evL σ ps := rfl
    rw [e] at b2
    simp only [List.headD, List.tail]; grind
section
variable {K : (α → α → α) → Prop} {J : (α → α → α) → α} (hJ : IsInt K J) {r : α} (hr : 0 ≤ r) (hr2 : r ^ 2 = 3)
  {rt : α → α} (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
include hJ hr hr2 hrt
theorem rect_intO {i : Nat} (hi : i ≤ 2) {m h tol : Int} {n : Nat} {o : Fin 4 → Out} (H : AccO i m h tol n o) (hs : Bd σ 1) (k : Fin 4) {f : α → α → α} {q : α}
    (hK : K (pull k f)) (hf : ∀ x y, InRect k x y → q * f x y = WatO rt i r k.val m h x y σ) :
    OutOK σ (o k) (q * (hx k * hy k * J (pull k f))) := by
  have e : (fun u v => q * f (cX (roots.getD k.val default) u) (cY (roots.getD k.val default) v)) = fun u v => q * pull k f u v := by
    funext u v; obtain ⟨h1, h2, _⟩ := root_eq k u v; rw [h1, h2]; rfl
  have k1 := hJ.smul q _ hK
  have R := sweep_int hJ (σ := σ) (f := cellOutO i m h tol) (k := k) (F := fun x y => q * f x y) (fun c o hc ho hKc => by
      obtain ⟨q', p, hq, ht⟩ := cellOutO_ok ho
      obtain ⟨t1, t2, t3⟩ := cellTail_some ht
      rw [t3]
      refine cell_int hJ hs hKc (fun u v hu hv => ?_) 1
      obtain ⟨a1, a2⟩ := cellCubO_sound hu hv hr hr2 hq
      rw [hc.1] at a2
      obtain ⟨b1, b2⟩ := gMPR hu hv m h a2
      obtain ⟨G, B⟩ := cell_pt hu hv hs hi b1 b2 t1 t2 c.kx c.ky
      obtain ⟨y0, y5⟩ := hrt _ G
      obtain ⟨xs, x1, x2⟩ := B _ y0 y5
      refine ⟨xs, x1, ?_⟩
      rw [hf _ _ (hc.2 u v hu hv)]; exact x2) n _ _ (root_in k) (H k) (by rw [e]; exact k1.1)
  unfold cInt at R; rw [e, k1.2, (root_eq (α := α) k 0 0).2.2.1] at R
  rw [show q * (hx k * hy k * J (pull k f)) = hx k * hy k * (q * J (pull k f)) by grind]; exact R
theorem job_intO {i : Nat} (hi : i ≤ 2) {m h tol : Int} {n : Nat} {o : Fin 4 → Out} (H : AccO i m h tol n o) (hs : Bd σ 1) {f : Fin 4 → α → α → α} {q : α}
    (hK : ∀ k, K (pull k (f k))) (hf : ∀ k x y, InRect k x y → q * f k x y = WatO rt i r k.val m h x y σ) :
    q * Spec.total J f ≤ P 50 * (2 * ((((o 0).add (o 1)).add (o 2)).add (o 3)).upper : α) ∧
    P 50 * (2 * ((((o 0).add (o 1)).add (o 2)).add (o 3)).lower : α) ≤ q * Spec.total J f := by
  have R := fun k => rect_intO hJ hr hr2 hrt hi H hs k (hK k) (hf k)
  have R4 := (((R 0).add (R 1)).add (R 2)).add (R 3)
  have S := upper_sound hs R4
  have S' := lower_sound hs R4
  unfold Spec.total
  constructor <;> grind
end
end Cert
