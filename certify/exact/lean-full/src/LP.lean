/- Soundness of the checker for the straight line (Line.lean): the same steps as SP, SW, JB and FI, with the new surface. -/
import FI
import Line
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {σ : α}

/-! ## the surface -/
theorem q_v (p : Vec α) : linV (qM.getD 0 []) (monV (p 0) (p 1) (p 2)) = Q p 0 ∧ linV (qM.getD 1 []) (monV (p 0) (p 1) (p 2)) = Q p 1 ∧
    linV (qM.getD 2 []) (monV (p 0) (p 1) (p 2)) = Q p 2 := by
  have z0 : ((0:Int):α) = 0 := Ring.intCast_zero
  refine ⟨?_, ?_, ?_⟩ <;>
  · unfold Q
    simp only [qM, List.getD_cons_zero, List.getD_cons_succ, monV, linV, z0, c1', P_zero, P16, reduceIte, Int.reduceEq, Int.reduceNeg, Ring.intCast_neg]
    generalize p 0 = X; generalize p 1 = Y; generalize p 2 = Z
    grind
section
attribute [local instance] arA
def cubL (r : α) (k : Nat) (x y : α) : Cub α × Cub α × Cub α := lcubs (pj r k x y) (sj k x y)
def qj (i k : Nat) (x y : α) : J α := linJ (qM.getD i []) (monos (sj k x y).1 (sj k x y).2.1 (sj k x y).2.2)
/-- (1-t) a + t b -/
def mix (t a b : α) : α := (1 - t) * a + t * b
def mixJ (t : α) (a b : J α) : J α := ⟨mix t a.v b.v, mix t a.x b.x, mix t a.y b.y, mix t a.xx b.xx, mix t a.xy b.xy, mix t a.yy b.yy⟩
def LJ (r : α) (k : Nat) (t : α) (c : Fin 3) (x y : α) : J α := mixJ t (SJ r k 1 c x y) (qj c.val k x y)
end
theorem mixD (t : α) {a b : α → α} {a' b' x : α} (h1 : HasD a a' x) (h2 : HasD b b' x) : HasD (fun s => mix t (a s) (b s)) (mix t a' b') x := by
  unfold mix; exact (h1.smul (1 - t)).add (h2.smul t)
theorem mixJD (t : α) {a b : α → α → J α} {x y : α} (h1 : JD a x y) (h2 : JD b x y) : JD (fun x y => mixJ t (a x y) (b x y)) x y :=
  ⟨mixD t h1.dx h2.dx, mixD t h1.dy h2.dy, mixD t h1.dxx h2.dxx, mixD t h1.dxy h2.dxy, mixD t h1.dyy h2.dyy⟩
theorem LJ_D (r : α) (k : Fin 4) (t : α) (c : Fin 3) {x y : α} (hC : C r (za k x y) (zb k x y) ≠ 0) : JD (LJ r k.val t c) x y := by
  obtain ⟨h1, h2⟩ := chD k.val x y
  obtain ⟨⟨s1, s2, s3⟩, s4⟩ := sphD (ab := ch k.val) h1 h2
  have hS := sph_den k x y
  have M := monF_D (s1.div s4 hS) (s2.div s4 hS) (s3.div s4 hS)
  exact mixJD t (SJ_D r k 1 c hC) (linJ_D (qM.getD c.val []) M)
theorem LJ_v (r : α) (k : Fin 4) (t : α) (c : Fin 3) (x y : α) : (LJ r k.val t c x y).v = Spec.L r k t x y c := by
  obtain ⟨s1, s2, s3⟩ := sj_v k x y
  obtain ⟨a1, a2, a3⟩ := q_v (sph (za k x y) (zb k x y))
  have L : ∀ i, (qj i k.val x y).v = linV (qM.getD i []) (monV (sph (za k x y) (zb k x y) 0) (sph (za k x y) (zb k x y) 1) (sph (za k x y) (zb k x y) 2)) := by
    intro i; unfold qj; rw [linJ_v, ← s1, ← s2, ← s3]; rfl
  show mix t (SJ r k.val 1 c x y).v (qj c.val k.val x y).v = _
  unfold Spec.L mix; rw [SJ_v, L]
  match c with
  | 0 => rw [← a1]; rfl
  | 1 => rw [← a2]; rfl
  | 2 => rw [← a3]; rfl
theorem line_ev (t a b c d q : α) : cub3 t (a + b + c + d) (q - (a + b + c + d)) (0 : α) 0 = mix t (cub3 1 a b c d) q := by
  unfold cub3 mix; grind
theorem LJ_cub (r : α) (k : Nat) (t : α) (c : Fin 3) (x y : α) :
    (LJ r k t c x y).d5 = ⟨ev5 t D5.x (cq c (cubL r k x y)), ev5 t D5.y (cq c (cubL r k x y)), ev5 t D5.xx (cq c (cubL r k x y)),
      ev5 t D5.xy (cq c (cubL r k x y)), ev5 t D5.yy (cq c (cubL r k x y))⟩ := by
  have L : ∀ i, @linD α arA (qM.getD i []) ((@monos α arA (sj k x y).1 (sj k x y).2.1 (sj k x y).2.2).map J.d5) = (qj i k x y).d5 := fun i => linJ_d5 _ _
  have H : ∀ (c0 : Cub α) (qq : J α) (s1 : J α), s1.d5 = ⟨ev5 1 D5.x c0, ev5 1 D5.y c0, ev5 1 D5.xx c0, ev5 1 D5.xy c0, ev5 1 D5.yy c0⟩ →
      (mixJ t s1 qq).d5 = ⟨ev5 t D5.x (@lineOf α arA c0 qq.d5), ev5 t D5.y (@lineOf α arA c0 qq.d5), ev5 t D5.xx (@lineOf α arA c0 qq.d5),
        ev5 t D5.xy (@lineOf α arA c0 qq.d5), ev5 t D5.yy (@lineOf α arA c0 qq.d5)⟩ := by
    intro c0 qq s1 h
    have q1 := congrArg D5.x h; have q2 := congrArg D5.y h; have q3 := congrArg D5.xx h; have q4 := congrArg D5.xy h; have q5 := congrArg D5.yy h
    have E : ∀ a b c d q : α, cub3 t (a + b + c + d) (q - (a + b + c + d)) (@zr α arA) (@zr α arA) = mix t (cub3 1 a b c d) q := by
      intro a b c d q; rw [zr0]; exact line_ev t a b c d q
    show D5.mk _ _ _ _ _ = _
    refine (D5.mk.injEq ..).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (congrArg (fun z => mix t z qq.x) q1).trans (E _ _ _ _ _).symm
    · exact (congrArg (fun z => mix t z qq.y) q2).trans (E _ _ _ _ _).symm
    · exact (congrArg (fun z => mix t z qq.xx) q3).trans (E _ _ _ _ _).symm
    · exact (congrArg (fun z => mix t z qq.xy) q4).trans (E _ _ _ _ _).symm
    · exact (congrArg (fun z => mix t z qq.yy) q5).trans (E _ _ _ _ _).symm
  have h := H _ (qj c.val k x y) _ (SJ_cub r k 1 c x y)
  match c with
  | 0 => unfold cubL lcubs; simp only [L]; exact h
  | 1 => unfold cubL lcubs; simp only [L]; exact h
  | 2 => unfold cubL lcubs; simp only [L]; exact h

theorem partials_eqL {r : α} (d : PartialsOf r (L r)) (k : Fin 4) (hC : ∀ x y, InRect k x y → C r (za k x y) (zb k x y) ≠ 0) (s : α) :
    ∀ x y, InRect k x y → ∀ c, d.x k s x y c = ev5 s D5.x (cq c (cubL r k.val x y)) ∧ d.y k s x y c = ev5 s D5.y (cq c (cubL r k.val x y)) ∧
      d.xx k s x y c = ev5 s D5.xx (cq c (cubL r k.val x y)) ∧ d.xy k s x y c = ev5 s D5.xy (cq c (cubL r k.val x y)) ∧
      d.yy k s x y c = ev5 s D5.yy (cq c (cubL r k.val x y)) := by
  have px := hx_pos (α := α) k; have py := hy_pos (α := α) k
  have ex : ∀ x y, InRect k x y → ∀ c, d.x k s x y c = (LJ r k.val s c x y).x := by
    intro x y h c
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact HasD_inj (lo := cx k - hx k) (hi := cx k + hx k) (by grind) h1 h2 (fun t _ _ => (LJ_v r k s c t y).symm) (d.hx k s x y c ⟨h1, h2, h3, h4⟩ (hC _ _ ⟨h1, h2, h3, h4⟩)) (LJ_D r k s c (hC _ _ ⟨h1, h2, h3, h4⟩)).dx
  have ey : ∀ x y, InRect k x y → ∀ c, d.y k s x y c = (LJ r k.val s c x y).y := by
    intro x y h c
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact HasD_inj (lo := -hy k) (hi := hy k) (by grind) h3 h4 (fun t _ _ => (LJ_v r k s c x t).symm) (d.hy k s x y c ⟨h1, h2, h3, h4⟩ (hC _ _ ⟨h1, h2, h3, h4⟩)) (LJ_D r k s c (hC _ _ ⟨h1, h2, h3, h4⟩)).dy
  intro x y h c
  have cb := LJ_cub r k.val s c x y
  have q1 := congrArg D5.x cb; have q2 := congrArg D5.y cb; have q3 := congrArg D5.xx cb; have q4 := congrArg D5.xy cb; have q5 := congrArg D5.yy cb
  have J := LJ_D r k s c (hC _ _ h)
  have H1 := d.hxx k s x y c h (hC _ _ h); have H2 := d.hxy k s x y c h (hC _ _ h); have H3 := d.hyy k s x y c h (hC _ _ h)
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨(ex x y ⟨h1, h2, h3, h4⟩ c).trans q1, (ey x y ⟨h1, h2, h3, h4⟩ c).trans q2, Eq.trans ?_ q3, Eq.trans ?_ q4, Eq.trans ?_ q5⟩
  · exact HasD_inj (lo := cx k - hx k) (hi := cx k + hx k) (by grind) h1 h2 (fun t a b => ex t y ⟨a, b, h3, h4⟩ c) H1 J.dxx
  · exact HasD_inj (lo := -hy k) (hi := hy k) (by grind) h3 h4 (fun t a b => ex x t ⟨h1, h2, a, b⟩ c) H2 J.dxy
  · exact HasD_inj (lo := -hy k) (hi := hy k) (by grind) h3 h4 (fun t a b => ey x t ⟨h1, h2, a, b⟩ c) H3 J.dyy

/-! ## one cell -/
section
variable {u v : α} (hu : Bd u 1) (hv : Bd v 1)
attribute [local instance] arA
attribute [local irreducible] F.add F.sub F.mul F.mulB F.neg F.sc F.cst F.crush En F.affu F.affv inverse
include hu hv
theorem addDR {a b : D5 F} {x y : D5 α} (h : DR u v a x) (k : DR u v b y) : DR u v (a.add b) (x.add y) :=
  ⟨Eadd hu hv h.ex k.ex, Eadd hu hv h.ey k.ey, Eadd hu hv h.exx k.exx, Eadd hu hv h.exy k.exy, Eadd hu hv h.eyy k.eyy⟩
theorem subDR {a b : D5 F} {x y : D5 α} (h : DR u v a x) (k : DR u v b y) : DR u v (a.sub b) (x.sub y) :=
  ⟨Esub hu hv h.ex k.ex, Esub hu hv h.ey k.ey, Esub hu hv h.exx k.exx, Esub hu hv h.exy k.exy, Esub hu hv h.eyy k.eyy⟩
theorem lineR {a : Cub F} {b : Cub α} {q : D5 F} {q' : D5 α} (h : QR u v a b) (k : DR u v q q') : QR u v (lineOf a q) (lineOf b q') := by
  have s := addDR hu hv (addDR hu hv (addDR hu hv h.h0 h.h1) h.h2) h.h3
  have z : DR u v (D5.zero : D5 F) (D5.zero : D5 α) := ⟨Ezr, Ezr, Ezr, Ezr, Ezr⟩
  exact ⟨s, subDR hu hv k s, z, z⟩
theorem lcubsR {p q : J F × J F × J F} {p' q' : J α × J α × J α} (h : R3 u v p p') (k : R3 u v q q') : QQ u v (lcubs p q) (lcubs p' q') := by
  have m := mapD5 hu hv (monosR hu hv k.h1 k.h2 k.h3)
  have c := cubsR hu hv h k
  exact ⟨lineR hu hv c.h1 (linDR hu hv _ m), lineR hu hv c.h2 (linDR hu hv _ m), lineR hu hv c.h3 (linDR hu hv _ m)⟩
omit hu hv in
attribute [-instance] arA in
theorem cellCubL_sound {u v r : α} (hu : Bd u 1) (hv : Bd v 1) (hr : 0 ≤ r) (hr2 : r ^ 2 = 3) {c : Cell} {q : Cub F × Cub F × Cub F}
    (h : cellCubL c = some q) : (nd r c.ch (cX c u) (cY c v)).2.v ≠ 0 ∧ QQ u v q (cubL r c.ch (cX c u) (cY c v)) := by
  have c1 : En u v (Ar.cst 1 0 : F) (@Ar.cst α arA 1 0) := Ecst 1 0
  have z1 : En u v (zr : F) (@zr α arA) := Ezr
  have X : JR u v ⟨F.affu c.x c.kx, Ar.cst 1 0, zr, zr, zr, zr⟩ (bx (cX c u)) := ⟨affu_sound hu c.x c.kx, c1, z1, z1, z1, z1⟩
  have Y : JR u v ⟨F.affv c.y c.ky, zr, Ar.cst 1 0, zr, zr, zr⟩ (by' (cY c v)) := ⟨affv_sound hv c.y c.ky, z1, c1, z1, z1, z1⟩
  obtain ⟨a1, a2⟩ := chartR hu hv c.ch X Y
  obtain ⟨p1, p2⟩ := psiR hu hv (r3_sound hr hr2) a1 a2
  obtain ⟨s1, s2⟩ := sphR hu hv a1 a2
  unfold cellCubL at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨i, hi, k, hk, h⟩ := h
  have i1 := inverse_sound hu hv p2.e hi
  have k1 := inverse_sound hu hv s2.e hk
  cases h
  refine ⟨i1.1, ?_⟩
  exact lcubsR hu hv ⟨p1.h1.div hu hv p2 i1.2, p1.h2.div hu hv p2 i1.2, p1.h3.div hu hv p2 i1.2⟩
    ⟨s1.h1.div hu hv s2 k1.2, s1.h2.div hu hv s2 k1.2, s1.h3.div hu hv s2 k1.2⟩
end
theorem cellOutL_ok {m h tol : Int} {c : Cell} {o : Out} (e : cellOutL m h tol c = .ok o) :
    ∃ q p, cellCubL c = some q ∧ cellTail 0 tol c.kx c.ky (gM m h q).1 (gM m h q).2 p = some o := by
  unfold cellOutL at e; split at e
  · cases e
  · rename_i q hq; simp only at e; split at e
    · rename_i o' ho; cases e; exact ⟨q, _, hq, ho⟩
    · cases e

/-! ## one stretch -/
def AccL (m h tol : Int) (n : Nat) (o : Fin 4 → Out) : Prop := ∀ k : Fin 4, sweep (cellOutL m h tol) n (roots.getD k.val default) = some (o k)
section
variable {r : α} (hr : 0 ≤ r) (hr2 : r ^ 2 = 3)
include hr hr2
theorem pt_okL {m h tol : Int} {n : Nat} {o : Fin 4 → Out} (H : AccL m h tol n o) (hs : Bd σ 1) (k : Fin 4) (x y : α) (hR : InRect k x y) :
    C r (za k x y) (zb k x y) ≠ 0 ∧ 0 < gS (cubL r k.val x y) (sOf m h σ) := by
  obtain ⟨u, v, hu, hv, e1, e2⟩ := root_surj k hR
  have := sweep_pt (α := α) (f := cellOutL m h tol) (k := k) (Q := fun x y => C r (za k x y) (zb k x y) ≠ 0 ∧ 0 < gS (cubL r k.val x y) (sOf m h σ))
    (fun c o hc ho u v hu hv => by
      obtain ⟨q, p, hq, ht⟩ := cellOutL_ok ho
      obtain ⟨a1, a2⟩ := cellCubL_sound hu hv hr hr2 hq
      rw [hc.1] at a1 a2
      obtain ⟨b1, b2⟩ := gMR hu hv m h a2
      obtain ⟨t1, t2, _⟩ := cellTail_some ht
      have G := (cell_pt hu hv hs (i := 0) (by decide) b1 b2 t1 t2 c.kx c.ky).1
      rw [(gM_ev m h σ _).1] at G
      rw [nd_den] at a1
      exact ⟨a1, G⟩) n _ _ (root_in k) (H k) u v hu hv
  rw [e1, e2] at this; exact this
end
theorem dvec_eqL {r : α} (d : PartialsOf r (L r)) (k : Fin 4) (hC : ∀ x y, InRect k x y → C r (za k x y) (zb k x y) ≠ 0) (s : α) {x y : α} (h : InRect k x y) :
    g d k s x y = gS (cubL r k.val x y) s ∧ M d k s x y = MS (cubL r k.val x y) s := by
  have e := partials_eqL d k hC s x y h
  have e1 : d.x k s x y = dvec D5.x (cubL r k.val x y) s := funext fun c => (e c).1
  have e2 : d.y k s x y = dvec D5.y (cubL r k.val x y) s := funext fun c => (e c).2.1
  have e3 : d.xx k s x y = dvec D5.xx (cubL r k.val x y) s := funext fun c => (e c).2.2.1
  have e4 : d.xy k s x y = dvec D5.xy (cubL r k.val x y) s := funext fun c => (e c).2.2.2.1
  have e5 : d.yy k s x y = dvec D5.yy (cubL r k.val x y) s := funext fun c => (e c).2.2.2.2
  unfold g M E1 F1 G1 normal; rw [e1, e2, e3, e4, e5]; exact ⟨rfl, rfl⟩
/-- 4 h at a point, in the form used by `cell_pt` -/
def WatL (rt : α → α) (r : α) (k : Nat) (m h : Int) (x y σ : α) : α :=
  let q := @gM α arA m h (cubL r k x y)
  Wi 0 (evL σ q.2) (evL σ (@dL α arA q.2)) (evL σ (@dL α arA (@dL α arA q.2)))
    (evL σ (@dL α arA q.1)) (evL σ (@dL α arA (@dL α arA q.1))) (rt (evL σ q.1)) (evL σ q.1)⁻¹
theorem w0L {r : α} (d : PartialsOf r (L r)) (rt : α → α) (k : Fin 4)
    (hC : ∀ x y, InRect k x y → C r (za k x y) (zb k x y) ≠ 0) (m h : Int) {x y : α} (hR : InRect k x y) :
    4 * Spec.h d k (sOf m h σ) x y rt = WatL rt r k.val m h x y σ := by
  obtain ⟨e1, e2⟩ := dvec_eqL d k hC (sOf m h σ) hR
  unfold WatL Wi Spec.h; dsimp only; rw [ite_eq_left (show (0:Nat) = 0 from rfl), (gM_ev m h σ _).1, (gM_ev m h σ _).2, e1, e2]; grind
section
variable {K : (α → α → α) → Prop} {J : (α → α → α) → α} (hJ : IsInt K J) {r : α} (hr : 0 ≤ r) (hr2 : r ^ 2 = 3)
  {rt : α → α} (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
include hJ hr hr2 hrt
theorem rect_intL {m h tol : Int} {n : Nat} {o : Fin 4 → Out} (H : AccL m h tol n o) (hs : Bd σ 1) (k : Fin 4) {f : α → α → α} {q : α}
    (hK : K (pull k f)) (hf : ∀ x y, InRect k x y → q * f x y = WatL rt r k.val m h x y σ) :
    OutOK σ (o k) (q * (hx k * hy k * J (pull k f))) := by
  have e : (fun u v => q * f (cX (roots.getD k.val default) u) (cY (roots.getD k.val default) v)) = fun u v => q * pull k f u v := by
    funext u v; obtain ⟨h1, h2, _⟩ := root_eq k u v; rw [h1, h2]; rfl
  have k1 := hJ.smul q _ hK
  have R := sweep_int hJ (σ := σ) (f := cellOutL m h tol) (k := k) (F := fun x y => q * f x y) (fun c o hc ho hKc => by
      obtain ⟨q', p, hq, ht⟩ := cellOutL_ok ho
      obtain ⟨t1, t2, t3⟩ := cellTail_some ht
      rw [t3]
      refine cell_int hJ hs hKc (fun u v hu hv => ?_) 1
      obtain ⟨a1, a2⟩ := cellCubL_sound hu hv hr hr2 hq
      rw [hc.1] at a2
      obtain ⟨b1, b2⟩ := gMR hu hv m h a2
      obtain ⟨G, B⟩ := cell_pt hu hv hs (i := 0) (by decide) b1 b2 t1 t2 c.kx c.ky
      obtain ⟨y0, y5⟩ := hrt _ G
      obtain ⟨xs, x1, x2⟩ := B _ y0 y5
      refine ⟨xs, x1, ?_⟩
      rw [hf _ _ (hc.2 u v hu hv)]; exact x2) n _ _ (root_in k) (H k) (by rw [e]; exact k1.1)
  unfold cInt at R; rw [e, k1.2, (root_eq (α := α) k 0 0).2.2.1] at R
  rw [show q * (hx k * hy k * J (pull k f)) = hx k * hy k * (q * J (pull k f)) by grind]; exact R
theorem job_intL {m h tol : Int} {n : Nat} {o : Fin 4 → Out} (H : AccL m h tol n o) (hs : Bd σ 1) {f : Fin 4 → α → α → α} {q : α}
    (hK : ∀ k, K (pull k (f k))) (hf : ∀ k x y, InRect k x y → q * f k x y = WatL rt r k.val m h x y σ) :
    q * Spec.total J f ≤ P 50 * (2 * ((((o 0).add (o 1)).add (o 2)).add (o 3)).upper : α) := by
  have R := fun k => rect_intL hJ hr hr2 hrt H hs k (hK k) (hf k)
  have S := upper_sound hs ((((R 0).add (R 1)).add (R 2)).add (R 3))
  unfold Spec.total
  grind
end

/-! ## the whole line -/
theorem runLine_get (n : Nat) (j : Job) : ((runLine n j).1.get, (runLine n j).2.1.get, (runLine n j).2.2.1.get, (runLine n j).2.2.2.get) =
    (sweep (cellOutL j.m j.h j.tol) n (roots.getD 0 default), sweep (cellOutL j.m j.h j.tol) n (roots.getD 1 default),
     sweep (cellOutL j.m j.h j.tol) n (roots.getD 2 default), sweep (cellOutL j.m j.h j.tol) n (roots.getD 3 default)) := rfl
theorem total_someL {n : Nat} {j : Job} {p : Int → Bool} (H : (Cert.total (runLine n j)).any p = true) :
    ∃ o : Fin 4 → Out, AccL j.m j.h j.tol n o ∧ p ((((o 0).add (o 1)).add (o 2)).add (o 3)).upper = true := by
  have e := runLine_get n j
  simp only [Prod.mk.injEq] at e
  obtain ⟨e0, e1, e2, e3⟩ := e
  unfold Cert.total at H
  rw [e0, e1, e2, e3] at H
  cases h0 : sweep (cellOutL j.m j.h j.tol) n (roots.getD 0 default) with
  | none => rw [h0] at H; cases H
  | some a =>
  cases h1 : sweep (cellOutL j.m j.h j.tol) n (roots.getD 1 default) with
  | none => rw [h0, h1] at H; cases H
  | some b =>
  cases h2 : sweep (cellOutL j.m j.h j.tol) n (roots.getD 2 default) with
  | none => rw [h0, h1, h2] at H; cases H
  | some c =>
  cases h3 : sweep (cellOutL j.m j.h j.tol) n (roots.getD 3 default) with
  | none => rw [h0, h1, h2, h3] at H; cases H
  | some d =>
    rw [h0, h1, h2, h3] at H
    refine ⟨fun k => [a, b, c, d].getD k.val a, fun k => ?_, H⟩
    match k with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
    | ⟨3, _⟩ => exact h3
theorem frameL_cov : ∀ {js : List Job} {e : Int}, frameL e js = true → ∀ s : α, (e : α) * P 20 ≤ s → s ≤ 1 →
    ∃ j ∈ js, ∃ σ : α, Bd σ 1 ∧ s = sOf j.m j.h σ
  | [], e, H, s, h1, h2 => by unfold frameL at H; cases H
  | [j], e, H, s, h1, h2 => by
    unfold frameL at H; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at H
    exact ⟨j, List.mem_cons_self .., in_job H.1.1 (by rw [H.1.2]; exact h1) (by rw [H.2, one20]; exact h2)⟩
  | j :: k :: js, e, H, s, h1, h2 => by
    unfold frameL at H; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at H
    by_cases c : s ≤ ((j.m + j.h : Int) : α) * P 20
    · exact ⟨j, List.mem_cons_self .., in_job H.1.1 (by rw [H.1.2]; exact h1) c⟩
    · obtain ⟨i, hi, r⟩ := frameL_cov H.2 s (by grind) h2
      exact ⟨i, List.mem_cons_of_mem _ hi, r⟩
theorem endOK_sound {U : Int} (h : endOK U = true) {W pi : α} (hpi : 314159265 / 100000000 ≤ pi) (B : 4 * W ≤ P 50 * (2 * (U : α))) : W ≤ 771 / 100 * pi := by
  unfold endOK at h
  have E := cast_le (α := α) (of_decide_eq_true h)
  have P5 := P_mul_pow (α := α) 50
  have P5p := P_pos (α := α) 50
  have E' := OrderedRing.mul_le_mul_of_nonneg_left E (lle P5p)
  have E2 : P 50 * ((U:α) * 10 ^ 10) ≤ 2 * 771 * 314159265 := by
    simp only [Ring.intCast_mul, Ring.intCast_pow] at E'
    grind
  grind
theorem line_path'
    (check : Cert.checkLine 30 = true)
    (r3 pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : PartialsOf r3 (L r3)) (V : α → α)
    (paper : (∀ t, 0 ≤ t → t ≤ 1 → Immersed d t) → ∀ t, 0 ≤ t → t ≤ 1 →
      (∀ k, K (pull k fun x y => h d k t x y rt)) ∧ V t = Spec.total J fun k x y => h d k t x y rt) :
    (∀ t, 0 ≤ t → t ≤ 1 → Immersed d t) ∧ (∀ t, 0 ≤ t → t ≤ 1 → V t ≤ 771 / 100 * pi) := by
  unfold checkLine at check
  simp only [Bool.and_eq_true, List.all_eq_true] at check
  obtain ⟨c1, c3⟩ := check
  have z : ((0 : Int) : α) * P 20 = 0 := by rw [Ring.intCast_zero]; grind
  have hjob : ∀ j ∈ lineJobs, ∃ o : Fin 4 → Out, AccL j.m j.h j.tol 30 o ∧ endOK ((((o 0).add (o 1)).add (o 2)).add (o 3)).upper = true :=
    fun j hj => total_someL (c3 _ (List.mem_map_of_mem hj))
  have cov : ∀ s : α, 0 ≤ s → s ≤ 1 → ∃ j ∈ lineJobs, ∃ σ : α, Bd σ 1 ∧ s = sOf j.m j.h σ := fun s h0 h1 =>
    frameL_cov c1 s (by rw [z]; exact h0) h1
  have pt : ∀ s : α, 0 ≤ s → s ≤ 1 → ∀ k x y, InRect k x y → C r3 (za k x y) (zb k x y) ≠ 0 ∧ 0 < gS (cubL r3 k.val x y) s := by
    intro s h0 h1 k x y hR
    obtain ⟨j, j1, σ, j4, j5⟩ := cov s h0 h1
    obtain ⟨o, o1, _⟩ := hjob j j1
    rw [j5]; exact pt_okL hr3.1 hr3.2 o1 j4 k x y hR
  have hC : ∀ k x y, InRect k x y → C r3 (za k x y) (zb k x y) ≠ 0 := fun k x y h =>
    (pt 0 (by grind) (lle OrderedRing.zero_lt_one) k x y h).1
  have imm : ∀ s, 0 ≤ s → s ≤ 1 → Immersed d s := fun s h0 h1 k x y h => by
    refine ⟨hC k x y h, ?_⟩
    rw [(dvec_eqL d k (hC k) s h).1]; exact (pt s h0 h1 k x y h).2
  refine ⟨imm, fun s h0 h1 => ?_⟩
  obtain ⟨k0, e⟩ := paper imm s h0 h1
  obtain ⟨j, j1, σ, j4, j5⟩ := cov s h0 h1
  obtain ⟨o, o1, o2⟩ := hjob j j1
  refine endOK_sound o2 hpi ?_
  rw [e]; subst j5
  exact job_intL hJ hr3.1 hr3.2 hrt o1 j4 (f := fun k x y => Spec.h d k (sOf j.m j.h σ) x y rt) (q := 4) k0 fun k x y h => w0L d rt k (hC k) j.m j.h h

/-! ## the two ends of the line -/
theorem L_start (r3 : α) (k : Fin 4) (x y : α) (c : Fin 3) : L r3 k 0 x y c = Spec.S r3 k 1 x y c := by unfold L; grind
theorem sph_unit (k : Fin 4) (x y : α) : dot (sph (za k x y) (zb k x y)) (sph (za k x y) (zb k x y)) = 1 := by
  have hS : Co.reConj (za k x y) (za k x y) + Co.reConj (zb k x y) (zb k x y) ≠ 0 := by
    have := sph_den k x y
    obtain ⟨c1, c2⟩ := ch_v k x y
    have e : (me k.val x y).2.v = Co.reConj (za k x y) (za k x y) + Co.reConj (zb k x y) (zb k x y) := by rw [← c1, ← c2]; rfl
    rwa [e] at this
  revert hS; generalize za k x y = a; generalize zb k x y = b
  intro hS
  simp only [dot, sph]
  unfold Co.reConj at *
  have i := Field.mul_inv_cancel hS
  simp only [Field.div_eq_mul_inv]
  generalize (a.re * a.re + a.im * a.im + (b.re * b.re + b.im * b.im))⁻¹ = q at *
  have : (2 * (a.re * b.re + a.im * b.im) * q) * (2 * (a.re * b.re + a.im * b.im) * q) + (2 * (a.im * b.re - a.re * b.im) * q) * (2 * (a.im * b.re - a.re * b.im) * q) +
    ((b.re * b.re + b.im * b.im - (a.re * a.re + a.im * a.im)) * q) * ((b.re * b.re + b.im * b.im - (a.re * a.re + a.im * a.im)) * q) =
    ((a.re * a.re + a.im * a.im + (b.re * b.re + b.im * b.im)) * q) * ((a.re * a.re + a.im * a.im + (b.re * b.re + b.im * b.im)) * q) := by grind
  rw [this, i]; grind
/-- the last surface lies on the round sphere of radius 44950·17/65536 about the origin -/
theorem L_end (r3 : α) (k : Fin 4) (x y : α) : dot (L r3 k 1 x y) (L r3 k 1 x y) = (44950 * 17 / 65536) ^ 2 := by
  have u := sph_unit k x y
  have e : ∀ c, L r3 k 1 x y c = Q (sph (za k x y) (zb k x y)) c := fun c => by unfold L; grind
  unfold dot at *; rw [e, e, e]; unfold Q; grind
end Cert
