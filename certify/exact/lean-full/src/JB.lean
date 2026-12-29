/- One stretch of s: what the four accepted sweeps say about the surface and the energy. -/
import SW
import Check
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {σ : α}

/-- all four rectangles accepted -/
def Acc (i : Nat) (m h tol : Int) (n : Nat) (o : Fin 4 → Out) : Prop := ∀ k : Fin 4, sweep (cellOut i m h tol) n (roots.getD k.val default) = some (o k)
section
variable {r : α} (hr : 0 ≤ r) (hr2 : r ^ 2 = 3)
include hr hr2
theorem pt_ok {i : Nat} (hi : i ≤ 2) {m h tol : Int} {n : Nat} {o : Fin 4 → Out} (H : Acc i m h tol n o) (hs : Bd σ 1) (k : Fin 4) (x y : α) (hR : InRect k x y) :
    C r (za k x y) (zb k x y) ≠ 0 ∧ 0 < gS (cubA r k.val x y) (sOf m h σ) := by
  obtain ⟨u, v, hu, hv, e1, e2⟩ := root_surj k hR
  have := sweep_pt (α := α) (f := cellOut i m h tol) (k := k) (Q := fun x y => C r (za k x y) (zb k x y) ≠ 0 ∧ 0 < gS (cubA r k.val x y) (sOf m h σ))
    (fun c o hc ho u v hu hv => by
      obtain ⟨q, p, hq, ht⟩ := cellOut_ok ho
      obtain ⟨a1, a2⟩ := cellCub_sound hu hv hr hr2 hq
      rw [hc.1] at a1 a2
      obtain ⟨b1, b2⟩ := gMR hu hv m h a2
      obtain ⟨t1, t2, _⟩ := cellTail_some ht
      have G := (cell_pt hu hv hs hi b1 b2 t1 t2 c.kx c.ky).1
      rw [(gM_ev m h σ _).1] at G
      rw [nd_den] at a1
      exact ⟨a1, G⟩) n _ _ (root_in k) (H k) u v hu hv
  rw [e1, e2] at this; exact this
end
theorem dvec_eq {r : α} (d : Partials r) (k : Fin 4) (hC : ∀ x y, InRect k x y → C r (za k x y) (zb k x y) ≠ 0) (s : α) {x y : α} (h : InRect k x y) :
    g d k s x y = gS (cubA r k.val x y) s ∧ M d k s x y = MS (cubA r k.val x y) s := by
  have e := partials_eq d k hC s x y h
  have e1 : d.x k s x y = dvec D5.x (cubA r k.val x y) s := funext fun c => (e c).1
  have e2 : d.y k s x y = dvec D5.y (cubA r k.val x y) s := funext fun c => (e c).2.1
  have e3 : d.xx k s x y = dvec D5.xx (cubA r k.val x y) s := funext fun c => (e c).2.2.1
  have e4 : d.xy k s x y = dvec D5.xy (cubA r k.val x y) s := funext fun c => (e c).2.2.2.1
  have e5 : d.yy k s x y = dvec D5.yy (cubA r k.val x y) s := funext fun c => (e c).2.2.2.2
  unfold g M E1 F1 G1 normal; rw [e1, e2, e3, e4, e5]; exact ⟨rfl, rfl⟩
theorem h_eq {r : α} (d : Partials r) (rt : α → α) (k : Fin 4) (hC : ∀ x y, InRect k x y → C r (za k x y) (zb k x y) ≠ 0) (s : α) {x y : α} (h : InRect k x y) :
    4 * Spec.h d k s x y rt = MS (cubA r k.val x y) s * MS (cubA r k.val x y) s * rt (gS (cubA r k.val x y) s) := by
  obtain ⟨e1, e2⟩ := dvec_eq d k hC s h
  unfold Spec.h; rw [e1, e2]; grind

/-! ## derivatives with respect to sigma -/
def hw (h : Int) : α := (h : α) * P 20
theorem hw_pos {h : Int} (hh : 0 < h) : (0:α) < hw h := OrderedRing.mul_pos (OrderedRing.pos_intCast_of_pos _ hh) (P_pos _)
theorem sOf_add (m h : Int) (σ t : α) : sOf m h (σ + t) = sOf m h σ + t * hw h := by unfold sOf hw; grind
theorem chain {f : α → α} {a : α} {m h : Int} (hh : 0 < h) (H : HasD f a (sOf m h σ)) : HasD (fun t => f (sOf m h t)) (a * hw h) σ := by
  have p := hw_pos (α := α) hh
  have i : hw h * (hw h : α)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have ip := inv_pos p
  have H' := HasD_iff.mp H
  refine HasD_iff.mpr (fun ε he => ?_)
  obtain ⟨δ, d0, B⟩ := H' (ε * (hw h)⁻¹) (OrderedRing.mul_pos he ip)
  refine ⟨δ * (hw h)⁻¹, OrderedRing.mul_pos d0 ip, fun t s h1 h2 h3 => ?_⟩
  have q1 := OrderedRing.mul_lt_mul_of_pos_right h1 p; have q2 := OrderedRing.mul_lt_mul_of_pos_right h2 p
  have e1 : δ * (hw h)⁻¹ * hw h = δ := by rw [show δ * (hw h)⁻¹ * hw h = δ * (hw h * (hw h)⁻¹) by grind, i]; grind
  have := B (t * hw h) (s * hw h) (by grind) (by grind) (h3.mul (Bd.self (lle p)))
  try simp only at this
  try simp only
  rw [sOf_add, show t * (a * hw h) = t * hw h * a by grind]
  refine this.mono ?_
  rw [show ε * (hw h)⁻¹ * (s * hw h) = ε * s * (hw h * (hw h)⁻¹) by grind, i]; grind
theorem Wi1 (a b c d e y I : α) : Wi 1 a b c d e y I = Wi 1 a b 0 d 0 y I := rfl
/-- sigma polynomials of g and M at a point -/
def gl (r : α) (k : Nat) (m h : Int) (x y : α) : List α := (@gM α arA m h (cubA r k x y)).1
def Ml (r : α) (k : Nat) (m h : Int) (x y : α) : List α := (@gM α arA m h (cubA r k x y)).2
def Wat (rt : α → α) (i : Nat) (r : α) (k : Nat) (m h : Int) (x y σ : α) : α :=
  Wi i (evL σ (Ml r k m h x y)) (evL σ (@dL α arA (Ml r k m h x y))) (evL σ (@dL α arA (@dL α arA (Ml r k m h x y))))
    (evL σ (@dL α arA (gl r k m h x y))) (evL σ (@dL α arA (@dL α arA (gl r k m h x y)))) (rt (evL σ (gl r k m h x y))) (evL σ (gl r k m h x y))⁻¹
section
variable {r : α} (d : Partials r) {rt : α → α} (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1) (k : Fin 4)
  (hC : ∀ x y, InRect k x y → C r (za k x y) (zb k x y) ≠ 0) (m h : Int) {x y : α} (hR : InRect k x y)
include hrt hC hR
theorem w0 : 4 * Spec.h d k (sOf m h σ) x y rt = Wat rt 0 r k.val m h x y σ := by
  rw [h_eq d rt k hC _ hR]; unfold Wat Wi gl Ml; rw [ite_eq_left rfl, (gM_ev m h σ _).1, (gM_ev m h σ _).2]
theorem w1 (hh : 0 < h) (h0 : 0 < gS (cubA r k.val x y) (sOf m h σ)) {a : α} (H : HasD (fun t => Spec.h d k t x y rt) a (sOf m h σ)) :
    4 * hw h * a = Wat rt 1 r k.val m h x y σ := by
  have A := (chain hh H).smul 4
  have B := W_d1 hrt (dL_D σ (Ml r k.val m h x y)) (dL_D σ (gl r k.val m h x y)) (by unfold gl; rw [(gM_ev m h σ _).1]; exact h0)
  have E := HasD_inj (lo := σ) (hi := σ + 1) (by have := OrderedRing.zero_lt_one (R := α); grind) (by grind) (by have := OrderedRing.zero_lt_one (R := α); grind)
    (fun t _ _ => (w0 (σ := t) d hrt k hC m h hR).trans (by unfold Wat Wi; rw [ite_eq_left rfl])) A B
  unfold Wat; rw [Wi1, ← E]; grind
theorem w2 (hh : 0 < h) (h0 : ∀ τ : α, Bd τ 1 → 0 < gS (cubA r k.val x y) (sOf m h τ)) {h1 : α → α} {b : α}
    (H : ∀ τ : α, Bd τ 1 → HasD (fun t => Spec.h d k t x y rt) (h1 (sOf m h τ)) (sOf m h τ)) (hs : Bd σ 1) (H2 : HasD h1 b (sOf m h σ)) :
    4 * (hw h * hw h) * b = Wat rt 2 r k.val m h x y σ := by
  have A := (chain hh H2).smul (4 * hw h)
  have B := W_d2 hrt (M := fun t => evL t (Ml r k.val m h x y)) (g := fun t => evL t (gl r k.val m h x y))
    (M1 := fun t => evL t (@dL α arA (Ml r k.val m h x y))) (g1 := fun t => evL t (@dL α arA (gl r k.val m h x y)))
    (dL_D σ (Ml r k.val m h x y)) (dL_D σ (gl r k.val m h x y)) (dL_D σ _) (dL_D σ _) (by show 0 < evL σ _; unfold gl; rw [(gM_ev m h σ _).1]; exact h0 σ hs)
  have E := HasD_inj (lo := -1) (hi := 1) (by have := OrderedRing.zero_lt_one (R := α); grind) hs.1 hs.2
    (fun t t1 t2 => (w1 (σ := t) d hrt k hC m h hR hh (h0 t ⟨t1, t2⟩) (H t ⟨t1, t2⟩)).trans (by unfold Wat; rw [Wi1])) A B
  unfold Wat; try simp only at E
  rw [← E]; grind
end

/-! ## the integral over the four rectangles -/
theorem upper_sound (hs : Bd σ 1) {o : Out} {X : α} (H : OutOK σ o X) : X ≤ P 50 * (o.upper : α) := by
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
  unfold Out.upper; rw [Ring.intCast_add, Ring.intCast_add]
  obtain ⟨_, b2⟩ := b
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
theorem rect_int {i : Nat} (hi : i ≤ 2) {m h tol : Int} {n : Nat} {o : Fin 4 → Out} (H : Acc i m h tol n o) (hs : Bd σ 1) (k : Fin 4) {f : α → α → α} {q : α}
    (hK : K (pull k f)) (hf : ∀ x y, InRect k x y → q * f x y = Wat rt i r k.val m h x y σ) :
    OutOK σ (o k) (q * (hx k * hy k * J (pull k f))) := by
  have e : (fun u v => q * f (cX (roots.getD k.val default) u) (cY (roots.getD k.val default) v)) = fun u v => q * pull k f u v := by
    funext u v; obtain ⟨h1, h2, _⟩ := root_eq k u v; rw [h1, h2]; rfl
  have k1 := hJ.smul q _ hK
  have R := sweep_int hJ (σ := σ) (f := cellOut i m h tol) (k := k) (F := fun x y => q * f x y) (fun c o hc ho hKc => by
      obtain ⟨q', p, hq, ht⟩ := cellOut_ok ho
      obtain ⟨t1, t2, t3⟩ := cellTail_some ht
      rw [t3]
      refine cell_int hJ hs hKc (fun u v hu hv => ?_) 1
      obtain ⟨a1, a2⟩ := cellCub_sound hu hv hr hr2 hq
      rw [hc.1] at a2
      obtain ⟨b1, b2⟩ := gMR hu hv m h a2
      obtain ⟨G, B⟩ := cell_pt hu hv hs hi b1 b2 t1 t2 c.kx c.ky
      obtain ⟨y0, y5⟩ := hrt _ G
      obtain ⟨xs, x1, x2⟩ := B _ y0 y5
      refine ⟨xs, x1, ?_⟩
      rw [hf _ _ (hc.2 u v hu hv)]; exact x2) n _ _ (root_in k) (H k) (by rw [e]; exact k1.1)
  unfold cInt at R; rw [e, k1.2, (root_eq (α := α) k 0 0).2.2.1] at R
  rw [show q * (hx k * hy k * J (pull k f)) = hx k * hy k * (q * J (pull k f)) by grind]; exact R
theorem job_int {i : Nat} (hi : i ≤ 2) {m h tol : Int} {n : Nat} {o : Fin 4 → Out} (H : Acc i m h tol n o) (hs : Bd σ 1) {f : Fin 4 → α → α → α} {q : α}
    (hK : ∀ k, K (pull k (f k))) (hf : ∀ k x y, InRect k x y → q * f k x y = Wat rt i r k.val m h x y σ) :
    q * Spec.total J f ≤ P 50 * (2 * ((((o 0).add (o 1)).add (o 2)).add (o 3)).upper : α) := by
  have R := fun k => rect_int hJ hr hr2 hrt hi H hs k (hK k) (hf k)
  have S := upper_sound hs ((((R 0).add (R 1)).add (R 2)).add (R 3))
  unfold Spec.total
  grind
end
end Cert
