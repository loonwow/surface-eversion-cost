/- Derivative rules from the ε-δ definition of Spec.HasD. -/
import Spec
import Rel
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-- E(t) = o(t);  E(t) → 0;  E bounded near 0 -/
def Oo (E : α → α) : Prop := ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ t r, -δ < t → t < δ → Bd t r → Bd (E t) (ε * r)
def Cz (E : α → α) : Prop := ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ t, -δ < t → t < δ → Bd (E t) ε
def Lb (E : α → α) : Prop := ∃ B, 0 < B ∧ ∃ δ, 0 < δ ∧ ∀ t, -δ < t → t < δ → Bd (E t) B
theorem HasD_iff {f : α → α} {f' x : α} : HasD f f' x ↔ Oo (fun t => f (x + t) - f x - t * f') := by
  constructor
  · intro h ε he; obtain ⟨δ, d0, H⟩ := h ε he; exact ⟨δ, d0, fun t r h1 h2 h3 => H t r h1 h2 h3.1 h3.2⟩
  · intro h ε he; obtain ⟨δ, d0, H⟩ := h ε he; exact ⟨δ, d0, fun t r h1 h2 h3 h4 => H t r h1 h2 ⟨h3, h4⟩⟩
theorem min2 {a b : α} (ha : 0 < a) (hb : 0 < b) : ∃ d, 0 < d ∧ d ≤ a ∧ d ≤ b := by
  by_cases c : a ≤ b
  · exact ⟨a, ha, by grind, c⟩
  · exact ⟨b, hb, by grind, by grind⟩
theorem abs_ex (t : α) : ∃ r, Bd t r ∧ (r = t ∨ r = -t) := by
  by_cases c : 0 ≤ t
  · exact ⟨t, ⟨by grind, by grind⟩, .inl rfl⟩
  · exact ⟨-t, ⟨by grind, by grind⟩, .inr rfl⟩
theorem half_pos' {a : α} (h : 0 < a) : 0 < a / 2 := by grind
theorem Oo.add {E G : α → α} (h : Oo E) (k : Oo G) : Oo (fun t => E t + G t) := by
  intro ε he
  obtain ⟨d1, p1, H1⟩ := h (ε / 2) (half_pos' he); obtain ⟨d2, p2, H2⟩ := k (ε / 2) (half_pos' he)
  obtain ⟨d, p, q1, q2⟩ := min2 p1 p2
  refine ⟨d, p, fun t r a b c => ?_⟩
  exact ((H1 t r (by grind) (by grind) c).add (H2 t r (by grind) (by grind) c)).mono (by grind)
theorem Oo.mulLb {E G : α → α} (h : Oo E) (k : Lb G) : Oo (fun t => E t * G t) := by
  intro ε he
  obtain ⟨B, B0, d2, p2, H2⟩ := k
  have hi : B * B⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  obtain ⟨d1, p1, H1⟩ := h (ε * B⁻¹) (OrderedRing.mul_pos he (inv_pos B0))
  obtain ⟨d, p, q1, q2⟩ := min2 p1 p2
  refine ⟨d, p, fun t r a b c => ?_⟩
  exact ((H1 t r (by grind) (by grind) c).mul (H2 t (by grind) (by grind))).mono (by
    rw [show ε * B⁻¹ * r * B = ε * r * (B * B⁻¹) by grind, hi]; grind)
theorem Cz.tmul {G : α → α} (k : Cz G) : Oo (fun t => t * G t) := by
  intro ε he
  obtain ⟨d, p, H⟩ := k ε he
  refine ⟨d, p, fun t r a b c => ?_⟩
  exact (c.mul (H t a b)).mono (by grind)
theorem Cz.add {E G : α → α} (h : Cz E) (k : Cz G) : Cz (fun t => E t + G t) := by
  intro ε he
  obtain ⟨d1, p1, H1⟩ := h (ε / 2) (half_pos' he); obtain ⟨d2, p2, H2⟩ := k (ε / 2) (half_pos' he)
  obtain ⟨d, p, q1, q2⟩ := min2 p1 p2
  refine ⟨d, p, fun t a b => ?_⟩
  exact ((H1 t (by grind) (by grind)).add (H2 t (by grind) (by grind))).mono (by grind)
theorem Cz.mulLb {E G : α → α} (h : Cz E) (k : Lb G) : Cz (fun t => E t * G t) := by
  intro ε he
  obtain ⟨B, B0, d2, p2, H2⟩ := k
  have hi : B * B⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  obtain ⟨d1, p1, H1⟩ := h (ε * B⁻¹) (OrderedRing.mul_pos he (inv_pos B0))
  obtain ⟨d, p, q1, q2⟩ := min2 p1 p2
  refine ⟨d, p, fun t a b => ?_⟩
  exact ((H1 t (by grind) (by grind)).mul (H2 t (by grind) (by grind))).mono (by
    rw [show ε * B⁻¹ * B = ε * (B * B⁻¹) by grind, hi]; grind)
theorem Cz.lb {E : α → α} (h : Cz E) (c : α) : Lb (fun t => E t + c) := by
  obtain ⟨d, p, H⟩ := h 1 OrderedRing.zero_lt_one
  obtain ⟨r, hr, _⟩ := abs_ex c
  have := hr.nonneg
  exact ⟨1 + r, by grind, d, p, fun t a b => (H t a b).add hr⟩
theorem Lb.cst (c : α) : Lb (fun _ => c) := by
  obtain ⟨r, hr, _⟩ := abs_ex c
  have := hr.nonneg
  exact ⟨r + 1, by grind, 1, OrderedRing.zero_lt_one, fun t _ _ => hr.mono (by grind)⟩
theorem Cz_id : Cz (fun t : α => t) := fun ε he => ⟨ε, he, fun t a b => ⟨by grind, by grind⟩⟩
theorem Oo.cz {E : α → α} (h : Oo E) : Cz E := by
  intro ε he
  obtain ⟨d1, p1, H1⟩ := h 1 OrderedRing.zero_lt_one
  obtain ⟨d, p, q1, q2⟩ := min2 p1 he
  refine ⟨d, p, fun t a b => ?_⟩
  exact (H1 t d (by grind) (by grind) ⟨by grind, by grind⟩).mono (by grind)
theorem Oo.congr {E G : α → α} (h : Oo E) (e : ∀ t, G t = E t) : Oo G := by
  have : G = E := funext e
  rw [this]; exact h
/-- congruence near 0 -/
theorem Oo.near {E G : α → α} (h : Oo E) {δ : α} (hδ : 0 < δ) (e : ∀ t, -δ < t → t < δ → G t = E t) : Oo G := by
  intro ε he
  obtain ⟨d1, p1, H1⟩ := h ε he
  obtain ⟨d, p, q1, q2⟩ := min2 p1 hδ
  exact ⟨d, p, fun t r a b c => by rw [e t (by grind) (by grind)]; exact H1 t r (by grind) (by grind) c⟩
theorem Cz.near {E G : α → α} (h : Cz E) {δ : α} (hδ : 0 < δ) (e : ∀ t, -δ < t → t < δ → G t = E t) : Cz G := by
  intro ε he
  obtain ⟨d1, p1, H1⟩ := h ε he
  obtain ⟨d, p, q1, q2⟩ := min2 p1 hδ
  exact ⟨d, p, fun t a b => by rw [e t (by grind) (by grind)]; exact H1 t (by grind) (by grind)⟩

theorem _root_.Spec.HasD.cont {f : α → α} {f' x : α} (h : HasD f f' x) : Cz (fun t => f (x + t) - f x) := by
  have h1 := (HasD_iff.mp h).cz.add (Cz_id.mulLb (Lb.cst f'))
  have : (fun t => f (x + t) - f x) = fun t => f (x + t) - f x - t * f' + t * f' := by funext t; grind
  rw [this]; exact h1
theorem _root_.Spec.HasD.lb {f : α → α} {f' x : α} (h : HasD f f' x) : Lb (fun t => f (x + t)) := by
  have h1 := h.cont.lb (f x)
  have : (fun t => f (x + t)) = fun t => f (x + t) - f x + f x := by funext t; grind
  rw [this]; exact h1
theorem _root_.Spec.HasD.congr {f g : α → α} {a b x : α} (h : HasD f a x) (e : ∀ t, g t = f t) (e' : b = a) : HasD g b x := by
  have : g = f := funext e
  rw [this, e']; exact h
theorem Oo_zero : Oo (fun _ : α => 0) := fun _ he => ⟨1, OrderedRing.zero_lt_one, fun _ _ _ _ c => Bd.zero.mono (mul_nn (lle he) c.nonneg)⟩
theorem _root_.Spec.HasD.cst (c x : α) : HasD (fun _ => c) 0 x := HasD_iff.mpr (Oo_zero.congr (fun t => by grind))
theorem _root_.Spec.HasD.id (x : α) : HasD (fun t => t) 1 x := HasD_iff.mpr (Oo_zero.congr (fun t => by grind))
theorem _root_.Spec.HasD.add {f g : α → α} {a b x : α} (h : HasD f a x) (k : HasD g b x) : HasD (fun t => f t + g t) (a + b) x :=
  HasD_iff.mpr (((HasD_iff.mp h).add (HasD_iff.mp k)).congr (fun t => by grind))
theorem _root_.Spec.HasD.mul {f g : α → α} {a b x : α} (h : HasD f a x) (k : HasD g b x) : HasD (fun t => f t * g t) (a * g x + f x * b) x := by
  have h1 := (HasD_iff.mp h).mulLb k.lb
  have h2 := (HasD_iff.mp k).mulLb (Lb.cst (f x))
  have h3 := (k.cont.mulLb (Lb.cst a)).tmul
  exact HasD_iff.mpr (((h1.add h2).add h3).congr (fun t => by grind))
theorem _root_.Spec.HasD.smul {f : α → α} {a x : α} (c : α) (h : HasD f a x) : HasD (fun t => c * f t) (c * a) x :=
  ((HasD.cst c x).mul h).congr (fun _ => rfl) (by grind)
theorem _root_.Spec.HasD.neg {f : α → α} {a x : α} (h : HasD f a x) : HasD (fun t => -f t) (-a) x :=
  (h.smul (-1)).congr (fun _ => by grind) (by grind)
theorem _root_.Spec.HasD.sub {f g : α → α} {a b x : α} (h : HasD f a x) (k : HasD g b x) : HasD (fun t => f t - g t) (a - b) x :=
  (h.add k.neg).congr (fun _ => by grind) (by grind)
/-- near a nonzero value the reciprocal is bounded and f stays nonzero -/
theorem _root_.Spec.HasD.away {f : α → α} {a x : α} (h : HasD f a x) (hf : 0 < f x) : ∃ δ, 0 < δ ∧ ∀ t, -δ < t → t < δ → f x / 2 < f (x + t) := by
  obtain ⟨d, p, H⟩ := h.cont (f x / 4) (by grind)
  refine ⟨d, p, fun t a b => ?_⟩
  obtain ⟨h1, h2⟩ := H t a b; grind
theorem inv_le {a b : α} (ha : 0 < a) (h : a ≤ b) : Bd b⁻¹ a⁻¹ := by
  have hb : 0 < b := by grind
  have i1 : a * a⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have i2 : b * b⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have p := inv_pos hb; have q := inv_pos ha
  refine ⟨by grind, ?_⟩
  have := OrderedRing.mul_le_mul_of_nonneg_right h (mul_nn (lle p) (lle q)); grind
theorem _root_.Spec.HasD.invP {f : α → α} {a x : α} (h : HasD f a x) (hf : 0 < f x) : HasD (fun t => (f t)⁻¹) (-(a * ((f x)⁻¹ * (f x)⁻¹))) x := by
  obtain ⟨δ, d0, H⟩ := h.away hf
  have L : Lb (fun t => (f (x + t))⁻¹) := ⟨(f x / 2)⁻¹, inv_pos (by grind), δ, d0, fun t a b => inv_le (by grind) (lle (H t a b))⟩
  have h1 := ((HasD_iff.mp h).mulLb L).mulLb (Lb.cst (-(f x)⁻¹))
  have h2 := ((h.cont.mulLb L).mulLb (Lb.cst (a * ((f x)⁻¹ * (f x)⁻¹)))).tmul
  have ix : f x * (f x)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  refine HasD_iff.mpr ((h1.add h2).near d0 (fun t ta tb => ?_))
  have it : f (x + t) * (f (x + t))⁻¹ = 1 := Field.mul_inv_cancel (by have := H t ta tb; grind)
  generalize (f (x + t))⁻¹ = J at *; generalize (f x)⁻¹ = I at *
  generalize f (x + t) = F at *; generalize f x = f0 at *
  grind
theorem _root_.Spec.HasD.inv {f : α → α} {a x : α} (h : HasD f a x) (hf : f x ≠ 0) : HasD (fun t => (f t)⁻¹) (-(a * ((f x)⁻¹ * (f x)⁻¹))) x := by
  by_cases c : 0 < f x
  · exact h.invP c
  · have k := (h.neg.invP (by grind)).neg
    have en : ∀ y : α, (-y)⁻¹ = -y⁻¹ := by intro y; exact Field.inv_neg _
    refine k.congr (fun t => ?_) ?_
    · rw [en]; grind
    · simp only [en]; grind
/-- y ↦ y(t) > 0 with y² g⁵ = 1 near x: y' = -(5/2) y g'/g -/
theorem _root_.Spec.HasD.rt {g : α → α} {rt : α → α} (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1) {a x : α} (h : HasD g a x) (hg : 0 < g x) :
    HasD (fun t => rt (g t)) (-(5 * a * rt (g x) * (g x)⁻¹) / 2) x := by
  obtain ⟨δ, d0, H⟩ := h.away hg
  have g2 := h.mul h; have g4 := g2.mul g2; have g5 := g4.mul h
  have p5 : 0 < g x * g x * (g x * g x) * g x := OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos hg hg) (OrderedRing.mul_pos hg hg)) hg
  have W := g5.invP p5
  obtain ⟨y0, yx⟩ := hrt _ hg
  -- y² = (g⁵)⁻¹
  have sq : ∀ t, 0 < g t → rt (g t) * rt (g t) = (g t * g t * (g t * g t) * g t)⁻¹ := by
    intro t ht
    obtain ⟨_, e⟩ := hrt _ ht
    have pt : 0 < g t * g t * (g t * g t) * g t := OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos ht ht) (OrderedRing.mul_pos ht ht)) ht
    have i : (g t * g t * (g t * g t) * g t) * (g t * g t * (g t * g t) * g t)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
    have e2 : rt (g t) * rt (g t) * (g t * g t * (g t * g t) * g t) = 1 := by grind
    generalize (g t * g t * (g t * g t) * g t)⁻¹ = I at *
    generalize g t * g t * (g t * g t) * g t = K at *
    grind
  have hy : ∀ t, -δ < t → t < δ → 0 < rt (g (x + t)) := fun t ha hb => (hrt _ (by have := H t ha hb; grind)).1
  have L : Lb (fun t => (rt (g (x + t)) + rt (g x))⁻¹) := ⟨(rt (g x))⁻¹, inv_pos y0, δ, d0, fun t ha hb => inv_le y0 (by have := hy t ha hb; grind)⟩
  have W' := HasD_iff.mp W; have Wc := W.cont
  have sx := sq x hg
  -- value of the derivative of y²
  have ix : g x * (g x)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have ey : rt (g x) * (rt (g x))⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have hw : -((((a * g x + g x * a) * (g x * g x) + g x * g x * (a * g x + g x * a)) * g x + g x * g x * (g x * g x) * a) *
      ((g x * g x * (g x * g x) * g x)⁻¹ * (g x * g x * (g x * g x) * g x)⁻¹)) = -(5 * a * rt (g x) * (g x)⁻¹) * rt (g x) := by
    rw [← sx]
    have e : rt (g x) * rt (g x) * (g x * g x * (g x * g x) * g x) = 1 := by grind
    generalize rt (g x) = y at *; generalize (g x)⁻¹ = I at *; generalize g x = G at *
    have : ((((a * G + G * a) * (G * G) + G * G * (a * G + G * a)) * G + G * G * (G * G) * a)) = 5 * a * (G * G * (G * G)) := by grind
    rw [this]
    have e3 : G * G * (G * G) * (y * y) = I := by grind
    grind
  rw [hw, ← sx] at W'
  rw [← sx] at Wc
  have W2 := (W'.mulLb L)
  have W3 := ((Wc.mulLb L).mulLb L).mulLb (Lb.cst ((5 * a * rt (g x) * (g x)⁻¹) / 2)) |>.tmul
  refine HasD_iff.mpr ((W2.add W3).near d0 (fun t ta tb => ?_))
  have gt : 0 < g (x + t) := by have := H t ta tb; grind
  have st := sq (x + t) gt; have yt := hy t ta tb
  rw [← st]
  generalize rt (g (x + t)) = Y at *; generalize rt (g x) = y at *
  have iY : (Y + y) * (Y + y)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  generalize (Y + y)⁻¹ = J at *
  generalize 5 * a * y * (g x)⁻¹ = D at *
  have e1 : Y - y = (Y * Y - y * y) * J := by grind
  have e2 : y * J * 2 = 1 - (Y - y) * J := by grind
  have e3 : (Y * Y - y * y - t * (-D * y)) * J + t * ((Y * Y - y * y) * J * J * (D / 2)) = (Y - y) + t * D * (y * J) + t * ((Y - y) * J * (D / 2)) := by grind
  rw [e3]
  have e4 : t * D * (y * J) = t * D * (1 - (Y - y) * J) / 2 := by rw [← e2]; grind
  rw [e4]; grind
/-- a derivative is determined by the values on an interval with end point or interior point x -/
theorem HasD_inj {f g : α → α} {p q x lo hi : α} (hl : lo < hi) (h1 : lo ≤ x) (h2 : x ≤ hi) (e : ∀ t, lo ≤ t → t ≤ hi → f t = g t)
    (hp : HasD f p x) (hq : HasD g q x) : p = q := by
  have D := HasD_iff.mp (hp.sub hq)
  have key : ∀ ε, 0 < ε → Bd (p - q) ε := by
    intro ε he
    obtain ⟨d, d0, H⟩ := D ε he
    have : ∃ t, t ≠ 0 ∧ -d < t ∧ t < d ∧ lo ≤ x + t ∧ x + t ≤ hi := by
      by_cases c : x < hi
      · obtain ⟨m, m0, m1, m2⟩ := min2 (show 0 < d / 2 by grind) (show 0 < hi - x by grind)
        exact ⟨m, by grind, by grind, by grind, by grind, by grind⟩
      · obtain ⟨m, m0, m1, m2⟩ := min2 (show 0 < d / 2 by grind) (show 0 < x - lo by grind)
        exact ⟨-m, by grind, by grind, by grind, by grind, by grind⟩
    obtain ⟨t, t0, t1, t2, t3, t4⟩ := this
    obtain ⟨r, hr, hr2⟩ := abs_ex t
    have r0 := hr.nonneg
    have K := H t r t1 t2 hr
    simp only at K
    rw [e _ t3 t4, e x h1 h2] at K
    have i : r * r⁻¹ = 1 := Field.mul_inv_cancel (by grind)
    have rp : 0 < r := by grind
    have K2 : Bd (t * (p - q)) (ε * r) := by
      have := K.neg; refine ⟨?_, ?_⟩ <;> have h3 := this.1 <;> have h4 := this.2 <;> grind
    have K3 := K2.mul (Bd.self (lle (inv_pos rp)))
    rw [show ε * r * r⁻¹ = ε * (r * r⁻¹) by grind, i, show ε * 1 = ε by grind, show t * (p - q) * r⁻¹ = (t * r⁻¹) * (p - q) by grind] at K3
    cases hr2 with
    | inl h => rw [← h, i, show 1 * (p - q) = p - q by grind] at K3; exact K3
    | inr h =>
      have : t * r⁻¹ = -1 := by rw [show t = -r by grind]; grind
      rw [this] at K3; have := K3.neg; rw [show -(-1 * (p - q)) = p - q by grind] at this; exact this
  by_cases c : p = q
  · exact c
  · exfalso
    obtain ⟨r, hr, hr2⟩ := abs_ex (p - q)
    have r0 := hr.nonneg
    have := key (r / 2) (by grind)
    obtain ⟨h1, h2⟩ := this; grind
end Cert
