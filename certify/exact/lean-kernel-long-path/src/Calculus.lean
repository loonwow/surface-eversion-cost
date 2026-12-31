/- The derivatives of the exact formulas in Spec.lean. -/
import Spec
import Model
section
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
end
section
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
attribute [local instance] arA

section noar
attribute [-instance] arA
theorem P1 : (P 1 : α) = 1 / 2 := by
  have := P_mul_pow (α := α) 1; rw [show ((1:Nat):Int) = 1 from rfl] at this; grind
theorem P2 : (P 2 : α) = 1 / 4 := by
  have := P_mul_pow (α := α) 2; rw [show ((2:Nat):Int) = 2 from rfl] at this; grind
theorem P3 : (P 3 : α) = 1 / 8 := by
  have := P_mul_pow (α := α) 3; rw [show ((3:Nat):Int) = 3 from rfl] at this; grind
theorem P16 : (P 16 : α) = 1 / 65536 := by
  have := P_mul_pow (α := α) 16; rw [show ((16:Nat):Int) = 16 from rfl] at this; grind
theorem c2 : ((2:Int):α) = 2 := Ring.intCast_ofNat 2
theorem c1' : ((1:Int):α) = 1 := Ring.intCast_one
end noar

/-- j is a jet: its entries are the derivatives of its first entry -/
structure JD (j : α → α → J α) (x y : α) : Prop where
  dx : HasD (fun t => (j t y).v) (j x y).x x
  dy : HasD (fun t => (j x t).v) (j x y).y y
  dxx : HasD (fun t => (j t y).x) (j x y).xx x
  dxy : HasD (fun t => (j x t).x) (j x y).xy y
  dyy : HasD (fun t => (j x t).y) (j x y).yy y
section
variable {j k : α → α → J α} {x y : α}
theorem JD.add (h : JD j x y) (h' : JD k x y) : JD (fun x y => j x y + k x y) x y :=
  ⟨h.dx.add h'.dx, h.dy.add h'.dy, h.dxx.add h'.dxx, h.dxy.add h'.dxy, h.dyy.add h'.dyy⟩
theorem JD.neg (h : JD j x y) : JD (fun x y => -j x y) x y := ⟨h.dx.neg, h.dy.neg, h.dxx.neg, h.dxy.neg, h.dyy.neg⟩
theorem JD.sub (h : JD j x y) (h' : JD k x y) : JD (fun x y => j x y - k x y) x y :=
  ⟨h.dx.sub h'.dx, h.dy.sub h'.dy, h.dxx.sub h'.dxx, h.dxy.sub h'.dxy, h.dyy.sub h'.dyy⟩
theorem JD.cst (c : α) : JD (fun _ _ => J.cst c) x y := by
  have e : (zr : α) = 0 := by show ((0:Int):α) * P 0 = 0; rw [Ring.intCast_zero]; grind
  have h : ∀ (c x : α), HasD (fun _ => c) zr x := fun c x => by rw [e]; exact HasD.cst c x
  exact ⟨h _ _, h _ _, h _ _, h _ _, h _ _⟩
end
section noar2
attribute [-instance] arA
theorem mulr {f : α → α} {a x : α} (c : α) (h : HasD f a x) : HasD (fun t => f t * c) (a * c) x :=
  (h.smul c).congr (fun _ => by grind) (by grind)
theorem m_xx {av ax bv bx : α → α} {axx bxx t : α} (h1 : HasD av (ax t) t) (h2 : HasD ax axx t) (k1 : HasD bv (bx t) t) (k2 : HasD bx bxx t) :
    HasD (fun s => ax s * bv s + av s * bx s) (axx * bv t + (ax t * ((2:Int):α) * P 0) * bx t + av t * bxx) t :=
  ((h2.mul k1).add (h1.mul k2)).congr (fun _ => rfl) (by rw [P_zero, c2]; grind)
theorem m_xy {av ax bv bx : α → α} {ay by' axy bxy t : α} (h1 : HasD av ay t) (h2 : HasD ax axy t) (k1 : HasD bv by' t) (k2 : HasD bx bxy t) :
    HasD (fun s => ax s * bv s + av s * bx s) (axy * bv t + ax t * by' + ay * bx t + av t * bxy) t :=
  ((h2.mul k1).add (h1.mul k2)).congr (fun _ => rfl) (by grind)
theorem d_x {av cv : α → α} {a' c' t : α} (h : HasD av a' t) (k : HasD cv c' t) (hc : cv t ≠ 0) :
    HasD (fun s => av s * (cv s)⁻¹) ((a' - av t * (cv t)⁻¹ * c') * (cv t)⁻¹) t :=
  (h.mul (k.inv hc)).congr (fun _ => rfl) (by grind)
theorem d_xx {av ax cv cx : α → α} {ay cy axy cxy t : α} (h1 : HasD av ay t) (h2 : HasD ax axy t) (k1 : HasD cv cy t) (k2 : HasD cx cxy t)
    (hc : cv t ≠ 0) :
    HasD (fun s => (ax s - av s * (cv s)⁻¹ * cx s) * (cv s)⁻¹)
      ((axy - (ax t - av t * (cv t)⁻¹ * cx t) * (cv t)⁻¹ * cy - (ay - av t * (cv t)⁻¹ * cy) * (cv t)⁻¹ * cx t - av t * (cv t)⁻¹ * cxy) * (cv t)⁻¹) t :=
  ((h2.sub ((d_x h1 k1 hc).mul k2)).mul (k1.inv hc)).congr (fun _ => rfl) (by grind)
theorem dbl (p i axx cxx r q : α) : (axx - (p * ((2:Int):α) * P 0) * r - q * cxx) * i = (axx - p * r - p * r - q * cxx) * i := by
  rw [P_zero, c2]; grind
end noar2
section
variable {j k : α → α → J α} {x y : α}
theorem JD.sc (h : JD j x y) (a b : Int) : JD (fun x y => (j x y).sc a b) x y :=
  ⟨mulr _ (mulr _ h.dx), mulr _ (mulr _ h.dy), mulr _ (mulr _ h.dxx), mulr _ (mulr _ h.dxy), mulr _ (mulr _ h.dyy)⟩
theorem JD.mul (h : JD j x y) (h' : JD k x y) : JD (fun x y => j x y * k x y) x y :=
  ⟨h.dx.mul h'.dx, h.dy.mul h'.dy, m_xx h.dx h.dxx h'.dx h'.dxx, m_xy h.dy h.dxy h'.dy h'.dxy, m_xx h.dy h.dyy h'.dy h'.dyy⟩
/-- the reciprocal used in divisions -/
def rI (c : J α) : α := Inv.inv c.v
theorem JD.div (h : JD j x y) (h' : JD k x y) (hc : (k x y).v ≠ 0) : JD (fun x y => (j x y).div (k x y) (rI (k x y))) x y := by
  refine ⟨d_x h.dx h'.dx hc, d_x h.dy h'.dy hc, ?_, ?_, ?_⟩
  · exact (d_xx h.dx h.dxx h'.dx h'.dxx hc).congr (fun _ => rfl) (dbl _ _ _ _ _ _)
  · exact d_xx h.dy h.dxy h'.dy h'.dxy hc
  · exact (d_xx h.dy h.dyy h'.dy h'.dyy hc).congr (fun _ => rfl) (dbl _ _ _ _ _ _)
end
structure CD (j : α → α → C2 α) (x y : α) : Prop where
  re : JD (fun x y => (j x y).re) x y
  im : JD (fun x y => (j x y).im) x y
section
variable {j k : α → α → C2 α} {x y : α}
theorem CD.add (h : CD j x y) (h' : CD k x y) : CD (fun x y => j x y + k x y) x y := ⟨h.re.add h'.re, h.im.add h'.im⟩
theorem CD.sub (h : CD j x y) (h' : CD k x y) : CD (fun x y => j x y - k x y) x y := ⟨h.re.sub h'.re, h.im.sub h'.im⟩
theorem CD.mul (h : CD j x y) (h' : CD k x y) : CD (fun x y => j x y * k x y) x y :=
  ⟨(h.re.mul h'.re).sub (h.im.mul h'.im), (h.re.mul h'.im).add (h.im.mul h'.re)⟩
theorem CD.mi (h : CD j x y) : CD (fun x y => (j x y).mi) x y := ⟨h.im.neg, h.re⟩
theorem CD.half (h : CD j x y) : CD (fun x y => (j x y).half) x y := ⟨h.re.sc 1 1, h.im.sc 1 1⟩
theorem CD.dot (h : CD j x y) (h' : CD k x y) : JD (fun x y => dotC (j x y) (k x y)) x y := (h.re.mul h'.re).add (h.im.mul h'.im)
end
/-- the coordinate jets -/
def bx (x : α) : J α := ⟨x, Ar.cst 1 0, zr, zr, zr, zr⟩
def by' (y : α) : J α := ⟨y, zr, Ar.cst 1 0, zr, zr, zr⟩
theorem zr0 : (zr : α) = 0 := by show ((0:Int):α) * P 0 = 0; rw [Ring.intCast_zero]; grind
theorem cst1 : (Ar.cst 1 0 : α) = 1 := by show ((1:Int):α) * P 0 = 1; rw [Ring.intCast_one, P_zero]; grind
theorem HDz (c x : α) : HasD (fun _ => c) zr x := by rw [zr0]; exact HasD.cst c x
theorem bxD (x y : α) : JD (fun x _ => bx x) x y :=
  ⟨by show HasD (fun t => t) (Ar.cst 1 0) x; rw [cst1]; exact HasD.id x, HDz _ _, HDz _ _, HDz _ _, HDz _ _⟩
theorem byD (x y : α) : JD (fun _ y => by' y) x y :=
  ⟨HDz _ _, by show HasD (fun t => t) (Ar.cst 1 0) y; rw [cst1]; exact HasD.id y, HDz _ _, HDz _ _, HDz _ _⟩
def ch (k : Nat) (x y : α) : C2 α × C2 α := chart k (bx x) (by' y)
theorem chD (k : Nat) (x y : α) : CD (fun x y => (ch k x y).1) x y ∧ CD (fun x y => (ch k x y).2) x y := by
  have o := JD.cst (x := x) (y := y) (Ar.cst 1 0 : α)
  have z' := JD.cst (x := x) (y := y) (zr : α)
  have X := bxD x y; have Y := byD x y
  have q := (X.sc 2 0).add (((o.sub X).mul (o.add (Y.mul Y))).sc 1 1)
  unfold ch chart; simp only
  split
  · exact ⟨⟨X, Y⟩, ⟨o, z'⟩⟩
  split
  · exact ⟨⟨o, z'⟩, ⟨X, Y⟩⟩
  split
  · exact ⟨⟨q, z'⟩, ⟨o, Y.neg⟩⟩
  · exact ⟨⟨z', q⟩, ⟨o, Y.neg⟩⟩
theorem psiD (r : α) {ab : α → α → C2 α × C2 α} {x y : α} (h1 : CD (fun x y => (ab x y).1) x y) (h2 : CD (fun x y => (ab x y).2) x y) :
    (JD (fun x y => (psiND r (ab x y)).1.1) x y ∧ JD (fun x y => (psiND r (ab x y)).1.2.1) x y ∧ JD (fun x y => (psiND r (ab x y)).1.2.2) x y) ∧
      JD (fun x y => (psiND r (ab x y)).2) x y := by
  have a2 := h1.mul h1; have b2 := h2.mul h2; have p := h1.mul h2
  have a4 := a2.mul a2; have b4 := b2.mul b2; have q := p.mul p
  have r2 := JD.cst (x := x) (y := y) (Ar.sc r 2 0)
  have m : CD (fun x y => (⟨((ab x y).1 * (ab x y).2 * ((ab x y).1 * (ab x y).2)).re * J.cst (Ar.sc r 2 0),
    ((ab x y).1 * (ab x y).2 * ((ab x y).1 * (ab x y).2)).im * J.cst (Ar.sc r 2 0)⟩ : C2 α)) x y := ⟨q.re.mul r2, q.im.mul r2⟩
  have df := a4.sub b4
  have d := df.add m; have ds := df.sub m
  have n1 := (p.mul (a2.sub b2)).mi
  have n2 := p.mul (a2.add b2)
  have n3 := ((a4.add b4).mi).half
  have dd := d.dot d; have nd := n3.dot d
  refine ⟨⟨n1.dot d, n2.dot d, nd.add (dd.sc 1 1)⟩, ?_⟩
  exact ((((((n1.dot n1).add (n2.dot n2)).add (n3.dot n3)).sc 1 1).sub ((ds.dot d).sc 1 3)).add nd).add (dd.sc 1 2)
theorem sphD {ab : α → α → C2 α × C2 α} {x y : α} (h1 : CD (fun x y => (ab x y).1) x y) (h2 : CD (fun x y => (ab x y).2) x y) :
    (JD (fun x y => (sphND (ab x y)).1.1) x y ∧ JD (fun x y => (sphND (ab x y)).1.2.1) x y ∧ JD (fun x y => (sphND (ab x y)).1.2.2) x y) ∧
      JD (fun x y => (sphND (ab x y)).2) x y := by
  have aa := h1.dot h1; have bb := h2.dot h2
  exact ⟨⟨(h1.dot h2).sc 2 0, ((h1.im.mul h2.re).sub (h1.re.mul h2.im)).sc 2 0, bb.sub aa⟩, aa.add bb⟩
end Cert
end
section
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
attribute [local instance] arA

/-- value of a complex jet -/
def vC (a : C2 α) : Co α := ⟨a.re.v, a.im.v⟩
section noar
attribute [-instance] arA
theorem half1 (x : α) : x * ((1:Int):α) * P 1 = 1 / 2 * x := by rw [c1', P1]; grind
theorem half2 (x : α) : x * ((1:Int):α) * P 2 = 1 / 4 * x := by rw [c1', P2]; grind
theorem half3 (x : α) : x * ((1:Int):α) * P 3 = 1 / 8 * x := by rw [c1', P3]; grind
theorem dbl0 (x : α) : x * ((2:Int):α) * P 0 = 2 * x := by rw [c2, P_zero]; grind
theorem ce {a b : Co α} (h : a.re = b.re) (h' : a.im = b.im) : a = b := by cases a; cases b; simp only at h h'; rw [h, h']
theorem mre (a b : Co α) : (a * b).re = a.re * b.re - a.im * b.im := rfl
theorem mim (a b : Co α) : (a * b).im = a.re * b.im + a.im * b.re := rfl
theorem are (a b : Co α) : (a + b).re = a.re + b.re := rfl
theorem aim (a b : Co α) : (a + b).im = a.im + b.im := rfl
theorem sre (a b : Co α) : (a - b).re = a.re - b.re := rfl
theorem sim (a b : Co α) : (a - b).im = a.im - b.im := rfl
macro "co" : tactic => `(tactic| (apply ce <;> simp only [D, Dst, N, Co.real, Co.i, mre, mim, are, aim, sre, sim] <;> grind))
theorem Dv (r : α) (a b : Co α) :
    (a * a) * (a * a) - (b * b) * (b * b) + ⟨((a * b) * (a * b)).re * (2 * r), ((a * b) * (a * b)).im * (2 * r)⟩ = D r a b := by co
theorem Dsv (r : α) (a b : Co α) :
    (a * a) * (a * a) - (b * b) * (b * b) - ⟨((a * b) * (a * b)).re * (2 * r), ((a * b) * (a * b)).im * (2 * r)⟩ = Dst r a b := by co
def mI (a : Co α) : Co α := ⟨-a.im, a.re⟩
theorem N0v (a b : Co α) : mI ((a * b) * (a * a - b * b)) = N a b 0 := by unfold mI; co
theorem N1v (a b : Co α) : (a * b) * (a * a + b * b) = N a b 1 := by co
theorem N2v (a b : Co α) : (⟨1 / 2 * (mI ((a * a) * (a * a) + (b * b) * (b * b))).re, 1 / 2 * (mI ((a * a) * (a * a) + (b * b) * (b * b))).im⟩ : Co α) = N a b 2 := by unfold mI; co
end noar
theorem psi_v (r : α) (ab : C2 α × C2 α) :
    (psiND r ab).1.1.v = A r (vC ab.1) (vC ab.2) 0 ∧ (psiND r ab).1.2.1.v = A r (vC ab.1) (vC ab.2) 1 ∧
    (psiND r ab).1.2.2.v = A r (vC ab.1) (vC ab.2) 2 ∧ (psiND r ab).2.v = C r (vC ab.1) (vC ab.2) := by
  obtain ⟨a, b⟩ := ab
  have hd := Dv r (vC a) (vC b); have hs := Dsv r (vC a) (vC b)
  have h0 := N0v (vC a) (vC b); have h1 := N1v (vC a) (vC b); have h2 := N2v (vC a) (vC b)
  unfold A C
  simp only
  rw [← hd, ← hs, ← h0, ← h1, ← h2, ← half1, ← half1, ← half2, ← half3, ← half1, ← half1, ← dbl0]
  exact ⟨rfl, rfl, rfl, rfl⟩
end Cert
end
section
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
end
section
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
end Cert
end
section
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
end
section
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {σ : α}

/-! ## one cell -/
section
variable {u v : α} (hu : Bd u 1) (hv : Bd v 1)
attribute [local instance] arA
attribute [local irreducible] F.add F.sub F.mul F.neg F.sc F.cst En F.affu F.affv inverse
structure TR (u v : α) (a : T3 F) (b : T3 α) : Prop where
  h1 : LL (DR u v) a.1 b.1
  h2 : LL (DR u v) a.2.1 b.2.1
  h3 : LL (DR u v) a.2.2 b.2.2
include hu hv
theorem subDR {a b : D5 F} {x y : D5 α} (h : DR u v a x) (k : DR u v b y) : DR u v (a.sub b) (x.sub y) :=
  ⟨Esub hu hv h.ex k.ex, Esub hu hv h.ey k.ey, Esub hu hv h.exx k.exx, Esub hu hv h.exy k.exy, Esub hu hv h.eyy k.eyy⟩
theorem scDR {a : D5 F} {x : D5 α} (h : DR u v a x) (k j : Int) : DR u v (a.sc k j) (x.sc k j) :=
  ⟨Esc hu hv h.ex k j, Esc hu hv h.ey k j, Esc hu hv h.exx k j, Esc hu hv h.exy k j, Esc hu hv h.eyy k j⟩
theorem oneR {a : Cub F} {b : Cub α} {q : D5 F} {q' : D5 α} (h : QR u v a b) (k : DR u v q q') : LL (DR u v) (oneOf a q) (oneOf b q') := by
  have a1 := scDR hu hv h.h1 3 1; have a2 := scDR hu hv h.h2 9 2; have a3 := scDR hu hv h.h3 27 3
  exact .cons h.h0 (.cons a1 (.cons (subDR hu hv a2 h.h0) (.cons (subDR hu hv a3 a1) (.cons (scDR hu hv a2 (-1) 0) (.cons (subDR hu hv k a3) .nil)))))
theorem ocubsR {p q : J F × J F × J F} {p' q' : J α × J α × J α} (h : R3 u v p p') (k : R3 u v q q') : TR u v (ocubs p q) (ocubs p' q') := by
  have m := mapD5 hu hv (monosR hu hv k.h1 k.h2 k.h3)
  have c := cubsR hu hv h k
  exact ⟨oneR hu hv c.h1 (linDR hu hv _ m), oneR hu hv c.h2 (linDR hu hv _ m), oneR hu hv c.h3 (linDR hu hv _ m)⟩
end
end Cert
end
section
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {σ : α}

/-! ## one cell -/
theorem cubF_ok {n m : (J F × J F × J F) × J F} {q : T3 F} (h : cubF n m = some q) : ∃ i k, inverse n.2.v = some i ∧ inverse m.2.v = some k ∧
    q = ocubs (n.1.1.div n.2 i, n.1.2.1.div n.2 i, n.1.2.2.div n.2 i) (m.1.1.div m.2 k, m.1.2.1.div m.2 k, m.1.2.2.div m.2 k) := by
  unfold cubF at h
  cases a : inverse n.2.v with
  | none => rw [a] at h; cases h
  | some i => cases b : inverse m.2.v with
    | none => rw [a, b] at h; cases h
    | some k => rw [a, b] at h; cases h; exact ⟨i, k, rfl, rfl, rfl⟩
theorem cubG_eq (ab : C2 F × C2 F) : cubG ab = cubF (psiND r3F ab) (sphND ab) := rfl
section
attribute [local irreducible] F.add F.sub F.mul F.neg F.sc F.cst En F.affu F.affv inverse q1 q2 q3 q4 q5 q6
theorem cellCubO_sound {u v r : α} (hu : Bd u 1) (hv : Bd v 1) (hr : 0 ≤ r) (hr2 : r ^ 2 = 3) {c : Cell} {q : T3 F}
    (h : cellCubO c = some q) : (nd r c.ch (cX c u) (cY c v)).2.v ≠ 0 ∧ TR u v q (cubO r c.ch (cX c u) (cY c v)) := by
  have c1 : En u v (Ar.cst 1 0 : F) (@Ar.cst α arA 1 0) := Ecst 1 0
  have z1 : En u v (zr : F) (@zr α arA) := Ezr
  have X : JR u v ⟨F.affu c.x c.kx, Ar.cst 1 0, zr, zr, zr, zr⟩ (bx (cX c u)) := ⟨affu_sound hu c.x c.kx, c1, z1, z1, z1, z1⟩
  have Y : JR u v ⟨F.affv c.y c.ky, zr, Ar.cst 1 0, zr, zr, zr⟩ (by' (cY c v)) := ⟨affv_sound hv c.y c.ky, z1, c1, z1, z1, z1⟩
  obtain ⟨a1, a2⟩ := chartR hu hv c.ch X Y
  change CR u v (cellAB c).1 (ch c.ch (cX c u) (cY c v)).1 at a1
  change CR u v (cellAB c).2 (ch c.ch (cX c u) (cY c v)).2 at a2
  unfold cellCubO at h; rw [cubG_eq] at h
  generalize cellAB c = AB at *
  obtain ⟨p1, p2⟩ := psiR hu hv (r3_sound hr hr2) a1 a2
  obtain ⟨s1, s2⟩ := sphR hu hv a1 a2
  obtain ⟨i, k, hi, hk, e⟩ := cubF_ok h
  have i1 := inverse_sound hu hv p2.e hi
  have k1 := inverse_sound hu hv s2.e hk
  rw [e]
  refine ⟨i1.1, ?_⟩
  exact ocubsR hu hv ⟨p1.h1.div hu hv p2 i1.2, p1.h2.div hu hv p2 i1.2, p1.h3.div hu hv p2 i1.2⟩
    ⟨s1.h1.div hu hv s2 k1.2, s1.h2.div hu hv s2 k1.2, s1.h3.div hu hv s2 k1.2⟩
end
end Cert
end
section
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {σ : α}

theorem dvec_eqO {r : α} (d : PartialsOf r (O r)) (k : Fin 4) (hC : ∀ x y, InRect k x y → C r (za k x y) (zb k x y) ≠ 0) (s : α) {x y : α} (h : InRect k x y) :
    g d k s x y = gSO (cubO r k.val x y) s ∧ M d k s x y = MSO (cubO r k.val x y) s := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := partials_eqO d k hC s x y h
  unfold g M E1 F1 G1 normal; rw [e1, e2, e3, e4, e5]; exact ⟨rfl, rfl⟩
end Cert
end
