/- The derivatives of the exact formulas in Spec.lean. -/
import Spec
import Model
open Lean Lean.Grind Std Spec
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {σ : α}
/-- p holds near 0;  E(t) → a for t → 0 -/
def Nr (p : α → Prop) : Prop := ∃ δ, 0 < δ ∧ ∀ t, -δ < t → t < δ → p t
def Lim (E : α → α) (a : α) : Prop := ∀ ε, 0 < ε → Nr fun t => Bd (E t - a) ε
theorem min2 {a b : α} (ha : 0 < a) (hb : 0 < b) : ∃ d, 0 < d ∧ d ≤ a ∧ d ≤ b := by
  by_cases c : a ≤ b
  · exact ⟨a, ha, by grind, c⟩
  · exact ⟨b, hb, by grind, by grind⟩
theorem abs_ex (t : α) : ∃ r, Bd t r ∧ (r = t ∨ r = -t) := by
  by_cases c : 0 ≤ t
  · exact ⟨t, ⟨by grind, by grind⟩, .inl rfl⟩
  · exact ⟨-t, ⟨by grind, by grind⟩, .inr rfl⟩
theorem half_pos' {a : α} (h : 0 < a) : 0 < a / 2 := by grind
theorem Nr.and {p q s : α → Prop} (h : Nr p) (k : Nr q) (H : ∀ t, p t → q t → s t) : Nr s := by
  obtain ⟨a, a0, h⟩ := h; obtain ⟨b, b0, k⟩ := k; obtain ⟨d, d0, d1, d2⟩ := min2 a0 b0
  exact ⟨d, d0, fun t _ _ => H t (h t (by grind) (by grind)) (k t (by grind) (by grind))⟩
theorem Nr.imp {p q : α → Prop} (h : Nr p) (H : ∀ t, p t → q t) : Nr q := h.and h fun t a _ => H t a
theorem Nr.all {p : α → Prop} (h : ∀ t, p t) : Nr p := ⟨1, OrderedRing.zero_lt_one, fun t _ _ => h t⟩
theorem Lim.cst (a : α) : Lim (fun _ => a) a := fun ε he => .all fun _ => by constructor <;> grind
theorem Lim.id : Lim (fun t : α => t) 0 := fun ε he => ⟨ε, he, fun t _ _ => by constructor <;> grind⟩
theorem Lim.add {E G : α → α} {a b : α} (h : Lim E a) (k : Lim G b) : Lim (fun t => E t + G t) (a + b) := fun ε he =>
  (h _ (half_pos' he)).and (k _ (half_pos' he)) fun t ⟨_, _⟩ ⟨_, _⟩ => by constructor <;> grind
theorem Lim.mul {E G : α → α} {a b : α} (h : Lim E a) (k : Lim G b) : Lim (fun t => E t * G t) (a * b) := fun ε he => by
  obtain ⟨A, hA, _⟩ := abs_ex a; obtain ⟨B, hB, _⟩ := abs_ex b
  have o := OrderedRing.zero_lt_one (R := α); have := hA.nonneg; have := hB.nonneg
  have i : (A + B + 1) * (A + B + 1)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  obtain ⟨d, d0, d1, d2⟩ := min2 o (OrderedRing.mul_pos he (inv_pos (show 0 < A + B + 1 by grind)))
  have m1 := OrderedRing.mul_le_mul_of_nonneg_left d1 (lle d0)
  have m2 := OrderedRing.mul_le_mul_of_nonneg_right d2 (show 0 ≤ A + B + 1 by grind)
  have m3 : ε * (A + B + 1)⁻¹ * (A + B + 1) = ε := by grind
  refine (h d d0).and (k d d0) fun t x y => ?_
  rw [show E t * G t - a * b = (E t - a) * (G t - b) + (E t - a) * b + a * (G t - b) by grind]
  exact (((x.mul y).add (x.mul hB)).add (hA.mul y)).mono (by grind)
theorem Lim.near {E : α → α} {a b : α} (h : Lim E a) (hb : b < a) : Nr fun t => b < E t :=
  (h _ (half_pos' (show 0 < a - b by grind))).imp fun t ⟨_, _⟩ => by grind
theorem inv_le {a b : α} (ha : 0 < a) (h : a ≤ b) : Bd b⁻¹ a⁻¹ := by
  have hb : 0 < b := by grind
  have i1 : a * a⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have i2 : b * b⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have p := inv_pos hb; have q := inv_pos ha
  refine ⟨by grind, ?_⟩
  have := OrderedRing.mul_le_mul_of_nonneg_right h (mul_nn (lle p) (lle q)); grind
theorem Lim.inv {E : α → α} {a : α} (h : Lim E a) (ha : 0 < a) : Lim (fun t => (E t)⁻¹) a⁻¹ := fun ε he => by
  have a2 := half_pos' ha; have ia := inv_pos ha; have ib := inv_pos a2
  have i1 : a * a⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have i2 : a / 2 * (a / 2)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  refine (h.near (show a / 2 < a by grind)).and (h (ε * (a * (a / 2))) (OrderedRing.mul_pos he (OrderedRing.mul_pos ha a2))) fun t x y => ?_
  have i3 : E t * (E t)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  rw [show (E t)⁻¹ - a⁻¹ = -((E t - a) * (E t)⁻¹ * a⁻¹) by clear x ia ib i2 h; generalize (E t)⁻¹ = I at *; generalize a⁻¹ = J at *; grind]
  exact ((y.mul (inv_le a2 (lle x))).mul (Bd.self (lle ia))).neg.mono (by
    rw [show ε * (a * (a / 2)) * (a / 2)⁻¹ * a⁻¹ = ε * (a / 2 * (a / 2)⁻¹) * (a * a⁻¹) by grind, i1, i2]; grind)
open Classical in
/-- the derivative as a limit of difference quotients φ -/
theorem HasD_iff {f : α → α} {a x : α} : HasD f a x ↔ ∃ φ, Nr (fun t => f (x + t) - f x = t * φ t) ∧ Lim φ a := by
  constructor
  · intro h
    have i : ∀ t : α, t ≠ 0 → t * t⁻¹ = 1 := fun _ => Field.mul_inv_cancel
    refine ⟨fun t => if t = 0 then a else (f (x + t) - f x) * t⁻¹, .all fun t => ?_, fun ε he => ?_⟩
    · by_cases c : t = 0
      · subst c; grind
      · simp only [if_neg c]; have := i t c; grind
    · obtain ⟨δ, d0, H⟩ := h ε he
      refine ⟨δ, d0, fun t h1 h2 => ?_⟩
      dsimp only
      by_cases c : t = 0
      · rw [if_pos c]; constructor <;> grind
      · obtain ⟨r, hr, e⟩ := abs_ex t
        have K : Bd (f (x + t) - f x - t * a) (ε * r) := H t r h1 h2 hr.1 hr.2
        have k := i t c; have r0 := hr.nonneg; have l := i r (by grind)
        have : Bd t⁻¹ r⁻¹ := by
          have := inv_pos (show 0 < r by grind)
          rcases e with rfl | rfl
          · constructor <;> grind
          · rw [show t⁻¹ = -(-t)⁻¹ by grind]; constructor <;> grind
        rw [if_neg c, show (f (x + t) - f x) * t⁻¹ - a = (f (x + t) - f x - t * a) * t⁻¹ by grind]
        exact (K.mul this).mono (by grind)
  · intro ⟨φ, e, l⟩ ε he
    obtain ⟨δ, d0, H⟩ := e.and (l ε he) fun t => And.intro
    refine ⟨δ, d0, fun t r t1 t2 c d => ?_⟩
    obtain ⟨e, l⟩ := H t t1 t2
    rw [e, show t * φ t - t * a = t * (φ t - a) by grind]; exact ((show Bd t r from ⟨c, d⟩).mul l).mono (by grind)
theorem _root_.Spec.HasD.cont {f : α → α} {a x : α} (h : HasD f a x) : Lim (fun t => f (x + t)) (f x) := by
  obtain ⟨φ, e, l⟩ := HasD_iff.mp h
  exact fun ε he => e.and ((Lim.id.mul l).add (.cst (f x)) ε he) fun t e k => by constructor <;> obtain ⟨_, _⟩ := k <;> grind
theorem _root_.Spec.HasD.congr {f g : α → α} {a b x : α} (h : HasD f a x) (e : ∀ t, g t = f t) (e' : b = a) : HasD g b x := by
  obtain rfl : g = f := funext e
  exact e' ▸ h
theorem _root_.Spec.HasD.cst (c x : α) : HasD (fun _ => c) 0 x := HasD_iff.mpr ⟨_, .all fun t => by grind, .cst 0⟩
theorem _root_.Spec.HasD.id (x : α) : HasD (fun t => t) 1 x := HasD_iff.mpr ⟨_, .all fun t => by grind, .cst 1⟩
theorem _root_.Spec.HasD.add {f g : α → α} {a b x : α} (h : HasD f a x) (k : HasD g b x) : HasD (fun t => f t + g t) (a + b) x := by
  obtain ⟨φ, e, l⟩ := HasD_iff.mp h; obtain ⟨ψ, i, m⟩ := HasD_iff.mp k
  exact HasD_iff.mpr ⟨_, e.and i fun t _ _ => by grind, l.add m⟩
theorem _root_.Spec.HasD.mul {f g : α → α} {a b x : α} (h : HasD f a x) (k : HasD g b x) : HasD (fun t => f t * g t) (a * g x + f x * b) x := by
  obtain ⟨φ, e, l⟩ := HasD_iff.mp h; obtain ⟨ψ, i, m⟩ := HasD_iff.mp k
  exact HasD_iff.mpr ⟨_, e.and i fun t _ _ => by grind, (l.mul k.cont).add ((Lim.cst (f x)).mul m)⟩
theorem _root_.Spec.HasD.smul {f : α → α} {a x : α} (c : α) (h : HasD f a x) : HasD (fun t => c * f t) (c * a) x :=
  ((HasD.cst c x).mul h).congr (fun _ => rfl) (by grind)
theorem _root_.Spec.HasD.neg {f : α → α} {a x : α} (h : HasD f a x) : HasD (fun t => -f t) (-a) x :=
  (h.smul (-1)).congr (fun _ => by grind) (by grind)
theorem _root_.Spec.HasD.sub {f g : α → α} {a b x : α} (h : HasD f a x) (k : HasD g b x) : HasD (fun t => f t - g t) (a - b) x :=
  (h.add k.neg).congr (fun _ => by grind) (by grind)
theorem _root_.Spec.HasD.invP {f : α → α} {a x : α} (h : HasD f a x) (hf : 0 < f x) : HasD (fun t => (f t)⁻¹) (-(a * ((f x)⁻¹ * (f x)⁻¹))) x := by
  obtain ⟨φ, e, l⟩ := HasD_iff.mp h
  refine (HasD_iff.mpr ⟨_, e.and (h.cont.near hf) fun t e k => ?_, (l.mul (h.cont.inv hf)).mul (.cst (-(f x)⁻¹))⟩).congr (fun _ => rfl) (by grind)
  have i := Field.mul_inv_cancel (show f x ≠ 0 by grind); have j := Field.mul_inv_cancel (show f (x + t) ≠ 0 by grind)
  generalize (f (x + t))⁻¹ = I at *; generalize (f x)⁻¹ = J at *; clear hf k; grind
theorem _root_.Spec.HasD.inv {f : α → α} {a x : α} (h : HasD f a x) (hf : f x ≠ 0) : HasD (fun t => (f t)⁻¹) (-(a * ((f x)⁻¹ * (f x)⁻¹))) x := by
  by_cases c : 0 < f x
  · exact h.invP c
  · exact (h.neg.invP (by grind)).neg.congr (fun t => by rw [Field.inv_neg]; grind) (by rw [Field.inv_neg]; grind)
/-- y ↦ y(t) > 0 with y² g⁵ = 1 near x: y' = -(5/2) y g'/g -/
theorem _root_.Spec.HasD.rt {g : α → α} {rt : α → α} (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1) {a x : α} (h : HasD g a x) (hg : 0 < g x) :
    HasD (fun t => rt (g t)) (-(5 * a * rt (g x) * (g x)⁻¹) / 2) x := by
  have g2 := h.mul h
  obtain ⟨φ, e, l⟩ := HasD_iff.mp (((g2.mul g2).mul h).invP (by have := pow_ps hg 5; grind))
  have sq : ∀ t, 0 < t → 0 < rt t ∧ (t * t * (t * t) * t)⁻¹ = rt t * rt t := fun t ht => by
    obtain ⟨p, q⟩ := hrt t ht; have := Field.mul_inv_cancel (show t * t * (t * t) * t ≠ 0 by have := pow_ps ht 5; grind)
    refine ⟨p, ?_⟩; generalize (t * t * (t * t) * t)⁻¹ = I at *; clear ht p; grind
  obtain ⟨y0, s0⟩ := sq _ hg
  have q0 := (hrt _ hg).2
  have near : Nr fun t => 0 < rt (g (x + t)) ∧ (rt (g (x + t)) - rt (g x)) * (rt (g (x + t)) + rt (g x)) = t * φ t :=
    e.and (h.cont.near hg) fun t e k => by obtain ⟨y1, s1⟩ := sq _ k; rw [s0, s1] at e; exact ⟨y1, by grind⟩
  have c : Lim (fun t => rt (g (x + t))) (rt (g x)) := fun ε he => near.and (Lim.id.mul l _ (OrderedRing.mul_pos he y0)) fun t ⟨y1, e⟩ k => by
    have K := k.mul (inv_le y0 (show rt (g x) ≤ rt (g (x + t)) + rt (g x) by grind))
    have i := Field.mul_inv_cancel (show rt (g x) ≠ 0 by grind); have j := Field.mul_inv_cancel (show rt (g (x + t)) + rt (g x) ≠ 0 by grind)
    simp only [← e] at K; clear s0 q0 near k y1 e
    generalize (rt (g (x + t)) + rt (g x))⁻¹ = J at *; generalize (rt (g x))⁻¹ = I at *; exact cast (by congr 1 <;> grind) K
  refine (HasD_iff.mpr ⟨_, near.imp fun t ⟨y1, e⟩ => ?_, l.mul ((c.add (.cst (rt (g x)))).inv (by grind))⟩).congr (fun _ => rfl) ?_
  · have := Field.mul_inv_cancel (show rt (g (x + t)) + rt (g x) ≠ 0 by grind)
    generalize (rt (g (x + t)) + rt (g x))⁻¹ = J at *; clear s0 q0 near c; grind
  · have i := Field.mul_inv_cancel (show rt (g x) + rt (g x) ≠ 0 by grind); have j := Field.mul_inv_cancel (show g x ≠ 0 by grind)
    rw [s0]; clear s0 near c; generalize rt (g x) = y at *; generalize (y + y)⁻¹ = J at *; generalize (g x)⁻¹ = I at *; generalize g x = z at *
    grind
theorem Pv {x : α} (n : Nat) (h : x * 2 ^ n = 1) : P (n : Int) = x := by
  have := P_mul_pow (α := α) n; have : (2:α) ^ n ≠ 0 := by intro e; rw [e] at h; grind
  grind
theorem P1 : (P 1 : α) = 1 / 2 := Pv 1 (by grind)
theorem P2 : (P 2 : α) = 1 / 4 := Pv 2 (by grind)
theorem P3 : (P 3 : α) = 1 / 8 := Pv 3 (by grind)
theorem P4 : (P 4 : α) = 1 / 16 := Pv 4 (by grind)
theorem P8 : (P 8 : α) = 1 / 256 := Pv 8 (by grind)
theorem c2 : ((2:Int):α) = 2 := Ring.intCast_ofNat 2
theorem c1' : ((1:Int):α) = 1 := Ring.intCast_one
theorem zr0 : @zr α arA = 0 := by show ((0:Int):α) * P 0 = 0; rw [Ring.intCast_zero]; grind
theorem cst1 : @Ar.cst α arA 1 0 = 1 := one_v
theorem ce {a b : Co α} (h : a.re = b.re) (h' : a.im = b.im) : a = b := by cases a; cases b; simp only at h h'; rw [h, h']
theorem mre (a b : Co α) : (a * b).re = a.re * b.re - a.im * b.im := rfl
theorem mim (a b : Co α) : (a * b).im = a.re * b.im + a.im * b.re := rfl
theorem are (a b : Co α) : (a + b).re = a.re + b.re := rfl
theorem aim (a b : Co α) : (a + b).im = a.im + b.im := rfl
theorem sre (a b : Co α) : (a - b).re = a.re - b.re := rfl
theorem sim (a b : Co α) : (a - b).im = a.im - b.im := rfl
/-! what the operations on jets are over α -/
section
variable (a b : J α) (z w : C2 α) (i t : α) (k j : Int)
theorem jm : (letI := arA (α := α); a * b) = ⟨a.v * b.v, a.x * b.v + a.v * b.x, a.y * b.v + a.v * b.y, a.xx * b.v + a.x * ((2:Int):α) * P 0 * b.x + a.v * b.xx,
  a.xy * b.v + a.x * b.y + a.y * b.x + a.v * b.xy, a.yy * b.v + a.y * ((2:Int):α) * P 0 * b.y + a.v * b.yy⟩ := rfl
theorem ja : (letI := arA (α := α); a + b) = ⟨a.v + b.v, a.x + b.x, a.y + b.y, a.xx + b.xx, a.xy + b.xy, a.yy + b.yy⟩ := rfl
theorem js : (letI := arA (α := α); a - b) = ⟨a.v - b.v, a.x - b.x, a.y - b.y, a.xx - b.xx, a.xy - b.xy, a.yy - b.yy⟩ := rfl
theorem jn : (letI := arA (α := α); -a) = ⟨-a.v, -a.x, -a.y, -a.xx, -a.xy, -a.yy⟩ := rfl
theorem jsc : (letI := arA (α := α); a.sc k j) = ⟨a.v * k * P j, a.x * k * P j, a.y * k * P j, a.xx * k * P j, a.xy * k * P j, a.yy * k * P j⟩ := rfl
theorem jd : (letI := arA (α := α); a.div b i) =
    let p := a.v * i; let q := (a.x - p * b.x) * i; let s := (a.y - p * b.y) * i
    ⟨p, q, s, (a.xx - q * ((2:Int):α) * P 0 * b.x - p * b.xx) * i, (a.xy - q * b.y - s * b.x - p * b.xy) * i,
      (a.yy - s * ((2:Int):α) * P 0 * b.y - p * b.yy) * i⟩ := rfl
theorem cm : (letI := arA (α := α); z * w) = letI := arA (α := α); ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩ := rfl
theorem ca : (letI := arA (α := α); z + w) = letI := arA (α := α); ⟨z.re + w.re, z.im + w.im⟩ := rfl
theorem cs : (letI := arA (α := α); z - w) = letI := arA (α := α); ⟨z.re - w.re, z.im - w.im⟩ := rfl
theorem asc : (letI := arA (α := α); Ar.sc t k j) = t * k * P j := rfl
end
theorem zadd (x : α) : 0 + x = x := by grind
/-- writes jets out as polynomials -/
macro "jets" : tactic => `(tactic| simp only [psiND, sphND, chart, dotC, C2.mi, C2.half, J.cst, jm, ja, js, jn, jsc, jd, cm, ca, cs, asc, zr0, cst1,
  P1, P2, P3, P4, P8, P_zero, c1', c2, Ring.intCast_ofNat, Semiring.mul_zero, Semiring.zero_mul, Semiring.add_zero, zadd, Semiring.mul_one, Semiring.one_mul,
  AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_zero, reduceIte])
theorem mulr {f : α → α} {a x : α} (c : α) (h : HasD f a x) : HasD (fun t => f t * c) (a * c) x :=
  (h.smul c).congr (fun _ => by grind) (by grind)
/-- p³ a + p² q b + p q² c + q³ d -/
def cub3 (p q a b c d : α) : α := p^3 * a + p^2 * q * b + p * q^2 * c + q^3 * d
theorem cub3D (p q : α) {a b c d : α → α} {a' b' c' d' x : α} (h1 : HasD a a' x) (h2 : HasD b b' x) (h3 : HasD c c' x) (h4 : HasD d d' x) :
    HasD (fun t => cub3 p q (a t) (b t) (c t) (d t)) (cub3 p q a' b' c' d') x := (((h1.smul _).add (h2.smul _)).add (h3.smul _)).add (h4.smul _)
theorem ev_f (s a b c d : α) : cub3 1 s a b c d = a + s * (b + s * (c + s * (d + s * 0))) := by unfold cub3; grind
theorem ev_b (s a b c d : α) : cub3 s 1 a b c d = d + s * (c + s * (b + s * (a + s * 0))) := by unfold cub3; grind
/-- value at s of a polynomial with coefficients f(q_i) -/
def evD (s : α) (f : D5 α → α) : List (D5 α) → α
  | [] => 0
  | q :: qs => f q + s * evD s f qs
/-- the derivative vectors computed from the polynomials in s -/
def dvecO (f : D5 α → α) (q : T3 α) (s : α) : Vec α
  | 0 => evD s f q.1
  | 1 => evD s f q.2.1
  | 2 => evD s f q.2.2
def gSO (q : T3 α) (s : α) : α :=
  let px := dvecO D5.x q s; let py := dvecO D5.y q s
  Spec.dot px px * Spec.dot py py - Spec.dot px py ^ 2
def MSO (q : T3 α) (s : α) : α :=
  let px := dvecO D5.x q s; let py := dvecO D5.y q s; let n := Spec.cross px py
  Spec.dot px px * Spec.dot (dvecO D5.yy q s) n - 2 * Spec.dot px py * Spec.dot (dvecO D5.xy q s) n + Spec.dot py py * Spec.dot (dvecO D5.xx q s) n
def cX (c : Cell) (u : α) : α := ((c.x : α) + u) * P c.kx
def cY (c : Cell) (v : α) : α := ((c.y : α) + v) * P c.ky
attribute [local instance] arA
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
theorem HDz (c x : α) : HasD (fun _ => c) zr x := by rw [zr0]; exact HasD.cst c x
theorem JD.cst (c : α) : JD (fun _ _ => J.cst c) x y := ⟨HDz _ _, HDz _ _, HDz _ _, HDz _ _, HDz _ _⟩
theorem JD.sc (h : JD j x y) (a b : Int) : JD (fun x y => (j x y).sc a b) x y :=
  ⟨mulr _ (mulr _ h.dx), mulr _ (mulr _ h.dy), mulr _ (mulr _ h.dxx), mulr _ (mulr _ h.dxy), mulr _ (mulr _ h.dyy)⟩
theorem JD.mul (h : JD j x y) (h' : JD k x y) : JD (fun x y => j x y * k x y) x y := by
  refine ⟨h.dx.mul h'.dx, h.dy.mul h'.dy, ((h.dxx.mul h'.dx).add (h.dx.mul h'.dxx)).congr (fun _ => rfl) ?_,
    ((h.dxy.mul h'.dy).add (h.dy.mul h'.dxy)).congr (fun _ => rfl) ?_, ((h.dyy.mul h'.dy).add (h.dy.mul h'.dyy)).congr (fun _ => rfl) ?_⟩ <;> jets <;> grind
/-- the reciprocal used in divisions -/
def rI (c : J α) : α := Inv.inv c.v
theorem JD.div (h : JD j x y) (h' : JD k x y) (hc : (k x y).v ≠ 0) : JD (fun x y => (j x y).div (k x y) (rI (k x y))) x y := by
  have X := h'.dx.inv hc; have Y := h'.dy.inv hc
  have A := (h.dx.mul X).congr (b := ((j x y).div (k x y) (rI (k x y))).x) (fun _ => rfl) (by jets; grind [rI])
  have B := (h.dy.mul Y).congr (b := ((j x y).div (k x y) (rI (k x y))).y) (fun _ => rfl) (by jets; grind [rI])
  refine ⟨A, B, ((h.dxx.sub (A.mul h'.dxx)).mul X).congr (fun _ => rfl) ?_, ((h.dxy.sub (B.mul h'.dxy)).mul Y).congr (fun _ => rfl) ?_,
    ((h.dyy.sub (B.mul h'.dyy)).mul Y).congr (fun _ => rfl) ?_⟩ <;> jets <;> grind [rI]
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
/-- a list of jets -/
inductive LD (x y : α) : (α → α → List (J α)) → Prop
  | nil : LD x y fun _ _ => []
  | cons {j ms} : JD j x y → LD x y ms → LD x y fun x y => j x y :: ms x y
/-- finds the rule for each operation -/
macro "jD" : tactic => `(tactic| with_reducible repeat' (first
  | assumption | exact JD.cst _ | apply CD.dot | apply JD.add | apply JD.sub | apply JD.mul | apply JD.neg | apply JD.sc
  | apply CD.add | apply CD.sub | apply CD.mul | apply CD.mi | apply CD.half | apply CD.re | apply CD.im | apply CD.mk | exact LD.nil | apply LD.cons))
/-- the coordinate jets -/
def bx (x : α) : J α := ⟨x, Ar.cst 1 0, zr, zr, zr, zr⟩
def by' (y : α) : J α := ⟨y, zr, Ar.cst 1 0, zr, zr, zr⟩
theorem bxD (x y : α) : JD (fun x _ => bx x) x y :=
  ⟨by show HasD (fun t => t) (Ar.cst 1 0) x; rw [cst1]; exact HasD.id x, HDz _ _, HDz _ _, HDz _ _, HDz _ _⟩
theorem byD (x y : α) : JD (fun _ y => by' y) x y :=
  ⟨HDz _ _, by show HasD (fun t => t) (Ar.cst 1 0) y; rw [cst1]; exact HasD.id y, HDz _ _, HDz _ _, HDz _ _⟩
def ch (k : Nat) (x y : α) : C2 α × C2 α := chart k (bx x) (by' y)
theorem chD (k : Nat) (x y : α) : CD (fun x y => (ch k x y).1) x y ∧ CD (fun x y => (ch k x y).2) x y := by
  have X := bxD x y; have Y := byD x y
  unfold ch chart; dsimp only
  split; rotate_left; split; rotate_left; split
  all_goals constructor <;> jD
def pc (c : Fin 3) (q : J α × J α × J α) : J α := match c with | 0 => q.1 | 1 => q.2.1 | 2 => q.2.2
theorem psiD (r : α) {ab : α → α → C2 α × C2 α} {x y : α} (h1 : CD (fun x y => (ab x y).1) x y) (h2 : CD (fun x y => (ab x y).2) x y) :
    (∀ c, JD (fun x y => pc c (psiND r (ab x y)).1) x y) ∧ JD (fun x y => (psiND r (ab x y)).2) x y := by
  refine ⟨fun c => match c with | 0 | 1 | 2 => ?_, ?_⟩ <;> dsimp only [psiND, pc] <;> jD
theorem sphD {ab : α → α → C2 α × C2 α} {x y : α} (h1 : CD (fun x y => (ab x y).1) x y) (h2 : CD (fun x y => (ab x y).2) x y) :
    (∀ c, JD (fun x y => pc c (sphND (ab x y)).1) x y) ∧ JD (fun x y => (sphND (ab x y)).2) x y := by
  refine ⟨fun c => match c with | 0 | 1 | 2 => ?_, ?_⟩ <;> dsimp only [sphND, pc] <;> jD
/-- value of a complex jet -/
def vC (a : C2 α) : Co α := ⟨a.re.v, a.im.v⟩
theorem psi_v (r : α) (ab : C2 α × C2 α) : (∀ c, (pc c (psiND r ab).1).v = A r (vC ab.1) (vC ab.2) c) ∧ (psiND r ab).2.v = C r (vC ab.1) (vC ab.2) := by
  refine ⟨fun c => ?_, ?_⟩
  · match c with | 0 | 1 | 2 => simp only [pc, A, D, N, vC, Co.real, Co.i, Co.reConj, mre, mim, are, aim, sre, sim]; jets; grind (ringSteps := 1000000)
  · simp only [C, D, Dst, N, vC, Co.real, Co.i, Co.reConj, mre, mim, are, aim, sre, sim]; jets; grind (ringSteps := 1000000)
theorem ch_v (k : Fin 4) (x y : α) : vC (ch k.val x y).1 = za k x y ∧ vC (ch k.val x y).2 = zb k x y := by
  match k with | 0 | 1 | 2 | 3 => constructor <;> apply ce <;> simp only [vC, ch, bx, by', za, zb, Fin.isValue] <;> jets <;> grind
/-- numerators/denominators at a point of piece k, and the coordinate jets -/
def nd (r : α) (k : Nat) (x y : α) := psiND r (ch k x y)
def me (k : Nat) (x y : α) : (J α × J α × J α) × J α := sphND (ch k x y)
def quot (n : (J α × J α × J α) × J α) : J α × J α × J α := (n.1.1.div n.2 (rI n.2), n.1.2.1.div n.2 (rI n.2), n.1.2.2.div n.2 (rI n.2))
theorem quot_D {n : α → α → (J α × J α × J α) × J α} {x y : α} (h : (∀ c, JD (fun x y => pc c (n x y).1) x y) ∧ JD (fun x y => (n x y).2) x y)
    (h0 : (n x y).2.v ≠ 0) (c : Fin 3) : JD (fun x y => pc c (quot (n x y))) x y := by
  match c, h.1 c with | 0, d | 1, d | 2, d => exact d.div h.2 h0
theorem quot_v (n : (J α × J α × J α) × J α) (c : Fin 3) : (pc c (quot n)).v = (pc c n.1).v / n.2.v := by
  rw [Field.div_eq_mul_inv]; match c with | 0 | 1 | 2 => rfl
theorem nd_v (r : α) (k : Fin 4) (x y : α) (c : Fin 3) : (pc c (nd r k.val x y).1).v = A r (za k x y) (zb k x y) c := by
  rw [← (ch_v k x y).1, ← (ch_v k x y).2]; exact (psi_v ..).1 c
theorem nd_den (r : α) (k : Fin 4) (x y : α) : (nd r k.val x y).2.v = C r (za k x y) (zb k x y) := by
  rw [← (ch_v k x y).1, ← (ch_v k x y).2]; exact (psi_v ..).2
theorem sj_v (k : Fin 4) (x y : α) (c : Fin 3) : (pc c (quot (me k.val x y))).v = sph (za k x y) (zb k x y) c := by
  rw [← (ch_v k x y).1, ← (ch_v k x y).2, quot_v]
  match c with | 0 | 1 | 2 => simp only [me, pc, sph, vC, Co.reConj]; jets; try grind
theorem sph_den (k : Fin 4) (x y : α) : (me k.val x y).2.v ≠ 0 := by
  have := sqs x; have := sqs y; have := sqs (2*x + (1 - x) * (1 + y*y) / 2); have := OrderedRing.zero_lt_one (R := α)
  rw [show (me k.val x y).2.v = Co.reConj (za k x y) (za k x y) + Co.reConj (zb k x y) (zb k x y) by rw [← (ch_v k x y).1, ← (ch_v k x y).2]; rfl]
  match k with | 0 | 1 | 2 | 3 => simp only [Co.reConj, za, zb]; grind
/-! ## corrections -/
def linJ0 : List Int → List (J α) → J α
  | c :: cs, m :: ms => if c = 0 then linJ0 cs ms else m.sc c 0 + linJ0 cs ms
  | _, _ => J.cst zr
def linJ (cs : List Int) (ms : List (J α)) : J α := (linJ0 cs ms).sc 1 2
theorem linJ0_d5 : ∀ (cs : List Int) (ms : List (J α)), (linJ0 cs ms).d5 =
    ⟨lin0 D5.x cs (ms.map J.d5), lin0 D5.y cs (ms.map J.d5), lin0 D5.xx cs (ms.map J.d5), lin0 D5.xy cs (ms.map J.d5), lin0 D5.yy cs (ms.map J.d5)⟩
  | [], _ | _ :: _, [] => rfl
  | c :: cs, m :: ms => by
    have ih := linJ0_d5 cs ms
    simp only [linJ0, lin0, List.map_cons]
    by_cases c0 : c = 0
    · simp only [c0, decide_true, cond_true, if_true]; exact ih
    · simp only [c0, decide_false, cond_false, if_false]; simp only [J.d5, D5.mk.injEq] at ih ⊢; simp only [← ih]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem linJ_d5 (cs : List Int) (ms : List (J α)) : linD cs (ms.map J.d5) = (linJ cs ms).d5 := by
  have h := linJ0_d5 cs ms
  simp only [J.d5, D5.mk.injEq] at h; simp only [linD, lin, ← h]; rfl
theorem linJ_D (cs : List Int) {ms : α → α → List (J α)} {x y : α} (h : LD x y ms) : JD (fun x y => linJ cs (ms x y)) x y := by
  refine JD.sc ?_ 1 2
  induction h generalizing cs with
  | nil => cases cs <;> exact JD.cst _
  | cons h _ ih =>
    cases cs with
    | nil => exact JD.cst _
    | cons c cs => dsimp only [linJ0]; split
                   · exact ih _
                   · exact (h.sc c 0).add (ih _)
theorem corr_v (X Y Z : J α) (p : Vec α) (h0 : X.v = p 0) (h1 : Y.v = p 1) (h2 : Z.v = p 2) (c : Fin 3) : (linJ (corrM.getD c.val []) (monos X Y Z)).v = U1 p c ∧
    (linJ (corrM.getD (c.val + 3) []) (monos X Y Z)).v = U2 p c ∧ (linJ (corrM.getD (c.val + 6) []) (monos X Y Z)).v = U3 p c := by
  match c with
  | 0 | 1 | 2 =>
    simp only [corrM, U1, U2, U3, List.getD_cons_zero, List.getD_cons_succ, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd,
      monos, linJ, linJ0, reduceIte, Int.reduceEq, Int.reduceNeg, ← h0, ← h1, ← h2]
    jets; simp only [Ring.intCast_neg, Ring.intCast_ofNat]; refine ⟨?_, ?_, ?_⟩ <;> grind
def totJ (p q : α) (a b c d : J α) : J α :=
  ⟨cub3 p q a.v b.v c.v d.v, cub3 p q a.x b.x c.x d.x, cub3 p q a.y b.y c.y d.y,
    cub3 p q a.xx b.xx c.xx d.xx, cub3 p q a.xy b.xy c.xy d.xy, cub3 p q a.yy b.yy c.yy d.yy⟩
def lj (i k : Nat) (x y : α) : J α := let q := quot (me k x y); linJ (corrM.getD i []) (monos q.1 q.2.1 q.2.2)
/-- the jet of coordinate c of the surface at (p, q) -/
def SJ (r : α) (k : Nat) (p q : α) (c : Fin 3) (x y : α) : J α :=
  totJ p q (pc c (quot (nd r k x y))) (lj c.val k x y) (lj (c.val + 3) k x y) (lj (c.val + 6) k x y)
theorem monos_D {X Y Z : α → α → J α} {x y : α} (hx : JD X x y) (hy : JD Y x y) (hz : JD Z x y) : LD x y fun x y => monos (X x y) (Y x y) (Z x y) := by
  unfold monos; jD
theorem SJ_D (r : α) (k : Fin 4) (p q : α) (c : Fin 3) {x y : α} (hC : C r (za k x y) (zb k x y) ≠ 0) : JD (SJ r k.val p q c) x y := by
  obtain ⟨h1, h2⟩ := chD k.val x y
  have P := quot_D (psiD r (ab := ch k.val) h1 h2) (nd_den r k x y ▸ hC) c
  have S := quot_D (sphD (ab := ch k.val) h1 h2) (sph_den k x y)
  have L : ∀ i, JD (lj i k.val) x y := fun i => linJ_D (corrM.getD i []) (monos_D (S 0) (S 1) (S 2))
  have A := L c.val; have B := L (c.val + 3); have E := L (c.val + 6)
  exact ⟨cub3D _ _ P.dx A.dx B.dx E.dx, cub3D _ _ P.dy A.dy B.dy E.dy,
    cub3D _ _ P.dxx A.dxx B.dxx E.dxx, cub3D _ _ P.dxy A.dxy B.dxy E.dxy, cub3D _ _ P.dyy A.dyy B.dyy E.dyy⟩
theorem SJ_v (r : α) (k : Fin 4) (p q : α) (c : Fin 3) (x y : α) : (SJ r k.val p q c x y).v = Path r p q (za k x y) (zb k x y) c := by
  obtain ⟨a1, a2, a3⟩ := corr_v _ _ _ _ (sj_v k x y 0) (sj_v k x y 1) (sj_v k x y 2) c
  show cub3 p q (pc c (quot (nd r k.val x y))).v _ _ _ = _
  rw [quot_v, nd_v, nd_den]
  exact (congr (congr (congrArg _ a1) a2) a3).trans rfl
theorem hx_pos (k : Fin 4) : (0:α) < hx k := by match k with | 0 | 1 | 2 | 3 => simp only [hx]; grind
theorem hy_pos (k : Fin 4) : (0:α) < hy k := by match k with | 0 | 1 | 2 | 3 => simp only [hy]; grind
/-! ## the surface -/
def cubO (r : α) (j k : Nat) (x y : α) : T3 α := turnT j (ocubs (quot (nd r k x y)) (quot (me k x y)))
/-- the jet of O r j k s -/
abbrev OJ (r : α) (j k : Nat) (s : α) : Fin 3 → α → α → J α := SJ r k (if j = 1 then s else 1) (if j = 1 then 1 else s)
theorem OJ_v (r : α) (j : Nat) (k : Fin 4) (s : α) (c : Fin 3) (x y : α) : (OJ r j k.val s c x y).v = O r j k s x y c := by
  rw [SJ_v]; unfold O; split <;> rfl
theorem OJ_cub (r : α) (j k : Nat) (s : α) (c : Fin 3) (x y : α) : (OJ r j k s c x y).d5 =
    ⟨dvecO D5.x (cubO r j k x y) s c, dvecO D5.y (cubO r j k x y) s c,
     dvecO D5.xx (cubO r j k x y) s c, dvecO D5.xy (cubO r j k x y) s c, dvecO D5.yy (cubO r j k x y) s c⟩ := by
  unfold cubO ocubs; simp only [linJ_d5]
  by_cases h : j = 1
  · subst h
    match c with
    | 0 | 1 | 2 => exact (D5.mk.injEq ..).mpr ⟨ev_b .., ev_b .., ev_b .., ev_b .., ev_b ..⟩
  · unfold turnT OJ; rw [if_neg h, if_neg h, show Nat.beq j 1 = false from beq_false_of_ne h]
    match c with
    | 0 | 1 | 2 => exact (D5.mk.injEq ..).mpr ⟨ev_f .., ev_f .., ev_f .., ev_f .., ev_f ..⟩
/-- the partial derivatives of the surfaces of the path exist -/
def parts (r : α) (j : Nat) : PathPartials r j := fun k s =>
  { x := fun u v c => (OJ r j k.val s c u v).x, y := fun u v c => (OJ r j k.val s c u v).y, xx := fun u v c => (OJ r j k.val s c u v).xx
    xy := fun u v c => (OJ r j k.val s c u v).xy, yy := fun u v c => (OJ r j k.val s c u v).yy
    hx := fun _ v c h => (SJ_D r k _ _ c h).dx.congr (fun t => (OJ_v r j k s c t v).symm) rfl
    hy := fun u _ c h => (SJ_D r k _ _ c h).dy.congr (fun t => (OJ_v r j k s c u t).symm) rfl
    hxx := fun _ _ c h => (SJ_D r k _ _ c h).dxx, hxy := fun _ _ c h => (SJ_D r k _ _ c h).dxy, hyy := fun _ _ c h => (SJ_D r k _ _ c h).dyy }
theorem dvec_eqO (r : α) (j : Nat) (k : Fin 4) (s x y : α) :
    g (parts r j k s) x y = gSO (cubO r j k.val x y) s ∧ M (parts r j k s) x y = MSO (cubO r j k.val x y) s := by
  have e : ∀ f : D5 α → α, (fun c => f (OJ r j k.val s c x y).d5) = fun c => f ⟨_, _, _, _, _⟩ := fun f => funext fun c => congrArg f (OJ_cub ..)
  unfold g M E1 F1 G1 normal
  rw [show (parts r j k s).x x y = _ from e D5.x, show (parts r j k s).y x y = _ from e D5.y, show (parts r j k s).xx x y = _ from e D5.xx,
    show (parts r j k s).xy x y = _ from e D5.xy, show (parts r j k s).yy x y = _ from e D5.yy]
  exact ⟨rfl, rfl⟩
/-! ## one cell -/
section
variable {u v : α} (hu : Bd u 1) (hv : Bd v 1)
attribute [local irreducible] F.add F.sub F.mul F.neg F.sc F.cst En F.affu F.affv inverse
structure TR (u v : α) (a : T3 F) (b : T3 α) : Prop where
  h1 : LL (DR u v) a.1 b.1
  h2 : LL (DR u v) a.2.1 b.2.1
  h3 : LL (DR u v) a.2.2 b.2.2
include hu hv
theorem ocubsR {p q : J F × J F × J F} {p' q' : J α × J α × J α} (h : R3 u v p p') (k : R3 u v q q') : TR u v (ocubs p q) (ocubs p' q') := by
  have m := mapD5 hu hv (monosR hu hv k.h1 k.h2 k.h3)
  have L := fun i => linDR hu hv (corrM.getD i []) m
  exact ⟨.cons h.h1.d5 (.cons (L 0) (.cons (L 3) (.cons (L 6) .nil))), .cons h.h2.d5 (.cons (L 1) (.cons (L 4) (.cons (L 7) .nil))),
    .cons h.h3.d5 (.cons (L 2) (.cons (L 5) (.cons (L 8) .nil)))⟩
omit hu hv in
theorem LL.app {A B : Type _} {R : A → B → Prop} {a : List A} {b : List B} {c : List A} {d : List B} (h : LL R a b) (k : LL R c d) : LL R (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact k
  | cons x _ ih => exact .cons x ih
omit hu hv in
theorem LL.rev {A B : Type _} {R : A → B → Prop} {a : List A} {b : List B} (h : LL R a b) : LL R a.reverse b.reverse := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => rw [List.reverse_cons, List.reverse_cons]; exact ih.app (.cons x .nil)
omit hu hv in
theorem TR.turn {a : T3 F} {b : T3 α} (h : TR u v a b) (j : Nat) : TR u v (turnT j a) (turnT j b) := by
  unfold turnT; cases Nat.beq j 1 with
  | false => exact h
  | true => exact ⟨h.h1.rev, h.h2.rev, h.h3.rev⟩
end
/-! ## one cell -/
theorem cubF_ok {n m : (J F × J F × J F) × J F} {q : T3 F} (h : cubF n m = some q) : ∃ i k, inverse n.2.v = some i ∧ inverse m.2.v = some k ∧
    q = ocubs (n.1.1.div n.2 i, n.1.2.1.div n.2 i, n.1.2.2.div n.2 i) (m.1.1.div m.2 k, m.1.2.1.div m.2 k, m.1.2.2.div m.2 k) := by
  unfold cubF at h
  split at h
  · cases h
  split at h <;> cases h; exact ⟨_, _, ‹_›, ‹_›, rfl⟩
theorem cubG_eq (ab : C2 F × C2 F) : cubG ab = cubF (psiND r3F ab) (sphND ab) := rfl
section
attribute [local irreducible] F.add F.sub F.mul F.neg F.sc F.cst En F.affu F.affv inverse q1 q2 q3 q4 q6
theorem cellCubO_sound {u v r : α} (hu : Bd u 1) (hv : Bd v 1) (hr : 0 ≤ r) (hr2 : r ^ 2 = 3) {c : Cell} {q : T3 F}
    (h : cellCubO c = some q) : (nd r c.ch (cX c u) (cY c v)).2.v ≠ 0 ∧ TR u v q (cubO r 0 c.ch (cX c u) (cY c v)) := by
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
