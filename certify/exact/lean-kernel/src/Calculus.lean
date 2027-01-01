/- The derivatives of the exact formulas in Spec.lean. -/
import Spec
import Model
import Lean.Elab.Tactic.Basic
open Lean Lean.Grind Std Spec
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {σ : α}
/-! ## Four parameter rectangles
 0: z = x+iy;  1: 1/z = x+iy;  on [0,1/2]×[-1/2,1/2]
 2: z = q/(1-iy); 3: z = iq/(1-iy);  q = 2x + (1-x)(1+y²)/2, on [0,1]×[-1,1]
 The rectangles 2 and 3 are the faces 2 and 3 of Spec.lean, 0 and 1 are halves of the faces 0 and 1; so, with z → -z, they make up the sphere
 (Faces.lean). -/
def za (k : Fin 4) (x y : α) : Co α :=
  match k with
  | 0 => ⟨x, y⟩ | 1 => ⟨1, 0⟩
  | 2 => ⟨2*x + (1 - x) * (1 + y^2) / 2, 0⟩ | 3 => ⟨0, 2*x + (1 - x) * (1 + y^2) / 2⟩
def zb (k : Fin 4) (x y : α) : Co α :=
  match k with
  | 0 => ⟨1, 0⟩ | 1 => ⟨x, y⟩ | 2 => ⟨1, -y⟩ | 3 => ⟨1, -y⟩
/-- centre and half widths of rectangle k -/
def cx (k : Fin 4) : α := match k with | 0 => 1/4 | 1 => 1/4 | 2 => 1/2 | 3 => 1/2
def hx (k : Fin 4) : α := match k with | 0 => 1/4 | 1 => 1/4 | 2 => 1/2 | 3 => 1/2
def hy (k : Fin 4) : α := match k with | 0 => 1/2 | 1 => 1/2 | 2 => 1 | 3 => 1
def InRect (k : Fin 4) (x y : α) : Prop := cx k - hx k ≤ x ∧ x ≤ cx k + hx k ∧ -hy k ≤ y ∧ y ≤ hy k
/-- f on rectangle k, pulled back to [-1,1]² -/
def pull (k : Fin 4) (f : α → α → α) : α → α → α := fun u v => f (cx k + hx k * u) (hy k * v)
/-- 2 · Σ over the four rectangles of ∫ f_k dx dy  (2 because of the symmetry z → -z; `energy_total` in Faces.lean) -/
noncomputable def total (f : Fin 4 → α → α → α) : α :=
  2 * (hx 0 * hy 0 * integral2 (pull 0 (f 0)) + hx 1 * hy 1 * integral2 (pull 1 (f 1)) + hx 2 * hy 2 * integral2 (pull 2 (f 2)) + hx 3 * hy 3 * integral2 (pull 3 (f 3)))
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
  have := inv1 ha; have := inv1 hb; have p := inv_pos hb; have q := inv_pos ha
  have := OrderedRing.mul_le_mul_of_nonneg_right h (mul_nn (lle p) (lle q)); constructor <;> grind
theorem Lim.inv {E : α → α} {a : α} (h : Lim E a) (ha : 0 < a) : Lim (fun t => (E t)⁻¹) a⁻¹ := fun ε he => by
  have a2 := half_pos' ha; have ia := inv_pos ha; have i1 := inv1 ha; have i2 := inv1 a2
  refine (h.near (show a / 2 < a by grind)).and (h (ε * (a * (a / 2))) (OrderedRing.mul_pos he (OrderedRing.mul_pos ha a2))) fun t x y => ?_
  have K := ((y.mul (inv_le a2 (lle x))).mul (Bd.self (lle ia))).neg
  have i3 := inv1 (show 0 < E t by grind); clear x y h ia
  generalize (E t)⁻¹ = I at *; generalize a⁻¹ = J at *; generalize (a / 2)⁻¹ = H at *
  exact cast (by congr 1 <;> grind) K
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
        have r0 := hr.nonneg; have k := i t c; have l := i r (by grind)
        have K := K.mul (Bd.self (lle (inv_pos (show 0 < r by grind))))
        rw [if_neg c]; generalize f (x + t) - f x = F at *; rcases e with rfl | rfl <;> grind [Bd]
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
    have := mul_nn (lle he) (lle y1); have p : 0 < rt (g (x + t)) + rt (g x) := by grind
    simp only [← e] at k; exact ⟨le_of_mul_le (by grind [Bd]) p, le_of_mul_le (by grind [Bd]) p⟩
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
theorem P6 : (P 6 : α) = 1 / 64 := Pv 6 (by grind)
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
universe uA
variable {A : Type uA} [Ar A]
def C2.add (a b : C2 A) : C2 A := ⟨a.re + b.re, a.im + b.im⟩
def C2.sub (a b : C2 A) : C2 A := ⟨a.re - b.re, a.im - b.im⟩
def C2.mul (a b : C2 A) : C2 A := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def C2.mi (a : C2 A) : C2 A := ⟨-a.im, a.re⟩              -- times i
def C2.half (a : C2 A) : C2 A := ⟨a.re.sc 1 1, a.im.sc 1 1⟩
instance : Add (C2 A) := ⟨C2.add⟩
instance : Sub (C2 A) := ⟨C2.sub⟩
instance : Mul (C2 A) := ⟨C2.mul⟩
/-- A and C of Spec.lean as jets, times |b|^8; r = sqrt 3. The program uses the shorter `halfN`. -/
def psiND (r : A) (ab : C2 A × C2 A) : (J A × J A × J A) × J A :=
  let a := ab.1; let b := ab.2
  let a2 := a * a; let b2 := b * b; let p := a * b
  let a4 := a2 * a2; let b4 := b2 * b2; let q := p * p
  let r2 := J.cst (Ar.sc r 2 0)
  let m : C2 A := ⟨q.re * r2, q.im * r2⟩
  let df := a4 - b4
  let d := df + m; let ds := df - m
  let n1 := (p * (a2 - b2)).mi; let n2 := p * (a2 + b2); let n3 := ((a4 + b4).mi).half
  let dd := dotC d d; let nd := dotC n3 d
  ((dotC n1 d, dotC n2 d, nd + dd.sc 3 4),
   (dotC n1 n1 + dotC n2 n2 + dotC n3 n3).sc 1 1 - (dotC ds d).sc 1 3 + nd.sc 3 3 + dd.sc 9 8)
end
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
/-- one third, in exact arithmetic -/
theorem ath (t : α) : (letI := arA (α := α); t * (Ar.th : α)) = t * (1 / 3) := rfl
theorem asc : (letI := arA (α := α); Ar.sc t k j) = t * k * P j := rfl
end
theorem zadd (x : α) : 0 + x = x := by grind
/-- writes jets out as polynomials -/
macro "jets" : tactic => `(tactic| simp only [psiND, sphND, chart, dotC, C2.mi, C2.half, J.cst, jm, ja, js, jn, jsc, jd, cm, ca, cs, asc, zr0, cst1,
  P1, P2, P3, P4, P6, P8, P_zero, c1', c2, Ring.intCast_ofNat, Semiring.mul_zero, Semiring.zero_mul, Semiring.add_zero, zadd, Semiring.mul_one, Semiring.one_mul,
  AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_zero, reduceIte])
theorem mulr {f : α → α} {a x : α} (c : α) (h : HasD f a x) : HasD (fun t => f t * c) (a * c) x :=
  (h.smul c).congr (fun _ => by grind) (by grind)
/-- p³ a + p² q b + p q² c + q³ d -/
def cub3 (p q a b c d : α) : α := p^3 * a + p^2 * q * b + p * q^2 * c + q^3 * d
theorem cub3D (u v : α) {a b c d : α → α} {a1 a2 b1 b2 c1 c2 d1 d2 p q x : α} (h1 : HasD a (a1 * p + a2 * q) x) (h2 : HasD b (b1 * p + b2 * q) x)
    (h3 : HasD c (c1 * p + c2 * q) x) (h4 : HasD d (d1 * p + d2 * q) x) :
    HasD (fun t => cub3 u v (a t) (b t) (c t) (d t)) (cub3 u v a1 b1 c1 d1 * p + cub3 u v a2 b2 c2 d2 * q) x :=
  ((((h1.smul _).add (h2.smul _)).add (h3.smul _)).add (h4.smul _)).congr (fun _ => rfl) (by unfold cub3; grind)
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
/-- j(t) are jets along a curve with velocity (p, q) at time s: their entries change as the next derivatives say (the chain rule) -/
structure JD (j : α → J α) (p q s : α) : Prop where
  v : HasD (fun t => (j t).v) ((j s).x * p + (j s).y * q) s
  x : HasD (fun t => (j t).x) ((j s).xx * p + (j s).xy * q) s
  y : HasD (fun t => (j t).y) ((j s).xy * p + (j s).yy * q) s
structure CD (j : α → C2 α) (p q s : α) : Prop where
  re : JD (fun t => (j t).re) p q s
  im : JD (fun t => (j t).im) p q s
theorem HDz {c p q x : α} : HasD (fun _ => c) (zr * p + zr * q) x := (HasD.cst c x).congr (fun _ => rfl) (by rw [zr0]; grind)
/-- the reciprocal used in divisions -/
def rI (c : J α) : α := Inv.inv c.v
section
variable {j k : α → J α} {p q s : α}
theorem JD.add (h : JD j p q s) (h' : JD k p q s) : JD (fun t => j t + k t) p q s :=
  ⟨(h.v.add h'.v).congr (fun _ => rfl) (by jets; grind), (h.x.add h'.x).congr (fun _ => rfl) (by jets; grind), (h.y.add h'.y).congr (fun _ => rfl) (by jets; grind)⟩
theorem JD.neg (h : JD j p q s) : JD (fun t => -j t) p q s :=
  ⟨h.v.neg.congr (fun _ => rfl) (by jets; grind), h.x.neg.congr (fun _ => rfl) (by jets; grind), h.y.neg.congr (fun _ => rfl) (by jets; grind)⟩
theorem JD.sub (h : JD j p q s) (h' : JD k p q s) : JD (fun t => j t - k t) p q s :=
  ⟨(h.v.sub h'.v).congr (fun _ => rfl) (by jets; grind), (h.x.sub h'.x).congr (fun _ => rfl) (by jets; grind), (h.y.sub h'.y).congr (fun _ => rfl) (by jets; grind)⟩
theorem JD.cst (c : α) : JD (fun _ => J.cst c) p q s := ⟨HDz, HDz, HDz⟩
theorem JD.sc (h : JD j p q s) (a b : Int) : JD (fun t => (j t).sc a b) p q s :=
  have c {f : α → α} {x y : α} (h : HasD f (x * p + y * q) s) : HasD (fun t => Ar.sc (f t) a b) (Ar.sc x a b * p + Ar.sc y a b * q) s :=
    (mulr _ (mulr _ h)).congr (fun _ => rfl) (by jets; grind)
  ⟨c h.v, c h.x, c h.y⟩
theorem JD.mul (h : JD j p q s) (h' : JD k p q s) : JD (fun t => j t * k t) p q s :=
  ⟨(h.v.mul h'.v).congr (fun _ => rfl) (by jets; grind), ((h.x.mul h'.v).add (h.v.mul h'.x)).congr (fun _ => rfl) (by jets; grind),
    ((h.y.mul h'.v).add (h.v.mul h'.y)).congr (fun _ => rfl) (by jets; grind)⟩
theorem JD.div (h : JD j p q s) (h' : JD k p q s) (hc : (k s).v ≠ 0) : JD (fun t => (j t).div (k t) (rI (k t))) p q s := by
  have i := h'.v.inv hc; have A := h.v.mul i
  exact ⟨A.congr (fun _ => rfl) (by jets; grind [rI]), ((h.x.sub (A.mul h'.x)).mul i).congr (fun _ => rfl) (by jets; grind [rI]),
    ((h.y.sub (A.mul h'.y)).mul i).congr (fun _ => rfl) (by jets; grind [rI])⟩
end
section
variable {j k : α → C2 α} {p q s : α}
theorem CD.dot (h : CD j p q s) (h' : CD k p q s) : JD (fun t => dotC (j t) (k t)) p q s := (h.re.mul h'.re).add (h.im.mul h'.im)
end
variable {p q s : α} {X Y : α → α}
/-- a list of jets -/
inductive LD (p q s : α) : (α → List (J α)) → Prop
  | nil : LD p q s fun _ => []
  | cons {j ms} : JD j p q s → LD p q s ms → LD p q s fun t => j t :: ms t
/-- finds the rule for each operation -/
macro "jD" : tactic => `(tactic| with_reducible repeat' (first
  | assumption | exact JD.cst _ | apply CD.dot | apply JD.add | apply JD.sub | apply JD.mul | apply JD.neg | apply JD.sc
  | apply CD.re | apply CD.im | apply CD.mk | exact LD.nil | apply LD.cons))
/-- the coordinate jets -/
def bx (x : α) : J α := ⟨x, Ar.cst 1 0, zr, zr, zr, zr⟩
def by' (y : α) : J α := ⟨y, zr, Ar.cst 1 0, zr, zr, zr⟩
/-- the coordinate jets along the curve (X, Y) -/
theorem bxD (hX : HasD X p s) : JD (fun t => bx (X t)) p q s := ⟨hX.congr (fun _ => rfl) (by unfold bx; rw [cst1, zr0]; grind), HDz, HDz⟩
theorem byD (hY : HasD Y q s) : JD (fun t => by' (Y t)) p q s := ⟨hY.congr (fun _ => rfl) (by unfold by'; rw [cst1, zr0]; grind), HDz, HDz⟩
def ch (k : Nat) (x y : α) : C2 α × C2 α := chart k (bx x) (by' y)
theorem chD (k : Nat) (hX : HasD X p s) (hY : HasD Y q s) : CD (fun t => (ch k (X t) (Y t)).1) p q s ∧ CD (fun t => (ch k (X t) (Y t)).2) p q s := by
  have X := bxD (q := q) hX; have Y := byD (p := p) hY
  unfold ch chart; dsimp only
  split; rotate_left; split; rotate_left; split
  all_goals constructor <;> jD
def pc (c : Fin 3) (q : J α × J α × J α) : J α := match c with | 0 => q.1 | 1 => q.2.1 | 2 => q.2.2
theorem sphD {ab : α → C2 α × C2 α} (h1 : CD (fun t => (ab t).1) p q s) (h2 : CD (fun t => (ab t).2) p q s) :
    (∀ c, JD (fun t => pc c (sphND (ab t)).1) p q s) ∧ JD (fun t => (sphND (ab t)).2) p q s := by
  refine ⟨fun c => match c with | 0 | 1 | 2 => ?_, ?_⟩ <;> dsimp only [sphND, pc] <;> jD
/-- value of a complex jet -/
def vC (a : C2 α) : Co α := ⟨a.re.v, a.im.v⟩
theorem ch_v (k : Fin 4) (x y : α) : vC (ch k.val x y).1 = za k x y ∧ vC (ch k.val x y).2 = zb k x y := by
  match k with | 0 | 1 | 2 | 3 => constructor <;> apply ce <;> simp only [vC, ch, bx, by', za, zb, Fin.isValue] <;> jets <;> grind
/-- the coordinate jets at a point of piece k -/
def me (k : Nat) (x y : α) : (J α × J α × J α) × J α := sphND (ch k x y)
def quot (n : (J α × J α × J α) × J α) : J α × J α × J α := (n.1.1.div n.2 (rI n.2), n.1.2.1.div n.2 (rI n.2), n.1.2.2.div n.2 (rI n.2))
theorem quot_D {n : α → (J α × J α × J α) × J α} (h : (∀ c, JD (fun t => pc c (n t).1) p q s) ∧ JD (fun t => (n t).2) p q s)
    (h0 : (n s).2.v ≠ 0) (c : Fin 3) : JD (fun t => pc c (quot (n t))) p q s := by
  match c, h.1 c with | 0, d | 1, d | 2, d => exact d.div h.2 h0
theorem quot_v (n : (J α × J α × J α) × J α) (c : Fin 3) : (pc c (quot n)).v = (pc c n.1).v / n.2.v := by
  rw [Field.div_eq_mul_inv]; match c with | 0 | 1 | 2 => rfl
theorem sj_v (k : Fin 4) (x y : α) (c : Fin 3) : (pc c (quot (me k.val x y))).v = sph (za k x y) (zb k x y) c := by
  rw [← (ch_v k x y).1, ← (ch_v k x y).2, quot_v]
  match c with | 0 | 1 | 2 => simp only [me, pc, sph, vC, Co.reConj]; jets; try grind
theorem sph_den (k : Fin 4) (x y : α) : (me k.val x y).2.v ≠ 0 := by
  have := sqs x; have := sqs y; have := sqs (2*x + (1 - x) * (1 + y*y) / 2); have := OrderedRing.zero_lt_one (R := α)
  rw [show (me k.val x y).2.v = Co.reConj (za k x y) (za k x y) + Co.reConj (zb k x y) (zb k x y) by rw [← (ch_v k x y).1, ← (ch_v k x y).2]; rfl]
  match k with | 0 | 1 | 2 | 3 => simp only [Co.reConj, za, zb]; grind
/-- numerators and denominator of Ψ there -/
def nd (r : α) (k : Nat) (x y : α) := halfN r (quot (me k x y))
theorem halfD (r : α) {n : α → J α × J α × J α} (h : ∀ c, JD (fun t => pc c (n t)) p q s) :
    (∀ c, JD (fun t => pc c (halfN r (n t)).1) p q s) ∧ JD (fun t => (halfN r (n t)).2) p q s := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  refine ⟨fun c => match c with | 0 | 1 | 2 => ?_, ?_⟩ <;> dsimp only [halfN, pc] at h0 h1 h2 ⊢ <;> jD
/-- the parts of A and C in terms of U = 2 Re(a conj b), V = 2 Im(a conj b), W = |b|² - |a|², L = |a|² + |b|² -/
theorem half_parts {r : α} (h3 : r ^ 2 = 3) (a b : Co α) : let U := 2 * Co.reConj a b; let V := 2 * (a.im * b.re - a.re * b.im)
    let W := Co.reConj b b - Co.reConj a a; let L := Co.reConj a a + Co.reConj b b
    4 * Co.reConj (N a b 0) (D r a b) = -(2 * (V * W * (L^2 - U^2))) - r * (U^2 + V^2) * V * L ∧
    4 * Co.reConj (N a b 1) (D r a b) = r * (U^2 + V^2) * U * L - 2 * (U * W * (L^2 - V^2)) ∧
    4 * Co.reConj (N a b 2) (D r a b) = U * V * (U^2 - V^2 + 2 * (r * W * L)) ∧
    Co.reConj (D r a b) (D r a b) = W^2 * L^2 + U^2 * V^2 + 3/4 * (U^2 + V^2)^2 - r * W * L * (U^2 - V^2) ∧
    4 * (Co.reConj (N a b 0) (N a b 0) + Co.reConj (N a b 1) (N a b 1) + Co.reConj (N a b 2) (N a b 2)) - Co.reConj (Dst r a b) (D r a b) = 2 * ((U^2 + V^2) * L^2 - U^2 * V^2) := by
  simp only [D, Dst, N, Co.real, Co.i, Co.reConj, mre, mim, are, aim, sre, sim]
  and_intros <;> grind (ringSteps := 10000000)
/-- `halfN` at the sphere point of a/b: with L = |a|² + |b|² it is A and C, times 4/L⁴ -/
theorem half_v {r : α} (h3 : r ^ 2 = 3) (a b : Co α) {n : J α × J α × J α} (h : ∀ c, (pc c n).v = sph a b c) (h0 : Co.reConj a a + Co.reConj b b ≠ 0) :
    let i := (Co.reConj a a + Co.reConj b b)⁻¹; (∀ c, (pc c (halfN r n).1).v = A r a b c * (4 * i ^ 4)) ∧ (halfN r n).2.v = C r a b * (4 * i ^ 4) := by
  have hi := Field.mul_inv_cancel h0
  have x := h 0; have y := h 1; have z := h 2; obtain ⟨p0, p1, p2, p3, p4⟩ := half_parts h3 a b
  simp only [pc, sph, Field.div_eq_mul_inv] at x y z
  dsimp only; generalize Co.reConj a a + Co.reConj b b = L at *; generalize L⁻¹ = i at *
  generalize 2 * Co.reConj a b = U at *; generalize 2 * (a.im * b.re - a.re * b.im) = V at *; generalize Co.reConj b b - Co.reConj a a = W at *
  clear h h0 h3; refine ⟨fun c => match c with | 0 | 1 | 2 => ?_, ?_⟩ <;> simp only [A, C, pc, halfN] <;> jets <;> rw [x, y, z] <;> clear x y z
  · clear p1 p2 p3 p4; grind
  · clear p0 p2 p3 p4; grind
  · clear p0 p1 p4; generalize Co.reConj (D r a b) (D r a b) = d at *; subst p3; grind
  · clear p0 p1; generalize Co.reConj (D r a b) (D r a b) = d at *; generalize Co.reConj (N a b 2) (D r a b) = e at *
    generalize Co.reConj (Dst r a b) (D r a b) = f at *; generalize Co.reConj (N a b 0) (N a b 0) + Co.reConj (N a b 1) (N a b 1) + Co.reConj (N a b 2) (N a b 2) = g at *
    rw [show (1/2 * g + -(1/8 * f) + 3/8 * e + 9/256 * d) * (4 * i ^ 4) = (1/2 * (4 * g - f) + 3/8 * (4 * e) + 9/64 * d) * i ^ 4 by clear p2 p3 p4 hi; grind, p2, p3, p4]
    clear p2 p3 p4; grind
theorem sph_ne (k : Fin 4) (x y : α) : Co.reConj (za k x y) (za k x y) + Co.reConj (zb k x y) (zb k x y) ≠ 0 := by
  have := sph_den k x y
  rwa [show (me k.val x y).2.v = Co.reConj (za k x y) (za k x y) + Co.reConj (zb k x y) (zb k x y) by rw [← (ch_v k x y).1, ← (ch_v k x y).2]; rfl] at this
theorem nd_den {r : α} (h3 : r ^ 2 = 3) (k : Fin 4) (x y : α) : (nd r k.val x y).2.v ≠ 0 ↔ C r (za k x y) (zb k x y) ≠ 0 := by
  have hi := Field.mul_inv_cancel (sph_ne k x y)
  rw [show (nd r k.val x y).2.v = _ from (half_v h3 _ _ (sj_v k x y) (sph_ne k x y)).2]
  generalize Co.reConj (za k x y) (za k x y) + Co.reConj (zb k x y) (zb k x y) = L at *; generalize L⁻¹ = i at *
  have i0 : 4 * i ^ 4 ≠ 0 := fun h => by have : 4 * (L * i) ^ 4 = L ^ 4 * (4 * i ^ 4) := by grind
                                         rw [hi, h] at this; grind
  exact ⟨fun h e => h (by rw [e, Semiring.zero_mul]), fun h e => (Field.of_mul_eq_zero e).elim h i0⟩
theorem psi_v {r : α} (h3 : r ^ 2 = 3) (k : Fin 4) (x y : α) (c : Fin 3) (h : C r (za k x y) (zb k x y) ≠ 0) :
    (pc c (quot (nd r k.val x y))).v = Psi r (za k x y) (zb k x y) c := by
  have h' := (nd_den h3 k x y).2 h; have e := half_v h3 _ _ (sj_v k x y) (sph_ne k x y)
  rw [quot_v]; unfold nd at *; rw [e.1 c, e.2]; unfold Psi
  have a := Field.mul_inv_cancel h; rw [e.2] at h'; have b := Field.mul_inv_cancel h'
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  generalize (C r (za k x y) (zb k x y) * _)⁻¹ = m at *; generalize (C r (za k x y) (zb k x y))⁻¹ = n at *
  generalize C r (za k x y) (zb k x y) = C at *; generalize A r (za k x y) (zb k x y) c = A; generalize (4 : α) * _ ^ 4 = t at *
  rw [show A * t * m = A * n * (C * t * m) + A * t * m * (1 - C * n) by grind, a, b]; grind
/-! ## corrections -/
/-- the combination of jets, from the entries that the program computes -/
def linJ (cs : List Int) (ms : List (J α)) : J α :=
  let d := linD cs (ms.map J.d5); ⟨lin D5.x cs (ms.map fun m => ⟨m.v, zr, zr, zr, zr⟩), d.x, d.y, d.xx, d.xy, d.yy⟩
theorem lin_D {ms : α → List (J α)} (h : LD p q s ms) {f g g' : D5 α → α} {P Q : J α → D5 α}
    (H : ∀ j, JD j p q s → HasD (fun t => f (P (j t))) (g (Q (j s)) * p + g' (Q (j s)) * q) s) (cs : List Int) :
    HasD (fun t => lin f cs ((ms t).map P)) (lin g cs ((ms s).map Q) * p + lin g' cs ((ms s).map Q) * q) s := by
  refine (mulr _ (a := lin0 g cs ((ms s).map Q) * p + lin0 g' cs ((ms s).map Q) * q) ?_).congr (fun _ => rfl) (by simp only [lin, ath]; grind)
  induction h generalizing cs with
  | nil => cases cs <;> exact HDz
  | cons h _ ih =>
    cases cs with
    | nil => exact HDz
    | cons c cs =>
      simp only [lin0, List.map_cons]; cases decide (c = 0)
      · exact ((mulr _ (mulr _ (H _ h))).add (ih cs)).congr (fun _ => rfl) (by simp only [cond, asc]; grind)
      · exact ih cs
theorem linJ_D (cs : List Int) {ms : α → List (J α)} (h : LD p q s ms) : JD (fun t => linJ cs (ms t)) p q s :=
  ⟨lin_D h (fun _ d => d.v) cs, lin_D h (fun _ d => d.x) cs, lin_D h (fun _ d => d.y) cs⟩
theorem corr_v (X Y Z : J α) (p : Vec α) (h0 : X.v = p 0) (h1 : Y.v = p 1) (h2 : Z.v = p 2) (c : Fin 3) : (linJ (corrM.getD c.val []) (monos X Y Z)).v = U1 p c ∧
    (linJ (corrM.getD (c.val + 3) []) (monos X Y Z)).v = U2 p c ∧ (linJ (corrM.getD (c.val + 6) []) (monos X Y Z)).v = U3 p c := by
  match c with
  | 0 | 1 | 2 =>
    simp only [corrM, U1, U2, U3, List.getD_cons_zero, List.getD_cons_succ, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd,
      monos, linJ, lin, lin0, ath, List.map, cond, decide, Int.reduceEq, Int.reduceNeg, ← h0, ← h1, ← h2]
    jets; simp only [Ring.intCast_neg, Ring.intCast_ofNat]; refine ⟨?_, ?_, ?_⟩ <;> grind
def totJ (p q : α) (a b c d : J α) : J α :=
  ⟨cub3 p q a.v b.v c.v d.v, cub3 p q a.x b.x c.x d.x, cub3 p q a.y b.y c.y d.y,
    cub3 p q a.xx b.xx c.xx d.xx, cub3 p q a.xy b.xy c.xy d.xy, cub3 p q a.yy b.yy c.yy d.yy⟩
def lj (i k : Nat) (x y : α) : J α := let q := quot (me k x y); linJ (corrM.getD i []) (monos q.1 q.2.1 q.2.2)
/-- the jet of coordinate c of the surface at (p, q) -/
def SJ (r : α) (k : Nat) (p q : α) (c : Fin 3) (x y : α) : J α :=
  totJ p q (pc c (quot (nd r k x y))) (lj c.val k x y) (lj (c.val + 3) k x y) (lj (c.val + 6) k x y)
theorem monos_D {X Y Z : α → J α} (hx : JD X p q s) (hy : JD Y p q s) (hz : JD Z p q s) : LD p q s fun t => monos (X t) (Y t) (Z t) := by
  unfold monos; jD
/-- the derivatives of the surface along the curve (X, Y) -/
theorem SJ_D {r : α} (h3 : r ^ 2 = 3) (k : Fin 4) (u v : α) (c : Fin 3) (hX : HasD X p s) (hY : HasD Y q s) (hC : C r (za k (X s) (Y s)) (zb k (X s) (Y s)) ≠ 0) :
    JD (fun t => SJ r k.val u v c (X t) (Y t)) p q s := by
  obtain ⟨h1, h2⟩ := chD k.val hX hY
  have S := quot_D (sphD h1 h2) (sph_den k _ _)
  have P := quot_D (halfD r S) ((nd_den h3 k ..).2 hC) c
  have L : ∀ i, JD (fun t => lj i k.val (X t) (Y t)) p q s := fun i => linJ_D (corrM.getD i []) (monos_D (S 0) (S 1) (S 2))
  have A := L c.val; have B := L (c.val + 3); have E := L (c.val + 6)
  exact ⟨cub3D _ _ P.v A.v B.v E.v, cub3D _ _ P.x A.x B.x E.x, cub3D _ _ P.y A.y B.y E.y⟩
theorem SJ_v {r : α} (h3 : r ^ 2 = 3) (k : Fin 4) (p q : α) (c : Fin 3) (x y : α) (h : C r (za k x y) (zb k x y) ≠ 0) : (SJ r k.val p q c x y).v = Path r p q (za k x y) (zb k x y) c := by
  obtain ⟨a1, a2, a3⟩ := corr_v _ _ _ _ (sj_v k x y 0) (sj_v k x y 1) (sj_v k x y 2) c
  show cub3 p q (pc c (quot (nd r k.val x y))).v _ _ _ = _
  rw [psi_v h3 k x y c h]
  exact (congr (congr (congrArg _ a1) a2) a3).trans rfl
theorem hx_pos (k : Fin 4) : (0:α) < hx k := by match k with | 0 | 1 | 2 | 3 => simp only [hx]; grind
theorem hy_pos (k : Fin 4) : (0:α) < hy k := by match k with | 0 | 1 | 2 | 3 => simp only [hy]; grind
/-! ## the surface -/
def cubO (r : α) (j k : Nat) (x y : α) : T3 α := turnT j (ocubs (quot (nd r k x y)) (quot (me k x y)))
/-- the jet of the piece j of the path at s -/
abbrev OJ (r : α) (j k : Nat) (s : α) : Fin 3 → α → α → J α := SJ r k (if j = 1 then s else 1) (if j = 1 then 1 else s)
theorem OJ_cub (r : α) (j k : Nat) (s : α) (c : Fin 3) (x y : α) : (OJ r j k s c x y).d5 =
    ⟨dvecO D5.x (cubO r j k x y) s c, dvecO D5.y (cubO r j k x y) s c,
     dvecO D5.xx (cubO r j k x y) s c, dvecO D5.xy (cubO r j k x y) s c, dvecO D5.yy (cubO r j k x y) s c⟩ := by
  unfold cubO ocubs
  by_cases h : j = 1
  · subst h
    match c with
    | 0 | 1 | 2 => exact (D5.mk.injEq ..).mpr ⟨ev_b .., ev_b .., ev_b .., ev_b .., ev_b ..⟩
  · unfold turnT OJ; rw [if_neg h, if_neg h, show Nat.beq j 1 = false from beq_false_of_ne h]
    match c with
    | 0 | 1 | 2 => exact (D5.mk.injEq ..).mpr ⟨ev_f .., ev_f .., ev_f .., ev_f .., ev_f ..⟩
/-- the partial derivatives of the surface at (p, q), and of the piece j of the path at s: (p, q) = (1, s) or (s, 1) -/
def SP (r p q : α) (k : Fin 4) (x y : α) : Parts α :=
  ⟨fun c => (SJ r k.val p q c x y).x, fun c => (SJ r k.val p q c x y).y, fun c => (SJ r k.val p q c x y).xx, fun c => (SJ r k.val p q c x y).xy, fun c => (SJ r k.val p q c x y).yy⟩
abbrev pj (r : α) (j : Nat) (k : Fin 4) (s x y : α) : Parts α := SP r (if j = 1 then s else 1) (if j = 1 then 1 else s) k x y
/-- C is not 0 and the surface has no crease on the four rectangles -/
def Imm (r : α) (j : Nat) (s : α) : Prop := ∀ k x y, InRect k x y → C r (za k x y) (zb k x y) ≠ 0 ∧ 0 < g (pj r j k s x y)
theorem dvec_eqO (r : α) (j : Nat) (k : Fin 4) (s x y : α) :
    g (pj r j k s x y) = gSO (cubO r j k.val x y) s ∧ M (pj r j k s x y) = MSO (cubO r j k.val x y) s := by
  have e : ∀ f : D5 α → α, (fun c => f (OJ r j k.val s c x y).d5) = fun c => f ⟨_, _, _, _, _⟩ := fun f => funext fun c => congrArg f (OJ_cub ..)
  unfold g M E1 F1 G1 normal
  rw [show (pj r j k s x y).x = _ from e D5.x, show (pj r j k s x y).y = _ from e D5.y, show (pj r j k s x y).xx = _ from e D5.xx,
    show (pj r j k s x y).xy = _ from e D5.xy, show (pj r j k s x y).yy = _ from e D5.yy]
  exact ⟨rfl, rfl⟩
/-! ## one cell -/
/-- the point (x, y) of chart k, in homogeneous coordinates -/
def chI {A} [Ar A] (k : Nat) (x y : A) : C2 A × C2 A := chart k ⟨x, Ar.cst 1 0, zr, zr, zr, zr⟩ ⟨y, zr, Ar.cst 1 0, zr, zr, zr⟩
def sphI {A} [Ar A] (k : Nat) (x y i' : A) := divI (sphND (chI k x y)) i'
/-- the coefficients of the coordinate functions there; i and i' stand for the reciprocals of the two denominators -/
def cubI {A} [Ar A] (r : A) (j k : Nat) (x y i i' : A) : T3 A :=
  let p := sphI k x y i'; turnT j (ocubs (divI (halfN r p) i) p)
/-- the kernel checks that both sides compute to the same term -/
elab "krfl" : tactic => do
  let g ← Elab.Tactic.getMainGoal
  let some (_, a, _) := (← Meta.whnfR (← g.getType)).eq? | throwError "not an equation"
  g.assign (← Meta.mkEqRefl a)
/-- f on all entries -/
def D5.map {A B} (f : A → B) (a : D5 A) : D5 B := ⟨f a.x, f a.y, f a.xx, f a.xy, f a.yy⟩
def T3.map {A B} (f : A → B) (q : T3 A) : T3 B := (q.1.map (D5.map f), q.2.1.map (D5.map f), q.2.2.map (D5.map f))
/-- every coordinate polynomial has the four coefficients of 1, s, s², s³ -/
def Four {A} (l : List (D5 A)) : Prop := ∃ a b c d, l = [a, b, c, d]
def Four3 {A} (q : T3 A) : Prop := Four q.1 ∧ Four q.2.1 ∧ Four q.2.2
/-- the shapes of the path have them -/
theorem cubI_four {A} [Ar A] (r : A) (j k : Nat) (x y i i' : A) : Four3 (cubI r j k x y i i') := by
  unfold cubI turnT; cases Nat.beq j 1 <;> exact ⟨⟨_, _, _, _, rfl⟩, ⟨_, _, _, _, rfl⟩, ⟨_, _, _, _, rfl⟩⟩
/-- For pairs (model, value) r, x, y and i, i' the denominators and the shape are such pairs: their parts are the formulas for the parts. -/
theorem shapeR {l : Lv} {kp : Nat → Bool} {h : Nat} {w : Nat → α} (ok : LvOK l kp h) (hw : Wt kp w) (I : Ar F) (e : I = arS l) (r x y : Md kp h w) (k : Fin 4) :
    ∃ D' : Md kp h w, D'.1 = ((sphND (chI k.val x.1.1 y.1.1)).2.v, (me k.val x.1.2 y.1.2).2.v) ∧ ∀ i' : Md kp h w, i'.1.2 = (me k.val x.1.2 y.1.2).2.v⁻¹ →
      ∃ D : Md kp h w, D.1 = ((halfN r.1.1 (sphI k.val x.1.1 y.1.1 i'.1.1)).2.v, (nd r.1.2 k.val x.1.2 y.1.2).2.v) ∧ ∀ (j : Nat) (i : Md kp h w), i.1.2 = (nd r.1.2 k.val x.1.2 y.1.2).2.v⁻¹ →
        ∃ q : T3 (Md kp h w), Four3 q ∧ q.map (·.1.1) = cubI r.1.1 j k.val x.1.1 y.1.1 i.1.1 i'.1.1 ∧ q.map (·.1.2) = cubO r.1.2 j k.val x.1.2 y.1.2 := by
  letI := arM ok hw I e
  refine ⟨(sphND (chI k.val x y)).2.v, ?_, fun i' a => ⟨(halfN r (sphI k.val x y i')).2.v, ?_, fun j i b => ⟨cubI r j k.val x y i i', cubI_four .., ?_, ?_⟩⟩⟩
  · match k with | 0 | 1 | 2 | 3 => krfl
  · refine Prod.ext ?_ (.trans ?_ (b := (halfN r.1.2 (sphI k.val x.1.2 y.1.2 i'.1.2)).2.v) ?_)
    · match k with | 0 | 1 | 2 | 3 => krfl
    · match k with | 0 | 1 | 2 | 3 => krfl
    · rw [a]; match k with | 0 | 1 | 2 | 3 => krfl
  · unfold cubI turnT; match k with | 0 | 1 | 2 | 3 => cases Nat.beq j 1 <;> krfl
  · refine .trans (b := cubI r.1.2 j k.val x.1.2 y.1.2 i.1.2 i'.1.2) ?_ ?_
    · unfold cubI turnT; match k with | 0 | 1 | 2 | 3 => cases Nat.beq j 1 <;> krfl
    · rw [b, a]; match k with | 0 | 1 | 2 | 3 => krfl
/-- what the program computes when both inverses exist -/
theorem cubF_ok {r : F} {m : (J F × J F × J F) × J F} {q : T3 F} (h : cubF r m = some q) : ∃ k i, inverse m.2.v = some k ∧
    inverse (halfN r (divI m k)).2.v = some i ∧ q = ocubs (divI (halfN r (divI m k)) i) (divI m k) := by
  obtain ⟨k, a, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨i, b, h⟩ := Option.map_eq_some_iff.1 h; exact ⟨k, i, a, b, h.symm⟩
/-- at every point of a cell C is not 0, and the shape computed by the program encloses the exact one, on both pieces j of the path -/
theorem cellCubO_sound {u v r : α} (hu : Bd u 1) (hv : Bd v 1) (hr : 0 ≤ r ∧ r ^ 2 = 3) {c : Cell} {q : T3 F} (h : cellCubO c = some q)
    {k : Fin 4} (hk : c.ch = k.val) (σ : α) (j : Nat) : C r (za k (cX c u) (cY c v)) (zb k (cX c u) (cY c v)) ≠ 0 ∧
      ∃ Q : T3 (Md kp3 1975 (mo u v σ)), Four3 Q ∧ Q.map (·.1.1) = turnT j q ∧ Q.map (·.1.2) = cubO r j k.val (cX c u) (cY c v) := by
  obtain ⟨⟨_, d'⟩, rfl, S⟩ := shapeR ok2 (wt2 hu hv) instArF arF_eq.1 ⟨(r3F, r), r3_sound hr.1 hr.2⟩
    ⟨(F.affu c.x c.kx, cX c u), affu_sound hu c.x c.kx⟩ ⟨(F.affv c.y c.ky, cY c v), affv_sound hv c.y c.ky⟩ k
  change cubF r3F (sphND (chI c.ch (F.affu c.x c.kx) (F.affv c.y c.ky))) = some q at h
  rw [hk] at h; obtain ⟨i', i, hi', hi, rfl⟩ := cubF_ok h
  obtain ⟨⟨_, d⟩, rfl, S⟩ := S ⟨(i', (me k.val (cX c u) (cY c v)).2.v⁻¹), (inverse_sound hu hv d' hi').2⟩ rfl
  obtain ⟨a, b⟩ := inverse_sound hu hv d hi
  obtain ⟨q, ⟨⟨_, _, _, _, e1⟩, ⟨_, _, _, _, e2⟩, ⟨_, _, _, _, e3⟩⟩, g1, g2⟩ := S j ⟨(i, (nd r k.val (cX c u) (cY c v)).2.v⁻¹), b⟩ rfl
  refine ⟨(nd_den hr.2 k ..).1 a, q.map fun p => ⟨p.1, En.to3 p.2 σ⟩, ?_⟩
  obtain ⟨_, _, _⟩ := q; subst e1 e2 e3
  exact ⟨⟨⟨_, _, _, _, rfl⟩, ⟨_, _, _, _, rfl⟩, ⟨_, _, _, _, rfl⟩⟩, g1, g2⟩
end Cert
