/- Functions of (s, u, v) that are bounded, and change by at most a multiple of the distance, for s near s0 and u, v in [-1,1], and their integrals. -/
import Integral
open Lean Lean.Grind Std Spec
universe w
namespace Cert
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- 0 is within any r ≥ 0 -/
theorem Bd.z {x r : α} (h : 0 ≤ r) : Bd (x - x) r := by constructor <;> grind
/-- (s, u, v) -/
abbrev X3 (α : Type w) := α × α × α
/-- p and q lie in the box |s - s0| ≤ δ, |u| ≤ 1, |v| ≤ 1, and their coordinates differ by at most r -/
structure Two (s0 δ : α) (p q : X3 α) (r : α) : Prop where
  p1 : Bd (p.1 - s0) δ
  p2 : Bd p.2.1 1
  p3 : Bd p.2.2 1
  q1 : Bd (q.1 - s0) δ
  q2 : Bd q.2.1 1
  q3 : Bd q.2.2 1
  d1 : Bd (q.1 - p.1) r
  d2 : Bd (q.2.1 - p.2.1) r
  d3 : Bd (q.2.2 - p.2.2) r
/-- on the box f is at most K, and changes by at most K times the distance -/
def On (s0 δ K : α) (f : X3 α → α) : Prop := 0 ≤ K ∧ ∀ p q r, Two s0 δ p q r → Bd (f p) K ∧ Bd (f q) K ∧ Bd (f q - f p) (K * r)
/-- the same for some box and some K -/
def Near (s0 : α) (f : X3 α → α) : Prop := ∃ δ K, 0 < δ ∧ On s0 δ K f
section
variable {s0 δ δ' K K' : α} {f g : X3 α → α}
/-- on a smaller box, or with a larger bound -/
theorem On.mono (h : On s0 δ K f) (l : δ' ≤ δ) : On s0 δ' K f := ⟨h.1, fun p q r t => h.2 p q r { t with p1 := t.p1.mono l, q1 := t.q1.mono l }⟩
theorem On.le (h : On s0 δ K f) (l : K ≤ K') : On s0 δ K' f := ⟨Std.le_trans h.1 l, fun p q r t => by
  have ⟨a, b, c⟩ := h.2 p q r t; exact ⟨a.mono l, b.mono l, c.mono (OrderedRing.mul_le_mul_of_nonneg_right l t.d1.nonneg)⟩⟩
/-- after a map of the box that does not increase distances -/
theorem On.map {ψ : X3 α → X3 α} (h : On s0 δ K f) (e : ∀ {p q r}, Two s0 δ p q r → Two s0 δ (ψ p) (ψ q) r) : On s0 δ K fun p => f (ψ p) :=
  ⟨h.1, fun p q r t => h.2 _ _ r (e t)⟩
/-- u and v change places -/
theorem On.swap (h : On s0 δ K f) : On s0 δ K fun p => f (p.1, p.2.2, p.2.1) :=
  h.map (ψ := fun p => (p.1, p.2.2, p.2.1)) fun t => { t with p2 := t.p3, p3 := t.p2, q2 := t.q3, q3 := t.q2, d2 := t.d3, d3 := t.d2 }
/-- two functions have a common box -/
theorem Near.both {P : (X3 α → α) → Prop} (h : Near s0 f) (k : Near s0 g) (H : ∀ δ K K', 0 < δ → On s0 δ K f → On s0 δ K' g → P f) : P f := by
  obtain ⟨a, K, a0, h⟩ := h; obtain ⟨b, K', b0, k⟩ := k; obtain ⟨d, d0, d1, d2⟩ := min2 a0 b0
  exact H d K K' d0 (h.mono d1) (k.mono d2)
theorem Near.map {ψ : X3 α → X3 α} (h : Near s0 f) (e : ∀ {δ p q r}, Two s0 δ p q r → Two s0 δ (ψ p) (ψ q) r) : Near s0 fun p => f (ψ p) := by
  obtain ⟨δ, K, d0, h⟩ := h; exact ⟨δ, K, d0, h.map e⟩
/-! constants, s, u, v, and sums, products and powers of such functions -/
theorem Near.add (h : Near s0 f) (k : Near s0 g) : Near s0 fun p => f p + g p :=
  h.both (P := fun _ => _) k fun δ K K' d0 ⟨a, h⟩ ⟨b, k⟩ => ⟨δ, K + K', d0, by grind, fun p q r t => by
    have ⟨x, y, z⟩ := h p q r t; have ⟨x', y', z'⟩ := k p q r t
    exact ⟨x.add x', y.add y', cast (by congr 1 <;> grind) (z.add z')⟩⟩
theorem Near.mul (h : Near s0 f) (k : Near s0 g) : Near s0 fun p => f p * g p :=
  h.both (P := fun _ => _) k fun δ K K' d0 ⟨a, h⟩ ⟨b, k⟩ => ⟨δ, 2 * (K * K'), d0, by have := mul_nn a b; grind, fun p q r t => by
    have ⟨x, y, z⟩ := h p q r t; have ⟨x', y', z'⟩ := k p q r t; have := mul_nn a b
    exact ⟨(x.mul x').mono (by grind), (y.mul y').mono (by grind), cast (by congr 1 <;> grind) ((y.mul z').add (z.mul x'))⟩⟩
theorem Near.cst (c : α) : Near s0 fun _ => c := by
  obtain ⟨K, h, _⟩ := abs_ex c
  exact ⟨1, K, OrderedRing.zero_lt_one, h.nonneg, fun p q r t => ⟨h, h, by have := mul_nn h.nonneg t.d1.nonneg; constructor <;> grind⟩⟩
theorem Near.neg (h : Near s0 f) : Near s0 fun p => -f p := ((Near.cst (-1)).mul h).imp fun _ => by simp only [show ∀ a : α, -1 * a = -a by intros; grind]; exact id
theorem Near.sub (h : Near s0 f) (k : Near s0 g) : Near s0 fun p => f p - g p := (h.add k.neg).imp fun _ => by simp only [← Ring.sub_eq_add_neg]; exact id
theorem Near.pow (h : Near s0 f) (n : Nat) : Near s0 fun p => f p ^ n := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; exact .cst 1
  | succ n i => simp only [Semiring.pow_succ]; exact i.mul h
theorem Near.s : Near s0 fun p => p.1 := by
  obtain ⟨K, h, _⟩ := abs_ex s0
  have o := OrderedRing.zero_lt_one (R := α); have := h.nonneg
  exact ⟨1, K + 1, o, by grind, fun p q r t => by have := mul_nn this t.d1.nonneg; have := t.p1; have := t.q1; have := t.d1; and_intros <;> grind [Bd]⟩
theorem Near.u : Near s0 fun p => p.2.1 := ⟨1, 1, OrderedRing.zero_lt_one, OrderedRing.zero_le_one, fun _ _ _ t => ⟨t.p2, t.q2, t.d2.mono (by grind)⟩⟩
theorem Near.v : Near s0 fun p => p.2.2 := ⟨1, 1, OrderedRing.zero_lt_one, OrderedRing.zero_le_one, fun _ _ _ t => ⟨t.p3, t.q3, t.d3.mono (by grind)⟩⟩
/-- the bound on the change in u and v -/
theorem On.uv (h : On s0 δ K f) {s : α} (d : Bd (s - s0) δ) {u v u' v' r : α} (a : Bd u 1) (b : Bd v 1) (a' : Bd u' 1) (b' : Bd v' 1)
    (c : Bd (u' - u) r) (e : Bd (v' - v) r) : Bd (f (s, u', v') - f (s, u, v)) (K * r) := (h.2 (s, u, v) (s, u', v') r ⟨d, a, b, d, a', b', Bd.z c.nonneg, c, e⟩).2.2
end
/-- finds the rule for each operation -/
macro "near" : tactic => `(tactic| with_reducible repeat' (first
  | exact Near.cst _ | exact Near.s | exact Near.u | exact Near.v | assumption | exact Subtype.property _
  | apply Near.add | apply Near.sub | apply Near.mul | apply Near.neg | apply Near.pow))
/-! ## Positive functions have a positive lower bound -/
/-- if each point of [-1,1] has a positive lower bound for all φ_i, then so has the whole interval -/
theorem compact (H : Complete α) {ι : Type _} {φ : ι → α → α} {K : α} (k0 : 0 ≤ K) (l : ∀ i x y r, Bd x 1 → Bd y 1 → Bd (y - x) r → Bd (φ i y - φ i x) (K * r))
    (p : ∀ x, Bd x 1 → ∃ m, 0 < m ∧ ∀ i, m ≤ φ i x) : ∃ m, 0 < m ∧ ∀ i x, Bd x 1 → m ≤ φ i x := by
  obtain ⟨m, m0, M⟩ := cousin H (R := fun a b => ∃ m, 0 < m ∧ ∀ i x, a ≤ x → x ≤ b → m ≤ φ i x) (show (-1 : α) ≤ 1 by grind) (fun x y z _ _ _ _ ⟨m, m0, h⟩ ⟨n, n0, k⟩ => by
    obtain ⟨d, d0, a, b⟩ := min2 m0 n0
    refine ⟨d, d0, fun i t p q => ?_⟩
    by_cases c : t ≤ y <;> grind) fun x a b => by
    obtain ⟨m, m0, M⟩ := p x ⟨a, b⟩
    obtain ⟨d, d0, D⟩ := small k0 (half_pos' m0)
    exact ⟨d, d0, fun p q h1 h2 h3 h4 h5 h6 => ⟨m / 2, half_pos' m0, fun i y y1 y2 => by
      have := (l i x y d ⟨a, b⟩ ⟨by grind, by grind⟩ ⟨by grind, by grind⟩).1; have := M i; grind⟩⟩
  exact ⟨m, m0, fun i x h => M i x h.1 h.2⟩
/-- f is positive for s = s0: f ≥ m > 0 on some box -/
theorem Near.low (H : Complete α) {s0 : α} {f : X3 α → α} (h : Near s0 f) (p : ∀ u v, Bd u 1 → Bd v 1 → 0 < f (s0, u, v)) :
    ∃ δ K m, 0 < δ ∧ 0 < m ∧ On s0 δ K f ∧ ∀ q, Bd (q.1 - s0) δ → Bd q.2.1 1 → Bd q.2.2 1 → m ≤ f q := by
  obtain ⟨δ, K, d0, h⟩ := h
  have z : Bd (s0 - s0) δ := .z (lle d0)
  obtain ⟨m, m0, M⟩ := compact H (φ := fun (v : {v : α // Bd v 1}) u => f (s0, u, v)) h.1 (fun v x y r a b c => h.uv z a v.2 b v.2 c (.z c.nonneg)) fun u hu => by
    obtain ⟨m, m0, M⟩ := compact H (φ := fun (_ : Unit) v => f (s0, u, v)) h.1 (fun _ x y r a b c => h.uv z hu a hu b (.z c.nonneg) c) fun v hv =>
      ⟨_, p u v hu hv, fun _ => Std.le_refl _⟩
    exact ⟨m, m0, fun v => M () v v.2⟩
  obtain ⟨d, a, b⟩ := small h.1 (half_pos' m0)
  obtain ⟨d', a', b1, b2⟩ := min2 a d0
  refine ⟨d', K, m / 2, a', half_pos' m0, h.mono b2, fun q q1 q2 q3 => ?_⟩
  have := (h.2 (s0, q.2.1, q.2.2) q d' ⟨z, q2, q3, q1.mono b2, q2, q3, q1, Bd.z (lle a'), Bd.z (lle a')⟩).2.2.1
  have := M ⟨_, q3⟩ _ q2; have := OrderedRing.mul_le_mul_of_nonneg_left b1 h.1; grind
/-- then 1/f is such a function; `Near.inv'`: f ≠ 0 is enough -/
theorem Near.inv (H : Complete α) {s0 : α} {f : X3 α → α} (h : Near s0 f) (n : ∀ u v, Bd u 1 → Bd v 1 → 0 < f (s0, u, v)) : Near s0 fun p => (f p)⁻¹ := by
  obtain ⟨d, K, m, d0, m0, ⟨k0, h⟩, M⟩ := h.low H n
  have mi := lle (inv_pos m0); have := mul_nn k0 (mul_nn mi mi)
  refine ⟨d, m⁻¹ + K * (m⁻¹ * m⁻¹), d0, by grind, fun p q r t => ?_⟩
  have a := M p t.p1 t.p2 t.p3; have b := M q t.q1 t.q2 t.q3
  have i := inv_le m0 a; have j := inv_le m0 b
  have := mul_nn mi t.d1.nonneg
  refine ⟨i.mono (by grind), j.mono (by grind), Bd.mono (cast ?_ ((h p q r t).2.2.mul (i.mul j)).neg) (show K * r * (m⁻¹ * m⁻¹) ≤ _ by grind)⟩
  have hi := inv1 (show 0 < f p by grind); have hj := inv1 (show 0 < f q by grind)
  congr 1; generalize (f p)⁻¹ = I at *; generalize (f q)⁻¹ = J at *; clear h M n i j this; grind
theorem Near.inv' (H : Complete α) {s0 : α} {f : X3 α → α} (h : Near s0 f) (n : ∀ u v, Bd u 1 → Bd v 1 → f (s0, u, v) ≠ 0) : Near s0 fun p => (f p)⁻¹ := by
  refine cast (congrArg _ (funext fun p => ?_)) (h.mul ((h.mul h).inv H fun u v a b => by
    have := sqs (f (s0, u, v)); have := n u v a b; have : f (s0, u, v) ^ 2 ≠ 0 := by grind
    grind))
  by_cases c : f p = 0
  · rw [c, Field.inv_zero]; grind
  · have := Field.mul_inv_cancel c; have := Field.mul_inv_cancel (show f p * f p ≠ 0 by grind); grind
/-- y(t) > 0 with y² t⁵ = 1 -/
theorem Near.rt (H : Complete α) {s0 : α} {g : X3 α → α} {rt : α → α} (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1) (h : Near s0 g)
    (n : ∀ u v, Bd u 1 → Bd v 1 → 0 < g (s0, u, v)) : Near s0 fun p => rt (g p) := by
  obtain ⟨δ1, _, m, d1, m0, _, M⟩ := h.low H n
  have n5 := fun u v a b => pow_ps (n u v a b) 5
  obtain ⟨δ2, K, e, d2, e0, F, E⟩ := ((h.pow 5).inv H n5).low H fun u v a b => inv_pos (n5 u v a b)
  obtain ⟨d, d0, a, b⟩ := min2 d1 d2
  obtain ⟨c, c0, c1, c2⟩ := min2 (OrderedRing.zero_lt_one (R := α)) e0
  -- the square of y is Lipschitz, and c ≤ y
  have S : ∀ q, Bd (q.1 - s0) d → Bd q.2.1 1 → Bd q.2.2 1 → (g q ^ 5)⁻¹ = rt (g q) ^ 2 ∧ c ≤ rt (g q) := fun q q1 q2 q3 => by
    have g0 : 0 < g q := by have := M q (q1.mono a) q2 q3; grind
    obtain ⟨y0, y⟩ := hrt _ g0; have := E q (q1.mono b) q2 q3
    have e : (g q ^ 5)⁻¹ = rt (g q) ^ 2 := inv_eq (by grind)
    refine ⟨e, Classical.byContradiction fun k => ?_⟩
    have := OrderedRing.mul_pos y0 (show 0 < 1 - rt (g q) by grind); grind
  have k0 := F.1; have ci := lle (inv_pos c0); have := mul_nn k0 ci
  refine ⟨d, K + 1 + K * c⁻¹, d0, by grind, fun p q r t => ?_⟩
  obtain ⟨p1, p2⟩ := S p t.p1 t.p2 t.p3; obtain ⟨q1, q2⟩ := S q t.q1 t.q2 t.q3
  obtain ⟨A, B, D⟩ := (F.mono b).2 p q r t
  simp only [p1, q1] at A B D
  clear M E F n S p1 q1 h; dsimp only
  generalize rt (g p) = y at *; generalize rt (g q) = z at *
  have up : ∀ y, c ≤ y → Bd (y ^ 2) K → Bd y (K + 1 + K * c⁻¹) := fun y a b => by have := sqs (y - 1); constructor <;> grind [Bd]
  refine ⟨up y p2 A, up z q2 B, Bd.mono (cast ?_ (D.mul (inv_le c0 (show c ≤ y + z by grind)))) (?_ : K * r * c⁻¹ ≤ _)⟩
  · have := inv1 (show 0 < y + z by grind); congr 1; grind
  · have := mul_nn k0 t.d1.nonneg; have := t.d1.nonneg; grind
/-! ## The integral over the square [-1,1]² -/
variable (H : Complete α) {s0 s δ K : α} {f f1 : X3 α → α}
include H
/-- f(s, u, ·) has a primitive -/
theorem On.prm (h : On s0 δ K f) (d : Bd (s - s0) δ) {u : α} (hu : Bd u 1) : Prm (-1) 1 fun v => f (s, u, v) :=
  prim H h.1 fun v v' a b c => by
    have e := Bd.self (show 0 ≤ v' - v by grind)
    exact h.uv d hu ⟨a, by grind⟩ hu ⟨by grind, c⟩ (Bd.z e.nonneg) e
/-- f(s0, 0, ·) has a primitive -/
theorem Near.prm (h : Near s0 f) : Prm (-1) 1 fun v => f (s0, 0, v) := by
  obtain ⟨δ, K, d0, h⟩ := h; exact h.prm H (.z (lle d0)) (Bd.zero.mono (by grind))
/-- the integral over v is again such a function -/
theorem On.int (h : On s0 δ K f) : On s0 δ (2 * K) fun p => integral (-1) 1 fun v => f (p.1, p.2.1, v) := by
  have Z : integral (-1) 1 (fun _ : α => 0) = 0 := by rw [integral_eq H (by grind) fun x _ _ => .cst 0 x]; grind
  have B : ∀ s u, Bd (s - s0) δ → Bd u 1 → Bd (integral (-1) 1 fun v => f (s, u, v)) (2 * K) := fun s u a b => by
    have z : ∀ x : α, Bd (x - x) 0 := fun _ => .z (Std.le_refl _)
    have := int_sub H (by grind) (h.prm H a b) ⟨_, fun x _ _ => .cst 0 x⟩ (e := K) fun v c d =>
      cast (by congr 1; grind) (h.2 (s, u, v) (s, u, v) 0 ⟨a, b, ⟨c, d⟩, a, b, ⟨c, d⟩, z _, z _, z _⟩).1
    rw [Z] at this; exact cast (by congr 1 <;> grind) this
  exact ⟨by have := h.1; grind, fun p q r t => ⟨B _ _ t.p1 t.p2, B _ _ t.q1 t.q2, cast (by congr 1; grind) (int_sub H (by grind) (h.prm H t.q1 t.q2) (h.prm H t.p1 t.p2)
    fun v a b => (h.2 (p.1, p.2.1, v) (q.1, q.2.1, v) r ⟨t.p1, t.p2, ⟨a, b⟩, t.q1, t.q2, ⟨a, b⟩, t.d1, t.d2, Bd.z t.d1.nonneg⟩).2.2)⟩⟩
/-- the integral over v may be differentiated in s -/
theorem On.int_D (h : On s0 δ K f) (h1 : On s0 δ K f1) (d0 : 0 < δ) (D : ∀ s u v, Bd (s - s0) δ → Bd u 1 → Bd v 1 → HasD (fun t => f (t, u, v)) (f1 (s, u, v)) s)
    {u : α} (hu : Bd u 1) (hs : Bd (s - s0) (δ / 2)) : HasD (fun s => integral (-1) 1 fun v => f (s, u, v)) (integral (-1) 1 fun v => f1 (s, u, v)) s := fun ε he => by
  obtain ⟨d, a, b⟩ := small (show 0 ≤ 2 * K by have := h.1; grind) he; obtain ⟨d, k0, b1, b2⟩ := min2 a (half_pos' d0)
  refine ⟨d, k0, fun t r t1 t2 c1 c2 => ?_⟩
  obtain ⟨q, hq, e⟩ := abs_ex t
  have q0 := hq.nonneg
  have n : ∀ x, Bd (x - s) q → Bd (x - s0) δ := fun x _ => by constructor <;> grind [Bd]
  have hs' := n s (.z q0); have ht := n (s + t) (by grind)
  -- the error for each v
  have E : ∀ v, Bd v 1 → Bd (f (s + t, u, v) - (1 * f (s, u, v) + t * f1 (s, u, v))) (K * q * q) := fun v hv =>
    cast (by congr 1; grind) (mean' H hq (F := fun x => f (x, u, v) - f1 (s, u, v) * x) (f := fun x => f1 (x, u, v) - f1 (s, u, v)) fun x hx =>
      ⟨((D x u v (n x hx) hu hv).sub ((HasD.id x).smul _)).congr (fun _ => rfl) (by grind),
        (h1.2 (s, u, v) (x, u, v) q ⟨hs', hu, hv, n x hx, hu, hv, hx, .z q0, .z q0⟩).2.2⟩)
  have ab : (-1 : α) ≤ 1 := by grind
  have I := int_sub H ab (h.prm H ht hu) ((h.prm H hs' hu).lin (h1.prm H hs' hu) 1 t) fun v a b => E v ⟨a, b⟩
  rw [int_lin H ab (h.prm H hs' hu) (h1.prm H hs' hu) 1 t fun _ _ _ => rfl] at I
  refine Bd.mono (cast (by congr 1; grind) I) (?_ : K * q * q * (1 - -1) ≤ _)
  have := OrderedRing.mul_le_mul_of_nonneg_left (show q ≤ d by grind) (show 0 ≤ 2 * K by have := h.1; grind)
  have := OrderedRing.mul_le_mul_of_nonneg_right (show 2 * K * q ≤ ε by have := OrderedRing.mul_le_mul_of_nonneg_left b1 (show 0 ≤ 2 * K by have := h.1; grind); grind) q0
  have := OrderedRing.mul_le_mul_of_nonneg_left (show q ≤ r by grind) (lle he); grind
/-- the integral over the square may be differentiated in s -/
theorem int2_D (h : Near s0 f) (h1 : Near s0 f1) (D : ∃ δ, 0 < δ ∧ ∀ s u v, Bd (s - s0) δ → Bd u 1 → Bd v 1 → HasD (fun t => f (t, u, v)) (f1 (s, u, v)) s) :
    HasD (fun s => integral2 fun u v => f (s, u, v)) (integral2 fun u v => f1 (s0, u, v)) s0 := by
  refine h.both (P := fun _ => _) h1 fun δ K K' d0 h h1 => ?_
  obtain ⟨δ', d0', D⟩ := D; obtain ⟨d, e, e1, e2⟩ := min2 d0 d0'
  have a := h.1; have b := h1.1
  have h := (h.mono e1).le (show K ≤ K + K' by grind); have h1 := (h1.mono e1).le (show K' ≤ K + K' by grind)
  have sw : ∀ {f}, On s0 d (K + K') f → On s0 (d / 2) (2 * (K + K')) _ := fun h => ((h.int H).mono (show d / 2 ≤ d by grind)).swap
  exact (sw h).int_D H (sw h1) (half_pos' e) (fun s _ v a _ c => h.int_D H h1 e (fun s u v a => D s u v (a.mono e2)) c a) (u := 0) (Bd.zero.mono (by grind)) (.z (by grind))
/-- the functions that are integrated over the square -/
def Sq (g : α → α → α) : Prop := Near 0 fun p => g p.2.1 p.2.2
omit H in
/-- f(s0, ·, ·) is one of them -/
theorem Near.sq (h : Near s0 f) : Sq fun u v => f (s0, u, v) := by
  obtain ⟨δ, K, d0, k0, h⟩ := h
  exact ⟨δ, K, d0, k0, fun p q r t => h _ _ r { t with p1 := .z (lle d0), q1 := .z (lle d0), d1 := .z t.d1.nonneg }⟩
/-- the integrals that make up the integral over the square exist -/
theorem Sq.prm {g : α → α → α} (h : Sq g) : (∀ u, Bd u 1 → Prm (-1) 1 (g u)) ∧ Prm (-1) 1 fun u => integral (-1) 1 (g u) := by
  obtain ⟨δ, K, d0, h⟩ := h
  have z : Bd (0 - 0 : α) δ := .z (lle d0)
  exact ⟨fun u hu => h.prm H z hu, (h.int H).swap.prm H z (u := 0) (Bd.zero.mono (by grind))⟩
/-- the integral over [-1,1]² is linear, monotone, right on monomials, and additive under halving the square in either direction -/
structure Rules (α : Type w) [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] : Prop where
  add : ∀ f g : α → α → α, Sq f → Sq g → Sq (fun u v => f u v + g u v) ∧ integral2 (fun u v => f u v + g u v) = integral2 f + integral2 g
  smul : ∀ (c : α) f, Sq f → Sq (fun u v => c * f u v) ∧ integral2 (fun u v => c * f u v) = c * integral2 f
  mono : ∀ f g : α → α → α, Sq f → Sq g → (∀ u v, -1 ≤ u → u ≤ 1 → -1 ≤ v → v ≤ 1 → f u v ≤ g u v) → integral2 f ≤ integral2 g
  mon : ∀ i j : Nat, Sq (fun u v : α => u ^ i * v ^ j) ∧ integral2 (fun u v : α => u ^ i * v ^ j) = mom i * mom j
  halfu : ∀ f : α → α → α, Sq f → Sq (fun u v => f ((u - 1) / 2) v) ∧ Sq (fun u v => f ((u + 1) / 2) v) ∧
    integral2 f = (integral2 (fun u v => f ((u - 1) / 2) v) + integral2 (fun u v => f ((u + 1) / 2) v)) / 2
  halfv : ∀ f : α → α → α, Sq f → Sq (fun u v => f u ((v - 1) / 2)) ∧ Sq (fun u v => f u ((v + 1) / 2)) ∧
    integral2 f = (integral2 (fun u v => f u ((v - 1) / 2)) + integral2 (fun u v => f u ((v + 1) / 2))) / 2
/-- these rules hold -/
theorem rules : Rules α := by
  have ab : (-1 : α) ≤ 1 := by grind
  have lin : ∀ (c d : α) f g, Sq f → Sq g → integral2 (fun u v => c * f u v + d * g u v) = c * integral2 f + d * integral2 g := fun c d f g h k =>
    int_lin H ab (h.prm H).2 (k.prm H).2 c d fun u h1 h2 => int_lin H ab ((h.prm H).1 u ⟨h1, h2⟩) ((k.prm H).1 u ⟨h1, h2⟩) c d fun _ _ _ => rfl
  -- a substitution that does not leave [-1,1] and does not increase distances
  let Sub (φ : α → α) := (∀ x, Bd x 1 → Bd (φ x) 1) ∧ ∀ x y r, Bd (y - x) r → Bd (φ y - φ x) r
  have S0 : Sub fun x => x := ⟨fun _ h => h, fun _ _ _ h => h⟩
  have S1 : Sub fun x => (x - 1) / 2 := by constructor <;> intros <;> constructor <;> grind [Bd]
  have S2 : Sub fun x => (x + 1) / 2 := by constructor <;> intros <;> constructor <;> grind [Bd]
  have sub : ∀ {φ ψ f}, Sq f → Sub φ → Sub ψ → Sq fun u v => f (φ u) (ψ v) := fun {φ ψ f} h a b => h.map (ψ := fun p => (p.1, φ p.2.1, ψ p.2.2)) fun t =>
    { t with p2 := a.1 _ t.p2, q2 := a.1 _ t.q2, d2 := a.2 _ _ _ t.d2, p3 := b.1 _ t.p3, q3 := b.1 _ t.q3, d3 := b.2 _ _ _ t.d3 }
  refine ⟨fun f g h k => ⟨Near.add h k, ?_⟩, fun c f h => ⟨(Near.cst c).mul h, ?_⟩, fun f g h k l => ?_, fun i j => ⟨(Near.u.pow i).mul (Near.v.pow j), ?_⟩,
    fun f h => ⟨sub h S1 S0, sub h S2 S0, ?_⟩, fun f h => ⟨sub h S0 S1, sub h S0 S2, ?_⟩⟩
  · have := lin 1 1 f g h k; simp only [Semiring.one_mul] at this; exact this
  · have := lin c 0 f f h h; simp only [Semiring.zero_mul, Semiring.add_zero] at this; exact this
  · exact int_mono H ab (h.prm H).2 (k.prm H).2 fun u h1 h2 => int_mono H ab ((h.prm H).1 u ⟨h1, h2⟩) ((k.prm H).1 u ⟨h1, h2⟩) fun v h3 h4 => l u v h1 h2 h3 h4
  · unfold integral2; simp only [int_pow H, show ∀ u : α, u ^ i * mom j = mom j * u ^ i by intros; grind]; grind
  · exact (int_half H (h.prm H).2).trans (by unfold integral2; grind)
  · exact (int_lin H ab ((sub h S0 S1).prm H).2 ((sub h S0 S2).prm H).2 (1/2) (1/2) fun u h1 h2 => int_half H ((h.prm H).1 u ⟨h1, h2⟩)).trans (by unfold integral2; grind)
end Cert
