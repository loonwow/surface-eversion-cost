/- Arctangent, and the integral of ε w/(Q + ε)² over the square for a positive quadratic form Q around an interior point. -/
import Half16
open Lean Lean.Grind Std Spec
universe w
namespace Cert
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- 2 arctan x -/
noncomputable def atan2 (x : α) : α := integral (-1) 1 fun t => x * (1 + x ^ 2 * t ^ 2)⁻¹
/-- 1 + x² is positive -/
theorem one_sq (x : α) : 0 < 1 + x ^ 2 := by have := OrderedRing.sq_nonneg (a := x); have := OrderedRing.zero_lt_one (R := α); grind
variable (H : Complete α)
include H
/-- its derivative is 2/(1 + x²): ∂/∂x of x/(1 + x²t²) is ∂/∂t of t/(1 + x²t²) -/
theorem atan2_D (x : α) : HasD atan2 (2 * (1 + x ^ 2)⁻¹) x := by
  have p : ∀ x t : α, 0 < 1 + x ^ 2 * t ^ 2 := fun x t => by have := one_sq (x * t); grind
  have n : ∀ s : α, Near s fun p => (1 + p.1 ^ 2 * p.2.2 ^ 2)⁻¹ := fun s => Near.inv H (by near) fun u v _ _ => p s v
  have d : ∀ x t : α, HasD (fun x => 1 + x ^ 2 * t ^ 2) (2 * x * t ^ 2) x := fun x t =>
    ((((HasD.id x).mul (HasD.id x)).smul (t ^ 2)).add (.cst 1 x)).congr (fun _ => by grind) (by grind)
  have D : ∀ x t : α, HasD (fun x => x * (1 + x ^ 2 * t ^ 2)⁻¹) ((1 - x ^ 2 * t ^ 2) * (1 + x ^ 2 * t ^ 2)⁻¹ ^ 2) x := fun x t =>
    ((HasD.id x).mul ((d x t).inv (by have := p x t; grind))).congr (fun _ => rfl)
      (by have := inv1 (p x t); generalize (1 + x ^ 2 * t ^ 2)⁻¹ = I at *; grind)
  have E : ∀ t, HasD (fun t => t * (1 + x ^ 2 * t ^ 2)⁻¹) ((1 - x ^ 2 * t ^ 2) * (1 + x ^ 2 * t ^ 2)⁻¹ ^ 2) t := fun t =>
    (D t x).congr (fun _ => by grind) (by grind)
  have := (Near.s.mul (n x)).both (P := fun _ => _) (((Near.cst 1).sub ((Near.s.pow 2).mul (Near.v.pow 2))).mul ((n x).pow 2)) fun δ K K' d0 a b =>
    On.int_D H (a.le (show K ≤ K + K' by have := b.1; grind)) (b.le (by have := a.1; grind)) d0
      (fun s _ v _ _ _ => D s v) (u := 0) (Bd.zero.mono (by grind)) (.z (by grind))
  refine this.congr (fun _ => rfl) ?_
  dsimp only; rw [integral_eq H (by grind) fun t _ _ => E t, show x ^ 2 * 1 ^ 2 = x ^ 2 by grind, show x ^ 2 * (-1) ^ 2 = x ^ 2 by grind]; grind
omit H in
/-- the arctangent is odd -/
theorem atan2_neg (H : Complete α) (x : α) : atan2 (-x) = -atan2 x := by
  have h : Near 0 fun p : X3 α => x * (1 + x ^ 2 * p.2.2 ^ 2)⁻¹ := (Near.cst x).mul (Near.inv H (by near) fun u v _ _ => by have := one_sq (x * v); grind)
  unfold atan2
  rw [int_lin H (by grind) (h.prm H) (h.prm H) (-1) 0 fun t _ _ => by rw [show (-x) ^ 2 = x ^ 2 by grind]; grind]; grind
/-- arctan 1 = π/4 -/
theorem atan2_1 : (pi : α) = 2 * atan2 1 := by
  have h : Near 0 fun p : X3 α => 1 * (1 + 1 ^ 2 * p.2.2 ^ 2)⁻¹ := (Near.cst 1).mul (Near.inv H (by near) fun u v _ _ => by have := one_sq v; grind)
  unfold atan2 pi
  rw [int_lin H (by grind) (h.prm H) (h.prm H) 2 0 fun t _ _ => by rw [Field.div_eq_mul_inv, show 1 ^ 2 * t ^ 2 = t ^ 2 by grind]; grind]; grind
/-- a function with derivative 0 on [0,1] -/
theorem flat {f : α → α} (h : ∀ x, 0 ≤ x → x ≤ 1 → HasD f 0 x) : f 1 = f 0 := by
  have := mean H (OrderedRing.zero_le_one (R := α)) fun s a b => ⟨h s a b, Bd.zero⟩; grind [Bd]
/-- the addition theorem in the form that belongs to a corner of a rectangle -/
theorem atan2_add {z m n : α} (m0 : 0 < m) (e : m * n = 1 + z ^ 2) : atan2 (z + m) + atan2 (z + n) = atan2 z + pi := by
  have o := OrderedRing.zero_lt_one (R := α)
  have := flat H (f := fun t => atan2 (z * t + (1 + (m - 1) * t)) + atan2 (z * t + (1 + (z * t) ^ 2) * (1 + (m - 1) * t)⁻¹) + -atan2 (z * t)) fun t a b => by
    have M : 0 < 1 + (m - 1) * t := by
      by_cases c : t = 1
      · subst c; grind
      · have := OrderedRing.mul_nonneg a (lle m0); grind
    have dz := ((HasD.id t).smul z); have dm := (HasD.cst 1 t).add ((HasD.id t).smul (m - 1))
    have dy := dz.add (((HasD.cst 1 t).add (dz.mul dz)).mul (dm.inv (by grind)))
    refine (((atan2_D H _).comp (dz.add dm)).add (((atan2_D H _).comp
      (dy.congr (g := fun t => z * t + (1 + (z * t) ^ 2) * (1 + (m - 1) * t)⁻¹) (fun _ => by grind) rfl))) |>.add
      ((atan2_D H _).comp dz).neg).congr (fun _ => rfl) ?_
    have i := inv1 M; have jz := inv1 (one_sq (z * t)); have jx := inv1 (one_sq (z * t + (1 + (m - 1) * t)))
    have jy : (1 + (z * t + (1 + (z * t) ^ 2) * (1 + (m - 1) * t)⁻¹) ^ 2)⁻¹ = (1 + (z * t) ^ 2)⁻¹ * (1 + (z * t + (1 + (m - 1) * t)) ^ 2)⁻¹ * (1 + (m - 1) * t) ^ 2 := by
      apply inv_eq
      generalize (1 + (z * t) ^ 2)⁻¹ = Z at *; generalize (1 + (z * t + (1 + (m - 1) * t)) ^ 2)⁻¹ = X at *
      generalize (1 + (m - 1) * t)⁻¹ = I at *; generalize 1 + (m - 1) * t = m at *; generalize z * t = z at *; clear a b M dz dm dy e m0
      have : (1 + (z + (1 + z ^ 2) * I) ^ 2) * m ^ 2 = (1 + z ^ 2) * (1 + (z + m) ^ 2) := by grind
      grind
    rw [jy]; clear jy dy dz dm
    generalize (1 + (z * t) ^ 2)⁻¹ = Z at *; generalize (1 + (z * t + (1 + (m - 1) * t)) ^ 2)⁻¹ = X at *
    generalize (1 + (m - 1) * t)⁻¹ = I at *; generalize m - 1 = n at *; generalize 1 + n * t = m at *; generalize z * t = y at *; clear a b M e m0
    have : (1 + y ^ 2) * (X * (1 + (y + m) ^ 2)) = 1 + y ^ 2 := by grind
    grind
  have i : (1 + (m - 1) * 1)⁻¹ = m⁻¹ := by congr 1; grind
  have j : (1 + (m - 1) * 0)⁻¹ = (1 : α) := inv_eq (by grind)
  have k : (1 + (z * 1) ^ 2) * m⁻¹ = n := by have := inv1 m0; grind
  have N := atan2_neg H (0 : α)
  rw [i, k, j, show z * 1 + (1 + (m - 1) * 1) = z + m by grind, show z * 1 = z by grind, show z * 0 = 0 by grind, show (0 : α) + (1 + (m - 1) * 0) = 1 by grind,
    show (0 : α) + (1 + 0 ^ 2) * 1 = 1 by grind] at this
  rw [show (-0 : α) = 0 by grind] at N; have := atan2_1 H; grind
omit H
/-- a quadratic form E s² + 2F st + G t² with determinant w² > 0 -/
structure Form (E F G w : α) : Prop where
  w0 : 0 < w
  E0 : 0 < E
  G0 : 0 < G
  e : E * G = w ^ 2 + F ^ 2
section
variable {E F G w : α}
/-- s and t change places, or s changes its sign -/
theorem Form.swap (h : Form E F G w) : Form G F E w := ⟨h.w0, h.G0, h.E0, by have := h.e; grind⟩
theorem Form.neg (h : Form E F G w) : Form E (-F) G w := ⟨h.w0, h.E0, h.G0, by have := h.e; grind⟩
/-- its value is at least w²/(E + G) times s² + t² -/
theorem Form.low (h : Form E F G w) (s t : α) : w ^ 2 * (E + G)⁻¹ * (s ^ 2 + t ^ 2) ≤ E * s ^ 2 + 2 * F * s * t + G * t ^ 2 := by
  obtain ⟨_, _, _, e⟩ := h
  refine le_of_mul_le (c := E + G) ?_ (by grind)
  have := inv1 (show 0 < E + G by grind); have := sqs (F * s + G * t); have := sqs (E * s + F * t)
  generalize (E + G)⁻¹ = I at *
  have : w ^ 2 * I * (s ^ 2 + t ^ 2) * (E + G) = w ^ 2 * (s ^ 2 + t ^ 2) := by grind
  have : (E * s ^ 2 + 2 * F * s * t + G * t ^ 2) * (E + G) = (F * s + G * t) * (F * s + G * t) + (E * s + F * t) * (E * s + F * t) + w ^ 2 * (s ^ 2 + t ^ 2) := by grind
  grind
/-- it has no negative value -/
theorem Form.nn (h : Form E F G w) (s t : α) : 0 ≤ E * s ^ 2 + 2 * F * s * t + G * t ^ 2 := by
  have := h.low s t; have := mul_nn (mul_nn (OrderedRing.sq_nonneg (a := w)) (lle (inv_pos (show 0 < E + G by have := h.E0; have := h.G0; grind))))
    (show 0 ≤ s ^ 2 + t ^ 2 by have := sqs s; have := sqs t; grind)
  grind
end
variable (H : Complete α)
include H
/-- the flux through one side: seen from (a, b) the side is an angle, given by arctangents -/
theorem edge {E F G w a b η : α} (h : Form E F G w) (a0 : 0 < a) (hη : 0 < η) : ∃ ε0, 0 < ε0 ∧ ∀ ε, 0 < ε → ε ≤ ε0 →
    atan2 (F * w⁻¹ + G * (1 - b) * (w * a)⁻¹) + atan2 (-(F * w⁻¹) + G * (1 + b) * (w * a)⁻¹) - η ≤
      integral (-1) 1 fun v => 2 * (a * w) * (E * a ^ 2 + 2 * F * a * (v - b) + G * (v - b) ^ 2 + ε)⁻¹ := by
  have w0 := h.w0; have G0 := h.G0
  have aw := OrderedRing.mul_pos a0 w0
  have m0 : 0 < w ^ 2 * (E + G)⁻¹ * a ^ 2 := OrderedRing.mul_pos (OrderedRing.mul_pos (pow_ps w0 2) (inv_pos (by have := h.E0; grind))) (pow_ps a0 2)
  have low : ∀ t, w ^ 2 * (E + G)⁻¹ * a ^ 2 ≤ E * a ^ 2 + 2 * F * a * t + G * t ^ 2 := fun t => by
    have := h.low a t; have := mul_nn (mul_nn (OrderedRing.sq_nonneg (a := w)) (lle (inv_pos (show 0 < E + G by have := h.E0; grind)))) (sqs t); grind
  generalize w ^ 2 * (E + G)⁻¹ * a ^ 2 = m at *
  have M := mul_nn (lle (inv_pos m0)) (lle (inv_pos m0))
  obtain ⟨ε0, e0, l⟩ := small (show 0 ≤ 4 * (a * w) * (m⁻¹ * m⁻¹) by have := mul_nn (lle aw) M; grind) hη
  refine ⟨ε0, e0, fun ε he hl => ?_⟩
  have ab : (-1 : α) ≤ 1 := by grind
  have Pr : Near 0 fun p : X3 α => 2 * (a * w) * (E * a ^ 2 + 2 * F * a * (p.2.2 - b) + G * (p.2.2 - b) ^ 2 + ε)⁻¹ :=
    (Near.cst _).mul (Near.inv H (by near) fun u v _ _ => by have := low (v - b); grind)
  obtain ⟨P, hP⟩ := Pr.prm H
  dsimp only at hP
  rw [integral_eq H ab hP]
  -- without ε the primitive is the arctangent
  have D : ∀ v, HasD (fun v => atan2 (F * w⁻¹ + G * (v - b) * (w * a)⁻¹)) (2 * (a * w) * (E * a ^ 2 + 2 * F * a * (v - b) + G * (v - b) ^ 2)⁻¹) v := fun v => by
    refine ((atan2_D H _).comp ((HasD.cst (F * w⁻¹) v).add ((((HasD.id v).sub (.cst b v)).smul G).mul (.cst (w * a)⁻¹ v)))).congr (fun _ => rfl) ?_
    have i := inv1 w0; have j := inv1 (show 0 < w * a by grind); have e := h.e
    have q := inv1 (show 0 < E * a ^ 2 + 2 * F * a * (v - b) + G * (v - b) ^ 2 by have := low (v - b); grind)
    have x : (1 + (F * w⁻¹ + G * (v - b) * (w * a)⁻¹) ^ 2)⁻¹ = (w * a) ^ 2 * G⁻¹ * (E * a ^ 2 + 2 * F * a * (v - b) + G * (v - b) ^ 2)⁻¹ := by
      apply inv_eq
      have g := inv1 G0
      have : (w * a) ^ 2 * (1 + (F * w⁻¹ + G * (v - b) * (w * a)⁻¹) ^ 2) = G * (E * a ^ 2 + 2 * F * a * (v - b) + G * (v - b) ^ 2) := by
        have : (w * a) * (F * w⁻¹ + G * (v - b) * (w * a)⁻¹) = F * a + G * (v - b) := by
          clear low q hP l e M; generalize w⁻¹ = W at *; generalize (w * a)⁻¹ = V at *; grind
        clear low q hP l M i j g; generalize F * w⁻¹ + G * (v - b) * (w * a)⁻¹ = x at *; grind
      generalize (E * a ^ 2 + 2 * F * a * (v - b) + G * (v - b) ^ 2)⁻¹ = Q at *; generalize 1 + (F * w⁻¹ + G * (v - b) * (w * a)⁻¹) ^ 2 = x at *
      generalize E * a ^ 2 + 2 * F * a * (v - b) + G * (v - b) ^ 2 = q at *; generalize G⁻¹ = g at *; clear low hP l M i j e; grind
    rw [x]; have g := inv1 G0
    generalize (E * a ^ 2 + 2 * F * a * (v - b) + G * (v - b) ^ 2)⁻¹ = Q at *; generalize (w * a)⁻¹ = V at *; generalize G⁻¹ = g at *
    clear low hP l M i q e x; grind
  have := not_up' H ab (fun v _ _ => (D v).add ((HasD.id v).smul (-(2 * (a * w) * (m⁻¹ * m⁻¹) * ε)))) hP fun v _ _ => by
    have l := low (v - b); generalize E * a ^ 2 + 2 * F * a * (v - b) + G * (v - b) ^ 2 = q at *
    have i := inv1 (show 0 < q by grind); have j := inv1 (show 0 < q + ε by grind)
    have k := (inv_le m0 l).mul (inv_le m0 (show m ≤ q + ε by grind))
    have := mul_nn (lle aw) (mul_nn (lle he) (show 0 ≤ m⁻¹ * m⁻¹ - q⁻¹ * (q + ε)⁻¹ by grind [Bd]))
    generalize q⁻¹ = x at *; generalize (q + ε)⁻¹ = y at *; generalize m⁻¹ * m⁻¹ = n at *
    have : a * w * x - a * w * y = a * w * (ε * (x * y)) := by clear low hP; grind
    clear low hP l k; grind
  have N := atan2_neg H (-(F * w⁻¹) + G * (1 + b) * (w * a)⁻¹)
  rw [show -(-(F * w⁻¹) + G * (1 + b) * (w * a)⁻¹) = F * w⁻¹ + G * (-1 - b) * (w * a)⁻¹ by grind] at N
  have := OrderedRing.mul_le_mul_of_nonneg_left hl (show 0 ≤ 4 * (a * w) * (m⁻¹ * m⁻¹) by have := mul_nn (lle aw) M; grind)
  clear low D hP; grind
/-- The integral over the square of ε w/(Q + ε)², Q the form centred at the interior point (a, b), tends to π:
    2ε/(Q + ε)² is the divergence of (u - a, v - b)/(Q + ε). -/
theorem bump {E F G w a b η : α} (h : Form E F G w) (a0 : -1 < a) (a1 : a < 1) (b0 : -1 < b) (b1 : b < 1) (hη : 0 < η) :
    ∃ ε0, 0 < ε0 ∧ ∀ ε, 0 < ε → ε ≤ ε0 →
    let P := fun u v => ε * w * (E * (u - a) ^ 2 + 2 * F * (u - a) * (v - b) + G * (v - b) ^ 2 + ε)⁻¹ ^ 2
    Sq P ∧ pi - η ≤ integral2 P := by
  obtain ⟨e1, p1, h1⟩ := edge H h (b := b) (show 0 < 1 - a by grind) hη
  obtain ⟨e2, p2, h2⟩ := edge H h.neg (b := b) (show 0 < 1 + a by grind) hη
  obtain ⟨e3, p3, h3⟩ := edge H h.swap (b := a) (show 0 < 1 - b by grind) hη
  obtain ⟨e4, p4, h4⟩ := edge H h.swap.neg (b := a) (show 0 < 1 + b by grind) hη
  obtain ⟨x, x0, x1, x2⟩ := min2 p1 p2; obtain ⟨y, y0, y1, y2⟩ := min2 p3 p4; obtain ⟨ε0, e0, l1, l2⟩ := min2 x0 y0
  refine ⟨ε0, e0, fun ε he hl => ?_⟩
  have h1 := h1 ε he (by grind); have h2 := h2 ε he (by grind); have h3 := h3 ε he (by grind); have h4 := h4 ε he (by grind)
  have w0 := h.w0
  -- the corners
  have c : ∀ {F p q : α}, Form E F G w → 0 < p → 0 < q →
      atan2 (F * w⁻¹ + G * q * (w * p)⁻¹) + atan2 (F * w⁻¹ + E * p * (w * q)⁻¹) = atan2 (F * w⁻¹) + pi := fun {F p q} h p0 q0 => by
    have i := inv1 (OrderedRing.mul_pos w0 p0); have j := inv1 (OrderedRing.mul_pos w0 q0); have k := inv1 w0; have e := h.e
    refine atan2_add H (OrderedRing.mul_pos (OrderedRing.mul_pos h.G0 q0) (inv_pos (OrderedRing.mul_pos w0 p0))) ?_
    have : p * q * ((w * p)⁻¹ * (w * q)⁻¹) = w⁻¹ ^ 2 := by
      clear h1 h2 h3 h4 e; generalize (w * p)⁻¹ = P at *; generalize (w * q)⁻¹ = Q at *; generalize w⁻¹ = W at *; grind
    clear h1 h2 h3 h4 i j; generalize (w * p)⁻¹ = P at *; generalize (w * q)⁻¹ = Q at *; generalize w⁻¹ = W at *; grind
  have c1 := c h (show 0 < 1 - a by grind) (show 0 < 1 - b by grind); have c2 := c h.neg (show 0 < 1 - a by grind) (show 0 < 1 + b by grind)
  have c3 := c h.neg (show 0 < 1 + a by grind) (show 0 < 1 - b by grind); have c4 := c h (show 0 < 1 + a by grind) (show 0 < 1 + b by grind)
  have N := atan2_neg H (F * w⁻¹)
  rw [show -F * w⁻¹ = -(F * w⁻¹) by grind] at c2 c3 h2 h4
  rw [show - -(F * w⁻¹) = F * w⁻¹ by grind] at h2 h4
  -- the divergence theorem
  let J := fun u v => (E * (u - a) ^ 2 + 2 * F * (u - a) * (v - b) + G * (v - b) ^ 2 + ε)⁻¹
  have pos : ∀ u v, 0 < E * (u - a) ^ 2 + 2 * F * (u - a) * (v - b) + G * (v - b) ^ 2 + ε := fun u v => by have := h.nn (u - a) (v - b); grind
  have nJ : ∀ {s} {U V : X3 α → α}, Near s U → Near s V → Near s fun p => J (U p) (V p) := fun hU hV => Near.inv H (by near) fun u v _ _ => pos _ _
  have DJ : ∀ u v, HasD (fun t => J t v) (-((2 * E * (u - a) + 2 * F * (v - b)) * (J u v * J u v))) u ∧
      HasD (J u) (-((2 * F * (u - a) + 2 * G * (v - b)) * (J u v * J u v))) v := fun u v => by
    have d := fun a u : α => (HasD.id u).sub (.cst a u)
    refine ⟨(((((d a u).mul (d a u)).smul E).add ((d a u).smul (2 * F * (v - b)))).add (.cst (G * (v - b) ^ 2 + ε) u)
        |>.congr (fun _ => ?_) ?_).inv (by have := pos u v; grind),
      (((((d b v).mul (d b v)).smul G).add ((d b v).smul (2 * F * (u - a)))).add (.cst (E * (u - a) ^ 2 + ε) v)
        |>.congr (fun _ => ?_) ?_).inv (by have := pos u v; grind)⟩ <;> grind
  have g := Half.green H (F := fun u v => w * ((u - a) * J u v)) (G := fun u v => w * ((v - b) * J u v))
    (F1 := fun u v => w * (J u v + (u - a) * -((2 * E * (u - a) + 2 * F * (v - b)) * (J u v * J u v))))
    (G1 := fun u v => w * (J u v + (v - b) * -((2 * F * (u - a) + 2 * G * (v - b)) * (J u v * J u v))))
    (fun s => by have := nJ (s := s) .s .v; near) (fun s => by have := nJ (s := s) .s .v; near) (fun s => by have := nJ (s := s) .v .s; near)
    (fun u v => ((((HasD.id u).sub (.cst a u)).mul (DJ u v).1).smul w).congr (fun _ => rfl) (by grind))
    (fun u v => ((((HasD.id v).sub (.cst b v)).mul (DJ u v).2).smul w).congr (fun _ => rfl) (by grind))
  have S : Sq fun u v => ε * w * J u v ^ 2 := by have := nJ (s := 0) .u .v; exact (Near.cst _).mul (this.pow 2)
  refine ⟨S, ?_⟩
  show _ ≤ integral2 fun u v => ε * w * J u v ^ 2
  rw [show (fun u v => _) = fun u v => 2 * (ε * w * J u v ^ 2) from funext fun u => funext fun v => by
    have := inv1 (pos u v); change _ * J u v = 1 at this; generalize J u v = I at *; clear h1 h2 h3 h4 c1 c2 c3 c4 c; grind, ((rules H).smul 2 _ S).2] at g
  have ab : (-1 : α) ≤ 1 := by grind
  have n1 := Near.prm H (f := fun p => J 1 p.2.2) (nJ (s := 0) (.cst 1) .v); have n2 := Near.prm H (f := fun p => J (-1) p.2.2) (nJ (s := 0) (.cst (-1)) .v)
  have n3 := Near.prm H (f := fun p => J p.2.2 1) (nJ (s := 0) .v (.cst 1)); have n4 := Near.prm H (f := fun p => J p.2.2 (-1)) (nJ (s := 0) .v (.cst (-1)))
  have sc : ∀ {f k : α → α} (c : α), Prm (-1) 1 f → (∀ x, k x = c * f x) → integral (-1) 1 k = c * integral (-1) 1 f := fun c h e => by
    rw [int_lin H ab h h c 0 fun x _ _ => (e x).trans (by grind)]; grind
  rw [int_lin H ab (k := fun y => w * ((1 - a) * J 1 y) - w * ((-1 - a) * J (-1) y)) n1 n2 ((1 - a) * w) ((1 + a) * w)
      fun v _ _ => by clear h1 h2 h3 h4 c1 c2 c3 c4 c N g sc DJ; grind,
    int_lin H ab (k := fun x => w * ((1 - b) * J x 1) - w * ((-1 - b) * J x (-1))) n3 n4 ((1 - b) * w) ((1 + b) * w)
      fun v _ _ => by clear h1 h2 h3 h4 c1 c2 c3 c4 c N g sc DJ; grind] at g
  rw [sc _ n1 fun v => rfl] at h1
  rw [sc _ n2 fun v => congrArg (_ * ·⁻¹) (by clear h1 h2 h3 h4 c1 c2 c3 c4 c N g sc DJ; grind)] at h2
  rw [sc _ n3 fun v => congrArg (_ * ·⁻¹) (by clear h1 h2 h3 h4 c1 c2 c3 c4 c N g sc DJ; grind)] at h3
  rw [sc _ n4 fun v => congrArg (_ * ·⁻¹) (by clear h1 h2 h3 h4 c1 c2 c3 c4 c N g sc DJ; grind)] at h4
  dsimp only at h1 h2 h3 h4 g
  clear c sc n1 n2 n3 n4 S pos nJ DJ
  clear h
  generalize (integral2 _ : α) = I at *; generalize (integral (-1) 1 _ : α) = I1 at *; generalize (integral (-1) 1 _ : α) = I2 at *
  generalize (integral (-1) 1 _ : α) = I3 at *; generalize (integral (-1) 1 _ : α) = I4 at *; grind
end Cert
