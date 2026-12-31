/- The divergence theorem for Δ log C on the squares [-R,R]²: the integral of Δ log C over the plane is 16π, so the halfway surface costs 16π. -/
import Halfway
import Pi
import Density
open Lean Lean.Grind Std Spec
open Cert hiding dot
universe w
namespace Half
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
/-! ## The divergence theorem on the square [-1,1]² -/
section
variable (H : Complete α)
include H
/-- substitution of q x, whether the integrals exist or not -/
theorem int_scale {q c d : α} (q0 : 0 < q) (c0 : 0 < c) (hd : c * d = q) (f : α → α) : integral (-q) q f = d * integral (-1) 1 fun x => c * f (q * x) := by
  have i := inv1 q0; have j := inv1 c0
  by_cases h : Prm (-q) q f
  · obtain ⟨F, hF⟩ := h
    have B : ∀ {x : α}, -1 ≤ x → x ≤ 1 → -q ≤ q * x ∧ q * x ≤ q := fun a b => by
      have := OrderedRing.mul_le_mul_of_nonneg_left a (lle q0); have := OrderedRing.mul_le_mul_of_nonneg_left b (lle q0); constructor <;> grind
    rw [integral_eq H (by grind) hF, integral_eq H (by grind) fun x a b => ((((hF (0 + q * x) (by grind) (by grind)).aff 0 q q0).smul (c * q⁻¹)).congr (fun _ => rfl) (by
      rw [show 0 + q * x = q * x by grind]; grind) : HasD _ (c * f (q * x)) x), show 0 + q * 1 = q by grind, show 0 + q * -1 = -q by grind]; grind
  · have k : ¬Prm (-1) 1 fun x => c * f (q * x) := fun ⟨F, hF⟩ => h ⟨fun x => (q * c⁻¹) * F (0 + q⁻¹ * x), fun x a b => by
      have := OrderedRing.mul_le_mul_of_nonneg_left a (lle (inv_pos q0)); have := OrderedRing.mul_le_mul_of_nonneg_left b (lle (inv_pos q0))
      exact (((hF (0 + q⁻¹ * x) (by grind) (by grind)).aff 0 _ (inv_pos q0)).smul (q * c⁻¹)).congr (fun _ => rfl)
        (by dsimp only; rw [show q * (0 + q⁻¹ * x) = x by grind]; grind)⟩
    unfold Prm at h k; unfold integral; rw [dif_neg h, dif_neg k]; grind
/-- the integral of ∂F/∂x + ∂G/∂y over the square is the integral of F and G over the edges -/
theorem green {F F1 G G1 : α → α → α} (hF : ∀ s, Near s fun p => F p.1 p.2.2) (hF1 : ∀ s, Near s fun p => F1 p.1 p.2.2) (hG : ∀ s, Near s fun p => G p.2.2 p.1)
    (DF : ∀ x y, HasD (fun t => F t y) (F1 x y) x) (DG : ∀ x y, HasD (fun t => G x t) (G1 x y) y) :
    integral2 (fun x y => F1 x y + G1 x y) = integral (-1) 1 (fun y => F 1 y - F (-1) y) + integral (-1) 1 fun x => G x 1 - G x (-1) := by
  have ab : (-1 : α) ≤ 1 := by grind
  obtain ⟨Φ, hΦ⟩ := ((hG 1).prm H).lin ((hG (-1)).prm H) 1 (-1)
  unfold integral2
  rw [integral_eq H ab (F := fun x => integral (-1) 1 (F x) + Φ x) fun x h k => ?_,
    int_lin H ab (k := fun y => F 1 y - F (-1) y) ((hF 1).prm H) ((hF (-1)).prm H) 1 (-1) fun _ _ _ => by grind,
    integral_eq H ab fun x h k => (hΦ x h k).congr (b := G x 1 - G x (-1)) (fun _ => rfl) (by grind)]
  · grind
  obtain ⟨P, hP⟩ := (hF1 x).prm H
  rw [integral_eq H ab fun y h k => (hP y h k).add (DG x y), show ∀ a b c d : α, a + b - (c + d) = a - c + (1 * b + -1 * d) by intros; grind, ← integral_eq H ab hP]
  refine HasD.add ?_ (hΦ x h k)
  exact (hF x).both (P := fun _ => _) (hF1 x) fun δ K K' d0 a b => On.int_D H (a.le (show K ≤ K + K' by have := b.1; grind)) (b.le (by have := a.1; grind)) d0
    (fun s _ v _ _ _ => DF s v) (u := 0) (Bd.zero.mono (by grind)) (.z (by grind))
end
/-! ## The case of C: the square |x|, |y| ≤ R is the square [-1,1]² in homogeneous coordinates with t = 1/R -/
/-- C and its derivatives in homogeneous coordinates: z = (x + iy)/t -/
def chA {A} [Ar A] (r t x y : A) : J A := (psiND r (⟨⟨x, Ar.cst 1 0, zr, zr, zr, zr⟩, ⟨y, zr, Ar.cst 1 0, zr, zr, zr⟩⟩, ⟨J.cst t, J.cst zr⟩)).2
abbrev Ch (r t x y : α) : J α := @chA α arA r t x y
/-- C_x/C and its derivative in x -/
abbrev Fx (r t x y : α) : α := (Ch r t x y).x * (Ch r t x y).v⁻¹
abbrev Fxx (r t x y : α) : α := (Ch r t x y).xx * (Ch r t x y).v⁻¹ + (Ch r t x y).x * -((Ch r t x y).x * ((Ch r t x y).v⁻¹ * (Ch r t x y).v⁻¹))
/-- writes them out as polynomials -/
macro "poly" : tactic => `(tactic| (simp only [Ch, chA, Cn, nd, ch, bx, by']; jets))
/-- t = 1 is the plane -/
theorem Ch_one (r x y : α) : Cn r x y = Ch r 1 x y := by poly
/-- C is homogeneous of degree 8 -/
theorem Ch_hom (r q t x y : α) : (Ch r (q*t) (q*x) (q*y)).v = q^8 * (Ch r t x y).v ∧ (Ch r (q*t) (q*x) (q*y)).x = q^7 * (Ch r t x y).x ∧
    (Ch r (q*t) (q*x) (q*y)).y = q^7 * (Ch r t x y).y ∧ (Ch r (q*t) (q*x) (q*y)).xx + (Ch r (q*t) (q*x) (q*y)).yy = q^6 * ((Ch r t x y).xx + (Ch r t x y).yy) := by
  poly; and_intros <;> grind (ringSteps := 10000000)
/-- turning the plane by a right angle changes the sign of √3 -/
theorem Ch_turn (r t x y : α) : (Ch r t x y).v = (Ch (-r) t (-y) x).v ∧ (Ch r t x y).y = -(Ch (-r) t (-y) x).x := by poly; constructor <;> grind (ringSteps := 10000000)
/-- the terms of degree 8 -/
theorem Ch_zero (r x y : α) : (Ch r 0 x y).v = 9/256 * (x^2+y^2)^4 ∧ (Ch r 0 x y).x = 9/32 * x * (x^2+y^2)^3 := by poly; constructor <;> grind
/-- C and its derivatives are bounded with the Lipschitz condition, as polynomials -/
theorem Ch_near (r : α) {s : α} {T X Y : X3 α → α} (hT : Near s T) (hX : Near s X) (hY : Near s Y) : Near s (fun p => (Ch r (T p) (X p) (Y p)).v) ∧
    Near s (fun p => (Ch r (T p) (X p) (Y p)).x) ∧ Near s fun p => (Ch r (T p) (X p) (Y p)).xx := by
  let c := letI := arN s; chA (⟨_, .cst r⟩ : Fn s) ⟨T, hT⟩ ⟨X, hX⟩ ⟨Y, hY⟩
  exact ⟨cast (congrArg _ (by krfl)) c.v.2, cast (congrArg _ (by krfl)) c.x.2, cast (congrArg _ (by krfl)) c.xx.2⟩
/-- C > 0 where t > 0 -/
theorem Ch_pos {r t x y : α} (h : r ^ 2 = 3) (ht : 0 < t) : 0 < (Ch r t x y).v := by
  have i := inv1 ht; have := Cpos r (t⁻¹ * x) (t⁻¹ * y) h
  rw [Ch_one, show (1:α) = t⁻¹ * t by grind, (Ch_hom ..).1] at this
  exact Classical.byContradiction fun k => by have := mul_nn (lle (pow_ps (inv_pos ht) 8)) (show 0 ≤ -(Ch r t x y).v by grind); grind
/-- one half of the flux: the integral of C_x/C over the edges x = ±1 is continuous at t = 0, where C_x/C = 8x/(x²+y²) -/
theorem flux (H : Complete α) (r : α) {ε : α} (he : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ t, 0 < t → t ≤ δ → Bd (integral (-1) 1 (fun y => Fx r t 1 y - Fx r t (-1) y) - 8 * pi) ε := by
  have z : ∀ x y : α, x ^ 2 = 1 → 0 < x ^ 2 + y ^ 2 := fun x y e => by have := OrderedRing.sq_nonneg (a := y); have := OrderedRing.zero_lt_one (R := α); grind
  have N : ∀ x : α, x ^ 2 = 1 → Near 0 fun p => Fx r p.1 x p.2.2 := fun x e => by
    obtain ⟨a, b, _⟩ := Ch_near (s := 0) r .s (.cst x) .v
    exact b.mul (a.inv H fun u v _ _ => by dsimp only; rw [(Ch_zero ..).1]; have := pow_ps (z x v e) 4; grind)
  have n := (N 1 (by grind)).sub (N (-1) (by grind))
  have E : integral (-1) 1 (fun y => Fx r 0 1 y - Fx r 0 (-1) y) = 8 * pi := by
    rw [pi, int_lin H (by grind) (pi_prm H) (pi_prm H) 8 0 fun y _ _ => ?_]
    · grind
    have s0 := z 1 y (by grind); have i := inv1 s0; have j := inv1 (OrderedRing.mul_pos (show 0 < (9/256 : α) by grind) (pow_ps s0 4))
    rw [Fx, Fx, (Ch_zero ..).1, (Ch_zero ..).2, (Ch_zero ..).1, (Ch_zero ..).2, show (-1 : α) ^ 2 = 1 ^ 2 by grind,
      Field.div_eq_mul_inv, show 1 + y ^ 2 = 1 ^ 2 + y ^ 2 by grind]
    generalize 1 ^ 2 + y ^ 2 = s at *; generalize (9/256 * s ^ 4)⁻¹ = I at *; generalize s⁻¹ = J at *; grind
  obtain ⟨δ, K, d0, h⟩ := n
  have h := h.int H; obtain ⟨d, a, b⟩ := small h.1 he; obtain ⟨d, a', b1, b2⟩ := min2 a d0
  refine ⟨d, a', fun t t0 t1 => ?_⟩
  have o : Bd (0 : α) 1 := Bd.zero.mono (by grind)
  have := (h.2 (0, 0, 0) (t, 0, 0) t ⟨.z (lle d0), o, o, ⟨by grind, by grind⟩, o, o, ⟨by grind, by grind⟩, .z (lle t0), .z (lle t0)⟩).2.2
  dsimp only at this; rw [E] at this
  exact this.mono (by have := OrderedRing.mul_le_mul_of_nonneg_left (show t ≤ d by grind) h.1; have := OrderedRing.mul_le_mul_of_nonneg_left b1 h.1; grind)
/-- the integral of Δ log C over the plane is 16π -/
theorem C_flux (H : Complete α) (r : α) (h : r ^ 2 = 3) : PlaneInt (fun x y =>
    ((Cn r x y).v * ((Cn r x y).xx + (Cn r x y).yy) - (Cn r x y).x ^ 2 - (Cn r x y).y ^ 2) / (Cn r x y).v ^ 2) (16 * pi) := fun ε he => by
  obtain ⟨A, A0, hA⟩ := flux H r (half_pos' he); obtain ⟨B, B0, hB⟩ := flux H (-r) (half_pos' he)
  obtain ⟨t0, p0, p1, p2⟩ := min2 A0 B0
  refine ⟨t0⁻¹, fun R hR => ?_⟩
  have R0 : 0 < R := by have := inv_pos p0; grind
  have i := inv1 R0; have t0 := inv_pos R0
  have tl := (inv_le (inv_pos p0) hR).2; rw [Field.inv_inv] at tl
  have hA := hA _ t0 (by grind); have hB := hB _ t0 (by grind)
  have hr : (-r) ^ 2 = 3 := by grind
  have c := fun {r x y : α} (h : r ^ 2 = 3) => (show (Ch r R⁻¹ x y).v ≠ 0 by have := Ch_pos (x := x) (y := y) h t0; grind)
  have j : ∀ x y, JD (Ch r R⁻¹) x y := fun x y =>
    (psiD r (ab := fun x y => letI := arA (α := α); (⟨bx x, by' y⟩, ⟨J.cst R⁻¹, J.cst zr⟩)) ⟨bxD x y, byD x y⟩ ⟨JD.cst _, JD.cst _⟩).2
  have N : ∀ {r s : α} {X Y : X3 α → α}, r ^ 2 = 3 → Near s X → Near s Y →
      Near s (fun p => Fx r R⁻¹ (X p) (Y p)) ∧ Near s fun p => Fxx r R⁻¹ (X p) (Y p) := fun {r s X Y} h a b => by
    obtain ⟨a, b, d⟩ := Ch_near r (.cst R⁻¹) a b
    have i := a.inv H fun u v _ _ => Ch_pos h t0
    constructor <;> near
  have G := green H (F := Fx r R⁻¹) (G := fun x y => -Fx (-r) R⁻¹ (-y) x) (fun s => (N h .s .v).1) (fun s => (N h .s .v).2) (fun s => (N hr (.neg .s) .v).1.neg)
    (fun x y => (j x y).dxx.mul ((j x y).dx.inv (c h)))
    fun x y => ((j x y).dyy.mul ((j x y).dy.inv (c h))).congr (fun y => by rw [(Ch_turn r _ x y).1, (Ch_turn r _ x y).2]; grind) rfl
  rw [show (fun x => -Fx (-r) R⁻¹ (-1) x - -Fx (-r) R⁻¹ (- -1) x) = fun x => Fx (-r) R⁻¹ 1 x - Fx (-r) R⁻¹ (-1) x by funext x; rw [show - -(1:α) = 1 by grind]; grind] at G
  have S : ∀ f : α → α → α, integral (-R) R (fun x => integral (-R) R (f x)) = integral2 fun x y => R * R * f (R * x) (R * y) := fun f => by
    rw [int_scale H R0 R0 (d := 1) (by grind)]; unfold integral2; rw [Semiring.one_mul]; congr; funext x
    rw [int_scale H R0 (OrderedRing.mul_pos R0 R0) (d := R⁻¹) (by grind)]; grind
  rw [S, show (fun x y => R * R * _) = _ from ?_, G]
  · constructor <;> grind [Bd]
  funext x y
  obtain ⟨h1, h2, h3, h4⟩ := Ch_hom r R R⁻¹ x y
  rw [i, ← Ch_one] at h1 h2 h3 h4; rw [h1, h2, h3, h4]
  have v := Field.mul_inv_cancel (c (x := x) (y := y) h)
  have e : ((R ^ 8 * (Ch r R⁻¹ x y).v) ^ 2)⁻¹ = (R⁻¹ ^ 8 * (Ch r R⁻¹ x y).v⁻¹) ^ 2 := by
    refine inv_eq ?_; generalize (Ch r R⁻¹ x y).v⁻¹ = I at *; generalize R⁻¹ = t at *
    rw [show (R ^ 8 * (Ch r t x y).v) ^ 2 * (t ^ 8 * I) ^ 2 = (R * t) ^ 16 * ((Ch r t x y).v * I) ^ 2 by clear v i; grind, i, v]; grind
  rw [Field.div_eq_mul_inv, e]; clear e G hA hB j N c S h1 h2 h3 h4
  dsimp only [Fx, Fxx]
  generalize (Ch r R⁻¹ x y).v⁻¹ = I at *
  grind
/-- The halfway surface costs 16π. W is the energy; `plane`: rectangle 0 with all (x, y) allowed is the z-plane, the sphere without the point z = ∞.
    If the halfway surface is an immersion there, its energy is the integral of H² dA over that plane. -/
theorem halfway_16pi (H : Complete α) (r3 : α) (hr3 : r3 ^ 2 = 3) (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1) (W : α)
    (plane : (∀ x y, C r3 ⟨x, y⟩ ⟨1, 0⟩ ≠ 0 ∧ 0 < g (Cert.parts r3 0 0 0) x y) →
      ∀ I, PlaneInt (fun x y => Spec.h (Cert.parts r3 0 0 0) x y rt) I → W = I) : W = 16 * pi := by
  have D := fun x y => density r3 x y hr3 rt hrt
  refine plane (fun x y => ⟨by rw [C_eq]; have := Cpos r3 x y hr3; grind, (D x y).1⟩) _ ?_
  simp only [D]; exact C_flux H r3 hr3
end Half
