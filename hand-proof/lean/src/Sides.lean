/- Section 7 of the proof by hand: on which side of the last neck the two spheres lie. -/
import Limits
open Lean Lean.Grind Std Spec Cert
universe w
namespace Hand
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
open Co
/-! ## The three catenoids, in the same position in space as the limits in Limits.lean -/
noncomputable def catK (x : Co α) : Vec α
  | 0 => (lg (nsq (x - -1)) - lg (nsq (x - 1))) / 4 | 1 => (-(i * (x * (x ^ 2 - 1)⁻¹))).re | 2 => ((x ^ 2 - 1)⁻¹).re
noncomputable def catK' (z : Co α) : Vec α
  | 0 => (lg (nsq (z - -1)) - lg (nsq (z - 1))) / 4 | 1 => (-(i * (z * (z ^ 2 - 1)⁻¹))).re | 2 => -((z ^ 2 - 1)⁻¹).re
noncomputable def catL (s : Co α) : Vec α | 0 => (s + s⁻¹).re | 1 => (i * (s - s⁻¹)).re | 2 => lg (nsq s)
theorem lg_cd (H : Complete α) {a z : Co α} (n : 0 < nsq (z - a)) {Z : α → Co α} {v : Co α} {s : α} (e : Z s = z) (V : Vel Z v s) :
    HasD (fun t => lg (nsq (Z t - a))) (2 * ((z - a)⁻¹ * v)).re s := by
  subst e
  have x := V.1.sub (.cst a.re s); have y := V.2.sub (.cst a.im s)
  refine ((lg_D H n).comp (φ := fun t => nsq (Z t - a)) ((x.mul x).add (y.mul y))).congr (fun _ => rfl) ?_
  simp; generalize (nsq (Z s - a))⁻¹ = I; grind
theorem two_ne {x : Co α} (h : x ^ 2 - 1 ≠ 0) : 0 < nsq (x - 1) ∧ 0 < nsq (x - -1) ∧ (x ^ 2 - 1)⁻¹ = (x - 1)⁻¹ * (x - -1)⁻¹ := by
  refine ⟨nsq_pos fun e => h ?_, nsq_pos fun e => h ?_, ?_⟩
  · rw [show x ^ 2 - 1 = (x - 1) * (x - -1) by grind, e]; grind
  · rw [show x ^ 2 - 1 = (x - 1) * (x - -1) by grind, e]; grind
  · rw [← Field.inv_mul]; congr 1; grind
theorem K_12 (H : Complete α) {x : Co α} (h : x ^ 2 - 1 ≠ 0) {Z : α → Co α} {v : Co α} {s : α} (e : Z s = x) (V : Vel Z v s) :
    HasD (fun t => (lg (nsq (Z t - -1)) - lg (nsq (Z t - 1))) / 4) (-(x ^ 2 - 1)⁻¹ * v).re s ∧
    HasD (fun t => (-(i * (Z t * (Z t ^ 2 - 1)⁻¹))).re) (i * ((x ^ 2 + 1) * ((x ^ 2 - 1)⁻¹ * (x ^ 2 - 1)⁻¹)) * v).re s ∧
    HasD (fun t => ((Z t ^ 2 - 1)⁻¹).re) (-(2 * x * ((x ^ 2 - 1)⁻¹ * (x ^ 2 - 1)⁻¹)) * v).re s := by
  obtain ⟨n1, n2, e1⟩ := two_ne h
  have j1 := Field.mul_inv_cancel (ne_of n1); have j2 := Field.mul_inv_cancel (ne_of n2); have j := Field.mul_inv_cancel h
  have D := (((((CD.id x).mul (CD.id x)).sub (.cst 1 x)).inv (by grind)).congr (g := fun z => (z ^ 2 - 1)⁻¹) (fun z => by congr 1; grind) rfl)
  refine ⟨?_, ?_, ?_⟩
  · refine (((lg_cd H n2 e V).sub (lg_cd H n1 e V)).smul (1/4)).congr (fun _ => by grind) ?_
    rw [← sub_re, e1, show (-((x - 1)⁻¹ * (x - -1)⁻¹) * v) = real (1/4) * (2 * ((x - -1)⁻¹ * v) - 2 * ((x - 1)⁻¹ * v)) by
      rw [real_div, real_1, show (real 4 : Co α) = 4 by apply ext <;> simp]; grind]
    rw [mul_re]; simp; grind
  · refine (((((CD.id x).mul D).smul (-i)) Z v s e V).1).congr (fun _ => by congr 1; grind) ?_
    congr 1; rw [show x * x - 1 = x ^ 2 - 1 by grind]; generalize (x ^ 2 - 1)⁻¹ = J at *; clear j1 j2 e1; grind
  · refine (D Z v s e V).1.congr (fun _ => rfl) ?_
    congr 1; rw [show x * x - 1 = x ^ 2 - 1 by grind]; generalize (x ^ 2 - 1)⁻¹ = J at *; clear j1 j2 e1; grind
/-- they have the limit data of Limits.lean -/
theorem K_data (H : Complete α) {x : Co α} (h : x ^ 2 - 1 ≠ 0) : Wei catK (fun x => 1 / (x ^ 2 - 1)) (fun x => -x / (x ^ 2 - 1)) x := fun Z v s e V c => by
  obtain ⟨A, B, C⟩ := K_12 H h e V; have j := Field.mul_inv_cancel h
  match c with
  | 0 => exact A.congr (fun _ => rfl) (by simp only [Phi, Field.div_eq_mul_inv]; generalize (x ^ 2 - 1)⁻¹ = J at *; congr 1; grind)
  | 1 => exact B.congr (fun _ => rfl) (by simp only [Phi, Field.div_eq_mul_inv]; generalize (x ^ 2 - 1)⁻¹ = J at *; congr 1; grind)
  | 2 => exact C.congr (fun _ => rfl) (by simp only [Phi, Field.div_eq_mul_inv]; generalize (x ^ 2 - 1)⁻¹ = J at *; congr 1; grind)
theorem K'_data (H : Complete α) {x : Co α} (h : x ^ 2 - 1 ≠ 0) : Wei catK' (fun x => 1 / (x ^ 2 - 1)) (fun x => x / (x ^ 2 - 1)) x := fun Z v s e V c => by
  obtain ⟨A, B, C⟩ := K_12 H h e V; have j := Field.mul_inv_cancel h
  match c with
  | 0 => exact A.congr (fun _ => rfl) (by simp only [Phi, Field.div_eq_mul_inv]; generalize (x ^ 2 - 1)⁻¹ = J at *; congr 1; grind)
  | 1 => exact B.congr (fun _ => rfl) (by simp only [Phi, Field.div_eq_mul_inv]; generalize (x ^ 2 - 1)⁻¹ = J at *; congr 1; grind)
  | 2 => exact C.neg.congr (fun _ => rfl) (by rw [← neg_re]; simp only [Phi, Field.div_eq_mul_inv]; generalize (x ^ 2 - 1)⁻¹ = J at *; congr 1; grind)
theorem L_data (H : Complete α) {x : Co α} (h : x ≠ 0) : Wei catL (fun _ => -1) (fun x => -1 / x) x := fun Z v s e V c => by
  have j := Field.mul_inv_cancel h
  have I := (CD.id x).inv h
  match c with
  | 0 => exact (((CD.id x).add I) Z v s e V).1.congr (fun _ => rfl) (by simp only [Phi, Field.div_eq_mul_inv]; generalize x⁻¹ = J at *; congr 1; grind)
  | 1 => exact ((((CD.id x).sub I).smul i) Z v s e V).1.congr (fun _ => rfl) (by simp only [Phi, Field.div_eq_mul_inv]; generalize x⁻¹ = J at *; congr 1; grind)
  | 2 =>
    have n : 0 < nsq (x - 0) := by rw [show x - 0 = x by grind]; exact nsq_pos h
    exact (lg_cd H n e V).congr (fun t => by rw [show Z t - 0 = Z t by grind]; rfl) (by
      rw [show x - 0 = x by grind]; simp only [Phi, Field.div_eq_mul_inv]; generalize x⁻¹ = J at *; congr 1; grind)
/-! ## Closing a catenoid by touching spheres
The catenoid of waist radius 1 in the coordinate m = e^(t + iθ), n = |m|²: the position across the axis is (1 + 1/n)/2 · m and the one along the axis is log n/2. -/
/-- the touching cap for n ≥ T: across the axis `capH T n` · m, along the axis log T/2 + `capA T n`. T = e^(2t₀) > 0 is the parameter; the cap lies on a sphere
    of radius (T + 1)²/(4T) (`cap_sphere`) -/
def capH (T n : α) : α := (T + 1) ^ 2 / (2 * (n + T ^ 2))
def capA (T n : α) : α := (T + 1) * (n - T) / (2 * (n + T ^ 2))
open Classical in
/-- both ends closed, T ≥ 1. The second case is the first one for 1/n in place of n -/
noncomputable def hor (T : α) (m : Co α) : Co α :=
  if T < nsq m then real (capH T (nsq m)) * m else if nsq m * T < 1 then real ((T + 1) ^ 2 / (2 * (1 + T ^ 2 * nsq m))) * m else real ((1 + (nsq m)⁻¹) / 2) * m
open Classical in
noncomputable def axi (T : α) (m : Co α) : α :=
  if T < nsq m then lg T / 2 + capA T (nsq m) else if nsq m * T < 1 then -(lg T / 2 + (T + 1) * (1 - T * nsq m) / (2 * (1 + T ^ 2 * nsq m))) else lg (nsq m) / 2
/-- the cap lies on a sphere around a point of the axis, and it touches the catenoid: for n = T the positions and the derivatives with respect to n agree -/
theorem cap_sphere {T n : α} (hT : 0 < T) (hn : 0 ≤ n) : let s := (T + 1) ^ 2 / (4 * T); capH T n ^ 2 * n + (capA T n - (T ^ 2 - 1) / (4 * T)) ^ 2 = s ^ 2 := by
  have a := inv1 (show 0 < n + T ^ 2 by have := pow_ps hT 2; grind); have b := inv1 hT
  simp only [capH, capA, Field.div_eq_mul_inv, Field.inv_mul]; generalize (n + T ^ 2)⁻¹ = A at *; generalize T⁻¹ = B at *; grind
theorem cap_touch {T : α} (hT : 0 < T) : capH T T = (1 + T⁻¹) / 2 ∧ capA T T = 0 ∧ HasD (capH T) (-(T⁻¹ * T⁻¹) / 2) T ∧ HasD (capA T) (T⁻¹ / 2) T := by
  have p := OrderedRing.mul_pos hT (show 0 < T + 1 by grind)
  have a := inv1 (show 0 < T + T ^ 2 by grind); have b := inv1 hT
  have D := (((HasD.id T).add (.cst (T ^ 2) T)).inv (show T + T ^ 2 ≠ 0 by grind))
  have e : (T + T ^ 2)⁻¹ = T⁻¹ * (T + 1)⁻¹ := by rw [← Field.inv_mul]; congr 1; grind
  have c := inv1 (show 0 < T + 1 by grind)
  refine ⟨?_, ?_, (D.smul ((T + 1) ^ 2 / 2)).congr (fun n => ?_) ?_, ((((HasD.id T).sub (.cst T T)).mul D).smul ((T + 1) / 2)).congr (fun n => ?_) ?_⟩ <;>
    simp only [capH, capA, Field.div_eq_mul_inv, Field.inv_mul] <;> (first | rw [e] | skip) <;> generalize T⁻¹ = B at * <;> generalize (T + 1)⁻¹ = C at * <;> clear D e a p <;> grind
/-- the closed surfaces made from K and K'; x = (m + 1)/(m - 1), the neck to L is at m = 1 on K and at m = -1 on K' -/
noncomputable def capK (T : α) (m : Co α) : Vec α | 0 => axi T m / 2 | 1 => (hor T m).im / 2 | 2 => (hor T m).re / 2 - 1/2
noncomputable def capK' (T : α) (m : Co α) : Vec α | 0 => axi T m / 2 | 1 => (hor T m).im / 2 | 2 => 1/2 - (hor T m).re / 2
/-- between the caps these are the catenoids K and K' -/
theorem capK_eq (H : Complete α) {T : α} {m : Co α} (h1 : nsq m ≤ T) (h2 : 1 ≤ nsq m * T) (h : m ≠ 1) :
    capK T m = catK ((m + 1) / (m - 1)) ∧ capK' T m = catK' ((m + 1) / (m - 1)) := by
  have T0 : 0 < nsq m := Classical.byContradiction fun c => by
    have := nsq_nn m; have e : nsq m = 0 := (by grind); rw [e] at h2; grind
  have i := Field.mul_inv_cancel (ne_of T0); have j := Field.mul_inv_cancel (show m - 1 ≠ 0 by intro e; exact h (by grind)); have P := nsq_pos (show m - 1 ≠ 0 by intro e; exact h (by grind))
  obtain ⟨x, hx⟩ : ∃ x, x = (m + 1) / (m - 1) := ⟨_, rfl⟩
  have x1 : x - 1 = 2 * (m - 1)⁻¹ := by grind
  have x2 : x - -1 = m * (x - 1) := by grind
  have N1 : 0 < nsq (x - 1) := by rw [x1]; exact nsq_pos fun e => (Field.of_mul_eq_zero e).elim (by grind) (by grind)
  have L : lg (nsq (x - -1)) = lg (nsq m) + lg (nsq (x - 1)) := by rw [x2, nsq_mul, lg_mul H T0 N1]
  have r4 : (real (1/4) : Co α) = 1/4 := by rw [real_div, real_1, show (real 4 : Co α) = 4 by apply ext <;> simp]
  have V : (x ^ 2 - 1)⁻¹ = real (1/4) * (m + m⁻¹ - 2) := by rw [r4]; exact Par.inv_eq' (by rw [hx]; grind)
  have W : x * (real (1/4) * (m + m⁻¹ - 2)) = real (1/4) * (m - m⁻¹) := by rw [r4, hx]; grind
  have hh : hor T m = real ((1 + (nsq m)⁻¹) / 2) * m := by unfold hor; rw [ite_eq_right (by grind), ite_eq_right (by grind)]
  have ha : axi T m = lg (nsq m) / 2 := by unfold axi; rw [ite_eq_right (by grind), ite_eq_right (by grind)]
  rw [← hx]; constructor <;> funext c <;> match c with | 0 | 1 | 2 => simp only [capK, capK', catK, catK', V, W, L, hh, ha] <;> (first | (simp; grind) | grind)
/-- for T = 1 both are round spheres of radius 1/2, with the centres (0, 0, -1/2) and (0, 0, 1/2) -/
theorem round_1 (m : Co α) : axi 1 m = (nsq m - 1) / (nsq m + 1) ∧ hor 1 m = real (2 / (nsq m + 1)) * m := by
  have n0 := nsq_nn m; have i := inv1 (show 0 < nsq m + 1 by grind); have l := lg_1 (α := α)
  have E : (nsq m + 1 ^ 2)⁻¹ = (nsq m + 1)⁻¹ := by congr 1; grind
  unfold axi hor; split
  · simp only [l, capA, capH, Field.div_eq_mul_inv, Field.inv_mul, E]; exact ⟨by grind, by congr 2; grind⟩
  · split
    · have F : (1 + 1 ^ 2 * nsq m)⁻¹ = (nsq m + 1)⁻¹ := by congr 1; grind
      simp only [l, Field.div_eq_mul_inv, Field.inv_mul, F]; exact ⟨by grind, by congr 2; grind⟩
    · have e : nsq m = 1 := by grind
      rw [e, l]; exact ⟨by grind, by congr 2; grind⟩
/-! ## The side -/
/-- all points of the closed surface P lie in the direction e from the point p -/
def Lies (P : Co α → Vec α) (e p : Vec α) : Prop := ∀ m, 0 ≤ dot (fun c => P m c - p c) e
/-- the height of X in the direction e tends to +∞ at infinity -/
def UpInf (X : Co α → Vec α) (e : Vec α) : Prop := ∀ K, ∃ r, ∀ s, r < nsq s → K ≤ dot (X s) e
def down : Vec α | 0 => 0 | 1 => 0 | 2 => -1
def up : Vec α | 0 => 0 | 1 => 0 | 2 => 1
/-- THE SIDES. Both round spheres hang down from their point of contact with the neck L: S at m = 1 (x = ∞), S' at m = -1 (ζ = 0). The end of L at s = 0, which leads
    to S, goes down; the end at s = ∞, which leads to S', goes up. So S lies on the side to which its end of the neck grows, and S' does not. -/
theorem sides (H : Complete α) : Lies (capK 1) down (capK (1 : α) 1) ∧ Up catL (down (α := α)) 0 ∧ Lies (capK' 1) down (capK' (1 : α) (-1)) ∧ UpInf catL (up (α := α)) := by
  have R : ∀ m : Co α, (hor 1 m).re ≤ 1 ∧ -1 ≤ (hor 1 m).re := fun m => by
    have n0 := nsq_nn m; have p := inv_pos (show 0 < nsq m + 1 by grind); have i := inv1 (show 0 < nsq m + 1 by grind)
    rw [(round_1 m).2]; simp; rw [Field.div_eq_mul_inv]
    have a := mul_nn (show 0 ≤ nsq m + 1 - 2 * m.re by have := sqs (m.re - 1); have := sqs m.im; unfold nsq; grind) (lle p)
    have b := mul_nn (show 0 ≤ nsq m + 1 + 2 * m.re by have := sqs (m.re + 1); have := sqs m.im; unfold nsq; grind) (lle p)
    constructor <;> grind
  have r1 : (hor 1 (1 : Co α)).re = 1 := by rw [(round_1 1).2]; simp [nsq]; grind
  have r2 : (hor 1 (-1 : Co α)).re = -1 := by rw [(round_1 (-1)).2]; simp [nsq]; grind
  refine ⟨fun m => ?_, fun K => ?_, fun m => ?_, fun K => ?_⟩
  · have := R m; simp only [Spec.dot, down, capK, r1]; grind
  · obtain ⟨d, d0, h⟩ := lg_bot H (-K)
    refine ⟨d, d0, fun z a b => ?_⟩
    rw [show z - 0 = z by grind] at a b; have := h _ a (lle b); simp only [Spec.dot, down, catL]; grind
  · have := R m; simp only [Spec.dot, down, capK', r2]; grind
  · obtain ⟨d, d0, h⟩ := lg_bot H (-K)
    refine ⟨d⁻¹, fun z a => ?_⟩
    have p := inv_pos d0; have q : 0 < nsq z := by grind
    have := (inv_le p (lle a)).2; rw [show d⁻¹⁻¹ = d from inv_eq (by have := inv1 d0; grind)] at this
    have := h _ (inv_pos q) this
    have e := lg_mul H q (inv_pos q); rw [inv1 q, lg_1] at e; simp only [Spec.dot, up, catL]; grind
end Hand
