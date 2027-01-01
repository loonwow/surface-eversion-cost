/- Stage 3 of the proof by hand: all four ends grow. The ends ±1 grow towards N and the ends ±η towards -N. -/
import Poles
open Lean Lean.Grind Std Spec Cert
universe w
namespace Hand
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
open Co
namespace Stage3
/-- S = 1 - η², Y = 16η²/(S²(1 - β²)), b = 4(η + βσ)/(S(1 - β²)), e = 4(σ + βη)/(S(1 - β²)) -/
def S (η : α) : α := 1 - η ^ 2
def Y (η β : α) : α := 16 * η ^ 2 / (S η ^ 2 * (1 - β ^ 2))
def b (η β σ : α) : α := 4 * (η + β * σ) / (S η * (1 - β ^ 2))
def e (η β σ : α) : α := 4 * (σ + β * η) / (S η * (1 - β ^ 2))
/-- p = η/(ζ² - η²) + b/(ζ² - 1) -/
def p (η β σ : α) (z : Co α) : Co α := real η / (z ^ 2 - real η ^ 2) + real (b η β σ) / (z ^ 2 - 1)
/-- q = -σζ/(ζ² - η²) + eζ/(ζ² - 1) -/
def q (η β σ : α) (z : Co α) : Co α := -(real σ * z / (z ^ 2 - real η ^ 2)) + real (e η β σ) * z / (z ^ 2 - 1)
/-- what the numbers η, β, σ have to satisfy: the equation is σ - 1/σ = βSY/(η(1 + Y)) -/
structure Ok (η β σ : α) : Prop where
  η0 : 0 < η
  η1 : η < 1
  β0 : 0 ≤ β
  β1 : β < 1
  σ1 : 1 ≤ σ
  eq : σ - 1 / σ = β * S η * Y η β / (η * (1 + Y η β))
/-- there is such a σ -/
theorem exists_σ (H : Complete α) {η β : α} (h0 : 0 < η) (h1 : η < 1) (k0 : 0 ≤ β) (k1 : β < 1) : ∃ σ, Ok η β σ := by
  have a : 0 < S η := by have := OrderedRing.mul_pos (show 0 < 1 - η by grind) (show 0 < 1 + η by grind); unfold S; grind
  have c : 0 < 1 - β ^ 2 := by have := OrderedRing.mul_pos (show 0 < 1 - β by grind) (show 0 < 1 + β by grind); grind
  have y : 0 ≤ Y η β := by
    unfold Y; rw [Field.div_eq_mul_inv]; exact mul_nn (by have := sqs η; grind) (lle (inv_pos (OrderedRing.mul_pos (pow_ps a 2) c)))
  obtain ⟨t, ht⟩ : ∃ t, t = β * S η * Y η β / (η * (1 + Y η β)) := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by
    rw [ht, Field.div_eq_mul_inv]; exact mul_nn (mul_nn (mul_nn k0 (lle a)) y) (lle (inv_pos (OrderedRing.mul_pos h0 (by grind))))
  obtain ⟨r, r0, e⟩ := root H (show 0 < t ^ 2 + 4 by have := sqs t; grind)
  have r1 : 2 - t ≤ r := Classical.byContradiction fun n => by
    have := OrderedRing.mul_pos (show 0 < 2 - t - r by grind) (show 0 < 2 - t + r by grind); grind
  refine ⟨(t + r) / 2, h0, h1, k0, k1, by grind, ?_⟩
  rw [← ht]; have := Field.mul_inv_cancel (show (t + r) / 2 ≠ 0 by grind)
  rw [Field.div_eq_mul_inv 1]; generalize ((t + r) / 2)⁻¹ = J at *; clear ht; grind
/-- the poles 1, -1, η, -η and the coefficients of p and q there -/
def po (η : α) : Fin 4 → Co α | 0 => 1 | 1 => -1 | 2 => real η | 3 => -real η
def up (η β σ : α) : Fin 4 → Co α | 0 => real (b η β σ / 2) | 1 => real (-b η β σ / 2) | 2 => real (1/2) | 3 => real (-1/2)
def uq (η β σ : α) : Fin 4 → Co α | 0 => real (e η β σ / 2) | 1 => real (e η β σ / 2) | 2 => real (-σ / 2) | 3 => real (-σ / 2)
/-- the number k at the poles: β/2 at ±1, and -(2/σ)(1/(4η) + b/S) at ±η -/
def k (η β σ : α) : Fin 4 → α | 0 => β / 2 | 1 => β / 2 | 2 => -(2 / σ * (1 / (4 * η) + b η β σ / S η)) | 3 => -(2 / σ * (1 / (4 * η) + b η β σ / S η))
variable {η β σ : α}
theorem pos (h : Ok η β σ) : 0 < S η ∧ 0 < 1 - β ^ 2 ∧ 0 < σ ∧ 0 < b η β σ ∧ 0 < e η β σ ∧ 0 ≤ Y η β := by
  have := h.η0; have := h.η1; have := h.β0; have := h.β1; have := h.σ1
  have a : 0 < S η := by have := OrderedRing.mul_pos (show 0 < 1 - η by grind) (show 0 < 1 + η by grind); unfold S; grind
  have c : 0 < 1 - β ^ 2 := by have := OrderedRing.mul_pos (show 0 < 1 - β by grind) (show 0 < 1 + β by grind); grind
  have d := inv_pos (OrderedRing.mul_pos a c); have f := inv_pos (OrderedRing.mul_pos (pow_ps a 2) c)
  have g := mul_nn h.β0 (show 0 ≤ σ by grind); have g' := mul_nn h.β0 (lle h.η0)
  refine ⟨a, c, by grind, ?_, ?_, ?_⟩
  · unfold b; rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_pos (by grind) d
  · unfold e; rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_pos (by grind) d
  · unfold Y; rw [Field.div_eq_mul_inv]; exact mul_nn (by have := sqs η; grind) (lle f)
theorem apart (h : Ok η β σ) : ∀ i j, i ≠ j → po η i - po η j ≠ 0 := by
  have := h.η0; have := h.η1
  have a := real_ne (α := α) (a := 2) (by grind); have b := real_ne (a := 1 - η) (by grind); have c := real_ne (a := 1 + η) (by grind); have d := real_ne (a := 2 * η) (by grind)
  rw [real_2] at a; rw [real_sub, real_1] at b; rw [real_add, real_1] at c; rw [real_mul, real_2] at d
  intro i j n
  match i, j with
  | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => simp only [po]; intro e; grind
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact (n rfl).elim
theorem po_real (η : α) : po η 0 = real 1 ∧ po η 1 = real (-1) ∧ po η 2 = real η ∧ po η 3 = real (-η) := by
  simp only [po, real_neg, real_1, and_self]
/-- 1/(z² - c²) and z/(z² - c²) in partial fractions -/
theorem frac {z c : Co α} (a : z - c ≠ 0) (b : z - -c ≠ 0) (n : c ≠ 0) : z / (z ^ 2 - c ^ 2) = 1/2 * ((z - c)⁻¹ + (z - -c)⁻¹) ∧ c / (z ^ 2 - c ^ 2) = 1/2 * ((z - c)⁻¹ - (z - -c)⁻¹) := by
  have i := Field.mul_inv_cancel a; have j := Field.mul_inv_cancel b
  have k := Field.mul_inv_cancel (show z ^ 2 - c ^ 2 ≠ 0 by intro e; have : (z - c) * (z - -c) = 0 := (by grind); have := Field.of_mul_eq_zero this; grind)
  have : (z ^ 2 - c ^ 2)⁻¹ = (z - c)⁻¹ * (z - -c)⁻¹ := by generalize (z ^ 2 - c ^ 2)⁻¹ = x at *; generalize (z - c)⁻¹ = y at *; generalize (z - -c)⁻¹ = w at *; grind
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, this]; clear this k; generalize (z - c)⁻¹ = y at *; generalize (z - -c)⁻¹ = w at *; constructor <;> grind
/-- away from the poles these are the p and q of the text -/
theorem pq_eq (h : Ok η β σ) {z : Co α} (hz : ∀ j, 0 < nsq (z - po η j)) : p η β σ z = pf (po η) (up η β σ) z ∧ q η β σ z = pf (po η) (uq η β σ) z := by
  obtain ⟨f1, f2⟩ := frac (ne_of (hz 0)) (ne_of (hz 1)) (fun e => zero_ne e.symm)
  obtain ⟨f3, f4⟩ := frac (ne_of (hz 2)) (ne_of (hz 3)) (real_ne (show η ≠ 0 by have := h.η0; grind))
  simp only [po] at f1 f2 f3 f4; rw [show (1 : Co α) ^ 2 = 1 by grind] at f1 f2
  simp only [p, q, pf, po, up, uq, Field.div_eq_mul_inv, real_mul, real_inv, real_neg, real_2, real_1] at *; clear hz
  generalize (z - 1)⁻¹ = s0 at *; generalize (z - -1)⁻¹ = s1 at *; generalize (z - real η)⁻¹ = s2 at *; generalize (z - -real η)⁻¹ = s3 at *
  generalize (z ^ 2 - 1)⁻¹ = t at *; generalize (z ^ 2 - real η ^ 2)⁻¹ = t' at *; constructor <;> grind
/-- σ - 1/σ = βSY/(η(1 + Y)) without fractions -/
theorem eq' (h : Ok η β σ) : (σ ^ 2 - 1) * (S η ^ 2 * (1 - β ^ 2) + 16 * η ^ 2) = 16 * σ * β * S η * η := by
  obtain ⟨a, c, d, _, _, y⟩ := pos h
  have n := OrderedRing.mul_pos (pow_ps a 2) c
  have i := inv1 n; have j := inv1 d; have k := inv1 h.η0
  have l := inv1 (OrderedRing.mul_pos h.η0 (show 0 < 1 + Y η β by grind))
  have E := h.eq
  have Y0 : Y η β * (S η ^ 2 * (1 - β ^ 2)) = 16 * η ^ 2 := by unfold Y; grind
  simp only [Field.div_eq_mul_inv] at E; generalize (η * (1 + Y η β))⁻¹ = J at *; generalize Y η β = Y at *; generalize S η = S at *; generalize 1 - β ^ 2 = B at *
  have E : (σ ^ 2 - 1) * (1 + Y) * η = σ * β * S * Y := by grind
  have : η * ((σ ^ 2 - 1) * (S ^ 2 * B + 16 * η ^ 2) - 16 * σ * β * S * η) = 0 := by grind
  have := h.η0; grind
/-- the same four identities in real numbers; x, y, w, t stand for 1/(1 - η), 1/(1 + η), 1/(2η), 1/σ -/
theorem ends_re (h : Ok η β σ) {x y w t : α} (hx : (1 - η) * x = 1) (hy : (1 + η) * y = 1) (hw : 2 * η * w = 1) (ht : σ * t = 1) :
    b η β σ / 2 * (1/2) = (x - y) / 2 + β / 2 * (e η β σ / 2) ∧ e η β σ / 2 * (1/2) = σ / 2 * (x + y) + β / 2 * (b η β σ / 2) ∧
    k η β σ 2 = k η β σ 3 ∧ b η β σ / 2 * (x + y) + w / 2 = -k η β σ 2 * (σ / 2) ∧ e η β σ / 2 * (x - y) + σ / 2 * w = -k η β σ 2 / 2 := by
  obtain ⟨a, c, d, _, _, _⟩ := pos h
  have E := eq' h; have i := inv1 a; have j := inv1 c; have n := inv1 (OrderedRing.mul_pos a c)
  have m : (4 * η)⁻¹ = w / 2 := inv_eq (by grind)
  have s : S η = (1 - η) * (1 + η) := by unfold S; grind
  have n : (S η * (1 - β ^ 2))⁻¹ = (S η)⁻¹ * (1 - β ^ 2)⁻¹ := inv_eq (by grind)
  have u : (S η)⁻¹ = x * y := inv_eq (by rw [s]; grind)
  have v := inv_eq ht
  simp only [k, b, e, Field.div_eq_mul_inv, n, u, v, m]; rw [u] at i; generalize (1 - β ^ 2)⁻¹ = B at *
  have p : x + y = 2 * (x * y) := by grind
  have q : x - y = 2 * η * (x * y) := by grind
  have r : w = 2 * η * (w * w) * 1 := by grind
  have S1 : S η = 1 - η ^ 2 := rfl
  rw [p, q]; generalize x * y = X at *; rw [← s] at *; generalize S η = S at *; clear n u v m s p q r hx hy a c d h
  refine ⟨?_, ?_, trivial, ?_, ?_⟩
  · clear S1 E hw ht; grind
  · clear S1 E hw ht; grind
  · clear S1 E hw i j; grind
  · have A : (σ ^ 2 - 1) * (1 + 16 * η ^ 2 * (X * X * B)) = 16 * σ * β * S * η * (X * X * B) := by clear S1 hw ht; grind
    have C : (σ ^ 2 - 1) * w + (σ ^ 2 - 1) * (8 * η * (X * X * B)) = 8 * σ * β * S * (X * X * B) := by clear S1 i j E ht; grind
    have G : w / 2 + 4 * (η + β * σ) * (X * X * B) = σ * (4 * (σ + β * η) * η * (X * X * B) + σ * w / 2) := by clear E A i j hw ht; grind
    have G : t * (w / 2 + 4 * (η + β * σ) * (X * X * B)) = 4 * (σ + β * η) * η * (X * X * B) + σ * w / 2 := by rw [G]; clear E A C i j hw S1 G; grind
    clear E A C i j hw ht S1; grind
/-- the crucial signs: at every pole v = k(-conj u₂, conj u₁) -/
theorem ends (h : Ok η β σ) (j : Fin 4) : reg (po η) (up η β σ) j = real (-k η β σ j) * conj (uq η β σ j) ∧
    reg (po η) (uq η β σ) j = real (k η β σ j) * conj (up η β σ j) := by
  obtain ⟨_, _, d, _, _, _⟩ := pos h
  have m1 := inv1 (show 0 < 1 - η by have := h.η1; grind); have m2 := inv1 (show 0 < 1 + η by have := h.η0; grind)
  have m3 := inv1 (show 0 < 2 * η by have := h.η0; grind)
  have := ends_re h m1 m2 m3 (inv1 d); obtain ⟨r1, r2, r3, r4, r5⟩ := this
  obtain ⟨p0, p1, p2, p3⟩ := po_real η
  have D : ∀ x y z w : α, x = y ∧ z = w → (real x : Co α) = real y ∧ (real z : Co α) = real w := fun x y z w h => ⟨congrArg _ h.1, congrArg _ h.2⟩
  have q : ∀ x y : α, x * y = 1 → x⁻¹ = y := fun _ _ => inv_eq
  have q1 := q (1 - -1) (1/2) (by grind); have q2 := q (-1 - 1) (-1/2) (by grind); have q3 := q (1 - -η) _ (by grind : _ * (1 + η)⁻¹ = 1)
  have q4 := q (η - 1) _ (by grind : _ * -(1 - η)⁻¹ = 1); have q5 := q (η - -1) _ (by grind : _ * (1 + η)⁻¹ = 1); have q6 := q (η - -η) _ (by grind : _ * (2 * η)⁻¹ = 1)
  have q7 := q (-η - 1) _ (by grind : _ * -(1 + η)⁻¹ = 1); have q8 := q (-η - -1) _ (by grind : _ * (1 - η)⁻¹ = 1); have q9 := q (-η - η) _ (by grind : _ * -(2 * η)⁻¹ = 1)
  have q10 := q (-1 - η) _ (by grind : _ * -(1 + η)⁻¹ = 1); have q11 := q (-1 - -η) _ (by grind : _ * -(1 - η)⁻¹ = 1)
  match j with
  | 0 | 1 | 2 | 3 =>
    simp only [reg, up, uq, p0, p1, p2, p3, conj_real, ← real_sub, ← real_inv, ← real_mul, ← real_add, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11]
    clear q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 p0 p1 p2 p3 q m1 m2 m3
    exact D _ _ _ _ (by constructor <;> simp only [k] at * <;> grind)
theorem k_sign (h : Ok η β σ) : k η β σ 0 = β / 2 ∧ k η β σ 1 = β / 2 ∧ k η β σ 2 < 0 ∧ k η β σ 3 < 0 := by
  obtain ⟨a, _, d, e, _, _⟩ := pos h
  have : k η β σ 2 < 0 := by
    have x := inv_pos d; have y := inv_pos (show 0 < 4 * η by have := h.η0; grind); have z := OrderedRing.mul_pos e (inv_pos a)
    have := OrderedRing.mul_pos x (show 0 < (4 * η)⁻¹ + b η β σ * (S η)⁻¹ by grind)
    simp only [k, Field.div_eq_mul_inv]; grind
  exact ⟨rfl, rfl, this, this⟩
/-- |u|² > 0 at the poles -/
theorem u_pos (h : Ok η β σ) (j : Fin 4) : 0 < nsq (up η β σ j) + nsq (uq η β σ j) := by
  obtain ⟨_, _, _, e, _, _⟩ := pos h
  have := sqs (b η β σ / 2); have := OrderedRing.mul_pos e e; have := sqs (Stage3.e η β σ / 2); have := sqs (σ / 2)
  match j with | 0 | 1 | 2 | 3 => simp [nsq, up, uq]; grind
/-- p and q have no common zero, so the surface is an immersion; near ∞, where q is about (e - σ)/ζ, this is e - σ > 0 -/
theorem immersed (h : Ok η β σ) {z : Co α} (hz : ∀ j, 0 < nsq (z - po η j)) : 0 < nsq (p η β σ z) + nsq (q η β σ z) := by
  obtain ⟨_, _, d, b0, e0, _⟩ := pos h
  have a := ne_of (hz 0); have b := ne_of (hz 1); have c := ne_of (hz 2); have d := ne_of (hz 3); have η0 := h.η0
  simp only [po] at a b c d
  have i := Field.mul_inv_cancel (show z ^ 2 - real η ^ 2 ≠ 0 by intro e; have : (z - real η) * (z - -real η) = 0 := (by grind); have := Field.of_mul_eq_zero this; grind)
  have j := Field.mul_inv_cancel (show z ^ 2 - 1 ≠ 0 by intro e; have : (z - 1) * (z - -1) = 0 := (by grind); have := Field.of_mul_eq_zero this; grind)
  refine Classical.byContradiction fun n => ?_
  have := nsq_nn (p η β σ z); have := nsq_nn (q η β σ z)
  have zr : ∀ x : Co α, nsq x ≤ 0 → x = 0 := fun x h => Classical.byContradiction fun n => by have := nsq_pos n; grind
  have P := zr (p η β σ z) (by grind); have Q := zr (q η β σ z) (by grind)
  simp only [p, q, Field.div_eq_mul_inv] at P Q
  have k1 := real_ne (show η * Stage3.e η β σ + Stage3.b η β σ * σ ≠ 0 by have := OrderedRing.mul_pos η0 e0; have := OrderedRing.mul_pos b0 (show 0 < σ by assumption); grind)
  have k2 := real_ne (show 1 + Stage3.b η β σ * η ≠ 0 by have := OrderedRing.mul_pos b0 η0; grind)
  have k3 := real_ne (show η ≠ 0 by grind)
  rw [real_add, real_mul, real_mul] at k1; rw [real_add, real_mul, real_1] at k2
  generalize (z ^ 2 - real η ^ 2)⁻¹ = A at *; generalize (z ^ 2 - 1)⁻¹ = B at *
  generalize real (Stage3.b η β σ) = b at *; generalize real (Stage3.e η β σ) = e at *; generalize (real η : Co α) = η at *; generalize (real σ : Co α) = s at *
  clear hz h zr n
  by_cases c : z = 0
  · subst c; grind
  · have F : (η * e + b * s) * (z * (A * B)) = 0 := by grind
    have := Field.of_mul_eq_zero F; have := Field.of_mul_eq_zero (a := z) (b := A * B); have := Field.of_mul_eq_zero (a := A) (b := B); grind
theorem at_infinity (h : Ok η β σ) : 4 * σ ≤ e η β σ := by
  obtain ⟨a, c, d, _, _, _⟩ := pos h
  have i := inv1 (OrderedRing.mul_pos a c)
  have l : S η * (1 - β ^ 2) ≤ 1 := by
    have := mul_nn (show 0 ≤ 1 - S η by unfold S; have := sqs η; grind) (lle c); have := sqs β; grind
  have := OrderedRing.mul_le_mul_of_nonneg_right l (lle (inv_pos (OrderedRing.mul_pos a c)))
  have := mul_nn h.β0 (lle h.η0)
  unfold e; rw [Field.div_eq_mul_inv]
  have := OrderedRing.mul_le_mul_of_nonneg_left (show 1 ≤ (S η * (1 - β ^ 2))⁻¹ by grind) (show 0 ≤ 4 * (σ + β * η) by grind); grind
/-- THE SIGNS: the surface X with the data p, q of Stage 3 exists; its ends ±1 grow towards the normal N (for β > 0), its ends ±η towards -N -/
theorem signs (H : Complete α) (h : Ok η β σ) : ∃ X : Co α → Vec α, (∀ z, (∀ j, 0 < nsq (z - po η j)) → Wei X (p η β σ) (q η β σ) z) ∧
    (0 < β → Up X (nor (up η β σ 0) (uq η β σ 0)) 1 ∧ Up X (nor (up η β σ 1) (uq η β σ 1)) (-1)) ∧
    Up X (fun c => -nor (up η β σ 2) (uq η β σ 2) c) (real η) ∧ Up X (fun c => -nor (up η β σ 3) (uq η β σ 3) c) (-real η) := by
  have D : ∀ z, (∀ j, 0 < nsq (z - po η j)) → Wei (Sur (po η) (up η β σ) (uq η β σ)) (pf (po η) (up η β σ)) (pf (po η) (uq η β σ)) z := fun z hz =>
    sur_data H (apart h) (fun j => (res_real (u_pos h j)).2 ⟨_, ends h j⟩) hz
  have G : ∀ j, (0 < k η β σ j → Up _ _ _) ∧ (k η β σ j < 0 → Up _ _ _) := fun j => by
    have P := pf_pole (up η β σ) (apart h) j; have Q := pf_pole (uq η β σ) (apart h) j
    rw [(ends h j).1] at P; rw [(ends h j).2] at Q
    obtain ⟨d, d0, near⟩ := near_pole (apart h) j
    exact grows H P Q d0 (fun z a b => D z (near z a b)) (u_pos h j)
  obtain ⟨k0, k1, k2, k3⟩ := k_sign h
  exact ⟨_, fun z hz Z v s e V c => by rw [(pq_eq h hz).1, (pq_eq h hz).2]; exact D z hz Z v s e V c,
    fun b => ⟨(G 0).1 (by grind), (G 1).1 (by grind)⟩, (G 2).2 k2, (G 3).2 k3⟩
end Stage3
end Hand
