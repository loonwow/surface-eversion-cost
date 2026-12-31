/- Elementary facts about ordered fields and rounded integers. -/
import Basic0
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
theorem mle {a b c d : α} (h : a ≤ b) (k : c ≤ d) (ha : 0 ≤ a) (hd : 0 ≤ d) : a * c ≤ b * d := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left k ha
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right h hd
  grind
theorem sq_le {a b : α} (h : a * a ≤ b * b) (hb : 0 ≤ b) : a ≤ b := by
  by_cases c : a ≤ b
  · exact c
  · have := OrderedRing.mul_pos (a := a - b) (b := a + b) (by grind) (by grind); grind
theorem le_of_mul_le {a b c : α} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  by_cases k : a ≤ b
  · exact k
  · have := OrderedRing.mul_pos (a := a - b) (b := c) (by grind) hc; grind
/-- g > 0 from |1 - g p²| ≤ d < 1 (no hypothesis on p at all); also p ≠ 0. -/
theorem g_pos {g p d : α} (h : Bd (1 - g * (p * p)) d) (hd : d < 1) : 0 < g ∧ p ≠ 0 := by
  obtain ⟨h1, h2⟩ := h
  have hp : p ≠ 0 := by intro h0; subst h0; grind
  have h3 : 0 < g * (p * p) := by grind
  have h4 : 0 ≤ p * p := by have := OrderedRing.sq_nonneg (a := p); grind
  refine ⟨?_, hp⟩
  by_cases c : 0 < g
  · exact c
  · have := mul_nn (a := -g) (b := p * p) (by grind) h4; grind
/-- y = (1-t)^(-5/2) (characterised by y>0, y²(1-t)^5 = 1) lies in [1-k,1+k], k = c³-1, c ≥ 1/(1-d). -/
theorem rel_bound {t d y c : α} (ht : Bd t d) (hd : d < 1) (hc : 1 ≤ c * (1 - d))
    (hy : 0 < y) (hy2 : y * y * (1 - t) ^ 5 = 1) : Bd (y - 1) (c * c * c - 1) := by
  have hd0 := ht.nonneg
  obtain ⟨t1, t2⟩ := ht
  have hc1 : 1 + d ≤ c := by
    have h1 : (1 + d) * (1 - d) ≤ c * (1 - d) := by
      have := mul_nn hd0 hd0; grind
    exact le_of_mul_le h1 (by grind)
  have hc0 : 0 ≤ c := by grind
  constructor
  · -- lower: y ≥ (1+d)^-3 ≥ 1-3d ≥ 2 - c³
    have p1 : 0 ≤ 1 - t := by grind
    have q1 := mle (a := 1 - t) (b := 1 + d) (c := 1 - t) (d := 1 + d) (by grind) (by grind) p1 (by grind)
    have q2 := mle q1 q1 (mul_nn p1 p1) (mul_nn (by grind) (by grind))
    have q3 := mle q2 (show 1 - t ≤ 1 + d by grind) (mul_nn (mul_nn p1 p1) (mul_nn p1 p1)) (by grind)
    have q4 := OrderedRing.mul_le_mul_of_nonneg_left q3 (mul_nn (lle hy) (lle hy))
    let z := (1 + d) * (1 + d) * (1 + d)
    have hz : 1 ≤ y * z := by
      apply sq_le _ (mul_nn (lle hy) (mul_nn (mul_nn (by grind) (by grind)) (by grind)))
      have q5 : (1 + d) * (1 + d) * ((1 + d) * (1 + d)) * (1 + d) * 1 ≤ (1 + d) * (1 + d) * ((1 + d) * (1 + d)) * (1 + d) * (1 + d) := by
        apply OrderedRing.mul_le_mul_of_nonneg_left (by grind)
        exact mul_nn (mul_nn (mul_nn (by grind) (by grind)) (mul_nn (by grind) (by grind))) (by grind)
      have q6 := OrderedRing.mul_le_mul_of_nonneg_left q5 (mul_nn (lle hy) (lle hy))
      show 1 * 1 ≤ y * ((1 + d) * (1 + d) * (1 + d)) * (y * ((1 + d) * (1 + d) * (1 + d)))
      grind
    have hzp : 0 < z := OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) (by grind)) (by grind)
    have hzc : z ≤ c * c * c := mle (mle hc1 hc1 (by grind) hc0) hc1 (mul_nn (by grind) (by grind)) hc0
    -- (2 - z) z ≤ 1 ≤ y z
    have : (2 - z) * z ≤ y * z := by
      have := OrderedRing.sq_nonneg (a := z - 1); grind
    have := le_of_mul_le this hzp
    grind
  · -- upper: y ≤ c³
    have hc3 : 0 ≤ c * c * c := mul_nn (mul_nn hc0 hc0) hc0
    have h1 : 1 ≤ c * (1 - t) := by
      have := OrderedRing.mul_le_mul_of_nonneg_left (show 1 - d ≤ 1 - t by grind) hc0; grind
    have hx : 0 ≤ c * (1 - t) := by grind
    have h2 : 1 ≤ c * (1 - t) * (c * (1 - t)) := by have := mle h1 h1 (by grind) hx; grind
    have h4 : 1 ≤ c * (1 - t) * (c * (1 - t)) * (c * (1 - t) * (c * (1 - t))) := by
      have := mle h2 h2 (by grind) (by grind); grind
    have h5 : 1 ≤ c * (1 - t) * (c * (1 - t)) * (c * (1 - t) * (c * (1 - t))) * (c * (1 - t)) := by
      have := mle h4 h1 (by grind) hx; grind
    have h6 : 1 ≤ c * (1 - t) * (c * (1 - t)) * (c * (1 - t) * (c * (1 - t))) * (c * (1 - t)) * c := by
      have := mle h5 (show 1 ≤ c by grind) (by grind) hc0; grind
    have h7 := OrderedRing.mul_le_mul_of_nonneg_left h6 (mul_nn (lle hy) (lle hy))
    have : y ≤ c * c * c := by apply sq_le _ hc3; grind
    grind
theorem sqs (a : α) : 0 ≤ a * a := by have := OrderedRing.sq_nonneg (a := a); grind
/-- floor division in α -/
theorem fdiv (c : Int) {m : Int} (hm : 0 < m) :
    ((c / m : Int) : α) * m ≤ c ∧ (c : α) ≤ ((c / m : Int) : α) * m + m := by
  have h1 := cast_le (α := α) (Int.ediv_mul_le c (b := m) (by omega))
  have h2 := cast_le (α := α) (Int.le_of_lt (Int.lt_ediv_add_one_mul_self c hm))
  simp only [Ring.intCast_mul, Ring.intCast_add, Ring.intCast_one] at h1 h2
  constructor <;> grind
theorem castnn {a : Int} (h : 0 ≤ a) : (0:α) ≤ (a : α) := OrderedRing.nonneg_intCast_of_nonneg _ h
theorem p40 : (P 40 : α) * ((2 ^ 40 : Int) : α) = 1 := by rw [cast_two_pow]; exact P_mul_pow 40
/-- 2^80/m + 1 is at least 2^40/(m 2^-40) -/
theorem recip {m : Int} (hm : 0 < m) : 1 ≤ P 40 * ((2 ^ 80 / m + 1 : Int) : α) * (P 40 * (m : α)) := by
  obtain ⟨_, h⟩ := fdiv (α := α) (2 ^ 80) hm
  have hp := P_pos (α := α) 40
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left h (lle (OrderedRing.mul_pos hp hp))
  have h2 := p40 (α := α)
  have h3 : ((2 ^ 80 : Int) : α) = ((2 ^ 40 : Int) : α) * ((2 ^ 40 : Int) : α) := by rw [← Ring.intCast_mul]; rfl
  rw [h3] at h1; rw [Ring.intCast_add, Ring.intCast_one]
  generalize ((2 ^ 40 : Int) : α) = N at *
  have e1 : ∀ p : α, p * p * (N * N) = p * N * (p * N) := by intros; grind
  rw [e1, h2] at h1; grind
/-- METHOD A6, exact statement -/
theorem inverse_bound {f q d a : α} (h : Bd (1 - f * q) d) (hd : d < 1) (hq : Bd q a) :
    f ≠ 0 ∧ Bd (f⁻¹ - q) (a * (d / (1 - d))) := by
  have hf : f ≠ 0 := by
    intro h0; rw [h0] at h; obtain ⟨h1, h2⟩ := h; grind
  refine ⟨hf, ?_⟩
  have hi : f * f⁻¹ = 1 := Field.mul_inv_cancel hf
  -- r = 1/f - q satisfies r (1-t) = q t with t = 1 - f q
  have hd0 := h.nonneg
  have h1d : 0 < 1 - d := by grind
  have i1 : (1 - d) * (1 - d)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have key : (f⁻¹ - q) * (f * q) = q * (1 - f * q) := by grind
  have b := hq.mul h
  rw [← key] at b
  have g1 : 1 - d ≤ f * q := by obtain ⟨h1, h2⟩ := h; grind
  have an := hq.nonneg
  have hE : a * (d / (1 - d)) * (1 - d) = a * d := by rw [Field.div_eq_mul_inv]; grind
  have hE0 : 0 ≤ a * (d / (1 - d)) := by
    rw [Field.div_eq_mul_inv]; exact mul_nn an (mul_nn hd0 (lle (inv_pos h1d)))
  generalize a * (d / (1 - d)) = E at *
  generalize f⁻¹ - q = r at *
  generalize f * q = y at *
  obtain ⟨b1, b2⟩ := b
  have hy : 0 < y := by grind
  have m1 : E * (1 - d) ≤ E * y := OrderedRing.mul_le_mul_of_nonneg_left g1 hE0
  constructor
  · by_cases c : -E ≤ r
    · exact c
    · have := OrderedRing.mul_pos (a := -E - r) (b := y) (by grind) hy; grind
  · by_cases c : r ≤ E
    · exact c
    · have := OrderedRing.mul_pos (a := r - E) (b := y) (by grind) hy; grind
def nc (n : Nat) : α := ((n : Int) : α)
theorem nc_add (a b : Nat) : (nc (a + b) : α) = nc a + nc b := by unfold nc; rw [Int.natCast_add, Ring.intCast_add]
theorem nc_mul (a b : Nat) : (nc (a * b) : α) = nc a * nc b := by unfold nc; rw [Int.natCast_mul, Ring.intCast_mul]
theorem nc_le {a b : Nat} (h : a ≤ b) : (nc a : α) ≤ nc b := cast_le (by omega)
theorem nc_nn (a : Nat) : (0:α) ≤ nc a := castnn (by omega)
theorem nc_zero : (nc 0 : α) = 0 := Ring.intCast_zero
theorem nc_one : (nc 1 : α) = 1 := Ring.intCast_one
theorem nc_pow (k : Nat) : (nc (2 ^ k) : α) = 2 ^ k := by unfold nc; rw [Int.natCast_pow]; exact cast_two_pow k
theorem Pn (s : Int) : (0:α) ≤ P s := lle (P_pos s)
theorem P_sub_nat (s : Int) (k : Nat) : (P (s - k) : α) = P s * 2 ^ k := by
  rw [Int.sub_eq_add_neg, P_add, P_neg_nat]
theorem P_add_nat (s : Int) (k : Nat) : (P (s + k) : α) * 2 ^ k = P s := by
  rw [P_add]; have := P_mul_pow (α := α) k; grind
theorem Bd.scale {x b : α} (h : Bd x b) {c : α} (hc : 0 ≤ c) : Bd (c * x) (c * b) := (Bd.self hc).mul h
end Cert
