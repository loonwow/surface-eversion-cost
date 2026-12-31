/- Common setting: an abstract ordered field (the reals are an instance), two-sided bounds, powers of two. -/
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-- `Bd x b` means |x| ≤ b. -/
def Bd (x b : α) : Prop := -b ≤ x ∧ x ≤ b

theorem Bd.nonneg {x b : α} (h : Bd x b) : 0 ≤ b := by
  obtain ⟨h1, h2⟩ := h; grind
theorem Bd.add {x y a b : α} (h : Bd x a) (k : Bd y b) : Bd (x + y) (a + b) := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨k1, k2⟩ := k; constructor <;> grind
theorem Bd.sub {x y a b : α} (h : Bd x a) (k : Bd y b) : Bd (x - y) (a + b) := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨k1, k2⟩ := k; constructor <;> grind
theorem Bd.neg {x a : α} (h : Bd x a) : Bd (-x) a := by
  obtain ⟨h1, h2⟩ := h; constructor <;> grind
theorem Bd.mono {x a b : α} (h : Bd x a) (k : a ≤ b) : Bd x b := by
  obtain ⟨h1, h2⟩ := h; constructor <;> grind
theorem mul_nn {a b : α} (h : 0 ≤ a) (k : 0 ≤ b) : 0 ≤ a * b := OrderedRing.mul_nonneg h k
theorem Bd.mul {x y a b : α} (h : Bd x a) (k : Bd y b) : Bd (x * y) (a * b) := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨k1, k2⟩ := k
  have p1 : 0 ≤ (a - x) * (b + y) := mul_nn (by grind) (by grind)
  have p2 : 0 ≤ (a + x) * (b - y) := mul_nn (by grind) (by grind)
  have p3 : 0 ≤ (a - x) * (b - y) := mul_nn (by grind) (by grind)
  have p4 : 0 ≤ (a + x) * (b + y) := mul_nn (by grind) (by grind)
  constructor <;> grind
theorem Bd.zero : Bd (0 : α) 0 := by constructor <;> grind
theorem Bd.eq_zero {x : α} (h : Bd x 0) : x = 0 := by obtain ⟨h1, h2⟩ := h; grind
theorem Bd.self {a : α} (h : 0 ≤ a) : Bd a a := by constructor <;> grind

theorem pow_nn {a : α} (h : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_le_one
  | succ n ih => rw [Semiring.pow_succ]; exact mul_nn ih h
theorem pow_ps {a : α} (h : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_lt_one
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih h
theorem Bd.pow1 {u : α} (h : Bd u 1) (n : Nat) : Bd (u ^ n) 1 := by
  induction n with
  | zero => rw [Semiring.pow_zero]; constructor <;> grind
  | succ n ih => rw [Semiring.pow_succ]; have := ih.mul h; rwa [Semiring.mul_one] at this

theorem inv_pos {a : α} (h : 0 < a) : 0 < a⁻¹ := by
  have h1 : a * a⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  by_cases k : 0 < a⁻¹
  · exact k
  · have : 0 ≤ a * (-a⁻¹) := mul_nn (by grind) (by grind)
    have : (0:α) < 1 := OrderedRing.zero_lt_one
    grind

theorem two_pos : (0 : α) < 2 := by grind
theorem lle {a b : α} (h : a < b) : a ≤ b := by grind
/-- 2^(-s), s any integer -/
def P (s : Int) : α := (2 : α) ^ (-s)
omit [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] in
theorem P_zero : (P 0 : α) = 1 := by unfold P; exact Field.zpow_zero _
theorem P_add (a b : Int) : (P (a + b) : α) = P a * P b := by
  unfold P; rw [Int.neg_add]; exact Field.zpow_add (by have := two_pos (α := α); grind) _ _
theorem P_neg_nat (k : Nat) : (P (-(k:Int)) : α) = 2 ^ k := by
  unfold P; rw [Int.neg_neg]; exact Field.zpow_natCast _ _
theorem P_mul_pow (k : Nat) : (P (k:Int) : α) * 2 ^ k = 1 := by
  rw [← P_neg_nat, ← P_add, Int.add_right_neg, P_zero]
theorem P_nat_pos (k : Nat) : 0 < (P (k:Int) : α) := by
  have h : (P (k:Int) : α) = ((2:α) ^ k)⁻¹ := by
    unfold P; exact Field.zpow_neg_natCast _ _
  rw [h]; exact inv_pos (pow_ps two_pos k)
theorem P_pos (s : Int) : 0 < (P s : α) := by
  cases Int.le_total 0 s with
  | inl h => obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h; exact P_nat_pos k
  | inr h =>
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.neg_nonneg_of_nonpos h)
    have : s = -(k:Int) := by omega
    rw [this, P_neg_nat]; exact pow_ps two_pos k

omit [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] in
theorem cast_two_pow (k : Nat) : (((2:Int) ^ k : Int) : α) = 2 ^ k := by
  rw [Ring.intCast_pow]; congr 1; exact Ring.intCast_ofNat 2
theorem cast_le {a b : Int} (h : a ≤ b) : (a : α) ≤ (b : α) := by
  have := OrderedRing.nonneg_intCast_of_nonneg (R := α) (b - a) (by omega)
  rw [Ring.intCast_sub] at this; grind
theorem cast_lt {a b : Int} (h : a < b) : (a : α) < (b : α) := by
  have := OrderedRing.pos_intCast_of_pos (R := α) (b - a) (by omega)
  rw [Ring.intCast_sub] at this; grind
theorem cast_abs (c : Int) : Bd (c : α) ((c.natAbs : Int) : α) := by
  constructor
  · rw [← Ring.intCast_neg]; exact cast_le (by omega)
  · exact cast_le (by omega)
end Cert
