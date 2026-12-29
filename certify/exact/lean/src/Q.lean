/- Rationals inside an arbitrary ordered field α (rc : Rat → α), its homomorphism properties. -/
import Geo
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-- the rational r as an element of α -/
def rc (r : Rat) : α := (r.num : α) * (((r.den : Nat) : Int) : α)⁻¹
theorem den_pos (r : Rat) : 0 < (((r.den : Nat) : Int) : α) :=
  OrderedRing.pos_intCast_of_pos _ (by have := r.den_pos; omega)
theorem rc_den (r : Rat) : (rc r : α) * (((r.den : Nat) : Int) : α) = (r.num : α) := by
  have : (((r.den : Nat) : Int) : α) * (((r.den : Nat) : Int) : α)⁻¹ = 1 :=
    Field.mul_inv_cancel (by have := den_pos (α := α) r; grind)
  unfold rc; grind
theorem cancel {a b c : α} (h : a * c = b * c) (hc : 0 < c) : a = b := by
  have h1 := le_of_mul_le (a := a) (b := b) (c := c) (by grind) hc
  have h2 := le_of_mul_le (a := b) (b := a) (c := c) (by grind) hc
  grind
/-- if r = n/d as integers cross-multiplied, then rc r · d = n -/
theorem rc_eq {r : Rat} {n d : Int} (h : r.num * d = n * r.den) : (rc r : α) * (d : α) = (n : α) := by
  have h1 := rc_den (α := α) r
  have h2 := congrArg (fun z : Int => (z : α)) h
  simp only [Ring.intCast_mul] at h2
  apply cancel (c := (((r.den : Nat) : Int) : α)) _ (den_pos r)
  grind
theorem mkRat_cross (n : Int) (d : Nat) (hd : d ≠ 0) : (mkRat n d).num * d = n * (mkRat n d).den := by
  have h := Rat.mkRat_self (mkRat n d)
  exact (Rat.mkRat_eq_iff (Rat.den_nz _) hd).mp h
theorem rc_add (a b : Rat) : (rc (a + b) : α) = rc a + rc b := by
  have h := mkRat_cross (a.num * b.den + b.num * a.den) (a.den * b.den) (Nat.mul_ne_zero a.den_nz b.den_nz)
  rw [← Rat.add_def'] at h
  have h1 := rc_eq (α := α) h
  have ha := rc_den (α := α) a; have hb := rc_den (α := α) b
  have pa := den_pos (α := α) a; have pb := den_pos (α := α) b
  simp only [Int.natCast_mul, Ring.intCast_mul, Ring.intCast_add] at h1
  apply cancel (c := (((a.den : Nat) : Int) : α) * (((b.den : Nat) : Int) : α)) _ (OrderedRing.mul_pos pa pb)
  grind
theorem rc_mul (a b : Rat) : (rc (a * b) : α) = rc a * rc b := by
  have h := mkRat_cross (a.num * b.num) (a.den * b.den) (Nat.mul_ne_zero a.den_nz b.den_nz)
  rw [← Rat.mul_def'] at h
  have h1 := rc_eq (α := α) h
  have ha := rc_den (α := α) a; have hb := rc_den (α := α) b
  have pa := den_pos (α := α) a; have pb := den_pos (α := α) b
  simp only [Int.natCast_mul, Ring.intCast_mul] at h1
  apply cancel (c := (((a.den : Nat) : Int) : α) * (((b.den : Nat) : Int) : α)) _ (OrderedRing.mul_pos pa pb)
  grind
theorem rc_int (n : Int) : (rc (n : Rat) : α) = (n : α) := by
  have h := rc_den (α := α) (n : Rat)
  have h1 : ((n : Rat).den : Int) = 1 := rfl
  have h2 : (n : Rat).num = n := rfl
  rw [h1, h2, Ring.intCast_one] at h; grind
theorem rc_zero : (rc 0 : α) = 0 := (rc_int (α := α) 0).trans Ring.intCast_zero
theorem rc_one : (rc 1 : α) = 1 := (rc_int (α := α) 1).trans Ring.intCast_one
theorem rc_neg (a : Rat) : (rc (-a) : α) = - rc a := by
  have h := rc_add (α := α) (-a) a
  rw [Rat.neg_add_cancel, rc_zero] at h; grind
theorem rc_sub (a b : Rat) : (rc (a - b) : α) = rc a - rc b := by
  rw [Rat.sub_eq_add_neg, rc_add, rc_neg]; grind
theorem rc_nn {a : Rat} (h : 0 ≤ a) : 0 ≤ (rc a : α) := by
  have h1 : 0 ≤ a.num := Rat.num_nonneg.mpr h
  unfold rc; exact mul_nn (OrderedRing.nonneg_intCast_of_nonneg _ h1) (lle (inv_pos (den_pos a)))
theorem rc_le {a b : Rat} (h : a ≤ b) : (rc a : α) ≤ rc b := by
  have := rc_nn (α := α) ((Rat.le_iff_sub_nonneg a b).mp h); rw [rc_sub] at this; grind
theorem rc_lt {a b : Rat} (h : a < b) : (rc a : α) < rc b := by
  have h1 := rc_le (α := α) (Rat.le_of_lt h)
  by_cases c : (rc a : α) = rc b
  · -- then rc (b-a) = 0, but (b-a)·(b-a)⁻¹ = 1
    have h2 : (rc (b - a) : α) = 0 := by rw [rc_sub]; grind
    have h3 : b - a ≠ 0 := by have := (Rat.lt_iff_sub_pos a b).mp h; exact Rat.ne_of_gt this
    have h4 := rc_mul (α := α) (b - a) (b - a)⁻¹
    rw [Rat.mul_inv_cancel _ h3, h2, rc_one] at h4
    have : (0:α) < 1 := OrderedRing.zero_lt_one
    grind
  · grind
theorem rc_pow (a : Rat) (n : Nat) : (rc (a ^ n) : α) = rc a ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero, rc_one, Semiring.pow_zero]
  | succ n ih => rw [Rat.pow_succ, rc_mul, ih, Semiring.pow_succ]
theorem rc_nat (n : Nat) : (rc (n : Rat) : α) = ((n : Int) : α) := by
  have : ((n : Rat)) = (((n : Int)) : Rat) := rfl
  rw [this, rc_int]
theorem rc_div {a b : Rat} (hb : b ≠ 0) : (rc (a / b) : α) * rc b = rc a := by
  rw [← rc_mul, Rat.div_mul_cancel hb]
end Cert
