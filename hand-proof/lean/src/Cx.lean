/- The complex numbers over the ordered field α (the pairs `Co` of Spec) form a field, so `grind` can compute with them. -/
import Integral
open Lean Lean.Grind Std Spec
universe w
namespace Spec.Co
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w}
theorem ext {a b : Co α} (h : a.re = b.re) (k : a.im = b.im) : a = b := by cases a; cases b; simp_all
variable [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
def npow (a : Co α) : Nat → Co α | 0 => ⟨1, 0⟩ | n + 1 => npow a n * a
/-- |a|² -/
def nsq (a : Co α) : α := a.re * a.re + a.im * a.im
def conj (a : Co α) : Co α := ⟨a.re, -a.im⟩
theorem ofNat_0 : ((0 : Nat) : α) = 0 := by grind
theorem ofNat_1 : ((1 : Nat) : α) = 1 := by grind
theorem mul_mk (a b : Co α) : a * b = ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩ := rfl
theorem add_mk (a b : Co α) : a + b = ⟨a.re + b.re, a.im + b.im⟩ := rfl
theorem sub_mk (a b : Co α) : a - b = ⟨a.re - b.re, a.im - b.im⟩ := rfl
macro "cx" : tactic => `(tactic| (simp only [mul_mk, add_mk, sub_mk, Co.mk.injEq]; constructor <;> grind))
instance : Semiring (Co α) where
  toAdd := ⟨Co.add⟩
  toMul := ⟨Co.mul⟩
  natCast := ⟨fun n => ⟨(n : α), 0⟩⟩
  ofNat n := ⟨⟨(n : α), 0⟩⟩
  nsmul := ⟨fun n a => ⟨(n : α), 0⟩ * a⟩
  npow := ⟨npow⟩
  add_zero a := by show a + ⟨((0:Nat):α), 0⟩ = a; cases a; cx
  add_comm a b := by cx
  add_assoc a b c := by cx
  mul_assoc a b c := by cx
  mul_one a := by show a * ⟨((1:Nat):α), 0⟩ = a; cases a; cx
  one_mul a := by show ⟨((1:Nat):α), 0⟩ * a = a; cases a; cx
  left_distrib a b c := by cx
  right_distrib a b c := by cx
  zero_mul a := by show ⟨((0:Nat):α), 0⟩ * a = ⟨((0:Nat):α), 0⟩; cx
  mul_zero a := by show a * ⟨((0:Nat):α), 0⟩ = ⟨((0:Nat):α), 0⟩; cx
  pow_zero a := by show (⟨1, 0⟩ : Co α) = ⟨((1:Nat):α), 0⟩; cx
  pow_succ a n := rfl
  ofNat_succ n := by show (⟨((n+1:Nat):α), 0⟩ : Co α) = ⟨(n:α), 0⟩ + ⟨((1:Nat):α), 0⟩; cx
  nsmul_eq_natCast_mul n a := rfl
instance : Ring (Co α) where
  toNeg := ⟨fun a => ⟨-a.re, -a.im⟩⟩
  toSub := ⟨Co.sub⟩
  intCast := ⟨fun n => ⟨(n : α), 0⟩⟩
  zsmul := ⟨fun n a => ⟨(n : α), 0⟩ * a⟩
  neg_add_cancel a := by show (⟨-a.re, -a.im⟩ : Co α) + a = ⟨((0:Nat):α), 0⟩; cx
  sub_eq_add_neg a b := by show a - b = a + ⟨-b.re, -b.im⟩; cx
  neg_zsmul i a := by show (⟨((-i:Int):α), 0⟩ : Co α) * a = ⟨-(⟨(i:α), 0⟩ * a : Co α).re, -(⟨(i:α), 0⟩ * a : Co α).im⟩; cx
  zsmul_natCast_eq_nsmul n a := by show (⟨((n:Int):α), 0⟩ : Co α) * a = ⟨(n:α), 0⟩ * a; cx
  intCast_ofNat n := by show (⟨((n:Int):α), 0⟩ : Co α) = ⟨(n:α), 0⟩; cx
  intCast_neg i := by show (⟨((-i:Int):α), 0⟩ : Co α) = ⟨-(i:α), -0⟩; cx
instance : CommRing (Co α) where
  mul_comm a b := by cx
theorem nsq_pos {a : Co α} (h : a ≠ 0) : 0 < nsq a := by
  have p := Cert.sqs a.re; have q := Cert.sqs a.im
  have : ¬ (a.re = 0 ∧ a.im = 0) := fun e => h (ext (by rw [e.1]; exact ofNat_0.symm) e.2)
  refine Classical.byContradiction fun n => this ?_
  unfold nsq at n
  have : a.re * a.re = 0 := (by grind); have : a.im * a.im = 0 := (by grind); constructor <;> grind
instance : Inv (Co α) := ⟨fun a => ⟨a.re * (nsq a)⁻¹, -a.im * (nsq a)⁻¹⟩⟩
instance : Div (Co α) := ⟨fun a b => a * b⁻¹⟩
theorem mul_inv {a : Co α} (h : a ≠ 0) : a * a⁻¹ = 1 := by
  have := Cert.inv1 (nsq_pos h)
  show a * ⟨a.re * (nsq a)⁻¹, -a.im * (nsq a)⁻¹⟩ = ⟨((1:Nat):α), 0⟩
  generalize (nsq a)⁻¹ = n at *; unfold nsq at this; cx
theorem inv_0 : (0 : Co α)⁻¹ = 0 := by show (⟨((0:Nat):α) * _, -0 * _⟩ : Co α) = ⟨((0:Nat):α), 0⟩; cx
theorem zero_ne : (0 : Co α) ≠ 1 := fun h => by have : ((0:Nat):α) = ((1:Nat):α) := congrArg Co.re h; grind
theorem inv_inv (b : Co α) : b⁻¹⁻¹ = b := by
  by_cases h : b = 0
  · rw [h, inv_0, inv_0]
  have k := mul_inv h
  have := mul_inv (a := b⁻¹) fun e => zero_ne (α := α) (by rw [← k, e]; grind)
  generalize b⁻¹⁻¹ = c at *; generalize b⁻¹ = d at *; grind
instance : Field (Co α) where
  zpow := ⟨fun a n => match n with | .ofNat n => a ^ n | .negSucc n => (a ^ (n + 1))⁻¹⟩
  div_eq_mul_inv a b := rfl
  zero_ne_one := zero_ne
  inv_zero := inv_0
  mul_inv_cancel := mul_inv
  zpow_zero a := Semiring.pow_zero a
  zpow_succ a n := Semiring.pow_succ a n
  zpow_neg a n := by
    cases n with
    | ofNat n => cases n with
      | zero =>
        show a ^ (0:Nat) = (a ^ (0:Nat))⁻¹
        rw [Semiring.pow_zero]
        have := mul_inv (α := α) fun e => zero_ne e.symm
        generalize (1 : Co α)⁻¹ = c at *; grind
      | succ n => rfl
    | negSucc n => exact (inv_inv _).symm
instance : IsCharP (Co α) 0 where
  ofNat_ext_iff {x y} := by
    rw [← IsCharP.ofNat_ext_iff (α := α) (p := 0)]
    have e : ∀ n : Nat, (OfNat.ofNat n : α) = (n : α) := Semiring.ofNat_eq_natCast
    rw [e, e]; exact ⟨fun h => congrArg Co.re h, fun h => ext h rfl⟩
@[simp] theorem add_re (a b : Co α) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : Co α) : (a + b).im = a.im + b.im := rfl
@[simp] theorem sub_re (a b : Co α) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : Co α) : (a - b).im = a.im - b.im := rfl
@[simp] theorem neg_re (a : Co α) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : Co α) : (-a).im = -a.im := rfl
@[simp] theorem mul_re (a b : Co α) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem mul_im (a b : Co α) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem inv_re (a : Co α) : (a⁻¹).re = a.re * (nsq a)⁻¹ := rfl
@[simp] theorem inv_im (a : Co α) : (a⁻¹).im = -a.im * (nsq a)⁻¹ := rfl
@[simp] theorem conj_re (a : Co α) : (conj a).re = a.re := rfl
@[simp] theorem conj_im (a : Co α) : (conj a).im = -a.im := rfl
@[simp] theorem real_re (a : α) : (real a).re = a := rfl
@[simp] theorem real_im (a : α) : (real a).im = 0 := rfl
@[simp] theorem i_re : (i : Co α).re = 0 := rfl
@[simp] theorem i_im : (i : Co α).im = 1 := rfl
@[simp] theorem re_0 : (0 : Co α).re = 0 := (Semiring.ofNat_eq_natCast 0).symm
@[simp] theorem im_0 : (0 : Co α).im = 0 := rfl
@[simp] theorem re_1 : (1 : Co α).re = 1 := (Semiring.ofNat_eq_natCast 1).symm
@[simp] theorem im_1 : (1 : Co α).im = 0 := rfl
@[simp] theorem re_2 : (2 : Co α).re = 2 := (Semiring.ofNat_eq_natCast 2).symm
@[simp] theorem im_2 : (2 : Co α).im = 0 := rfl
@[simp] theorem re_3 : (3 : Co α).re = 3 := (Semiring.ofNat_eq_natCast 3).symm
@[simp] theorem im_3 : (3 : Co α).im = 0 := rfl
@[simp] theorem re_4 : (4 : Co α).re = 4 := (Semiring.ofNat_eq_natCast 4).symm
@[simp] theorem im_4 : (4 : Co α).im = 0 := rfl
@[simp] theorem re_8 : (8 : Co α).re = 8 := (Semiring.ofNat_eq_natCast 8).symm
@[simp] theorem im_8 : (8 : Co α).im = 0 := rfl
@[simp] theorem re_16 : (16 : Co α).re = 16 := (Semiring.ofNat_eq_natCast 16).symm
@[simp] theorem im_16 : (16 : Co α).im = 0 := rfl
/-- the real numbers inside the complex ones -/
theorem real_add (a b : α) : real (a + b) = real a + real b := by apply ext <;> simp; grind
theorem real_mul (a b : α) : real (a * b) = real a * real b := by apply ext <;> simp <;> grind
theorem real_neg (a : α) : real (-a) = -real a := by apply ext <;> simp; grind
theorem real_sub (a b : α) : real (a - b) = real a - real b := by apply ext <;> simp; grind
theorem real_0 : (real 0 : Co α) = 0 := by apply ext <;> simp
theorem real_1 : (real 1 : Co α) = 1 := by apply ext <;> simp
theorem real_2 : (real 2 : Co α) = 2 := by apply ext <;> simp
theorem real_ne {a : α} (h : a ≠ 0) : (real a : Co α) ≠ 0 := fun e => h (by have := congrArg Co.re e; simpa using this)
theorem real_inv (a : α) : real a⁻¹ = (real a)⁻¹ := by
  by_cases h : a = 0
  · rw [h, Field.inv_zero, real_0, Field.inv_zero]
  · have i := Field.mul_inv_cancel h; have j := Field.mul_inv_cancel (real_ne h)
    have := real_mul a a⁻¹; rw [i, real_1] at this; generalize real a⁻¹ = x at *; generalize (real a)⁻¹ = y at *; grind
theorem real_div (a b : α) : real (a / b) = real a / real b := by rw [Field.div_eq_mul_inv, real_mul, real_inv, ← Field.div_eq_mul_inv]
theorem real_pow2 (a : α) : real (a ^ 2) = real a ^ 2 := by rw [show a ^ 2 = a * a by grind, real_mul]; grind
theorem conj_real (a : α) : conj (real a) = real a := by apply ext <;> simp; grind
end Spec.Co
