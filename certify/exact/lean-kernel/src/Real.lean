import Spec
/- The real numbers, constructed: Cauchy sequences of rationals modulo null sequences (Cantor's construction; the supremum is taken from
   a grid of width 1/(n+1), as in the usual textbook proof). `complete` says that every nonempty bounded set has a supremum. -/
open Lean Lean.Grind Std
namespace Spec
namespace Cauchy
/-- P holds from some index on -/
def Ev (P : Nat → Prop) : Prop := ∃ N, ∀ n, N ≤ n → P n
theorem Ev.and {P Q : Nat → Prop} : Ev P → Ev Q → Ev fun n => P n ∧ Q n
  | ⟨N, h⟩, ⟨M, k⟩ => ⟨N + M, fun n hn => ⟨h n (by omega), k n (by omega)⟩⟩
theorem Ev.mono {P Q : Nat → Prop} (h : Ev P) (k : ∀ n, P n → Q n) : Ev Q := h.elim fun N h => ⟨N, fun n hn => k n (h n hn)⟩
theorem Ev.all {P : Nat → Prop} (h : ∀ n, P n) : Ev P := ⟨0, fun n _ => h n⟩
/-- a Cauchy sequence: for each ε > 0 all late terms are within ε of one rational number -/
def Seq := { a : Nat → Rat // ∀ ε, 0 < ε → ∃ q, Ev fun n => q - ε < a n ∧ a n < q + ε }
/-- the order of the limits -/
def Le (a b : Seq) : Prop := ∀ ε, 0 < ε → Ev fun n => a.1 n < b.1 n + ε
theorem Le.trans {a b c : Seq} (h : Le a b) (k : Le b c) : Le a c := fun ε e =>
  ((h (ε/2) (by grind)).and (k (ε/2) (by grind))).mono (by grind)
theorem Le.of {a b : Seq} (h : ∀ n, a.1 n ≤ b.1 n) : Le a b := fun ε e => .all fun n => by have := h n; grind
/-- two sequences are the same real number if each limit is at most the other -/
instance eqv : Setoid Seq := ⟨fun a b => Le a b ∧ Le b a, fun a => ⟨.of (by grind), .of (by grind)⟩, And.symm, fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩
theorem mul_lt {u v d B : Rat} (h : -d < u ∧ u < d) (k : -B < v ∧ v < B) : -(d * B) < u * v ∧ u * v < d * B := by
  have h1 := Rat.mul_pos (show 0 < d - u by grind) (show 0 < B + v by grind)
  have h2 := Rat.mul_pos (show 0 < d + u by grind) (show 0 < B - v by grind)
  have h3 := Rat.mul_pos (show 0 < d - u by grind) (show 0 < B - v by grind)
  have h4 := Rat.mul_pos (show 0 < d + u by grind) (show 0 < B + v by grind)
  grind
theorem bounded (a : Seq) : ∃ B, 0 < B ∧ Ev fun n => -B < a.1 n ∧ a.1 n < B := by
  have ⟨q, h⟩ := a.2 1 (by grind)
  exact if k : 0 ≤ q then ⟨q + 1, by grind, h.mono (by grind)⟩ else ⟨1 - q, by grind, h.mono (by grind)⟩
def const (q : Rat) : Seq := ⟨fun _ => q, fun _ _ => ⟨q, .all (by grind)⟩⟩
def add (a b : Seq) : Seq := ⟨fun n => a.1 n + b.1 n, fun ε e =>
  have ⟨q, h⟩ := a.2 (ε/2) (by grind); have ⟨r, k⟩ := b.2 (ε/2) (by grind); ⟨q + r, (h.and k).mono (by grind)⟩⟩
def neg (a : Seq) : Seq := ⟨fun n => -a.1 n, fun ε e => have ⟨q, h⟩ := a.2 ε e; ⟨-q, h.mono (by grind)⟩⟩
theorem div_mul {a b : Rat} (h : 0 < b) : 0 < a → 0 < a / b ∧ a / b * b = a := fun k =>
  ⟨by rw [Rat.div_def]; exact Rat.mul_pos k (Rat.inv_pos.2 h), by grind⟩
def mul (a b : Seq) : Seq := ⟨fun n => a.1 n * b.1 n, fun ε e => by
  have ⟨B, hB, h⟩ := bounded b
  have ⟨d1, d2⟩ := div_mul hB (show 0 < ε/2 by grind)
  have ⟨q, k⟩ := a.2 _ d1
  have ⟨C, hC⟩ : ∃ C, 0 < C ∧ -C < q ∧ q < C := if h : 0 ≤ q then ⟨q + 1, by grind⟩ else ⟨1 - q, by grind⟩
  have ⟨e1, e2⟩ := div_mul hC.1 (show 0 < ε/2 by grind)
  have ⟨r, l⟩ := b.2 _ e1
  refine ⟨q * r, ((h.and k).and l).mono fun n ⟨⟨x, y⟩, z⟩ => ?_⟩
  have h1 := mul_lt (u := a.1 n - q) (d := ε/2/B) (by grind) x
  have h2 := mul_lt (u := b.1 n - r) (d := ε/2/C) (by grind) hC.2
  grind⟩
theorem mul_le {a a' : Seq} (b : Seq) (h : a ≈ a') : Le (mul a b) (mul a' b) := fun ε e => by
  have ⟨B, hB, k⟩ := bounded b
  have ⟨d1, d2⟩ := div_mul hB e
  refine (((h.1 _ d1).and (h.2 _ d1)).and k).mono fun n ⟨x, y⟩ => ?_
  have := mul_lt (u := a.1 n - a'.1 n) (d := ε/B) (by grind) y
  simp only [mul]; grind
/-- if b ≤ a fails then a stays below b by a fixed amount -/
theorem gap {a b : Seq} (h : ¬ Le b a) : ∃ d, 0 < d ∧ Ev fun n => a.1 n + d < b.1 n := by
  simp only [Le, Classical.not_forall] at h
  have ⟨ε, e, h⟩ := h
  have ⟨q, N, k⟩ := a.2 (ε/5) (by grind)
  have ⟨r, M, l⟩ := b.2 (ε/5) (by grind)
  refine ⟨ε/5, by grind, N + M, fun n hn => Classical.byContradiction fun c => h ⟨N + M, fun m hm => ?_⟩⟩
  have := k n (by omega); have := k m (by omega); have := l n (by omega); have := l m (by omega)
  grind
theorem gap_not {a b : Seq} {d : Rat} (d0 : 0 < d) (h : Ev fun n => a.1 n + d < b.1 n) : ¬ Le b a := fun k =>
  have ⟨N, h⟩ := h.and (k d d0); by have := h N (Nat.le_refl N); grind
/-- a sequence that stays above d > 0 has an inverse -/
theorem inverse (a : Seq) {d : Rat} (d0 : 0 < d) (h : Ev fun n => d < a.1 n) : ∃ b, mul a b ≈ const 1 := by
  refine ⟨⟨fun n => (a.1 n)⁻¹, fun ε e => ?_⟩, ?_⟩
  · have ⟨q, k⟩ := a.2 (min (d/2) (ε * (d * (d/2)))) (by have := Rat.mul_pos e (Rat.mul_pos d0 (show 0 < d/2 by grind)); grind)
    refine ⟨q⁻¹, (h.and k).mono fun n ⟨x, y⟩ => ?_⟩
    have p3 := Rat.mul_pos (Rat.inv_pos.2 (show 0 < a.1 n by grind)) (Rat.inv_pos.2 (show 0 < q by grind))
    have h1 := Rat.mul_pos (show 0 < a.1 n - d by grind) (show 0 < q by grind)
    have h2 := Rat.mul_pos (show 0 < q - d/2 by grind) d0
    have h3 := Rat.mul_pos e (show 0 < a.1 n * q - d * (d/2) by grind)
    have h4 := Rat.mul_pos (show 0 < ε * (a.1 n * q) - (a.1 n - q) by grind) p3
    have h5 := Rat.mul_pos (show 0 < ε * (a.1 n * q) + (a.1 n - q) by grind) p3
    have ⟨i1, i2⟩ : a.1 n * (a.1 n)⁻¹ = 1 ∧ q * q⁻¹ = 1 := by grind
    change q⁻¹ - ε < (a.1 n)⁻¹ ∧ (a.1 n)⁻¹ < q⁻¹ + ε
    generalize (a.1 n)⁻¹ = u at *; generalize q⁻¹ = v at *
    rw [show (ε * (a.1 n * q) - (a.1 n - q)) * (u * v) = ε - v + u by grind] at h4
    rw [show (ε * (a.1 n * q) + (a.1 n - q)) * (u * v) = ε + v - u by grind] at h5
    grind
  · exact ⟨fun ε e => h.mono fun n x => by simp only [mul, const]; grind, fun ε e => h.mono fun n x => by simp only [mul, const]; grind⟩
end Cauchy
open Cauchy
/-- THE REAL NUMBERS -/
def Real : Type := Quotient eqv
namespace Real
def mk (a : Seq) : Real := Quotient.mk _ a
def ofRat (q : Rat) : Real := mk (const q)
theorem mk_eq {a b : Seq} (h : ∀ n, a.1 n = b.1 n) : mk a = mk b := Quotient.sound ⟨.of (by grind), .of (by grind)⟩
theorem mul_comm' (a b : Seq) : mk (mul a b) = mk (mul b a) := mk_eq fun _ => Rat.mul_comm ..
instance : Add Real := ⟨Quotient.lift₂ (fun a b => mk (add a b)) fun a b a' b' h k => Quotient.sound
  ⟨fun ε e => ((h.1 (ε/2) (by grind)).and (k.1 (ε/2) (by grind))).mono (by simp only [add]; grind),
   fun ε e => ((h.2 (ε/2) (by grind)).and (k.2 (ε/2) (by grind))).mono (by simp only [add]; grind)⟩⟩
instance : Neg Real := ⟨Quotient.lift (fun a => mk (neg a)) fun a a' h => Quotient.sound
  ⟨fun ε e => (h.2 ε e).mono (by simp only [neg]; grind), fun ε e => (h.1 ε e).mono (by simp only [neg]; grind)⟩⟩
theorem mul_congr {a a' : Seq} (b : Seq) (h : a ≈ a') : mk (mul a b) = mk (mul a' b) := Quotient.sound ⟨mul_le b h, mul_le b (Setoid.symm h)⟩
instance : Mul Real := ⟨Quotient.lift₂ (fun a b => mk (mul a b)) fun a b a' b' h k =>
  (mul_congr b h).trans ((mul_comm' a' b).trans ((mul_congr a' k).trans (mul_comm' b' a')))⟩
instance : LE Real := ⟨Quotient.lift₂ Le fun _ _ _ _ h k => propext ⟨fun l => (h.2.trans l).trans k.1, fun l => (h.1.trans l).trans k.2⟩⟩
instance : LT Real := ⟨fun x y => x ≤ y ∧ ¬ y ≤ x⟩
instance (n : Nat) : OfNat Real n := ⟨ofRat n⟩
open Classical in
noncomputable instance : Inv Real := ⟨fun x => if h : ∃ y, x * y = 1 then h.choose else 0⟩
/-- the powers of x, by repeated multiplication -/
def npow (x : Real) : Nat → Real | 0 => 1 | n + 1 => npow x n * x
instance : LawfulOrderLT Real := ⟨fun _ _ => Iff.rfl⟩
theorem le_total (x y : Real) : x ≤ y ∨ y ≤ x := Quotient.inductionOn₂ x y fun a b =>
  (Classical.em (Le b a)).symm.imp (fun h ε e => have ⟨_, _, k⟩ := gap h; k.mono (by grind)) id
instance : IsLinearOrder Real where
  le_refl x := (le_total x x).elim id id
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ => Le.trans
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h k => Quotient.sound ⟨h, k⟩
  le_total := le_total
instance : CommRing Real where
  natCast := ⟨fun n => ofRat n⟩
  nsmul := ⟨fun n x => ofRat n * x⟩
  npow := ⟨npow⟩
  intCast := ⟨fun n => ofRat n⟩
  zsmul := ⟨fun n x => ofRat n * x⟩
  sub x y := x + -y
  add_zero x := Quotient.inductionOn x fun _ => mk_eq fun _ => Rat.add_zero _
  add_comm x y := Quotient.inductionOn₂ x y fun _ _ => mk_eq fun _ => Rat.add_comm ..
  add_assoc x y z := Quotient.inductionOn₃ x y z fun _ _ _ => mk_eq fun _ => Rat.add_assoc ..
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun _ _ _ => mk_eq fun _ => Rat.mul_assoc ..
  mul_comm x y := Quotient.inductionOn₂ x y mul_comm'
  mul_one x := Quotient.inductionOn x fun _ => mk_eq fun _ => Rat.mul_one _
  one_mul x := Quotient.inductionOn x fun _ => mk_eq fun _ => Rat.one_mul _
  left_distrib x y z := Quotient.inductionOn₃ x y z fun _ _ _ => mk_eq fun _ => Rat.mul_add ..
  right_distrib x y z := Quotient.inductionOn₃ x y z fun _ _ _ => mk_eq fun _ => Rat.add_mul ..
  mul_zero x := Quotient.inductionOn x fun _ => mk_eq fun _ => Rat.mul_zero _
  zero_mul x := Quotient.inductionOn x fun _ => mk_eq fun _ => Rat.zero_mul _
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := mk_eq fun _ => Rat.natCast_add n 1
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel x := Quotient.inductionOn x fun _ => mk_eq fun _ => Rat.neg_add_cancel _
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i x := Quotient.inductionOn x fun a => mk_eq fun n => by simp only [mul, neg, const]; grind
  intCast_neg i := mk_eq fun _ => Rat.intCast_neg i
theorem lt_iff {a b : Seq} : mk a < mk b ↔ ∃ d, 0 < d ∧ Ev fun n => a.1 n + d < b.1 n :=
  ⟨fun h => gap h.2, fun ⟨_, d0, h⟩ => ⟨fun _ _ => h.mono (by grind), gap_not d0 h⟩⟩
theorem mul_pos (x y : Real) : 0 < x → 0 < y → 0 < x * y := Quotient.inductionOn₂ x y fun a b h k => by
  have ⟨d, d0, h⟩ := lt_iff.1 h
  have ⟨c, c0, k⟩ := lt_iff.1 k
  refine lt_iff.2 ⟨d * c, Rat.mul_pos d0 c0, (h.and k).mono fun n ⟨h, k⟩ => ?_⟩
  simp only [const, mul] at *
  have := Rat.mul_pos (show 0 < a.1 n - d by grind) (show 0 < b.1 n by grind)
  have := Rat.mul_pos (show 0 < b.1 n - c by grind) d0
  grind
instance : OrderedAdd Real := ⟨fun {x y} z => Quotient.inductionOn₃ x y z fun a b c =>
  ⟨fun h ε e => (h ε e).mono (by simp only [add]; grind), fun h ε e => (h ε e).mono (by simp only [add]; grind)⟩⟩
theorem mul_lt {a b c : Real} (h : a < b) (k : 0 < c) : c * a < c * b := by
  have := mul_pos c (b - a) k (by grind)
  rw [show c * (b - a) = c * b - c * a by grind] at this
  generalize c * b = u at *; generalize c * a = v at *; grind
instance : OrderedRing Real where
  zero_lt_one := lt_iff.2 ⟨1/2, by grind, .all fun _ => by simp only [const]; grind⟩
  mul_lt_mul_of_pos_left := mul_lt
  mul_lt_mul_of_pos_right {a b c} h k := by rw [CommSemiring.mul_comm a, CommSemiring.mul_comm b]; exact mul_lt h k
theorem inv_pos (x : Real) : 0 < x → ∃ y, x * y = 1 := Quotient.inductionOn x fun a h =>
  have ⟨_, d0, h⟩ := lt_iff.1 h
  have ⟨b, k⟩ := inverse a d0 (h.mono (by simp only [const]; grind))
  ⟨mk b, Quotient.sound k⟩
theorem inv_ex {x : Real} (h : x ≠ 0) : ∃ y, x * y = 1 := by
  by_cases k : 0 < x
  · exact inv_pos x k
  · have ⟨y, hy⟩ := inv_pos (-x) (by grind)
    exact ⟨-y, by grind⟩
theorem one_ne : (1 : Real) ≠ 0 := by have := OrderedRing.zero_lt_one (R := Real); grind
theorem mul_inv {x : Real} (h : x ≠ 0) : x * x⁻¹ = 1 := by simp only [Inv.inv, dite_eq_left (inv_ex h)]; exact (inv_ex h).choose_spec
theorem inv_zero : (0 : Real)⁻¹ = 0 := dite_eq_right fun ⟨_, h⟩ => one_ne (by grind)
theorem inv_inv (x : Real) : x⁻¹⁻¹ = x := by
  by_cases h : x = 0
  · rw [h, inv_zero, inv_zero]
  · have h1 := mul_inv h
    have h2 := mul_inv (x := x⁻¹) fun k => one_ne (by grind)
    grind
theorem inv_one : (1 : Real)⁻¹ = 1 := by have := mul_inv one_ne; grind
noncomputable instance : Field Real where
  div x y := x * y⁻¹
  zpow := ⟨fun | x, .ofNat n => npow x n | x, .negSucc n => (npow x (n + 1))⁻¹⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := one_ne.symm
  inv_zero := inv_zero
  mul_inv_cancel := mul_inv
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg x n := match n with
    | .ofNat 0 => inv_one.symm
    | .ofNat (_ + 1) => rfl
    | .negSucc _ => (inv_inv _).symm
/-- every real number lies strictly between -K and K for some K -/
theorem bound (x : Real) : ∃ K, ofRat (-K) < x ∧ x < ofRat K := Quotient.inductionOn x fun a =>
  have ⟨B, _, h⟩ := bounded a
  ⟨B + 1, lt_iff.2 ⟨1, by grind, h.mono (by simp only [const]; grind)⟩, lt_iff.2 ⟨1, by grind, h.mono (by simp only [const]; grind)⟩⟩
theorem ofRat_le {p q : Rat} : ofRat p ≤ ofRat q ↔ p ≤ q :=
  ⟨fun h => Classical.byContradiction fun k => by have ⟨N, h⟩ := h (p - q) (by grind); have := h N (Nat.le_refl N); simp only [const] at this; grind,
   fun h => Le.of fun _ => h⟩
theorem archimedes (K ε : Rat) (e : 0 < ε) : ∃ n : Nat, K < n * ε := by
  refine ⟨(K / ε).ceil.toNat + 1, ?_⟩
  have h1 : K / ε ≤ ((K / ε).ceil : Rat) := Rat.le_ceil
  have h2 : ((K / ε).ceil : Rat) ≤ (((K / ε).ceil.toNat : Int) : Rat) := Rat.intCast_le_intCast.2 (Int.self_le_toNat _)
  have := Rat.mul_pos (show 0 < (((K / ε).ceil.toNat : Nat) : Rat) + 1 - K / ε by grind) e
  have : K / ε * ε = K := by grind
  rw [Rat.natCast_add]; grind
/-- on a grid of width ε some point is no upper bound while the next one is -/
theorem grid (S : Real → Prop) (x b : Real) (hx : S x) (hb : ∀ x, S x → x ≤ b) (ε : Rat) (e : 0 < ε) :
    ∃ q, (∀ x, S x → x ≤ ofRat (q + ε)) ∧ ∃ x, S x ∧ ofRat q ≤ x := by
  have ⟨K, h, _⟩ := bound x
  have ⟨L, _, k⟩ := bound b
  have ⟨n, hn⟩ := archimedes (L + K) ε e
  refine Classical.byContradiction fun c => ?_
  have (m : Nat) : ∃ x, S x ∧ ofRat (-K + m * ε) ≤ x := by
    induction m with
    | zero => exact ⟨x, hx, by rw [show -K + ((0 : Nat) : Rat) * ε = -K by grind]; grind⟩
    | succ m ih =>
      refine Classical.byContradiction fun d => c ⟨_, fun y hy => ?_, ih⟩
      rw [show -K + m * ε + ε = -K + ((m + 1 : Nat) : Rat) * ε by grind]
      exact (le_total _ _).elim id fun l => (d ⟨y, hy, l⟩).elim
  have ⟨y, hy, l⟩ := this n
  have := hb y hy
  have := ofRat_le.1 (show ofRat (-K + n * ε) ≤ ofRat L by grind)
  grind
/-- every nonempty set of real numbers with an upper bound has a least one -/
theorem complete : Complete Real := fun S ⟨x, hx⟩ ⟨b, hb⟩ => by
  have pos (n : Nat) := div_mul (a := 1) (b := (n : Rat) + 1) (by have := Rat.natCast_nonneg (a := n); grind) (by grind)
  have small (ε : Rat) (e : 0 < ε) : ∃ N : Nat, ∀ n : Nat, N ≤ n → 1 / ((n : Rat) + 1) < ε := by
    have ⟨N, h⟩ := archimedes 1 ε e
    refine ⟨N, fun n hn => Classical.byContradiction fun c => ?_⟩
    have h1 : (N : Rat) ≤ n := Rat.natCast_le_natCast.2 hn
    have := Rat.mul_nonneg (show 0 ≤ (n : Rat) - N by grind) (Rat.le_of_lt e)
    have := Rat.mul_nonneg (show 0 ≤ 1 / ((n : Rat) + 1) - ε by grind) (show 0 ≤ (n : Rat) + 1 by have := Rat.natCast_nonneg (a := n); grind)
    have := pos n
    grind
  have ⟨q, hq⟩ := Classical.axiomOfChoice fun n : Nat => grid S x b hx hb _ (pos n).1
  have near (n m) : q n ≤ q m + 1 / ((m : Rat) + 1) := have ⟨y, hy, l⟩ := (hq n).2; ofRat_le.1 (by have := (hq m).1 y hy; grind)
  have close (ε : Rat) (e : 0 < ε) : ∃ N : Nat, 1 / ((N : Rat) + 1) < ε ∧ Ev fun n => q N - ε < q n ∧ q n < q N + ε :=
    have ⟨N, h⟩ := small ε e
    ⟨N, h N (Nat.le_refl N), N, fun n hn => by have := h n hn; have := h N (Nat.le_refl N); have := near n N; have := near N n; grind⟩
  refine ⟨mk ⟨q, fun ε e => have ⟨N, _, h⟩ := close ε e; ⟨q N, h⟩⟩, fun y => Quotient.inductionOn y fun a ha ε e => ?_,
    fun y => Quotient.inductionOn y fun a ha ε e => ?_⟩
  · have ⟨N, h1, h⟩ := close (ε/3) (by grind)
    exact (h.and ((hq N).1 _ ha (ε/3) (by grind))).mono (by simp only [const]; grind)
  · have ⟨N, h1, h⟩ := close (ε/3) (by grind)
    have ⟨z, hz, l⟩ := (hq N).2
    exact (h.and (IsPreorder.le_trans (ofRat (q N)) z (mk a) l (ha z hz) (ε/3) (by grind))).mono (by simp only [const]; grind)
end Real
end Spec
