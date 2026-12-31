/- Large whole numbers as packed polynomials: the operations of the program keep their error bounds. -/
import Program
section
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
theorem Bd.self {a : α} (h : 0 ≤ a) : Bd a a := by constructor <;> grind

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
end
section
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
theorem nc_zero : (nc 0 : α) = 0 := Ring.intCast_zero
theorem nc_one : (nc 1 : α) = 1 := Ring.intCast_one
theorem nc_pow (k : Nat) : (nc (2 ^ k) : α) = 2 ^ k := by unfold nc; rw [Int.natCast_pow]; exact cast_two_pow k
theorem Pn (s : Int) : (0:α) ≤ P s := lle (P_pos s)
theorem Bd.scale {x b : α} (h : Bd x b) {c : α} (hc : 0 ≤ c) : Bd (c * x) (c * b) := (Bd.self hc).mul h
end Cert
end
section
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-- 2^128, the size of one slot -/
local notation "𝔹" => 340282366920938463463374607431768211456
/-- 2^114, added to every signed coefficient -/
local notation "ℍ" => 20769187434139310514121985316880384

/-! ## signed lists -/
def pk : List Int → Int
  | [] => 0
  | a :: l => a + 𝔹 * pk l
def abL : List Int → Nat
  | [] => 0
  | a :: l => a.natAbs + abL l
def evl (w : Nat → α) : Nat → List Int → α
  | _, [] => 0
  | n, a :: l => (a : α) * w n + evl w (n + 1) l
/-- entries at positions that are not kept are 0 -/
def Sp (kp : Nat → Bool) : Nat → List Int → Prop
  | _, [] => True
  | n, a :: l => (kp n = false → a = 0) ∧ Sp kp (n + 1) l
def smL (x : Int) (l : List Int) : List Int := l.map (x * ·)
def adL : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: adL a b
def cvL : List Int → List Int → List Int
  | [], _ => []
  | x :: a, b => adL (smL x b) (0 :: cvL a b)

theorem pk_sm (x : Int) : ∀ l, pk (smL x l) = x * pk l
  | [] => by show (0:Int) = x * 0; grind
  | a :: l => by have := pk_sm x l; show x * a + 𝔹 * pk (smL x l) = x * (a + 𝔹 * pk l); rw [this]; grind
theorem pk_ad : ∀ a b, pk (adL a b) = pk a + pk b
  | [], b => by unfold adL; show _ = (0:Int) + _; omega
  | x :: a, [] => by unfold adL; show _ = _ + (0:Int); omega
  | x :: a, y :: b => by have := pk_ad a b; unfold adL; show x + y + 𝔹 * pk (adL a b) = (x + 𝔹 * pk a) + (y + 𝔹 * pk b); omega
theorem pk_cv : ∀ a b, pk (cvL a b) = pk a * pk b
  | [], b => by show (0:Int) = 0 * _; omega
  | x :: a, b => by
    unfold cvL; rw [pk_ad, pk_sm]; show x * pk b + (0 + 𝔹 * pk (cvL a b)) = (x + 𝔹 * pk a) * pk b; rw [pk_cv a b]; grind
theorem ab_sm (x : Int) : ∀ l, abL (smL x l) = x.natAbs * abL l
  | [] => rfl
  | a :: l => by have := ab_sm x l; show (x * a).natAbs + abL (smL x l) = _ * (_ + _); rw [this, Int.natAbs_mul, Nat.mul_add]
theorem ab_ad : ∀ a b, abL (adL a b) ≤ abL a + abL b
  | [], b => by unfold adL; show _ ≤ 0 + _; omega
  | x :: a, [] => by unfold adL; omega
  | x :: a, y :: b => by have := ab_ad a b; unfold adL; show (x + y).natAbs + abL (adL a b) ≤ (x.natAbs + abL a) + (y.natAbs + abL b); omega
theorem ab_cv : ∀ a b, abL (cvL a b) ≤ abL a * abL b
  | [], b => by unfold cvL; exact Nat.zero_le _
  | x :: a, b => by
    unfold cvL; have h := ab_ad (smL x b) (0 :: cvL a b); have h2 := ab_cv a b
    rw [ab_sm] at h
    have e : abL (0 :: cvL a b) = abL (cvL a b) := by show (0:Int).natAbs + _ = _; omega
    rw [e] at h; show _ ≤ (x.natAbs + abL a) * abL b; rw [Nat.add_mul]; omega
theorem len_ad : ∀ a b, (adL a b).length = max a.length b.length
  | [], b => by unfold adL; simp
  | x :: a, [] => by unfold adL; simp
  | x :: a, y :: b => by unfold adL; simp only [List.length_cons]; rw [len_ad]; omega
theorem len_sm (x : Int) (l) : (smL x l).length = l.length := by unfold smL; simp
theorem len_cv : ∀ a b, (cvL a b).length ≤ a.length + b.length
  | [], b => by unfold cvL; simp
  | x :: a, b => by unfold cvL; rw [len_ad, len_sm]; have := len_cv a b; simp only [List.length_cons]; omega
section
variable (w : Nat → α)
theorem ev_sm (x : Int) : ∀ n l, evl w n (smL x l) = (x : α) * evl w n l
  | _, [] => by show (0:α) = _ * 0; grind
  | n, a :: l => by
    have := ev_sm x (n + 1) l; show ((x * a : Int) : α) * w n + evl w (n + 1) (smL x l) = (x:α) * ((a:α) * w n + evl w (n + 1) l)
    rw [this, Ring.intCast_mul]; grind
theorem ev_ad : ∀ n a b, evl w n (adL a b) = evl w n a + evl w n b
  | n, [], b => by unfold adL; show _ = (0:α) + _; grind
  | n, x :: a, [] => by unfold adL; show _ = _ + (0:α); grind
  | n, x :: a, y :: b => by
    have := ev_ad (n + 1) a b; unfold adL
    show ((x + y : Int) : α) * w n + evl w (n + 1) (adL a b) = ((x:α) * w n + evl w (n + 1) a) + ((y:α) * w n + evl w (n + 1) b)
    rw [this, Ring.intCast_add]; grind
variable {kp : Nat → Bool}
theorem ev_shift (hw : ∀ i j, kp i = true → kp j = true → w (i + j) = w i * w j) {n : Nat} (hn : kp n = true) :
    ∀ m l, Sp kp m l → evl w (n + m) l = w n * evl w m l
  | _, [], _ => by show (0:α) = _ * 0; grind
  | m, a :: l, h => by
    have ih := ev_shift hw hn (m + 1) l h.2
    show (a:α) * w (n + m) + evl w (n + m + 1) l = w n * ((a:α) * w m + evl w (m + 1) l)
    rw [show n + m + 1 = n + (m + 1) by omega, ih]
    cases hm : kp m with
    | true => rw [hw n m hn hm]; grind
    | false => rw [h.1 hm, Ring.intCast_zero]; grind
theorem ev_cv (hw : ∀ i j, kp i = true → kp j = true → w (i + j) = w i * w j) {b : List Int} (hb : Sp kp 0 b) :
    ∀ n a, Sp kp n a → evl w n (cvL a b) = evl w n a * evl w 0 b
  | _, [], _ => by show (0:α) = 0 * _; grind
  | n, x :: a, h => by
    have ih := ev_cv hw hb (n + 1) a h.2
    unfold cvL; rw [ev_ad, ev_sm]
    show (x:α) * evl w n b + (((0:Int):α) * w n + evl w (n + 1) (cvL a b)) = ((x:α) * w n + evl w (n + 1) a) * evl w 0 b
    rw [ih, Ring.intCast_zero]
    cases hn : kp n with
    | true => have := ev_shift w hw hn 0 b hb; rw [Nat.add_zero] at this; rw [this]; grind
    | false => rw [h.1 hn, Ring.intCast_zero]; grind
theorem ev_bd (hw : ∀ i, Bd (w i) 1) : ∀ n l, Bd (evl w n l) (nc (abL l))
  | _, [] => by show Bd (0:α) (nc 0); rw [nc_zero]; exact Bd.zero
  | n, a :: l => by
    show Bd (_ + _) (nc (a.natAbs + abL l)); rw [nc_add]
    have := ((cast_abs (α := α) a).mul (hw n)).add (ev_bd hw (n + 1) l); exact this.mono (by unfold nc; grind)
end
theorem sp_ad {kp : Nat → Bool} : ∀ n a b, Sp kp n a → Sp kp n b → Sp kp n (adL a b)
  | n, [], b, _, h => by unfold adL; exact h
  | n, x :: a, [], h, _ => by unfold adL; exact h
  | n, x :: a, y :: b, h, k => by unfold adL; exact ⟨fun q => by rw [h.1 q, k.1 q]; rfl, sp_ad (n + 1) a b h.2 k.2⟩
theorem sp_sm {kp : Nat → Bool} (x : Int) : ∀ n l, Sp kp n l → Sp kp n (smL x l)
  | _, [], _ => trivial
  | n, a :: l, h => ⟨fun q => by show x * a = 0; rw [h.1 q]; omega, sp_sm x (n + 1) l h.2⟩
/-- zeros at the end -/
def zs (n : Nat) : List Int := List.replicate n 0
theorem zs_all (n : Nat) : ∀ x ∈ zs n, x = 0 := fun x h => (List.mem_replicate.mp h).2
theorem pk_z {z : List Int} (h : ∀ x ∈ z, x = 0) : ∀ l, pk (l ++ z) = pk l
  | [] => by
    show pk z = 0
    induction z with
    | nil => rfl
    | cons a z ih => show a + 𝔹 * pk z = 0; rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), h a (List.mem_cons_self ..)]; rfl
  | a :: l => by show a + 𝔹 * pk (l ++ z) = _; rw [pk_z h l]; rfl
theorem ab_z {z : List Int} (h : ∀ x ∈ z, x = 0) : ∀ l, abL (l ++ z) = abL l
  | [] => by
    show abL z = 0
    induction z with
    | nil => rfl
    | cons a z ih => show a.natAbs + abL z = 0; rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), h a (List.mem_cons_self ..)]; rfl
  | a :: l => by show a.natAbs + abL (l ++ z) = _; rw [ab_z h l]; rfl
theorem ev_z (w : Nat → α) {z : List Int} (h : ∀ x ∈ z, x = 0) : ∀ n l, evl w n (l ++ z) = evl w n l
  | n, [] => by
    show evl w n z = 0
    induction z generalizing n with
    | nil => rfl
    | cons a z ih =>
      show (a:α) * w n + evl w (n + 1) z = 0
      rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), h a (List.mem_cons_self ..), Ring.intCast_zero]; grind
  | n, a :: l => by show (a:α) * w n + evl w (n + 1) (l ++ z) = _; rw [ev_z w h (n + 1) l]; rfl
/-- small coefficients are determined by the packed number -/
theorem pk_inj : ∀ {a b : List Int}, a.length = b.length → abL a ≤ ℍ → abL b ≤ ℍ → pk a = pk b → a = b
  | [], [], _, _, _, _ => rfl
  | x :: a, y :: b, hl, ha, hb, h => by
    have h' : x + 𝔹 * pk a = y + 𝔹 * pk b := h
    have ha' : x.natAbs + abL a ≤ ℍ := ha
    have hb' : y.natAbs + abL b ≤ ℍ := hb
    have e : pk a = pk b := by omega
    have e2 : x = y := by omega
    rw [e2, pk_inj (by simpa using hl) (by omega) (by omega) e]

/-! ## natural numbers -/
def pn : List Nat → Nat
  | [] => 0
  | a :: l => a + 𝔹 * pn l
theorem land_step {x m y k : Nat} (hx : x < 𝔹) (hm : m < 𝔹) : (x + 𝔹 * y) &&& (m + 𝔹 * k) = (x &&& m) + 𝔹 * (y &&& k) := by
  have h1 := Nat.and_mod_two_pow (a := x + 𝔹 * y) (b := m + 𝔹 * k) (n := 128)
  have h2 := Nat.and_div_two_pow (a := x + 𝔹 * y) (b := m + 𝔹 * k) (n := 128)
  rw [show (2:Nat) ^ 128 = 𝔹 by decide] at h1 h2
  rw [show (x + 𝔹 * y) % 𝔹 = x by omega, show (m + 𝔹 * k) % 𝔹 = m by omega] at h1
  rw [show (x + 𝔹 * y) / 𝔹 = y by omega, show (m + 𝔹 * k) / 𝔹 = k by omega] at h2
  omega
section
universe z
variable {β : Type z}
theorem pn_land {f g : β → Nat} : ∀ {L : List β}, (∀ x ∈ L, f x < 𝔹) → (∀ x ∈ L, g x < 𝔹) →
    pn (L.map f) &&& pn (L.map g) = pn (L.map fun x => f x &&& g x)
  | [], _, _ => by show 0 &&& 0 = 0; decide
  | a :: L, h, k => by
    show (f a + 𝔹 * pn (L.map f)) &&& (g a + 𝔹 * pn (L.map g)) = (f a &&& g a) + 𝔹 * pn _
    rw [land_step (h a (List.mem_cons_self ..)) (k a (List.mem_cons_self ..)),
      pn_land (fun x hx => h x (List.mem_cons_of_mem _ hx)) (fun x hx => k x (List.mem_cons_of_mem _ hx))]
theorem pn_add (f g : β → Nat) : ∀ L : List β, pn (L.map f) + pn (L.map g) = pn (L.map fun x => f x + g x)
  | [] => rfl
  | a :: L => by have := pn_add f g L; show (f a + 𝔹 * pn (L.map f)) + (g a + 𝔹 * pn (L.map g)) = (f a + g a) + 𝔹 * pn _; omega
theorem pn_mul (k : Nat) (f : β → Nat) : ∀ L : List β, k * pn (L.map f) = pn (L.map fun x => k * f x)
  | [] => rfl
  | a :: L => by have := pn_mul k f L; show k * (f a + 𝔹 * pn (L.map f)) = k * f a + 𝔹 * pn _; rw [← this]; grind
theorem pn_congr {f g : β → Nat} : ∀ {L : List β}, (∀ x ∈ L, f x = g x) → pn (L.map f) = pn (L.map g)
  | [], _ => rfl
  | a :: L, h => by
    show f a + 𝔹 * pn (L.map f) = g a + 𝔹 * pn (L.map g)
    rw [h a (List.mem_cons_self ..), pn_congr (fun x hx => h x (List.mem_cons_of_mem _ hx))]
theorem pn_pk (f : β → Nat) (g : β → Int) (c : Nat) (d : β → Nat) : ∀ {L : List β}, (∀ x ∈ L, (f x : Int) = g x + d x) →
    ((pn (L.map f) : Nat) : Int) = pk (L.map g) + (pn (L.map d) : Nat)
  | [], _ => rfl
  | a :: L, h => by
    have h1 := h a (List.mem_cons_self ..)
    have := pn_pk f g c d (fun x hx => h x (List.mem_cons_of_mem _ hx))
    show ((f a + 𝔹 * pn (L.map f) : Nat) : Int) = (g a + 𝔹 * pk (L.map g)) + ((d a + 𝔹 * pn (L.map d) : Nat) : Int); omega
def sN : List Nat → Nat
  | [] => 0
  | a :: l => a + sN l
end
/-- the digit sum is the remainder modulo 2^128 - 1 -/
theorem pn_mod (l : List Nat) (h : sN l < 𝔹 - 1) : pn l % (𝔹 - 1) = sN l := by
  have : ∀ l, ∃ q, pn l = sN l + (𝔹 - 1) * q := by
    intro l; induction l with
    | nil => exact ⟨0, rfl⟩
    | cons a l ih => obtain ⟨q, hq⟩ := ih; refine ⟨pn l + q, ?_⟩; show a + 𝔹 * pn l = a + sN l + _; omega
  obtain ⟨q, hq⟩ := this l
  rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
theorem pn_digit : ∀ (l : List Nat) (i : Nat), (∀ x ∈ l, x < 𝔹) → pn l / 𝔹 ^ i % 𝔹 = l.getD i 0
  | [], i, _ => by show 0 / _ % _ = _; simp
  | a :: l, 0, h => by have := h a (List.mem_cons_self ..); show (a + 𝔹 * pn l) / 1 % 𝔹 = a; omega
  | a :: l, i + 1, h => by
    have h1 := h a (List.mem_cons_self ..)
    have := pn_digit l i (fun x hx => h x (List.mem_cons_of_mem _ hx))
    show (a + 𝔹 * pn l) / 𝔹 ^ (i + 1) % 𝔹 = l.getD i 0
    rw [Nat.pow_succ, Nat.mul_comm (𝔹 ^ i) 𝔹, ← Nat.div_div_eq_div_mul, show (a + 𝔹 * pn l) / 𝔹 = pn l by omega]; exact this
end Cert
end
section
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
local notation "𝔹" => 340282366920938463463374607431768211456
local notation "ℍ" => 20769187434139310514121985316880384

/-! ## the slots -/
def kl (kp : Nat → Bool) : Nat → Nat → List Nat
  | _, 0 => []
  | i, n + 1 => (if kp i then 1 else 0) :: kl kp (i + 1) n
/-- number of kept slots -/
def kc (kp : Nat → Bool) : Nat → Nat → Nat
  | _, 0 => 0
  | i, n + 1 => (if kp i then 1 else 0) + kc kp (i + 1) n
/-- the constants of l are right for the predicate kp; kept slots are below h, products of kept slots below n -/
structure LvOK (l : Lv) (kp : Nat → Bool) (h : Nat) : Prop where
  o1 : l.ones = pn (kl (fun _ => true) 0 l.n)
  o2 : l.ko = pn (kl kp 0 l.n)
  o3 : l.nk = kc kp 0 l.n
  o4 : ∀ i, kp i = true → i < h
  o5 : 2 * h ≤ l.n
def kp2 (i : Nat) : Bool := decide (i % 13 + i / 13 ≤ 6)
def kp3 (i : Nat) : Bool := decide (i % 13 + i / 13 % 13 ≤ 6 ∧ i / 169 ≤ 4)
theorem ok2 : LvOK L2 kp2 79 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun i h => by unfold kp2 at h; have := _root_.of_decide_eq_true h; omega, by decide⟩
set_option maxRecDepth 20000 in
theorem ok3 : LvOK L3 kp3 755 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun i h => by unfold kp3 at h; have := _root_.of_decide_eq_true h; omega, by decide⟩
/-- the coefficients with their positions -/
def ixl : Nat → List Int → List (Nat × Int)
  | _, [] => []
  | n, a :: l => (n, a) :: ixl (n + 1) l
theorem ixl_snd : ∀ n l, (ixl n l).map (fun x => x.2) = l
  | _, [] => rfl
  | n, a :: l => by show a :: _ = _; rw [ixl_snd (n + 1) l]
theorem ixl_kl (kp : Nat → Bool) : ∀ n l, (ixl n l).map (fun x => if kp x.1 then 1 else 0) = kl kp n l.length
  | _, [] => rfl
  | n, a :: l => by show _ :: _ = _; rw [ixl_kl kp (n + 1) l]; rfl
theorem ixl_ab : ∀ n l, ∀ x ∈ ixl n l, x.2.natAbs ≤ abL l
  | _, [], x, h => by cases h
  | n, a :: l, x, h => by
    show _ ≤ a.natAbs + abL l
    rcases List.mem_cons.mp h with rfl | h
    · show a.natAbs ≤ _; omega
    · have := ixl_ab (n + 1) l x h; omega
theorem abL_map {l : List (Nat × Int)} : sN (l.map fun x => x.2.natAbs) = abL (l.map fun x => x.2) := by
  induction l with
  | nil => rfl
  | cons a l ih => show _ + _ = _ + _; rw [ih]
/-! ## bits -/
theorem land_split {k x m y t : Nat} (hx : x < 2 ^ k) (hm : m < 2 ^ k) : (x + 2 ^ k * y) &&& (m + 2 ^ k * t) = (x &&& m) + 2 ^ k * (y &&& t) := by
  have h1 := Nat.and_mod_two_pow (a := x + 2 ^ k * y) (b := m + 2 ^ k * t) (n := k)
  have h2 := Nat.and_div_two_pow (a := x + 2 ^ k * y) (b := m + 2 ^ k * t) (n := k)
  have p := Nat.two_pow_pos k
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hm] at h1
  rw [Nat.add_mul_div_left _ _ p, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hm, Nat.zero_add, Nat.zero_add] at h2
  rw [← Nat.mod_add_div (_ &&& _) (2 ^ k), h1, h2]
theorem land_top {d : Nat} (h : d < 2 * ℍ) : d &&& ℍ = if ℍ ≤ d then ℍ else 0 := by
  have e : ℍ = 0 + 2 ^ 114 * 1 := by decide
  have := land_split (k := 114) (x := d % ℍ) (m := 0) (y := d / ℍ) (t := 1) (by have := Nat.mod_lt d (show ℍ > 0 by decide); omega) (by decide)
  rw [show d % ℍ + 2 ^ 114 * (d / ℍ) = d by omega, ← e, Nat.and_zero] at this
  rw [this]
  split
  · rw [show d / ℍ = 1 by omega]; decide
  · rw [show d / ℍ = 0 by omega]; decide
theorem land_low (d : Nat) : d &&& (ℍ - 1) = d % ℍ := by
  have := Nat.and_two_pow_sub_one_eq_mod d 114; rwa [show (2:Nat) ^ 114 = ℍ by decide] at this
theorem land_full {d : Nat} (h : d < 𝔹) : d &&& (𝔹 - 1) = d := by
  have := Nat.and_two_pow_sub_one_eq_mod d 128; rw [show (2:Nat) ^ 128 = 𝔹 by decide, Nat.mod_eq_of_lt h] at this; exact this
theorem land_high {d : Nat} (h : d < 𝔹) : d &&& (𝔹 - 2 ^ 40) = 2 ^ 40 * (d / 2 ^ 40) := by
  have := land_split (k := 40) (x := d % 2 ^ 40) (m := 0) (y := d / 2 ^ 40) (t := 2 ^ 88 - 1) (by omega) (by decide)
  rw [show d % 2 ^ 40 + 2 ^ 40 * (d / 2 ^ 40) = d by omega, show 0 + 2 ^ 40 * (2 ^ 88 - 1) = 𝔹 - 2 ^ 40 by decide, Nat.and_zero, Nat.zero_add,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)] at this
  exact this
/-! ## the normalisation -/
section
variable {l : Lv} {kp : Nat → Bool} {h : Nat} (ok : LvOK l kp h) {t : List Int} (hl : t.length = l.n)
include ok hl
theorem ones_eq : l.ones = pn ((ixl 0 t).map fun _ => 1) := by
  rw [ok.o1, ← hl, ← ixl_kl]; rfl
theorem ko_eq : l.ko = pn ((ixl 0 t).map fun x => if kp x.1 then 1 else 0) := by rw [ok.o2, ← hl, ← ixl_kl]
variable (hs : abL t < ℍ)
include hs
/-- the slot a + 2^114 -/
def dg (x : Nat × Int) : Nat := (x.2 + ℍ).toNat
omit ok hl in
theorem dg_lt : ∀ x ∈ ixl 0 t, dg x < 2 * ℍ ∧ (dg x : Int) = x.2 + ℍ := fun x hx => by
  have := ixl_ab 0 t x hx; unfold dg; omega
theorem T_eq : (pk t + (l.H : Nat)).toNat = pn ((ixl 0 t).map dg) := by
  have := pn_pk dg (fun x => x.2) 0 (fun _ => ℍ) (L := ixl 0 t) (fun x hx => (dg_lt hs x hx).2)
  rw [ixl_snd] at this
  have e : l.H = pn ((ixl 0 t).map fun _ => ℍ) := by
    unfold Lv.H; rw [ones_eq ok hl, Nat.shiftLeft_eq, Nat.mul_comm, pn_mul]
  rw [e]; omega
theorem abs_eq : absP l (pn ((ixl 0 t).map dg)) = pn ((ixl 0 t).map fun x => x.2.natAbs) := by
  have D := fun x hx => dg_lt hs x hx
  have eH : l.H = pn ((ixl 0 t).map fun _ => ℍ) := by
    unfold Lv.H; rw [ones_eq ok hl, Nat.shiftLeft_eq, Nat.mul_comm, pn_mul]
  have eL : l.LM = pn ((ixl 0 t).map fun _ => ℍ - 1) := by
    unfold Lv.LM; rw [ones_eq ok hl, Nat.mul_comm, pn_mul]
  have e1 : pn ((ixl 0 t).map dg) &&& l.H = pn ((ixl 0 t).map fun x => if x.2 < 0 then 0 else ℍ) := by
    rw [eH, pn_land (fun x hx => by have := (D x hx).1; omega) (fun _ _ => by decide)]
    refine pn_congr fun x hx => ?_
    obtain ⟨a, b⟩ := D x hx
    rw [land_top a]; by_cases c : x.2 < 0
    · rw [ite_eq_left c, ite_eq_right (by omega)]
    · rw [ite_eq_right c, ite_eq_left (by omega)]
  have e2 : l.H - (pn ((ixl 0 t).map dg) &&& l.H) = ℍ * pn ((ixl 0 t).map fun x => if x.2 < 0 then 1 else 0) := by
    rw [e1]
    have := pn_add (fun x : Nat × Int => if x.2 < 0 then 0 else ℍ) (fun x => ℍ * if x.2 < 0 then 1 else 0) (ixl 0 t)
    have c1 : pn ((ixl 0 t).map fun x => (if x.2 < 0 then 0 else ℍ) + ℍ * if x.2 < 0 then 1 else 0) = pn ((ixl 0 t).map fun _ => ℍ) :=
      pn_congr fun x _ => by split <;> rfl
    rw [c1, ← eH, ← pn_mul] at this; omega
  have e3 : (l.H - (pn ((ixl 0 t).map dg) &&& l.H)) - (l.H - (pn ((ixl 0 t).map dg) &&& l.H)) >>> 114 = pn ((ixl 0 t).map fun x => if x.2 < 0 then ℍ - 1 else 0) := by
    rw [e2, Nat.shiftRight_eq_div_pow, show (2:Nat) ^ 114 = ℍ by decide, Nat.mul_div_cancel_left _ (by decide)]
    have := pn_mul (ℍ - 1) (fun x : Nat × Int => if x.2 < 0 then 1 else 0) (ixl 0 t)
    have c1 : pn ((ixl 0 t).map fun x => (ℍ - 1) * if x.2 < 0 then 1 else 0) = pn ((ixl 0 t).map fun x => if x.2 < 0 then ℍ - 1 else 0) :=
      pn_congr fun x _ => by split <;> rfl
    rw [c1] at this; omega
  have e4 : pn ((ixl 0 t).map dg) &&& pn ((ixl 0 t).map fun x => if x.2 < 0 then ℍ - 1 else 0) = pn ((ixl 0 t).map fun x => if x.2 < 0 then dg x else 0) := by
    rw [pn_land (fun x hx => by have := (D x hx).1; omega) (fun x _ => by split <;> decide)]
    refine pn_congr fun x hx => ?_
    obtain ⟨a, b⟩ := D x hx
    by_cases c : x.2 < 0
    · rw [ite_eq_left c, ite_eq_left c, land_low, Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right c, ite_eq_right c, Nat.and_zero]
  have e5 : pn ((ixl 0 t).map dg) &&& l.LM = pn ((ixl 0 t).map fun x => dg x % ℍ) := by
    rw [eL, pn_land (fun x hx => by have := (D x hx).1; omega) (fun _ _ => by decide)]
    exact pn_congr fun x hx => land_low _
  unfold absP; simp only
  rw [e3, e4, e5, e2, pn_mul, pn_mul, pn_add]
  have := pn_add (fun x : Nat × Int => x.2.natAbs) (fun x => 2 * if x.2 < 0 then dg x else 0) (ixl 0 t)
  have c1 : pn ((ixl 0 t).map fun x => x.2.natAbs + 2 * if x.2 < 0 then dg x else 0) = pn ((ixl 0 t).map fun x => dg x % ℍ + ℍ * if x.2 < 0 then 1 else 0) :=
    pn_congr fun x hx => by obtain ⟨a, b⟩ := D x hx; have := ixl_ab 0 t x hx; split <;> omega
  rw [c1] at this; omega
end
/-- the new coefficient of a slot -/
def nw (kp : Nat → Bool) (x : Nat × Int) : Int := if kp x.1 then x.2 / 2 ^ 40 else 0
theorem sN_split (kp : Nat → Bool) : ∀ L : List (Nat × Int), sN (L.map fun x => if kp x.1 then x.2.natAbs else 0) + sN (L.map fun x => if kp x.1 then 0 else x.2.natAbs) = sN (L.map fun x => x.2.natAbs)
  | [] => rfl
  | a :: L => by
    have := sN_split kp L
    show ((if kp a.1 then a.2.natAbs else 0) + _) + ((if kp a.1 then 0 else a.2.natAbs) + _) = a.2.natAbs + _; split <;> omega
theorem nw_ab (kp : Nat → Bool) : ∀ n t, 2 ^ 40 * abL ((ixl n t).map (nw kp)) ≤ sN ((ixl n t).map fun x => if kp x.1 then x.2.natAbs else 0) + 2 ^ 40 * kc kp n t.length
  | _, [] => by show 0 ≤ _; omega
  | n, a :: t => by
    have := nw_ab kp (n + 1) t
    show 2 ^ 40 * ((nw kp (n, a)).natAbs + abL _) ≤ ((if kp n then a.natAbs else 0) + sN _) + 2 ^ 40 * ((if kp n then 1 else 0) + kc kp (n + 1) t.length)
    unfold nw at *; simp only at *; split <;> omega
theorem nw_sp (kp : Nat → Bool) : ∀ n t, Sp kp n ((ixl n t).map (nw kp))
  | _, [] => trivial
  | n, a :: t => ⟨fun q => by unfold nw; simp only [q]; rfl, nw_sp kp (n + 1) t⟩
theorem nw_ev (w : Nat → α) (hw : ∀ i, Bd (w i) 1) (kp : Nat → Bool) : ∀ n t, Bd (evl w n t - nc (2 ^ 40) * evl w n ((ixl n t).map (nw kp)))
    (nc (sN ((ixl n t).map fun x => if kp x.1 then 0 else x.2.natAbs)) + nc (2 ^ 40 * kc kp n t.length))
  | _, [] => by show Bd ((0:α) - _ * 0) (nc 0 + nc 0); rw [nc_zero]; constructor <;> grind
  | n, a :: t => by
    have ih := nw_ev w hw kp (n + 1) t
    show Bd (((a:α) * w n + evl w (n + 1) t) - nc (2 ^ 40) * (((nw kp (n, a) : Int) : α) * w n + evl w (n + 1) ((ixl (n + 1) t).map (nw kp))))
      (nc ((if kp n then 0 else a.natAbs) + sN ((ixl (n + 1) t).map fun x => if kp x.1 then 0 else x.2.natAbs)) + nc (2 ^ 40 * ((if kp n then 1 else 0) + kc kp (n + 1) t.length)))
    have B : Bd ((a:α) - nc (2 ^ 40) * ((nw kp (n, a) : Int) : α)) (nc (if kp n then 0 else a.natAbs) + nc (2 ^ 40 * if kp n then 1 else 0)) := by
      unfold nw; simp only
      cases kp n with
      | true =>
        simp only [ite_true]; unfold nc; rw [← Ring.intCast_mul, ← Ring.intCast_sub, ← Ring.intCast_add]
        exact (cast_abs _).mono (cast_le (by omega))
      | false =>
        simp only [Bool.false_eq_true, ite_false]; rw [Ring.intCast_zero, nc_zero]
        have := cast_abs (α := α) a; unfold nc at *
        rw [show (a:α) - ((2 ^ 40 : Nat) : Int) * 0 = a by grind]; exact this.mono (by grind)
    have := (B.mul (hw n)).add ih
    rw [nc_add, Nat.mul_add, nc_add]
    refine Bd.mono (by
      rw [show ∀ a w1 E q b E' : α, (a * w1 + E) - q * (b * w1 + E') = (a - q * b) * w1 + (E - q * E') by intros; grind]; exact this) (by grind)
/-- `norm` keeps the enclosure -/
theorem norm_sound {l : Lv} {kp : Nat → Bool} {h : Nat} (ok : LvOK l kp h) {t : List Int} (hl : t.length = l.n) (hs : abL t < ℍ) (e : Nat) :
    ∃ a : List Int, a.length = l.n ∧ Sp kp 0 a ∧ pk a = (norm l (pk t) e).c ∧ abL a ≤ (norm l (pk t) e).m ∧
      ∀ (w : Nat → α), (∀ i, Bd (w i) 1) → ∀ x : α, Bd (nc (2 ^ 40) * nc (2 ^ 40) * x - evl w 0 t) (nc e) →
        Bd (nc (2 ^ 40) * x - evl w 0 a) (nc (norm l (pk t) e).e) := by
  have D := fun x hx => dg_lt hs x hx
  have eT := T_eq ok hl hs; have eA := abs_eq ok hl hs
  have Q : sN ((ixl 0 t).map fun x => x.2.natAbs) = abL t := by rw [abL_map, ixl_snd]
  have S0 := sN_split kp (ixl 0 t)
  have eK : absP l (pn ((ixl 0 t).map dg)) &&& l.K = pn ((ixl 0 t).map fun x => if kp x.1 then x.2.natAbs else 0) := by
    have : l.K = pn ((ixl 0 t).map fun x => if kp x.1 then 𝔹 - 1 else 0) := by
      unfold Lv.K; rw [ko_eq ok hl, Nat.mul_comm, pn_mul]; exact pn_congr fun x _ => by (split <;> rfl)
    rw [eA, this, pn_land (fun x hx => by have := ixl_ab 0 t x hx; omega) (fun x _ => by split <;> decide)]
    refine pn_congr fun x hx => ?_
    have := ixl_ab 0 t x hx
    split
    · exact land_full (by omega)
    · exact Nat.and_zero _
  have ek : (absP l (pn ((ixl 0 t).map dg)) &&& l.K) % (2 ^ 128 - 1) = sN ((ixl 0 t).map fun x => if kp x.1 then x.2.natAbs else 0) := by
    rw [eK, show (2:Nat) ^ 128 - 1 = 𝔹 - 1 by decide]; exact pn_mod _ (by omega)
  have ea : absP l (pn ((ixl 0 t).map dg)) % (2 ^ 128 - 1) = abL t := by
    rw [eA, show (2:Nat) ^ 128 - 1 = 𝔹 - 1 by decide, ← Q]; exact pn_mod _ (by omega)
  have ec : (((pn ((ixl 0 t).map dg) &&& l.KH) >>> 40 : Nat) : Int) - (l.kb : Nat) = pk ((ixl 0 t).map (nw kp)) := by
    have e1 : l.KH = pn ((ixl 0 t).map fun x => if kp x.1 then 𝔹 - 2 ^ 40 else 0) := by
      unfold Lv.KH; rw [ko_eq ok hl, Nat.mul_comm, pn_mul]; exact pn_congr fun x _ => by (split <;> rfl)
    have e2 : l.kb = pn ((ixl 0 t).map fun x => if kp x.1 then 2 ^ 74 else 0) := by
      unfold Lv.kb; rw [ko_eq ok hl, Nat.shiftLeft_eq, Nat.mul_comm, pn_mul]; exact pn_congr fun x _ => by (split <;> rfl)
    have e3 : pn ((ixl 0 t).map dg) &&& l.KH = 2 ^ 40 * pn ((ixl 0 t).map fun x => if kp x.1 then dg x / 2 ^ 40 else 0) := by
      rw [e1, pn_land (fun x hx => by have := (D x hx).1; omega) (fun x _ => by split <;> decide), pn_mul]
      refine pn_congr fun x hx => ?_
      split
      · exact land_high (by have := (D x hx).1; omega)
      · exact Nat.and_zero _
    rw [e3, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by decide), e2]
    have := pn_pk (fun x => if kp x.1 then dg x / 2 ^ 40 else 0) (nw kp) 0 (fun x => if kp x.1 then 2 ^ 74 else 0) (L := ixl 0 t) (fun x hx => by
      have := (D x hx).2; unfold nw; split <;> omega)
    omega
  have ln : ((ixl 0 t).map (nw kp)).length = l.n := by
    have : ∀ n t, (ixl n t).length = t.length := fun n t => by
      have := congrArg List.length (ixl_snd n t); rwa [List.length_map] at this
    rw [List.length_map, this, hl]
  have NA := nw_ab kp 0 t
  rw [hl, ← ok.o3] at NA
  unfold norm; simp only
  rw [eT, ek, ea, ec]
  refine ⟨_, ln, nw_sp kp 0 t, rfl, by omega, fun w hw x B => ?_⟩
  have B2 := B.add (nw_ev w hw kp 0 t)
  rw [hl, ← ok.o3, show ∀ q x E A : α, q * q * x - E + (E - q * A) = q * (q * x - A) by intros; grind] at B2
  generalize evl w 0 ((ixl 0 t).map (nw kp)) = A at *
  generalize sN ((ixl 0 t).map fun x => if kp x.1 then 0 else x.2.natAbs) = r at *
  rw [show abL t - sN ((ixl 0 t).map fun x => if kp x.1 then x.2.natAbs else 0) = r by omega]
  rw [← nc_add, ← nc_add] at B2
  have qp : (0:α) < nc (2 ^ 40) := by rw [nc_pow]; exact pow_ps two_pos 40
  have B3 := B2.mono (nc_le (show e + (r + 2 ^ 40 * l.nk) ≤ 2 ^ 40 * ((e + r) / 2 ^ 40 + 1 + l.nk) by omega))
  rw [nc_mul] at B3
  obtain ⟨b1, b2⟩ := B3
  constructor
  · exact le_of_mul_le (c := nc (2 ^ 40)) (by grind) qp
  · exact le_of_mul_le (c := nc (2 ^ 40)) (by grind) qp
end Cert
end
section
namespace Cert
theorem norm2_eq (c : Int) (e : Nat) : norm2 c e = norm L2 c e := rfl
theorem q1_eq (a0 b0 : F) : q1 a0 b0 = sop L2 [(a0, b0)] := by
  unfold q1 sop; rw [norm2_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
theorem q2_eq (a0 b0 a1 b1 : F) : q2 a0 b0 a1 b1 = sop L2 [(a0, b0), (a1, b1)] := by
  unfold q2 sop; rw [norm2_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
theorem q3_eq (a0 b0 a1 b1 a2 b2 : F) : q3 a0 b0 a1 b1 a2 b2 = sop L2 [(a0, b0), (a1, b1), (a2, b2)] := by
  unfold q3 sop; rw [norm2_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
theorem q4_eq (a0 b0 a1 b1 a2 b2 a3 b3 : F) : q4 a0 b0 a1 b1 a2 b2 a3 b3 = sop L2 [(a0, b0), (a1, b1), (a2, b2), (a3, b3)] := by
  unfold q4 sop; rw [norm2_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
theorem norm3_eq (c : Int) (e : Nat) : norm3 c e = norm L3 c e := rfl
theorem t1_eq (a0 b0 : F) : t1 a0 b0 = sop L3 [(a0, b0)] := by
  unfold t1 sop; rw [norm3_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
theorem t2_eq (a0 b0 a1 b1 : F) : t2 a0 b0 a1 b1 = sop L3 [(a0, b0), (a1, b1)] := by
  unfold t2 sop; rw [norm3_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
theorem t3_eq (a0 b0 a1 b1 a2 b2 : F) : t3 a0 b0 a1 b1 a2 b2 = sop L3 [(a0, b0), (a1, b1), (a2, b2)] := by
  unfold t3 sop; rw [norm3_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
theorem t4_eq (a0 b0 a1 b1 a2 b2 a3 b3 : F) : t4 a0 b0 a1 b1 a2 b2 a3 b3 = sop L3 [(a0, b0), (a1, b1), (a2, b2), (a3, b3)] := by
  unfold t4 sop; rw [norm3_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
theorem t5_eq (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : F) : t5 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 = sop L3 [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4)] := by
  unfold t5 sop; rw [norm3_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
theorem t6_eq (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : F) : t6 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 = sop L3 [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5)] := by
  unfold t6 sop; rw [norm3_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
end Cert
end
section
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
local notation "ℍ" => 20769187434139310514121985316880384

/-- 2^40 -/
def QQ : α := nc (2 ^ 40)
theorem QQ_pos : (0:α) < QQ := by unfold QQ; rw [nc_pow]; exact pow_ps two_pos 40
/-- monomial values that multiply correctly on kept slots -/
structure Wt (kp : Nat → Bool) (w : Nat → α) : Prop where
  b : ∀ i, Bd (w i) 1
  m : ∀ i j, kp i = true → kp j = true → w (i + j) = w i * w j
/-- the coefficient list of the model t is a -/
structure Rp (kp : Nat → Bool) (h : Nat) (t : F) (a : List Int) : Prop where
  l : a.length ≤ h
  s : Sp kp 0 a
  c : pk a = t.c
  m : abL a ≤ t.m
/-- the model t encloses the value x -/
def Enc (kp : Nat → Bool) (h : Nat) (w : Nat → α) (t : F) (x : α) : Prop :=
  t.m < ℍ → ∃ a, Rp kp h t a ∧ Bd (QQ * x - evl w 0 a) (nc t.e)
section
variable {kp : Nat → Bool} {h : Nat} {w : Nat → α}
theorem Enc.sup (hw : ∀ i, Bd (w i) 1) {t : F} {x : α} (H : Enc kp h w t x) (hm : t.m < ℍ) : Bd (QQ * x) (nc (t.m + t.e)) := by
  obtain ⟨a, r, b⟩ := H hm
  have := b.add (ev_bd w hw 0 a)
  rw [show QQ * x - evl w 0 a + evl w 0 a = QQ * x by grind, ← nc_add] at this
  exact this.mono (nc_le (by have := r.m; omega))
theorem bad_enc (x : α) : Enc kp h w bad x := fun q => absurd q (by decide)
theorem Enc.add {a b : F} {x y : α} (H : Enc kp h w a x) (K : Enc kp h w b y) : Enc kp h w (a.add b) (x + y) := by
  intro q
  have q : a.m + b.m < ℍ := q
  obtain ⟨p, r, e⟩ := H (by omega); obtain ⟨p', r', e'⟩ := K (by omega)
  refine ⟨adL p p', ⟨by rw [len_ad]; have := r.l; have := r'.l; omega, sp_ad 0 _ _ r.s r'.s, by rw [pk_ad, r.c, r'.c]; rfl, ?_⟩, ?_⟩
  · have := ab_ad p p'; have := r.m; have := r'.m; show _ ≤ a.m + b.m; omega
  · have := e.add e'; rw [ev_ad]; show Bd _ (nc (a.e + b.e)); rw [nc_add]
    rw [show QQ * (x + y) - (evl w 0 p + evl w 0 p') = QQ * x - evl w 0 p + (QQ * y - evl w 0 p') by grind]; exact this
theorem Enc.zm {a : F} {x : α} (H : Enc kp h w a x) (k : Int) : Enc kp h w (a.zm k) (x * (k : α)) := by
  intro q
  have q : a.m * k.natAbs < ℍ := q
  by_cases k0 : k = 0
  · refine ⟨[], ⟨Nat.zero_le _, trivial, by subst k0; show (0:Int) = a.c * 0; omega, Nat.zero_le _⟩, ?_⟩
    subst k0; rw [Ring.intCast_zero]; show Bd (_ - (0:α)) (nc (a.e * 0)); rw [Nat.mul_zero, nc_zero]; constructor <;> grind
  obtain ⟨p, r, e⟩ := H (by have := Nat.le_mul_of_pos_right a.m (show 0 < k.natAbs by omega); omega)
  refine ⟨smL k p, ⟨by rw [len_sm]; exact r.l, sp_sm k 0 _ r.s, by rw [pk_sm, r.c, Int.mul_comm]; rfl, ?_⟩, ?_⟩
  · rw [ab_sm, Nat.mul_comm]; exact Nat.mul_le_mul_right _ r.m
  · have := e.mul (cast_abs (α := α) k); rw [ev_sm]; show Bd _ (nc (a.e * k.natAbs)); rw [nc_mul]
    rw [show QQ * (x * (k:α)) - (k:α) * evl w 0 p = (QQ * x - evl w 0 p) * (k:α) by grind]; exact this
theorem Enc.neg {a : F} {x : α} (H : Enc kp h w a x) : Enc kp h w a.neg (-x) := by
  have := H.zm (-1)
  have e : a.zm (-1) = a.neg := by unfold F.zm F.neg; congr 1; show a.c * -1 = -a.c; omega; show a.m * 1 = a.m; omega; show a.e * 1 = a.e; omega
  rw [e, show x * (((-1:Int)) : α) = -x by rw [Ring.intCast_neg, Ring.intCast_one]; grind] at this; exact this
theorem Enc.sub {a b : F} {x y : α} (H : Enc kp h w a x) (K : Enc kp h w b y) : Enc kp h w (a.sub b) (x - y) := by
  have := H.add K.neg
  rw [show x + -y = x - y by grind] at this
  have e : a.add b.neg = a.sub b := by unfold F.add F.sub F.neg; congr 1
  rwa [e] at this
/-- a constant -/
theorem cst_one (k0 : kp 0 = true) (h0 : 0 < h) (w0 : w 0 = 1) {n j : Int} : Enc kp h w (F.cst n j) ((n : α) * P j) := by
  unfold F.cst
  cases hc : (decide (0 ≤ j) && decide (j ≤ 40)) with
  | false => exact bad_enc _
  | true =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    intro q
    refine ⟨[n * 2 ^ (40 - j).toNat], ⟨h0, ⟨fun q => (by rw [k0] at q; cases q), trivial⟩, ?_, ?_⟩, ?_⟩
    · show _ + _ * (0:Int) = n * _; omega
    · show (n * 2 ^ (40 - j).toNat).natAbs + 0 ≤ n.natAbs * 2 ^ (40 - j).toNat
      rw [Int.natAbs_mul, Int.natAbs_pow]; exact Nat.le_refl _
    · show Bd (_ - (((n * 2 ^ (40 - j).toNat : Int) : α) * w 0 + 0)) (nc 0)
      have e : (P j : α) * QQ = 2 ^ (40 - j).toNat := by
        unfold QQ; rw [nc_pow, ← P_neg_nat, ← P_neg_nat, ← P_add]; congr 1; omega
      rw [w0, nc_zero, Ring.intCast_mul, cast_two_pow, ← e]; constructor <;> grind
/-- pairs of models enclosing pairs of values with sum of products z -/
inductive PR (kp : Nat → Bool) (h : Nat) (w : Nat → α) : List (F × F) → α → Prop
  | nil : PR kp h w [] 0
  | cons {a b x y ps z} : Enc kp h w a x → Enc kp h w b y → PR kp h w ps z → PR kp h w ((a, b) :: ps) (x * y + z)
theorem sq_lt {a b : Nat} (h : (a + 1) * (b + 1) < ℍ) : a < ℍ ∧ b < ℍ := by
  have := Nat.le_mul_of_pos_right (a + 1) (show 0 < b + 1 by omega); have := Nat.le_mul_of_pos_left (b + 1) (show 0 < a + 1 by omega); omega
theorem pr_sound (hw : Wt kp w) {ps : List (F × F)} {z : α} (H : PR kp h w ps z) (q : sm_ ps < ℍ) :
    ∃ t, t.length ≤ 2 * h ∧ pk t = sc_ ps ∧ abL t ≤ sm_ ps ∧ Bd (QQ * QQ * z - evl w 0 t) (nc (se_ ps)) := by
  induction H with
  | nil => exact ⟨[], Nat.zero_le _, rfl, Nat.le_refl _, by show Bd (_ * 0 - (0:α)) (nc 0); rw [nc_zero]; constructor <;> grind⟩
  | @cons a b x y ps z ha hb hp ih =>
    have q : (a.m + 1) * (b.m + 1) + sm_ ps < ℍ := q
    obtain ⟨t, t1, t2, t3, t4⟩ := ih (by omega)
    obtain ⟨a0, b0⟩ := sq_lt (a := a.m) (b := b.m) (by omega)
    obtain ⟨p, r, e⟩ := ha a0; obtain ⟨p', r', e'⟩ := hb b0
    refine ⟨adL (cvL p p') t, ?_, ?_, ?_, ?_⟩
    · rw [len_ad]; have := len_cv p p'; have := r.l; have := r'.l; omega
    · rw [pk_ad, pk_cv, r.c, r'.c, t2]; rfl
    · have h1 := ab_ad (cvL p p') t; have h2 := ab_cv p p'; have h3 := Nat.mul_le_mul r.m r'.m
      have h4 : a.m * b.m ≤ (a.m + 1) * (b.m + 1) := Nat.mul_le_mul (by omega) (by omega)
      show _ ≤ (a.m + 1) * (b.m + 1) + sm_ ps; omega
    · rw [ev_ad, ev_cv w hw.m r'.s 0 p r.s]
      show Bd _ (nc (a.m * b.e + b.m * a.e + a.e * b.e + se_ ps))
      rw [nc_add, nc_add, nc_add, nc_mul, nc_mul, nc_mul]
      have s1 := (ev_bd w hw.b 0 p).mono (nc_le r.m); have s2 := (ev_bd w hw.b 0 p').mono (nc_le r'.m)
      have := (((s1.mul e').add (s2.mul e)).add (e.mul e')).add t4
      generalize evl w 0 p = A at *; generalize evl w 0 p' = B at *; generalize evl w 0 t = C at *
      rw [show A * (QQ * y - B) + B * (QQ * x - A) + (QQ * x - A) * (QQ * y - B) + (QQ * QQ * z - C) = QQ * QQ * (x * y + z) - (A * B + C) by grind] at this
      exact this
theorem sp_drop : ∀ (k n : Nat) (a : List Int), Sp kp n a → Sp kp (n + k) (a.drop k)
  | 0, n, a, H => H
  | k + 1, n, [], H => trivial
  | k + 1, n, x :: a, H => by have := sp_drop k (n + 1) a H.2; rw [show n + (k + 1) = n + 1 + k by omega]; exact this
theorem sp_zero : ∀ (n : Nat) (a : List Int), (∀ i, n ≤ i → kp i = false) → Sp kp n a → ∀ x ∈ a, x = 0
  | _, [], _, _, x, hx => by cases hx
  | n, y :: a, q, H, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact H.1 (q n (Nat.le_refl _))
    · exact sp_zero (n + 1) a (fun i hi => q i (by omega)) H.2 x hx
theorem sp_take : ∀ (k n : Nat) (a : List Int), Sp kp n a → Sp kp n (a.take k)
  | 0, n, a, H => trivial
  | k + 1, n, [], H => trivial
  | k + 1, n, x :: a, H => ⟨H.1, sp_take k (n + 1) a H.2⟩
theorem sop_sound {l : Lv} (ok : LvOK l kp h) (hw : Wt kp w) {ps : List (F × F)} {z : α} (H : PR kp h w ps z) : Enc kp h w (sop l ps) z := by
  unfold sop
  cases hc : Nat.blt (sm_ ps) (2 ^ 114) with
  | false => exact bad_enc _
  | true =>
    have q : sm_ ps < 2 ^ 114 := by rw [← Nat.blt_eq]; exact hc
    obtain ⟨t, t1, t2, t3, t4⟩ := pr_sound hw H q
    have o5 := ok.o5
    have Z := zs_all (l.n - t.length)
    obtain ⟨a, a1, a2, a3, a4, a5⟩ := norm_sound (α := α) ok (t := t ++ zs (l.n - t.length)) (by unfold zs; simp; omega) (by rw [ab_z Z]; omega) (se_ ps)
    rw [pk_z Z, t2] at a3 a4 a5
    have B := a5 w hw.b z (by rw [ev_z w Z]; exact t4)
    have dz := sp_zero (0 + h) (a.drop h) (fun i hi => by cases hk : kp i with | false => rfl | true => have := ok.o4 i hk; omega) (sp_drop h 0 a a2)
    intro _
    rw [← List.take_append_drop h a] at a3 a4 B
    rw [pk_z dz] at a3; rw [ab_z dz] at a4; rw [ev_z w dz] at B
    exact ⟨a.take h, ⟨by rw [List.length_take]; omega, sp_take h 0 a a2, a3, a4⟩, B⟩
end
/-! ## the two kinds of models -/
def mo (u v σ : α) (i : Nat) : α := u ^ (i % 13) * v ^ (i / 13 % 13) * σ ^ (i / 169)
theorem mo_bd {u v σ : α} (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1) (i : Nat) : Bd (mo u v σ i) 1 := by
  have := ((hu.pow1 (i % 13)).mul (hv.pow1 (i / 13 % 13))).mul (hs.pow1 (i / 169)); rw [Semiring.mul_one, Semiring.mul_one] at this; exact this
theorem mo_mul (u v σ : α) {i j : Nat} (h1 : i % 13 + i / 13 % 13 ≤ 6) (h2 : j % 13 + j / 13 % 13 ≤ 6) : mo u v σ (i + j) = mo u v σ i * mo u v σ j := by
  unfold mo
  rw [show (i + j) % 13 = i % 13 + j % 13 by omega, show (i + j) / 13 % 13 = i / 13 % 13 + j / 13 % 13 by rw [show (i + j) / 13 = i / 13 + j / 13 by omega]; omega, show (i + j) / 169 = i / 169 + j / 169 by omega,
    Semiring.pow_add, Semiring.pow_add, Semiring.pow_add]; grind
theorem mo_0 (u v σ : α) : mo u v σ 0 = 1 := by
  unfold mo; show u ^ 0 * v ^ 0 * σ ^ 0 = 1; rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.pow_zero]; grind
theorem k2 {i : Nat} (h : kp2 i = true) : i % 13 + i / 13 ≤ 6 := by unfold kp2 at h; exact _root_.of_decide_eq_true h
theorem k3 {i : Nat} (h : kp3 i = true) : i % 13 + i / 13 % 13 ≤ 6 ∧ i / 169 ≤ 4 := by unfold kp3 at h; exact _root_.of_decide_eq_true h
theorem wt2 {u v : α} (hu : Bd u 1) (hv : Bd v 1) : Wt kp2 (mo u v 0) :=
  ⟨mo_bd hu hv (Bd.zero.mono OrderedRing.zero_le_one), fun i j h1 h2 => mo_mul u v 0 (by have := k2 h1; omega) (by have := k2 h2; omega)⟩
theorem wt3 {u v σ : α} (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1) : Wt kp3 (mo u v σ) :=
  ⟨mo_bd hu hv hs, fun i j h1 h2 => mo_mul u v σ (k3 h1).1 (k3 h2).1⟩
/-- enclosures by functions of (u,v), and of (u,v,σ) -/
def En (u v : α) (t : F) (x : α) : Prop := Enc kp2 79 (mo u v 0) t x
def E3 (u v σ : α) (t : F) (x : α) : Prop := Enc kp3 755 (mo u v σ) t x
theorem ev_2 (u v σ : α) : ∀ n a, Sp kp2 n a → evl (mo u v σ) n a = evl (mo u v 0) n a
  | _, [], _ => rfl
  | n, x :: a, h => by
    show (x:α) * mo u v σ n + evl _ (n + 1) a = (x:α) * mo u v 0 n + evl _ (n + 1) a
    rw [ev_2 u v σ (n + 1) a h.2]
    cases hk : kp2 n with
    | false => rw [h.1 hk, Ring.intCast_zero]; grind
    | true => have := k2 hk; unfold mo; rw [show n / 169 = 0 by omega, Semiring.pow_zero, Semiring.pow_zero]
theorem sp_23 : ∀ n a, Sp kp2 n a → Sp kp3 n a
  | _, [], _ => trivial
  | n, x :: a, h => ⟨fun q => h.1 (by
      cases hk : kp2 n with
      | false => rfl
      | true => have := k2 hk; unfold kp3 at q; have := _root_.of_decide_eq_false q; omega), sp_23 (n + 1) a h.2⟩
theorem En.to3 {u v : α} {t : F} {x : α} (H : En u v t x) (σ : α) : E3 u v σ t x := fun q => by
  obtain ⟨a, r, b⟩ := H q
  exact ⟨a, ⟨by have := r.l; omega, sp_23 0 a r.s, r.c, r.m⟩, by rw [ev_2 u v σ 0 a r.s]; exact b⟩
end Cert
end
