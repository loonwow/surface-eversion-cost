/- Large whole numbers as packed polynomials: the operations of the program keep their error bounds. -/
import Program
section
/- Common setting: an abstract ordered field (the reals are an instance), two-sided bounds, powers of two. -/
open Lean Lean.Grind Std
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- `Bd x b` means |x| ≤ b. -/
def Bd (x b : α) : Prop := -b ≤ x ∧ x ≤ b
theorem Bd.nonneg {x b : α} (h : Bd x b) : 0 ≤ b := by grind [Bd]
theorem Bd.add {x y a b : α} (h : Bd x a) (k : Bd y b) : Bd (x + y) (a + b) := by grind [Bd]
theorem Bd.neg {x a : α} (h : Bd x a) : Bd (-x) a := by grind [Bd]
theorem Bd.mono {x a b : α} (h : Bd x a) (k : a ≤ b) : Bd x b := by grind [Bd]
theorem mul_nn {a b : α} (h : 0 ≤ a) (k : 0 ≤ b) : 0 ≤ a * b := OrderedRing.mul_nonneg h k
theorem Bd.mul {x y a b : α} (h : Bd x a) (k : Bd y b) : Bd (x * y) (a * b) := by
  have p := fun s t : α => mul_nn (a := s) (b := t)
  have := p (a - x) (b + y); have := p (a + x) (b - y); have := p (a - x) (b - y); have := p (a + x) (b + y)
  grind [Bd]
theorem Bd.zero : Bd (0 : α) 0 := by grind [Bd]
theorem Bd.self {a : α} (h : 0 ≤ a) : Bd a a := by grind [Bd]
theorem pow_ps {a : α} (h : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => grind
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih h
theorem Bd.pow1 {u : α} (h : Bd u 1) (n : Nat) : Bd (u ^ n) 1 := by
  induction n with
  | zero => grind [Bd]
  | succ n ih => have := ih.mul h; grind
theorem inv_pos {a : α} (h : 0 < a) : 0 < a⁻¹ := Field.IsOrdered.inv_pos_iff.2 h
theorem inv1 {a : α} (h : 0 < a) : a * a⁻¹ = 1 := Field.mul_inv_cancel (by grind)
theorem two_pos : (0 : α) < 2 := by grind
theorem lle {a b : α} (h : a < b) : a ≤ b := by grind
/-- 2^(-s), s any integer -/
def P (s : Int) : α := (2 : α) ^ (-s)
omit [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] in
theorem P_zero : (P 0 : α) = 1 := Field.zpow_zero _
theorem P_add (a b : Int) : (P (a + b) : α) = P a * P b := by
  unfold P; rw [Int.neg_add]; exact Field.zpow_add (by have := two_pos (α := α); grind) _ _
theorem P_neg_nat (k : Nat) : (P (-(k:Int)) : α) = 2 ^ k := by
  unfold P; rw [Int.neg_neg]; exact Field.zpow_natCast _ _
theorem P_mul_pow (k : Nat) : (P (k:Int) : α) * 2 ^ k = 1 := by
  rw [← P_neg_nat, ← P_add, Int.add_right_neg, P_zero]
theorem P_pos (s : Int) : 0 < (P s : α) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg s
  · unfold P; rw [Field.zpow_neg_natCast]; exact inv_pos (pow_ps two_pos k)
  · rw [P_neg_nat]; exact pow_ps two_pos k
omit [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] in
theorem cast_two_pow (k : Nat) : (((2:Int) ^ k : Int) : α) = 2 ^ k := by
  rw [Ring.intCast_pow]; congr 1; exact Ring.intCast_ofNat 2
theorem castnn {a : Int} (h : 0 ≤ a) : (0:α) ≤ (a : α) := OrderedRing.nonneg_intCast_of_nonneg _ h
theorem cast_le {a b : Int} (h : a ≤ b) : (a : α) ≤ (b : α) := by
  have := castnn (α := α) (a := b - a) (by omega); grind
theorem cast_lt {a b : Int} (h : a < b) : (a : α) < (b : α) := by
  have := OrderedRing.pos_intCast_of_pos (R := α) (b - a) (by omega); grind
theorem cast_abs (c : Int) : Bd (c : α) ((c.natAbs : Int) : α) := by
  have := cast_le (α := α) (show -c ≤ c.natAbs by omega); have := cast_le (α := α) (show c ≤ c.natAbs by omega); grind [Bd]
theorem mle {a b c d : α} (h : a ≤ b) (k : c ≤ d) (ha : 0 ≤ a) (hd : 0 ≤ d) : a * c ≤ b * d :=
  Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left k ha) (OrderedRing.mul_le_mul_of_nonneg_right h hd)
theorem pow_le {a b : α} (ha : 0 ≤ a) (h : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n ∧ 0 ≤ a ^ n := by
  induction n with
  | zero => grind
  | succ n ih => have := mle ih.1 h ih.2 (by grind); have := mul_nn ih.2 ha; grind
theorem sq_le {a b : α} (h : a * a ≤ b * b) (hb : 0 ≤ b) : a ≤ b := by
  have := OrderedRing.mul_pos (a := a - b) (b := a + b); grind
theorem le_of_mul_le {a b c : α} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := (Field.IsOrdered.mul_le_mul_iff_of_pos_right hc).1 h
theorem sqs (a : α) : 0 ≤ a * a := by have := OrderedRing.sq_nonneg (a := a); grind
/-- g > 0 from |1 - g p²| ≤ d < 1 (no hypothesis on p at all); also p ≠ 0. -/
theorem g_pos {g p d : α} (h : Bd (1 - g * (p * p)) d) (hd : d < 1) : 0 < g ∧ p ≠ 0 := by
  have := mul_nn (a := -g) (b := p * p); have := sqs p; grind [Bd]
/-- y = (1-t)^(-5/2) (characterised by y>0, y²(1-t)^5 = 1) lies in [1-k,1+k], k = c³-1, c ≥ 1/(1-d). -/
theorem rel_bound {t d y c : α} (ht : Bd t d) (hd : d < 1) (hc : 1 ≤ c * (1 - d))
    (hy : 0 < y) (hy2 : y * y * (1 - t) ^ 5 = 1) : Bd (y - 1) (c * c * c - 1) := by
  have hd0 := ht.nonneg; have yy := sqs y; obtain ⟨t1, t2⟩ := ht
  have hc1 : 1 + d ≤ c := le_of_mul_le (c := 1 - d) (by have := sqs d; grind) (by grind)
  have c3 := mul_nn (mul_nn (show 0 ≤ c by grind) (show 0 ≤ c by grind)) (show 0 ≤ c by grind)
  -- 1 - t ≤ c and 1 ≤ c (1-t), so 1 ≤ y² c⁶ and y² ≤ c⁶
  have p := pow_le (a := 1 - t) (b := c) (by grind) (by grind) 5
  have a := OrderedRing.mul_le_mul_of_nonneg_left (mle p.1 (show 1 ≤ c by grind) p.2 (by grind)) yy
  have := OrderedRing.mul_le_mul_of_nonneg_left (show 1 - d ≤ 1 - t by grind) (show 0 ≤ c by grind)
  have q := pow_le (a := 1) (b := c * (1 - t)) (by grind) (by grind) 5
  have b := OrderedRing.mul_le_mul_of_nonneg_left (mle q.1 (show 1 ≤ c by grind) q.2 (by grind)) yy
  have a := sq_le (a := 1) (b := y * (c * c * c)) (by grind) (mul_nn (lle hy) c3)
  have b := sq_le (a := y) (b := c * c * c) (by grind) c3
  have : 2 - c * c * c ≤ y := le_of_mul_le (c := c * c * c) (by have := sqs (c * c * c - 1); grind) (by grind)
  constructor <;> grind
/-- floor division in α -/
theorem fdiv (c : Int) {m : Int} (hm : 0 < m) :
    ((c / m : Int) : α) * m ≤ c ∧ (c : α) ≤ ((c / m : Int) : α) * m + m := by
  have := cast_le (α := α) (Int.ediv_mul_le c (b := m) (by omega))
  have := cast_le (α := α) (Int.le_of_lt (Int.lt_ediv_add_one_mul_self c hm))
  grind
theorem p40 : (P 40 : α) * ((2 ^ 40 : Int) : α) = 1 := by rw [cast_two_pow]; exact P_mul_pow 40
/-- 2^80/m + 1 is at least 2^40/(m 2^-40) -/
theorem recip {m : Int} (hm : 0 < m) : 1 ≤ P 40 * ((2 ^ 80 / m + 1 : Int) : α) * (P 40 * (m : α)) := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left (fdiv (α := α) (2 ^ 80) hm).2 (sqs (P 40))
  have h2 := p40 (α := α)
  grind
/-- a positive factor in a bound can be cancelled -/
theorem Bd.div {x y b c : α} (h : Bd x y) (hx : x = c * b) {e : α} (hy : y ≤ c * e) (hc : 0 < c) : Bd b e :=
  ⟨le_of_mul_le (c := c) (by grind [Bd]) hc, le_of_mul_le (c := c) (by grind [Bd]) hc⟩
/-- METHOD A6 with the scale Q cleared: if |1 - f q| ≤ D/Q < 1 and |q| ≤ a/Q, then |1/f - q| ≤ E/Q for every E ≥ a D/(Q - D) -/
theorem inverse_bound {f q Q D a E : α} (h : Bd (Q * (1 - f * q)) D) (hd : D < Q) (hq : Bd (Q * q) a) (hE : a * D ≤ E * (Q - D)) :
    f ≠ 0 ∧ Bd (Q * (f⁻¹ - q)) E := by
  have hf : f ≠ 0 := by intro h0; subst h0; grind [Bd]
  have h0 : 0 ≤ E := le_of_mul_le (c := Q - D) (by have := mul_nn hq.nonneg h.nonneg; grind) (by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_left (show Q - D ≤ Q * (f * q) by grind [Bd]) h0
  exact ⟨hf, (hq.mul h).div (c := Q * (f * q)) (by grind) (by grind) (by grind [Bd])⟩
def nc (n : Nat) : α := ((n : Int) : α)
theorem nc_add (a b : Nat) : (nc (a + b) : α) = nc a + nc b := by unfold nc; rw [Int.natCast_add, Ring.intCast_add]
theorem nc_mul (a b : Nat) : (nc (a * b) : α) = nc a * nc b := by unfold nc; rw [Int.natCast_mul, Ring.intCast_mul]
theorem nc_le {a b : Nat} (h : a ≤ b) : (nc a : α) ≤ nc b := cast_le (by omega)
theorem nc_zero : (nc 0 : α) = 0 := Ring.intCast_zero
theorem nc_one : (nc 1 : α) = 1 := Ring.intCast_one
theorem nc_pow (k : Nat) : (nc (2 ^ k) : α) = 2 ^ k := by unfold nc; rw [Int.natCast_pow]; exact cast_two_pow k
theorem Pn (s : Int) : (0:α) ≤ P s := lle (P_pos s)
theorem Bd.scale {x b : α} (h : Bd x b) {c : α} (hc : 0 ≤ c) : Bd (c * x) (c * b) := (Bd.self hc).mul h
/-- 2^128, the size of one slot -/
local notation "𝔹" => 340282366920938463463374607431768211456
/-- 2^118, added to every signed coefficient -/
local notation "ℍ" => 332306998946228968225951765070086144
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
theorem pk_sm (x : Int) (l) : pk (smL x l) = x * pk l := by induction l <;> grind [pk, smL]
theorem pk_ad (a b) : pk (adL a b) = pk a + pk b := by fun_induction adL a b <;> grind [pk]
theorem pk_cv (a b) : pk (cvL a b) = pk a * pk b := by fun_induction cvL a b <;> simp only [pk, pk_ad, pk_sm] <;> grind
theorem ab_sm (x : Int) (l) : abL (smL x l) = x.natAbs * abL l := by induction l <;> grind [abL, smL, Int.natAbs_mul]
theorem ab_ad (a b) : abL (adL a b) ≤ abL a + abL b := by fun_induction adL a b <;> grind [abL]
theorem ab_cv (a b) : abL (cvL a b) ≤ abL a * abL b := by
  fun_induction cvL a b with
  | case1 => simp [abL]
  | case2 x a b ih => have := ab_ad (smL x b) (0 :: cvL a b); simp [abL, ab_sm, Nat.add_mul] at *; omega
theorem len_ad (a b) : (adL a b).length = max a.length b.length := by fun_induction adL a b <;> grind
theorem len_sm (x : Int) (l) : (smL x l).length = l.length := List.length_map _
theorem len_cv (a b) : (cvL a b).length ≤ a.length + b.length := by fun_induction cvL a b <;> grind [len_ad, len_sm]
section
variable (w : Nat → α)
theorem ev_sm (x : Int) (n l) : evl w n (smL x l) = (x : α) * evl w n l := by induction l generalizing n <;> grind [evl, smL]
theorem ev_ad (n a b) : evl w n (adL a b) = evl w n a + evl w n b := by fun_induction adL a b generalizing n <;> grind [evl]
variable {kp : Nat → Bool}
theorem ev_shift (hw : ∀ i j, kp i = true → kp j = true → w (i + j) = w i * w j) {n : Nat} (hn : kp n = true) (m l) (h : Sp kp m l) :
    evl w (n + m) l = w n * evl w m l := by
  induction l generalizing m with
  | nil => grind [evl]
  | cons a l ih =>
    replace ih := ih (m + 1) h.2; simp only [evl, Nat.add_assoc] at *; rw [ih]
    cases hm : kp m
    · rw [h.1 hm, Ring.intCast_zero]; grind
    · rw [hw n m hn hm]; grind
theorem ev_cv (hw : ∀ i j, kp i = true → kp j = true → w (i + j) = w i * w j) {b : List Int} (hb : Sp kp 0 b) (n a) (h : Sp kp n a) :
    evl w n (cvL a b) = evl w n a * evl w 0 b := by
  fun_induction cvL a b generalizing n with
  | case1 => grind [evl]
  | case2 x a b ih =>
    replace ih := ih hb (n + 1) h.2; simp only [evl, ev_ad, ev_sm]; rw [ih, Ring.intCast_zero]
    cases hn : kp n
    · rw [h.1 hn, Ring.intCast_zero]; grind
    · rw [show evl w n b = _ from ev_shift w hw hn 0 b hb]; grind
theorem ev_bd (hw : ∀ i, Bd (w i) 1) : ∀ n l, Bd (evl w n l) (nc (abL l))
  | _, [] => by rw [abL, nc_zero]; exact Bd.zero
  | n, a :: l => by
    have := ((cast_abs (α := α) a).mul (hw n)).add (ev_bd hw (n + 1) l); rw [abL, nc_add]; exact this.mono (by unfold nc; grind)
end
section
variable {kp : Nat → Bool}
theorem sp_ad (n a b) (h : Sp kp n a) (k : Sp kp n b) : Sp kp n (adL a b) := by fun_induction adL a b generalizing n <;> grind [Sp]
theorem sp_sm (x : Int) (n l) (h : Sp kp n l) : Sp kp n (smL x l) := by induction l generalizing n <;> grind [Sp, smL]
theorem sp_drop (k n a) (h : Sp kp n a) : Sp kp (n + k) (a.drop k) := by induction k generalizing n a <;> cases a <;> grind [Sp]
theorem sp_take (k n a) (h : Sp kp n a) : Sp kp n (a.take k) := by induction k generalizing n a <;> cases a <;> grind [Sp]
theorem sp_zero (n a) (q : ∀ i, n ≤ i → kp i = false) (h : Sp kp n a) : ∀ x ∈ a, x = 0 := by induction a generalizing n <;> grind [Sp]
end
/-- zeros at the end -/
def zs (n : Nat) : List Int := List.replicate n 0
theorem zs_all (n : Nat) : ∀ x ∈ zs n, x = 0 := fun x h => (List.mem_replicate.mp h).2
theorem pk_z {z : List Int} (h : ∀ x ∈ z, x = 0) (l) : pk (l ++ z) = pk l := by
  induction l <;> first | grind [pk] | (induction z <;> simp_all [pk])
theorem ab_z {z : List Int} (h : ∀ x ∈ z, x = 0) (l) : abL (l ++ z) = abL l := by
  induction l <;> first | grind [abL] | (induction z <;> simp_all [abL])
theorem ev_z (w : Nat → α) {z : List Int} (h : ∀ x ∈ z, x = 0) (n l) : evl w n (l ++ z) = evl w n l := by
  induction l generalizing n <;> first
    | grind [evl] | (induction z generalizing n <;> simp_all [evl, Ring.intCast_zero, Semiring.zero_mul, AddCommMonoid.add_zero])
/-- small coefficients are determined by the packed number -/
theorem pk_inj : ∀ {a b : List Int}, a.length = b.length → abL a ≤ ℍ → abL b ≤ ℍ → pk a = pk b → a = b
  | [], [], _, _, _, _ => rfl
  | x :: a, y :: b, hl, ha, hb, h => by
    simp only [pk, abL] at *
    rw [show x = y by omega, pk_inj (by simpa using hl) (by omega) (by omega) (show pk a = pk b by omega)]
/-! ## natural numbers -/
def pn : List Nat → Nat
  | [] => 0
  | a :: l => a + 𝔹 * pn l
theorem land_split {k x m y t : Nat} (hx : x < 2 ^ k) (hm : m < 2 ^ k) : (x + 2 ^ k * y) &&& (m + 2 ^ k * t) = (x &&& m) + 2 ^ k * (y &&& t) := by
  have p := Nat.two_pow_pos k
  rw [← Nat.mod_add_div (_ &&& _) (2 ^ k), Nat.and_mod_two_pow, Nat.and_div_two_pow]
  simp [Nat.add_mul_div_left _ _ p, Nat.mod_eq_of_lt, Nat.div_eq_of_lt, hx, hm]
section
universe z
variable {β : Type z}
theorem pn_land {f g h : β → Nat} {L : List β} (hf : ∀ x ∈ L, f x < 𝔹) (hg : ∀ x ∈ L, g x < 𝔹) (e : ∀ x ∈ L, f x &&& g x = h x) :
    pn (L.map f) &&& pn (L.map g) = pn (L.map h) := by
  induction L with
  | nil => simp [pn]
  | cons a L ih => have := land_split (k := 128) (x := f a) (m := g a) (y := pn (L.map f)) (t := pn (L.map g)); grind [pn]
theorem pn_add {f g h : β → Nat} {L : List β} (e : ∀ x ∈ L, f x + g x = h x) : pn (L.map f) + pn (L.map g) = pn (L.map h) := by
  induction L <;> grind [pn]
theorem pn_mul (k : Nat) {f h : β → Nat} {L : List β} (e : ∀ x ∈ L, k * f x = h x) : k * pn (L.map f) = pn (L.map h) := by
  induction L <;> grind [pn]
theorem pn_pk {f d : β → Nat} {g : β → Int} {L : List β} (e : ∀ x ∈ L, (f x : Int) = g x + d x) :
    ((pn (L.map f) : Nat) : Int) = pk (L.map g) + (pn (L.map d) : Nat) := by
  induction L <;> grind [pn, pk]
end
def sN : List Nat → Nat
  | [] => 0
  | a :: l => a + sN l
/-- the digit sum is the remainder modulo 2^128 - 1 -/
theorem pn_mod (l : List Nat) (h : sN l < 𝔹 - 1) : pn l % (𝔹 - 1) = sN l := by
  have : pn l % (𝔹 - 1) = sN l % (𝔹 - 1) := by clear h; induction l <;> grind [pn, sN]
  omega
theorem pn_digit (l : List Nat) (i : Nat) (h : ∀ x ∈ l, x < 𝔹) : pn l / 𝔹 ^ i % 𝔹 = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [pn]
  | cons a l ih =>
    have := h a; cases i with
    | zero => grind [pn]
    | succ i =>
      rw [Nat.pow_succ, Nat.mul_comm (𝔹 ^ i) 𝔹, ← Nat.div_div_eq_div_mul, pn, show (a + 𝔹 * pn l) / 𝔹 = pn l by grind]; grind
/-! ## the slots -/
/-- the constants of l are right for the predicate kp; kept slots are below h, products of kept slots below n -/
structure LvOK (l : Lv) (kp : Nat → Bool) (h : Nat) : Prop where
  o1 : l.ones = pn ((List.range' 0 l.n).map fun _ => 1)
  o2 : l.ko = pn ((List.range' 0 l.n).map fun i => if kp i then 1 else 0)
  o3 : l.nk = sN ((List.range' 0 l.n).map fun i => if kp i then 1 else 0)
  o4 : ∀ i, kp i = true → i < h
  o5 : 2 * h ≤ l.n
def kp2 (i : Nat) : Bool := decide (i % 21 + i / 21 ≤ 10)
def kp3 (i : Nat) : Bool := decide (i % 21 + i / 21 % 21 ≤ 10 ∧ i / 441 ≤ 4)
theorem ok2 : LvOK L2 kp2 211 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by grind [kp2], by decide⟩
set_option maxRecDepth 20000 in
theorem ok3 : LvOK L3 kp3 1975 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by grind [kp3], by decide⟩
/-- the coefficients with their positions -/
def ixl : Nat → List Int → List (Nat × Int)
  | _, [] => []
  | n, a :: l => (n, a) :: ixl (n + 1) l
theorem ixl_fst (n l) : (ixl n l).map (fun x => x.1) = List.range' n l.length := by induction l generalizing n <;> grind [ixl, List.range'_succ]
theorem ixl_snd (n l) : (ixl n l).map (fun x => x.2) = l := by induction l generalizing n <;> grind [ixl]
theorem ixl_ab (n l) : ∀ x ∈ ixl n l, x.2.natAbs ≤ abL l := by induction l generalizing n <;> grind [ixl, abL]
/-- the new coefficient of a slot -/
def nw (kp : Nat → Bool) (x : Nat × Int) : Int := if kp x.1 then x.2 / 2 ^ 40 else 0
/-- sizes of the kept part, of what the normalisation drops, and of the new coefficients -/
theorem sums (kp : Nat → Bool) (n t) : sN ((ixl n t).map fun x => x.2.natAbs) = abL t ∧ sN ((ixl n t).map fun x => if kp x.1 then x.2.natAbs else 0) ≤ abL t ∧
    sN ((ixl n t).map fun x => if kp x.1 then x.2.natAbs else 0) + sN ((ixl n t).map fun x => if kp x.1 then 2 ^ 40 else x.2.natAbs) =
      abL t + 2 ^ 40 * sN ((ixl n t).map fun x => if kp x.1 then 1 else 0) ∧
    2 ^ 40 * abL ((ixl n t).map (nw kp)) ≤
      sN ((ixl n t).map fun x => if kp x.1 then x.2.natAbs else 0) + 2 ^ 40 * sN ((ixl n t).map fun x => if kp x.1 then 1 else 0) ∧
    Sp kp n ((ixl n t).map (nw kp)) := by
  induction t generalizing n with
  | nil => simp [ixl, sN, abL, Sp]
  | cons a t ih =>
    obtain ⟨_, _, _, _, h⟩ := ih (n + 1); simp only [ixl, sN, abL, Sp, nw, List.map] at *; refine ⟨?_, ?_, ?_, ?_, ?_, h⟩ <;> (try split) <;> grind
theorem nw_ev (w : Nat → α) (hw : ∀ i, Bd (w i) 1) (kp : Nat → Bool) (n t) :
    Bd (evl w n t - nc (2 ^ 40) * evl w n ((ixl n t).map (nw kp))) (nc (sN ((ixl n t).map fun x => if kp x.1 then 2 ^ 40 else x.2.natAbs))) := by
  induction t generalizing n with
  | nil => simp only [ixl, List.map, evl, sN, nc_zero]; grind [Bd]
  | cons a t ih =>
    have B : Bd ((a:α) - nc (2 ^ 40) * ((nw kp (n, a) : Int) : α)) (nc (if kp n then 2 ^ 40 else a.natAbs)) := by
      unfold nc; rw [← Ring.intCast_mul, ← Ring.intCast_sub]
      exact (cast_abs _).mono (cast_le (by unfold nw; split <;> omega))
    have := (B.mul (hw n)).add (ih (n + 1))
    simp only [ixl, List.map, evl, sN, nc_add]; grind
theorem unscale {y : α} {n k : Nat} (h : Bd (nc (2 ^ 40) * y) (nc n)) (hk : n ≤ 2 ^ 40 * k) : Bd y (nc k) :=
  h.div rfl (nc_mul (α := α) _ _ ▸ nc_le hk) (by rw [nc_pow]; exact pow_ps two_pos 40)
/-! ## bits -/
theorem land_hi (d k t : Nat) : d &&& 2 ^ k * t = 2 ^ k * (d / 2 ^ k &&& t) := by
  have := land_split (y := d / 2 ^ k) (t := t) (Nat.mod_lt d (Nat.two_pow_pos k)) (Nat.two_pow_pos k)
  rwa [Nat.mod_add_div, Nat.zero_add, Nat.and_zero, Nat.zero_add] at this
theorem land_low (d k : Nat) : d &&& (2 ^ k - 1) = d % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod d k
/-! ## the normalisation -/
/-- the slot a + 2^118 -/
def dg (x : Nat × Int) : Nat := (x.2 + ℍ).toNat
section
variable {l : Lv} {kp : Nat → Bool} {h : Nat} (ok : LvOK l kp h) {t : List Int} (hl : t.length = l.n)
/-- the packed number with the slots f(position, coefficient) -/
local notation "S" f:max => pn (List.map f (ixl 0 t))
include ok hl
theorem ones_eq (c : Nat) : l.ones * c = S (fun _ => c) := by
  rw [ok.o1, ← hl, ← ixl_fst, List.map_map, Nat.mul_comm]; exact pn_mul c (by simp)
theorem ko_eq (c : Nat) : l.ko * c = S (fun x => if kp x.1 then c else 0) := by
  rw [ok.o2, ← hl, ← ixl_fst, List.map_map, Nat.mul_comm]; exact pn_mul c fun _ _ => by dsimp; split <;> omega
theorem H_eq : l.H = S (fun _ => ℍ) := (Nat.shiftLeft_eq ..).trans (ones_eq ok hl ℍ)
variable (hs : abL t < ℍ)
include hs
omit ok hl in
theorem dg_lt : ∀ x ∈ ixl 0 t, dg x < 2 * ℍ ∧ (dg x : Int) = x.2 + ℍ := fun x hx => by have := ixl_ab 0 t x hx; unfold dg; omega
theorem T_eq : (pk t + (l.H : Nat)).toNat = pn ((ixl 0 t).map dg) := by
  have := pn_pk (d := fun _ => ℍ) fun x hx => (dg_lt hs x hx).2
  rw [ixl_snd] at this
  rw [H_eq ok hl]; omega
/-- c in the slots with a negative coefficient -/
local notation "N" c:max => pn (List.map (fun x : Nat × Int => ite (Prod.snd x < 0) c 0) (ixl 0 t))
theorem abs_eq : absP l (S dg) = S (fun x => x.2.natAbs) := by
  have D := dg_lt hs
  have e1 : S dg &&& l.H = S (fun x => if x.2 < 0 then 0 else ℍ) := by
    rw [H_eq ok hl]
    refine pn_land (by grind) (by simp) fun x hx => ?_
    have := D x hx; have := land_hi (dg x) 118 1; rw [Nat.and_one_is_mod] at this
    refine this.trans ?_; split <;> omega
  have e2 : S (fun x => if x.2 < 0 then 0 else ℍ) + N ℍ = l.H := by rw [H_eq ok hl]; exact pn_add (by grind)
  have e3 : ℍ * N 1 = N ℍ := pn_mul ℍ (by grind)
  have e4 : N 1 + N (ℍ - 1) = N ℍ := pn_add (by grind)
  have e5 : S dg &&& N (ℍ - 1) = S (fun x => if x.2 < 0 then dg x else 0) :=
    pn_land (by grind) (by grind) fun x hx => by
      have := D x hx; split
      · exact (land_low (dg x) 118).trans (by omega)
      · exact Nat.and_zero _
  have e6 : S dg &&& l.LM = S (fun x => dg x % ℍ) := by
    rw [Lv.LM, ones_eq ok hl]; exact pn_land (by grind) (by simp) fun x _ => land_low (dg x) 118
  have e7 : S (fun x => dg x % ℍ) + N ℍ = S (fun x => x.2.natAbs) + 2 * S (fun x => if x.2 < 0 then dg x else 0) := by
    rw [pn_mul 2 fun _ _ => rfl, pn_add fun _ _ => rfl]; exact (pn_add (by grind)).symm
  unfold absP; simp only
  rw [e1, show l.H - S (fun x => if x.2 < 0 then 0 else ℍ) = N ℍ by omega, Nat.shiftRight_eq_div_pow, show N ℍ - N ℍ / 2 ^ 118 = N (ℍ - 1) by omega, e5, e6]
  omega
/-- `norm` keeps the enclosure -/
theorem norm_sound (e : Nat) :
    ∃ a : List Int, a.length = l.n ∧ Sp kp 0 a ∧ pk a = (norm l (pk t) e).c ∧ abL a ≤ (norm l (pk t) e).m ∧
      ∀ (w : Nat → α), (∀ i, Bd (w i) 1) → ∀ x : α, Bd (nc (2 ^ 40) * nc (2 ^ 40) * x - evl w 0 t) (nc e) →
        Bd (nc (2 ^ 40) * x - evl w 0 a) (nc (norm l (pk t) e).e) := by
  have D := dg_lt hs; have A := ixl_ab 0 t
  obtain ⟨s1, s2, s3, s4, s5⟩ := sums kp 0 t
  have nk : l.nk = sN ((ixl 0 t).map fun x => if kp x.1 then 1 else 0) := by rw [ok.o3, ← hl, ← ixl_fst, List.map_map]; rfl
  rw [← nk] at s3 s4
  have eK : S (fun x => x.2.natAbs) &&& l.K = S (fun x => if kp x.1 then x.2.natAbs else 0) := by
    rw [Lv.K, ko_eq ok hl]
    refine pn_land (fun x hx => by have := A x hx; omega) (fun x _ => by split <;> decide) fun x hx => ?_
    have := A x hx; split
    · exact (land_low x.2.natAbs 128).trans (by omega)
    · exact Nat.and_zero _
  have ek := pn_mod ((ixl 0 t).map fun x => if kp x.1 then x.2.natAbs else 0) (by omega)
  have ea := pn_mod ((ixl 0 t).map fun x => x.2.natAbs) (by omega)
  have ec : (((S dg &&& l.KH) >>> 40 : Nat) : Int) - (l.kb : Nat) = pk ((ixl 0 t).map (nw kp)) := by
    have e3 : S dg &&& l.KH = 2 ^ 40 * S (fun x => if kp x.1 then dg x / 2 ^ 40 else 0) := by
      rw [Lv.KH, ko_eq ok hl, pn_mul (2 ^ 40) fun _ _ => rfl]
      refine pn_land (fun x hx => by have := D x hx; omega) (fun x _ => by split <;> decide) fun x hx => ?_
      have := D x hx; have := land_hi (dg x) 40 (2 ^ 88 - 1); rw [land_low] at this; split
      · exact this.trans (by omega)
      · exact Nat.and_zero _
    have e4 : l.kb = _ := (Nat.shiftLeft_eq ..).trans (ko_eq ok hl _)
    rw [e3, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by decide), e4]
    exact Int.sub_eq_iff_eq_add.2 (pn_pk fun x hx => by have := D x hx; unfold nw; split <;> omega)
  unfold norm; simp only
  rw [T_eq ok hl hs, abs_eq ok hl hs, eK, ec, show (2:Nat) ^ 128 - 1 = 𝔹 - 1 by decide, ek, ea, s1]
  refine ⟨_, ?_, s5, rfl, by omega, fun w hw x B => ?_⟩
  · have := congrArg List.length (ixl_snd 0 t); simp_all
  · have := B.add (nw_ev w hw kp 0 t)
    rw [show ∀ q x E A : α, q * q * x - E + (E - q * A) = q * (q * x - A) by intros; grind, ← nc_add] at this
    exact unscale this (by omega)
end
/-! ## enclosures -/
/-- 2^40 -/
def QQ : α := nc (2 ^ 40)
theorem QQ_pos : (0:α) < QQ := by unfold QQ; rw [nc_pow]; exact pow_ps two_pos 40
theorem PQ {j : Int} {k : Nat} (h : j + k = 40) : (P j : α) * QQ = 2 ^ k := by
  unfold QQ; rw [nc_pow, ← P_neg_nat, ← P_neg_nat, ← P_add]; congr 1; omega
/-- monomial values that multiply correctly on kept slots -/
structure Wt (kp : Nat → Bool) (w : Nat → α) : Prop where
  b : ∀ i, Bd (w i) 1
  m : ∀ i j, kp i = true → kp j = true → w (i + j) = w i * w j
  k0 : kp 0 = true
  w0 : w 0 = 1
/-- the coefficient list of the model t is a -/
structure Rp (kp : Nat → Bool) (h : Nat) (t : F) (a : List Int) : Prop where
  l : a.length ≤ h
  s : Sp kp 0 a
  c : pk a = t.c
  m : abL a ≤ t.m
/-! ## the operations on signs are the usual ones -/
theorem zB_eq (a b : Nat) : zB a b = (a : Int) - b := by
  unfold zB
  cases h : Nat.sub b a with
  | zero => have : b - a = 0 := h; show ((a - b : Nat) : Int) = _; omega
  | succ k => have : b - a = k + 1 := h; show Int.negSucc k = _; omega
theorem zA_eq (a b : Int) : zA a b = a + b := by
  cases a <;> cases b <;> simp only [zA, zB_eq, Nat.add_eq, Nat.succ_eq_add_one, Int.ofNat_eq_natCast] <;> omega
theorem zS_eq (a b : Int) : zS a b = a - b := by
  cases a <;> cases b <;> simp only [zS, zB_eq, Nat.add_eq, Nat.succ_eq_add_one, Int.ofNat_eq_natCast] <;> omega
theorem zN_eq (a : Int) : zN a = -a := by
  cases a <;> simp only [zN, zB_eq, Nat.succ_eq_add_one, Int.ofNat_eq_natCast] <;> omega
/-- k P N is the packed result for P - N - H + r, where r is the sum still to come -/
def Coll (l : Lv) (H e : Nat) (k : Nat → Nat → F) (r : Int) : Prop := ∀ P N, k P N = norm l ((P : Int) - N - H + r) e
theorem Coll.zP {l : Lv} {H e : Nat} {k : Nat → Nat → F} {r : Int} (h : Coll l H e k r) (a b : Int) : Coll l H e (zP a b k) (a * b + r) := by
  intro P N
  cases a <;> cases b <;> simp only [Cert.zP, h _ _, Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one, Int.ofNat_eq_natCast, Int.negSucc_eq, Int.natCast_add, Int.natCast_mul] <;>
    congr 1 <;> grind
theorem Coll.fin {l : Lv} {H e : Nat} {k : Nat → Nat → F} {r : Int} (h : Coll l H e k r) : k H 0 = norm l r e := by rw [h]; congr 1; omega
theorem nr_eq (l : Lv) {c : Int} {e P N : Nat} (h : (P : Int) - N = c + l.H) :
    nrC l.H l.LM l.KH l.K l.kb l.nk e (Nat.sub P N) = norm l c e := by
  have t : Nat.sub P N = (c + l.H).toNat := by rw [← h]; show P - N = _; omega
  rw [t]; unfold norm; simp only [nrC, nrB, nrA, zB_eq]; rfl
/-- the model t encloses the value x -/
def Enc (kp : Nat → Bool) (h : Nat) (w : Nat → α) (t : F) (x : α) : Prop :=
  t.m < ℍ → ∃ a, Rp kp h t a ∧ Bd (QQ * x - evl w 0 a) (nc t.e)
section
variable {kp : Nat → Bool} {h : Nat} {w : Nat → α}
theorem Enc.sup (hw : ∀ i, Bd (w i) 1) {t : F} {x : α} (H : Enc kp h w t x) (hm : t.m < ℍ) : Bd (QQ * x) (nc (t.m + t.e)) := by
  obtain ⟨a, r, b⟩ := H hm
  have := b.add ((ev_bd w hw 0 a).mono (nc_le r.m)); rw [nc_add]; grind
theorem bad_enc (x : α) : Enc kp h w bad x := fun q => absurd q (by decide)
theorem Enc.add {a b : F} {x y : α} (H : Enc kp h w a x) (K : Enc kp h w b y) : Enc kp h w (a.add b) (x + y) := by
  intro (q : a.m + b.m < ℍ)
  obtain ⟨p, r, e⟩ := H (by omega); obtain ⟨p', r', e'⟩ := K (by omega)
  refine ⟨adL p p', ⟨?_, sp_ad 0 _ _ r.s r'.s, by rw [pk_ad, r.c, r'.c]; exact (zA_eq ..).symm, Nat.le_trans (ab_ad p p') (Nat.add_le_add r.m r'.m)⟩, ?_⟩
  · rw [len_ad]; have := r.l; have := r'.l; omega
  · have := e.add e'; rw [ev_ad]; show Bd _ (nc (a.e + b.e)); rw [nc_add]; grind
theorem Enc.zm {a : F} {x : α} (H : Enc kp h w a x) (k : Int) : Enc kp h w (a.zm k) (x * (k : α)) := by
  intro (q : a.m * k.natAbs < ℍ)
  show ∃ p, _ ∧ Bd _ (nc (a.e * k.natAbs))
  by_cases k0 : k = 0
  · subst k0
    exact ⟨[], ⟨Nat.zero_le _, trivial, (Int.mul_zero _).symm, Nat.zero_le _⟩, by
      rw [Ring.intCast_zero, evl, Int.natAbs_zero, Nat.mul_zero, nc_zero]; grind [Bd]⟩
  obtain ⟨p, r, e⟩ := H (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right a.m (by omega)) q)
  refine ⟨smL k p, ⟨by rw [len_sm]; exact r.l, sp_sm k 0 _ r.s, by rw [pk_sm, r.c, Int.mul_comm]; rfl, ?_⟩, ?_⟩
  · rw [ab_sm, Nat.mul_comm]; exact Nat.mul_le_mul_right _ r.m
  · have := e.mul (cast_abs (α := α) k); rw [ev_sm, nc_mul, nc, nc]; grind [nc]
theorem Enc.neg {a : F} {x : α} (H : Enc kp h w a x) : Enc kp h w a.neg (-x) := by
  have := H.zm (-1)
  rwa [show a.zm (-1) = a.neg by unfold F.zm F.neg; rw [zN_eq]; congr 1 <;> grind, show x * (((-1:Int)) : α) = -x by grind] at this
theorem Enc.sub {a b : F} {x y : α} (H : Enc kp h w a x) (K : Enc kp h w b y) : Enc kp h w (a.sub b) (x - y) := by
  have := H.add K.neg
  rwa [show x + -y = x - y by grind, show a.add b.neg = a.sub b by unfold F.add F.sub F.neg; rw [zA_eq, zS_eq, zN_eq]; rfl] at this
/-- a constant -/
theorem cst_one {l : Lv} (ok : LvOK l kp h) (hw : Wt kp w) (n j : Int) : Enc kp h w (F.cst n j) ((n : α) * P j) := by
  have k0 := hw.k0; have w0 := hw.w0
  unfold F.cst
  cases hc : (decide (0 ≤ j) && decide (j ≤ 40)) with
  | false => exact bad_enc _
  | true =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    refine fun _ => ⟨[n * 2 ^ (40 - j).toNat], ⟨ok.o4 0 k0, ⟨by grind, trivial⟩, Int.add_zero _, by simp [abL, Int.natAbs_mul, Int.natAbs_pow]⟩, ?_⟩
    simp only [evl, cond_true, nc_zero]; rw [w0, Ring.intCast_mul, cast_two_pow, ← PQ (j := j) (by omega)]; grind [Bd]
/-- the model of one third -/
theorem th_one {l : Lv} (ok : LvOK l kp h) (hw : Wt kp w) : Enc kp h w thF (1 / 3) := by
  have k0 := hw.k0; have w0 := hw.w0
  refine fun _ => ⟨[366503875925], ⟨ok.o4 0 k0, ⟨fun q => (by rw [k0] at q; cases q), trivial⟩, by decide, by decide⟩, ?_⟩
  show Bd _ (nc 1)
  have e : (QQ : α) = 1099511627776 := by show ((1099511627776 : Int) : α) = _; exact Ring.intCast_ofNat _
  rw [evl, evl, w0, nc_one, e]; grind [Bd]
/-- the list 0, ..., 0, y with n zeros -/
theorem zs_app (w : Nat → α) (kp : Nat → Bool) (y : Int) (n k : Nat) : pk (zs n ++ [y]) = y * 2 ^ (128 * n) ∧ abL (zs n ++ [y]) = y.natAbs ∧
    evl w k (zs n ++ [y]) = y * w (k + n) ∧ (kp (k + n) = true → Sp kp k (zs n ++ [y])) := by
  induction n generalizing k with
  | zero => simp [zs, pk, abL, evl, Sp]; grind
  | succ n ih =>
    obtain ⟨a, b, c, d⟩ := ih (k + 1)
    rw [show k + 1 + n = k + (n + 1) by omega] at c d
    simp only [zs, List.replicate_succ, List.cons_append, pk, abL, evl, Sp] at *
    refine ⟨?_, by omega, by rw [c, Ring.intCast_zero]; grind, fun h => ⟨by simp, d h⟩⟩
    rw [a, Nat.mul_succ, Int.pow_add]; grind
/-- a model with the constant term x and one more term y -/
theorem Enc.two (n : Nat) (k0 : kp 0 = true) (k1 : kp (1 + n) = true) (hn : n + 2 ≤ h) (w0 : w 0 = 1) {x y : Int} {m : Nat} {z : α}
    (hm : x.natAbs + y.natAbs ≤ m) (hz : QQ * z = x + y * w (1 + n)) : Enc kp h w ⟨x + y * 2 ^ (128 * (n + 1)), m, 0⟩ z := by
  obtain ⟨a, b, c, d⟩ := zs_app w kp y n 1
  refine fun _ => ⟨x :: (zs n ++ [y]), ⟨by simp [zs]; omega, ⟨by grind, d k1⟩, ?_, by rwa [abL, b]⟩, ?_⟩
  · show x + 𝔹 * pk _ = x + _; rw [a, Nat.mul_succ, Int.pow_add]; grind
  · rw [evl, c, w0, hz, nc_zero]; grind [Bd]
/-- pairs of models enclosing pairs of values with sum of products z -/
inductive PR (kp : Nat → Bool) (h : Nat) (w : Nat → α) : List (F × F) → α → Prop
  | nil : PR kp h w [] 0
  | cons {a b x y ps z} : Enc kp h w a x → Enc kp h w b y → PR kp h w ps z → PR kp h w ((a, b) :: ps) (x * y + z)
theorem pr_sound (hw : Wt kp w) {ps : List (F × F)} {z : α} (H : PR kp h w ps z) (q : sm_ ps < ℍ) :
    ∃ t, t.length ≤ 2 * h ∧ pk t = sc_ ps ∧ abL t ≤ sm_ ps ∧ Bd (QQ * QQ * z - evl w 0 t) (nc (se_ ps)) := by
  induction H with
  | nil => exact ⟨[], Nat.zero_le _, rfl, Nat.le_refl _, by simp only [evl, se_, nc_zero]; grind [Bd]⟩
  | @cons a b x y ps z ha hb hp ih =>
    simp only [sm_, sc_, se_, nc_add, nc_mul] at *
    have q1 := Nat.le_mul_of_pos_right (a.m + 1) (show 0 < b.m + 1 by omega); have q2 := Nat.le_mul_of_pos_left (b.m + 1) (show 0 < a.m + 1 by omega)
    obtain ⟨t, t1, t2, t3, t4⟩ := ih (by omega)
    obtain ⟨p, r, e⟩ := ha (by omega); obtain ⟨p', r', e'⟩ := hb (by omega)
    refine ⟨adL (cvL p p') t, ?_, by rw [pk_ad, pk_cv, r.c, r'.c, t2], ?_, ?_⟩
    · rw [len_ad]; have := len_cv p p'; have := r.l; have := r'.l; omega
    · have := ab_ad (cvL p p') t; have := ab_cv p p'; have := Nat.mul_le_mul r.m r'.m; grind
    · rw [ev_ad, ev_cv w hw.m r'.s 0 p r.s]
      have s1 := (ev_bd w hw.b 0 p).mono (nc_le r.m); have s2 := (ev_bd w hw.b 0 p').mono (nc_le r'.m)
      have := (((s1.mul e').add (s2.mul e)).add (e.mul e')).add t4
      grind
theorem sop_sound {l : Lv} (ok : LvOK l kp h) (hw : Wt kp w) {ps : List (F × F)} {z : α} (H : PR kp h w ps z) : Enc kp h w (sop l ps) z := by
  unfold sop
  cases hc : Nat.blt (sm_ ps) (2 ^ 118) with
  | false => exact bad_enc _
  | true =>
    have q : sm_ ps < 2 ^ 118 := by rw [← Nat.blt_eq]; exact hc
    obtain ⟨t, t1, t2, t3, t4⟩ := pr_sound hw H q
    have o5 := ok.o5
    have Z := zs_all (l.n - t.length)
    obtain ⟨a, a1, a2, a3, a4, a5⟩ := norm_sound (α := α) ok (t := t ++ zs (l.n - t.length)) (by unfold zs; simp; omega) (by rw [ab_z Z]; omega) (se_ ps)
    rw [pk_z Z, t2] at a3 a4 a5
    have B := a5 w hw.b z (by rw [ev_z w Z]; exact t4)
    have dz := sp_zero (0 + h) (a.drop h) (fun i hi => by have := ok.o4 i; grind) (sp_drop h 0 a a2)
    rw [← List.take_append_drop h a] at a3 a4 B
    rw [pk_z dz] at a3; rw [ab_z dz] at a4; rw [ev_z w dz] at B
    exact fun _ => ⟨a.take h, ⟨by rw [List.length_take]; omega, sp_take h 0 a a2, a3, a4⟩, B⟩
/-- the same with the sum of products written in another way -/
theorem so {l : Lv} (ok : LvOK l kp h) (hw : Wt kp w) {ps : List (F × F)} {z z' : α} (H : PR kp h w ps z) (e : z = z' := by grind) : Enc kp h w (sop l ps) z' :=
  e ▸ sop_sound ok hw H
end
/-! ## the two kinds of models -/
def mo (u v σ : α) (i : Nat) : α := u ^ (i % 21) * v ^ (i / 21 % 21) * σ ^ (i / 441)
theorem mo_bd {u v σ : α} (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1) (i : Nat) : Bd (mo u v σ i) 1 := by
  have := ((hu.pow1 (i % 21)).mul (hv.pow1 (i / 21 % 21))).mul (hs.pow1 (i / 441)); rwa [Semiring.mul_one, Semiring.mul_one] at this
theorem mo_mul (u v σ : α) {i j : Nat} (h1 : i % 21 + i / 21 % 21 ≤ 10) (h2 : j % 21 + j / 21 % 21 ≤ 10) : mo u v σ (i + j) = mo u v σ i * mo u v σ j := by
  unfold mo
  rw [show (i + j) % 21 = i % 21 + j % 21 by omega, show (i + j) / 21 % 21 = i / 21 % 21 + j / 21 % 21 by rw [show (i + j) / 21 = i / 21 + j / 21 by omega]; omega,
    show (i + j) / 441 = i / 441 + j / 441 by omega]
  grind
theorem mo_0 (u v σ : α) : mo u v σ 0 = 1 := by simp only [mo]; grind
theorem wt2 {u v : α} (hu : Bd u 1) (hv : Bd v 1) : Wt kp2 (mo u v 0) :=
  ⟨mo_bd hu hv (Bd.zero.mono OrderedRing.zero_le_one), fun i j h1 h2 => mo_mul u v 0 (by grind [kp2]) (by grind [kp2]), by decide, mo_0 ..⟩
theorem wt3 {u v σ : α} (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1) : Wt kp3 (mo u v σ) :=
  ⟨mo_bd hu hv hs, fun i j h1 h2 => mo_mul u v σ (by grind [kp3]) (by grind [kp3]), by decide, mo_0 ..⟩
/-- enclosures by functions of (u,v), and of (u,v,σ) -/
def En (u v : α) (t : F) (x : α) : Prop := Enc kp2 211 (mo u v 0) t x
def E3 (u v σ : α) (t : F) (x : α) : Prop := Enc kp3 1975 (mo u v σ) t x
theorem ev_2 (u v σ : α) (n a) (h : Sp kp2 n a) : evl (mo u v σ) n a = evl (mo u v 0) n a := by
  induction a generalizing n with
  | nil => rfl
  | cons x a ih =>
    rw [evl, evl, ih _ h.2]
    cases hk : kp2 n with
    | false => rw [h.1 hk, Ring.intCast_zero]; grind
    | true => rw [mo, mo, show n / 441 = 0 by grind [kp2], Semiring.pow_zero, Semiring.pow_zero]
theorem sp_23 (n a) (h : Sp kp2 n a) : Sp kp3 n a := by induction a generalizing n <;> grind [Sp, kp2, kp3]
theorem En.to3 {u v : α} {t : F} {x : α} (H : En u v t x) (σ : α) : E3 u v σ t x := fun q => by
  obtain ⟨a, r, b⟩ := H q
  exact ⟨a, ⟨Nat.le_trans r.l (by decide), sp_23 0 a r.s, r.c, r.m⟩, by rwa [ev_2 u v σ 0 a r.s]⟩
end Cert
end
