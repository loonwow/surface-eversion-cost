/- What it means that the program encloses a function, for the shape of a patch. -/
import Numbers
section
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v σ : α}
/-- exact arithmetic -/
@[reducible] def arA : Ar α where
  add := fun a b => a + b
  sub := fun a b => a - b
  mul := fun a b => a * b
  neg := fun a => -a
  sc := fun x k j => x * (k : α) * P j
  cst := fun n j => (n : α) * P j
  d2 := fun a b c d => a * b + c * d
  d3 := fun a b c d e f => a * b + c * d + e * f
  d4 := fun a b c d e f g h => a * b + c * d + e * f + g * h
  d5 := fun a b c d e f g h i j => a * b + c * d + e * f + g * h + i * j
  d6 := fun a b c d e f g h i j k l => a * b + c * d + e * f + g * h + i * j + k * l
  s1 := fun a b c => a - b * c
  s2 := fun a b c d e => a - b * c - d * e
  s3 := fun a b c d e f g => a - b * c - d * e - f * g
theorem kp2_0 : kp2 0 = true := by decide
theorem kp3_0 : kp3 0 = true := by decide
theorem En.cst (n j : Int) : En u v (F.cst n j) ((n : α) * P j) := cst_one kp2_0 (by decide) (mo_0 _ _ _)
theorem E3.cst (n j : Int) : E3 u v σ (F.cst n j) ((n : α) * P j) := cst_one kp3_0 (by decide) (mo_0 _ _ _)
theorem one_v : ((1 : Int) : α) * P 0 = 1 := by rw [Ring.intCast_one, P_zero]; grind
section
variable (hu : Bd u 1) (hv : Bd v 1)
include hu hv
theorem Eadd {a b : F} {x y : α} (h0 : En u v a x) (h1 : En u v b y) : En u v (Ar.toAdd.add a b) ((arA (α := α)).toAdd.add x y) := Enc.add h0 h1
theorem Esub {a b : F} {x y : α} (h0 : En u v a x) (h1 : En u v b y) : En u v (Ar.toSub.sub a b) ((arA (α := α)).toSub.sub x y) := Enc.sub h0 h1
theorem Eneg {a : F} {x : α} (h0 : En u v a x) : En u v (Ar.toNeg.neg a) ((arA (α := α)).toNeg.neg x) := Enc.neg h0
theorem Emul {a b : F} {x y : α} (h0 : En u v a x) (h1 : En u v b y) : En u v (Ar.toMul.mul a b) ((arA (α := α)).toMul.mul x y) := by
  have := sop_sound ok2 (wt2 hu hv) (.cons h0 h1 .nil)
  rw [← q1_eq] at this
  rw [show x * y + 0 = x * y by grind] at this; exact this
theorem Ed2 {a b c d : F} {x y z w : α} (h0 : En u v a x) (h1 : En u v b y) (h2 : En u v c z) (h3 : En u v d w) : En u v (Ar.d2 a b c d) (@Ar.d2 α arA x y z w) := by
  have := sop_sound ok2 (wt2 hu hv) (.cons h0 h1 (.cons h2 h3 .nil))
  rw [← q2_eq] at this
  rw [show x * y + (z * w + 0) = x * y + z * w by grind] at this; exact this
theorem Ed3 {a b c d e f : F} {x y z w p q : α} (h0 : En u v a x) (h1 : En u v b y) (h2 : En u v c z) (h3 : En u v d w) (h4 : En u v e p) (h5 : En u v f q) : En u v (Ar.d3 a b c d e f) (@Ar.d3 α arA x y z w p q) := by
  have := sop_sound ok2 (wt2 hu hv) (.cons h0 h1 (.cons h2 h3 (.cons h4 h5 .nil)))
  rw [← q3_eq] at this
  rw [show x * y + (z * w + (p * q + 0)) = x * y + z * w + p * q by grind] at this; exact this
theorem Ed4 {a b c d e f g h : F} {x y z w p q r t : α} (h0 : En u v a x) (h1 : En u v b y) (h2 : En u v c z) (h3 : En u v d w) (h4 : En u v e p) (h5 : En u v f q) (h6 : En u v g r) (h7 : En u v h t) : En u v (Ar.d4 a b c d e f g h) (@Ar.d4 α arA x y z w p q r t) := by
  have := sop_sound ok2 (wt2 hu hv) (.cons h0 h1 (.cons h2 h3 (.cons h4 h5 (.cons h6 h7 .nil))))
  rw [← q4_eq] at this
  rw [show x * y + (z * w + (p * q + (r * t + 0))) = x * y + z * w + p * q + r * t by grind] at this; exact this
theorem Es1 {a b c : F} {x y z : α} (h0 : En u v a x) (h1 : En u v b y) (h2 : En u v c z) : En u v (Ar.s1 a b c) (@Ar.s1 α arA x y z) := by
  have ho : En u v F.one 1 := by have := En.cst (α := α) (u := u) (v := v) 1 0; rw [one_v] at this; exact this
  have := sop_sound ok2 (wt2 hu hv) (.cons h0 ho (.cons (Enc.neg h1) h2 .nil))
  rw [← q2_eq] at this
  rw [show x * 1 + (-y * z + 0) = x - y * z by grind] at this; exact this
theorem Es2 {a b c d e : F} {x y z w p : α} (h0 : En u v a x) (h1 : En u v b y) (h2 : En u v c z) (h3 : En u v d w) (h4 : En u v e p) : En u v (Ar.s2 a b c d e) (@Ar.s2 α arA x y z w p) := by
  have ho : En u v F.one 1 := by have := En.cst (α := α) (u := u) (v := v) 1 0; rw [one_v] at this; exact this
  have := sop_sound ok2 (wt2 hu hv) (.cons h0 ho (.cons (Enc.neg h1) h2 (.cons (Enc.neg h3) h4 .nil)))
  rw [← q3_eq] at this
  rw [show x * 1 + (-y * z + (-w * p + 0)) = x - y * z - w * p by grind] at this; exact this
theorem Es3 {a b c d e f g : F} {x y z w p q r : α} (h0 : En u v a x) (h1 : En u v b y) (h2 : En u v c z) (h3 : En u v d w) (h4 : En u v e p) (h5 : En u v f q) (h6 : En u v g r) : En u v (Ar.s3 a b c d e f g) (@Ar.s3 α arA x y z w p q r) := by
  have ho : En u v F.one 1 := by have := En.cst (α := α) (u := u) (v := v) 1 0; rw [one_v] at this; exact this
  have := sop_sound ok2 (wt2 hu hv) (.cons h0 ho (.cons (Enc.neg h1) h2 (.cons (Enc.neg h3) h4 (.cons (Enc.neg h5) h6 .nil))))
  rw [← q4_eq] at this
  rw [show x * 1 + (-y * z + (-w * p + (-q * r + 0))) = x - y * z - w * p - q * r by grind] at this; exact this
theorem Esc {a : F} {x : α} (h0 : En u v a x) (k j : Int) : En u v (Ar.sc a k j) ((arA (α := α)).sc x k j) := by
  show En u v (F.sc a k j) (x * (k : α) * P j)
  unfold F.sc
  by_cases c : j = 0
  · rw [c]; have := Enc.zm h0 k; rw [show x * (k:α) = x * (k:α) * P 0 by rw [P_zero]; grind] at this; exact this
  · have := sop_sound ok2 (wt2 hu hv) (.cons h0 (En.cst k j) .nil)
    rw [← q1_eq, show x * ((k:α) * P j) + 0 = x * (k:α) * P j by grind] at this
    rw [decide_eq_false c]; exact this
end
section
variable (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1)
include hu hv hs
theorem Tadd {a b : F} {x y : α} (h0 : E3 u v σ a x) (h1 : E3 u v σ b y) : E3 u v σ ((@Ar.toAdd G _).add a b) ((arA (α := α)).toAdd.add x y) := Enc.add h0 h1
theorem Tneg {a : F} {x : α} (h0 : E3 u v σ a x) : E3 u v σ ((@Ar.toNeg G _).neg a) ((arA (α := α)).toNeg.neg x) := Enc.neg h0
theorem Tmul {a b : F} {x y : α} (h0 : E3 u v σ a x) (h1 : E3 u v σ b y) : E3 u v σ ((@Ar.toMul G _).mul a b) ((arA (α := α)).toMul.mul x y) := by
  have := sop_sound ok3 (wt3 hu hv hs) (.cons h0 h1 .nil)
  rw [← t1_eq] at this
  rw [show x * y + 0 = x * y by grind] at this; exact this
theorem Td2 {a b c d : F} {x y z w : α} (h0 : E3 u v σ a x) (h1 : E3 u v σ b y) (h2 : E3 u v σ c z) (h3 : E3 u v σ d w) : E3 u v σ (@Ar.d2 G _ a b c d) (@Ar.d2 α arA x y z w) := by
  have := sop_sound ok3 (wt3 hu hv hs) (.cons h0 h1 (.cons h2 h3 .nil))
  rw [← t2_eq] at this
  rw [show x * y + (z * w + 0) = x * y + z * w by grind] at this; exact this
theorem Td3 {a b c d e f : F} {x y z w p q : α} (h0 : E3 u v σ a x) (h1 : E3 u v σ b y) (h2 : E3 u v σ c z) (h3 : E3 u v σ d w) (h4 : E3 u v σ e p) (h5 : E3 u v σ f q) : E3 u v σ (@Ar.d3 G _ a b c d e f) (@Ar.d3 α arA x y z w p q) := by
  have := sop_sound ok3 (wt3 hu hv hs) (.cons h0 h1 (.cons h2 h3 (.cons h4 h5 .nil)))
  rw [← t3_eq] at this
  rw [show x * y + (z * w + (p * q + 0)) = x * y + z * w + p * q by grind] at this; exact this
theorem Td4 {a b c d e f g h : F} {x y z w p q r t : α} (h0 : E3 u v σ a x) (h1 : E3 u v σ b y) (h2 : E3 u v σ c z) (h3 : E3 u v σ d w) (h4 : E3 u v σ e p) (h5 : E3 u v σ f q) (h6 : E3 u v σ g r) (h7 : E3 u v σ h t) : E3 u v σ (@Ar.d4 G _ a b c d e f g h) (@Ar.d4 α arA x y z w p q r t) := by
  have := sop_sound ok3 (wt3 hu hv hs) (.cons h0 h1 (.cons h2 h3 (.cons h4 h5 (.cons h6 h7 .nil))))
  rw [← t4_eq] at this
  rw [show x * y + (z * w + (p * q + (r * t + 0))) = x * y + z * w + p * q + r * t by grind] at this; exact this
theorem Td5 {a b c d e f g h i j : F} {x y z w p q r t n m : α} (h0 : E3 u v σ a x) (h1 : E3 u v σ b y) (h2 : E3 u v σ c z) (h3 : E3 u v σ d w) (h4 : E3 u v σ e p) (h5 : E3 u v σ f q) (h6 : E3 u v σ g r) (h7 : E3 u v σ h t) (h8 : E3 u v σ i n) (h9 : E3 u v σ j m) : E3 u v σ (@Ar.d5 G _ a b c d e f g h i j) (@Ar.d5 α arA x y z w p q r t n m) := by
  have := sop_sound ok3 (wt3 hu hv hs) (.cons h0 h1 (.cons h2 h3 (.cons h4 h5 (.cons h6 h7 (.cons h8 h9 .nil)))))
  rw [← t5_eq] at this
  rw [show x * y + (z * w + (p * q + (r * t + (n * m + 0)))) = x * y + z * w + p * q + r * t + n * m by grind] at this; exact this
theorem Td6 {a b c d e f g h i j k l : F} {x y z w p q r t n m x' y' : α} (h0 : E3 u v σ a x) (h1 : E3 u v σ b y) (h2 : E3 u v σ c z) (h3 : E3 u v σ d w) (h4 : E3 u v σ e p) (h5 : E3 u v σ f q) (h6 : E3 u v σ g r) (h7 : E3 u v σ h t) (h8 : E3 u v σ i n) (h9 : E3 u v σ j m) (h10 : E3 u v σ k x') (h11 : E3 u v σ l y') : E3 u v σ (@Ar.d6 G _ a b c d e f g h i j k l) (@Ar.d6 α arA x y z w p q r t n m x' y') := by
  have := sop_sound ok3 (wt3 hu hv hs) (.cons h0 h1 (.cons h2 h3 (.cons h4 h5 (.cons h6 h7 (.cons h8 h9 (.cons h10 h11 .nil))))))
  rw [← t6_eq] at this
  rw [show x * y + (z * w + (p * q + (r * t + (n * m + (x' * y' + 0))))) = x * y + z * w + p * q + r * t + n * m + x' * y' by grind] at this; exact this
theorem Ts1 {a b c : F} {x y z : α} (h0 : E3 u v σ a x) (h1 : E3 u v σ b y) (h2 : E3 u v σ c z) : E3 u v σ (@Ar.s1 G _ a b c) (@Ar.s1 α arA x y z) := by
  have ho : E3 u v σ F.one 1 := by have := E3.cst (α := α) (u := u) (v := v) (σ := σ) 1 0; rw [one_v] at this; exact this
  have := sop_sound ok3 (wt3 hu hv hs) (.cons h0 ho (.cons (Enc.neg h1) h2 .nil))
  rw [← t2_eq] at this
  rw [show x * 1 + (-y * z + 0) = x - y * z by grind] at this; exact this
theorem Tsc {a : F} {x : α} (h0 : E3 u v σ a x) (k j : Int) : E3 u v σ (@Ar.sc G _ a k j) ((arA (α := α)).sc x k j) := by
  show E3 u v σ (G.sc a k j) (x * (k : α) * P j)
  unfold G.sc
  by_cases c : j = 0
  · rw [c]; have := Enc.zm h0 k; rw [show x * (k:α) = x * (k:α) * P 0 by rw [P_zero]; grind] at this; exact this
  · have := sop_sound ok3 (wt3 hu hv hs) (.cons h0 (E3.cst k j) .nil)
    rw [← t1_eq, show x * ((k:α) * P j) + 0 = x * (k:α) * P j by grind] at this
    rw [decide_eq_false c]; exact this
end
/-! ## the coordinates, the square root of 3 and the inverse -/
theorem affu_sound (hu : Bd u 1) (n : Int) (k : Nat) : En u v (F.affu n k) (((n : α) + u) * P k) := by
  unfold F.affu
  cases hc : Nat.ble k 40 with
  | false => exact bad_enc _
  | true =>
    have hk : k ≤ 40 := Nat.le_of_ble_eq_true hc
    intro _
    refine ⟨[n * 2 ^ (40 - k), 2 ^ (40 - k)], ⟨show 2 ≤ 79 by decide, ⟨fun q => absurd q (by decide), fun q => absurd q (by decide), trivial⟩, ?_, ?_⟩, ?_⟩
    · show _ + _ * (_ + _ * (0:Int)) = n * 2 ^ (40 - k) + 2 ^ (40 - k) * 2 ^ 128; omega
    · show (n * 2 ^ (40 - k)).natAbs + ((2 ^ (40 - k) : Int).natAbs + 0) ≤ (n.natAbs + 1) * 2 ^ (40 - k)
      rw [Int.natAbs_mul, Int.natAbs_pow, Nat.add_mul]; simp
    · show Bd (_ - (((n * 2 ^ (40 - k) : Int) : α) * mo u v 0 0 + (((2 ^ (40 - k) : Int) : α) * mo u v 0 1 + 0))) (nc 0)
      have e : (P (k:Int) : α) * QQ = 2 ^ (40 - k) := by
        unfold QQ; rw [nc_pow, ← P_neg_nat, ← P_neg_nat, ← P_add]; congr 1; omega
      have m1 : mo u v 0 1 = u := by unfold mo; show u ^ 1 * v ^ 0 * 0 ^ 0 = u; rw [Semiring.pow_zero, Semiring.pow_zero]; grind
      rw [mo_0, m1, nc_zero, Ring.intCast_mul, cast_two_pow, ← e]; constructor <;> grind
theorem affv_sound (hv : Bd v 1) (n : Int) (k : Nat) : En u v (F.affv n k) (((n : α) + v) * P k) := by
  unfold F.affv
  cases hc : Nat.ble k 40 with
  | false => exact bad_enc _
  | true =>
    have hk : k ≤ 40 := Nat.le_of_ble_eq_true hc
    intro _
    refine ⟨[n * 2 ^ (40 - k), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2 ^ (40 - k)], ⟨show 14 ≤ 79 by decide, ?_, ?_, ?_⟩, ?_⟩
    · unfold Sp Sp Sp Sp Sp Sp Sp Sp Sp Sp Sp Sp Sp Sp Sp
      exact ⟨fun q => absurd q (by decide), fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun q => absurd q (by decide), trivial⟩
    · simp only [pk]; show _ = n * 2 ^ (40 - k) + 2 ^ (40 - k) * 2 ^ 1664; generalize (2:Int) ^ (40 - k) = q; omega
    · simp only [abL]; show _ ≤ (n.natAbs + 1) * 2 ^ (40 - k)
      rw [Int.natAbs_mul, Int.natAbs_pow, Nat.add_mul]; simp
    · simp only [evl]; show Bd _ (nc 0)
      have e : (P (k:Int) : α) * QQ = 2 ^ (40 - k) := by
        unfold QQ; rw [nc_pow, ← P_neg_nat, ← P_neg_nat, ← P_add]; congr 1; omega
      have m1 : mo u v 0 13 = v := by unfold mo; show u ^ 0 * v ^ 1 * 0 ^ 0 = v; rw [Semiring.pow_zero, Semiring.pow_zero]; grind
      simp only [Ring.intCast_zero, Nat.zero_add, Nat.reduceAdd]
      rw [mo_0, m1, nc_zero, Ring.intCast_mul, cast_two_pow, ← e]; constructor <;> grind
theorem r3_sound {r : α} (h0 : 0 ≤ r) (h : r ^ 2 = 3) : En u v r3F r := by
  intro _
  refine ⟨[1904410002820], ⟨by decide, ⟨fun q => absurd q (by decide), trivial⟩, by decide, by decide⟩, ?_⟩
  show Bd (_ - (((1904410002820 : Int) : α) * mo u v 0 0 + 0)) (nc 1)
  have hh : r * r = 3 := by grind
  have q0 := QQ_pos (α := α)
  have q2 : (QQ * QQ : α) = nc 1208925819614629174706176 := by unfold QQ; rw [← nc_mul]
  have k1 : (((1904410002820 : Int) : α)) ≤ QQ * r := by
    apply sq_le _ (mul_nn (lle q0) h0)
    rw [show QQ * r * (QQ * r) = QQ * QQ * (r * r) by grind, hh, q2, ← Ring.intCast_mul]
    have := cast_le (α := α) (show (1904410002820 : Int) * 1904410002820 ≤ 1208925819614629174706176 * 3 by decide)
    rw [Ring.intCast_mul _ 3, show ((3:Int):α) = 3 from Ring.intCast_ofNat 3] at this; exact this
  have k2 : QQ * r ≤ (((1904410002821 : Int) : α)) := by
    apply sq_le _ (castnn (by decide))
    rw [show QQ * r * (QQ * r) = QQ * QQ * (r * r) by grind, hh, q2, ← Ring.intCast_mul]
    have := cast_le (α := α) (show (1208925819614629174706176 : Int) * 3 ≤ 1904410002821 * 1904410002821 by decide)
    rw [Ring.intCast_mul _ 3, show ((3:Int):α) = 3 from Ring.intCast_ofNat 3] at this; exact this
  rw [show (1904410002821 : Int) = 1904410002820 + 1 by decide, Ring.intCast_add, Ring.intCast_one] at k2
  rw [mo_0, nc_one]; constructor <;> grind
/-- dropping the error leaves a model of its own polynomial -/
theorem Enc.strip {kp : Nat → Bool} {h : Nat} {w : Nat → α} {t : F} {x : α} (H : Enc kp h w t x) : ∃ y, Enc kp h w t.strip y := by
  by_cases c : t.m < 2 ^ 114
  · obtain ⟨a, r, _⟩ := H c
    have i : (QQ : α) * QQ⁻¹ = 1 := Field.mul_inv_cancel (by have := QQ_pos (α := α); grind)
    refine ⟨QQ⁻¹ * evl w 0 a, fun _ => ⟨a, ⟨r.l, r.s, r.c, r.m⟩, ?_⟩⟩
    show Bd _ (nc 0); rw [nc_zero, show QQ * (QQ⁻¹ * evl w 0 a) = QQ * QQ⁻¹ * evl w 0 a by grind, i]; constructor <;> grind
  · exact ⟨0, fun q => absurd q c⟩
theorem nwt_ex (hu : Bd u 1) (hv : Bd v 1) {f q : F} (hf : ∃ y, En u v f y) (hq : ∃ y, En u v q y) : ∃ y, En u v (nwt f q) y := by
  obtain ⟨x, hf⟩ := hf; obtain ⟨y, hq⟩ := hq
  exact Enc.strip (Emul hu hv hq (Es1 hu hv (En.cst 2 0) hf hq))
theorem inverse_sound (hu : Bd u 1) (hv : Bd v 1) {f r : F} {x : α} (H : En u v f x) (hr : inverse f = some r) : x ≠ 0 ∧ En u v r x⁻¹ := by
  have G0 := Enc.strip H
  obtain ⟨y, hq⟩ := nwt_ex hu hv G0 (nwt_ex hu hv G0 (nwt_ex hu hv G0 ⟨_, En.cst (α := α) (2 ^ 80 / f.c0 L2) 40⟩))
  unfold inverse at hr
  simp only at hr
  generalize nwt f.strip (nwt f.strip (nwt f.strip (F.cst (2 ^ 80 / f.c0 L2) 40))) = q at *
  have E := Es1 hu hv (En.cst 1 0) H hq
  rw [one_v] at E
  change En u v (Ar.s1 (Ar.cst 1 0) f q) (1 - x * y) at E
  generalize (Ar.s1 (Ar.cst 1 0) f q : F) = d at *
  cases hc : Nat.blt (d.m + d.e) (2 ^ 38) with
  | false => rw [hc] at hr; cases hr
  | true =>
  rw [hc] at hr; cases hr
  have hd : d.m + d.e < 2 ^ 38 := by rw [← Nat.blt_eq]; exact hc
  generalize hD : d.m + d.e = D at *
  have q0 := QQ_pos (α := α)
  have iq : (QQ : α) * QQ⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have ip := inv_pos q0
  have B0 := E.sup (wt2 hu hv).b (by omega)
  rw [hD] at B0
  have B : Bd (1 - x * y) (QQ⁻¹ * nc D) := by
    have := B0.scale (lle ip); rwa [show QQ⁻¹ * (QQ * (1 - x * y)) = QQ * QQ⁻¹ * (1 - x * y) by grind, iq, show 1 * (1 - x * y) = 1 - x * y by grind] at this
  have hlt : QQ⁻¹ * nc D < (1:α) := by
    have := cast_lt (α := α) (show (D:Int) < ((2 ^ 40 : Nat) : Int) by omega)
    have := OrderedRing.mul_lt_mul_of_pos_left this ip
    change QQ⁻¹ * nc D < QQ⁻¹ * QQ at this; rwa [show (QQ⁻¹ * QQ : α) = 1 by grind] at this
  refine ⟨?_, fun qm => ?_⟩
  · intro h0; rw [h0] at B; obtain ⟨b1, b2⟩ := B; grind
  · have qm : q.m < 2 ^ 114 := qm
    obtain ⟨a, ra, ea⟩ := hq qm
    have S := Enc.sup (wt2 hu hv).b hq qm
    have S2 : Bd y (QQ⁻¹ * nc (q.m + q.e)) := by
      have := S.scale (lle ip); rwa [show QQ⁻¹ * (QQ * y) = QQ * QQ⁻¹ * y by grind, iq, show 1 * y = y by grind] at this
    obtain ⟨_, R⟩ := inverse_bound B hlt S2
    refine ⟨a, ⟨ra.l, ra.s, ra.c, ra.m⟩, ?_⟩
    show Bd _ (nc (q.e + ((q.m + q.e) * D / (2 ^ 40 - D) + 1)))
    rw [nc_add]
    have R2 := (R.scale (lle q0)).add ea
    rw [show QQ * (x⁻¹ - y) + (QQ * y - evl (mo u v 0) 0 a) = QQ * x⁻¹ - evl (mo u v 0) 0 a by grind] at R2
    refine R2.mono ?_
    have hpos : 0 < 1 - QQ⁻¹ * (nc D : α) := by grind
    have hi : (1 - QQ⁻¹ * (nc D : α)) * (1 - QQ⁻¹ * (nc D : α))⁻¹ = 1 := Field.mul_inv_cancel (by grind)
    have key : QQ * (QQ⁻¹ * nc (q.m + q.e) * (QQ⁻¹ * nc D / (1 - QQ⁻¹ * nc D))) ≤ (nc ((q.m + q.e) * D / (2 ^ 40 - D) + 1) : α) := by
      rw [Field.div_eq_mul_inv]
      apply le_of_mul_le _ hpos
      rw [show ∀ s t n i j : α, s * (t * n * (i * j)) * (1 - t * (nc D : α)) = (s * t) * n * i * ((1 - t * nc D) * j) by intros; grind, hi, iq]
      have m : (q.m + q.e) * D ≤ ((q.m + q.e) * D / (2 ^ 40 - D) + 1) * (2 ^ 40 - D) := by
        have h1 := Nat.div_add_mod ((q.m + q.e) * D) (2 ^ 40 - D); have h2 := Nat.mod_lt ((q.m + q.e) * D) (show 0 < 2 ^ 40 - D by omega)
        generalize (q.m + q.e) * D = N at *; generalize 2 ^ 40 - D = K at *; generalize N / K = J at *
        rw [Nat.succ_mul, Nat.mul_comm J K]; omega
      have m2 := nc_le (α := α) m
      rw [nc_mul, nc_mul _ (2 ^ 40 - D)] at m2
      generalize (nc ((q.m + q.e) * D / (2 ^ 40 - D) + 1) : α) = K at *
      have e1 : (nc (2 ^ 40 - D) : α) = QQ - nc D := by
        have := nc_add (α := α) (2 ^ 40 - D) D; rw [show 2 ^ 40 - D + D = 2 ^ 40 by omega] at this; unfold QQ; grind
      rw [e1] at m2
      have m3 := OrderedRing.mul_le_mul_of_nonneg_left m2 (lle ip)
      grind
    grind
end Cert
end
section
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v : α}
attribute [local instance] arA
attribute [local irreducible] F.add F.sub F.mul F.neg F.sc F.cst En q1 q2 q3 q4 q5 q6
theorem Ecst (n j : Int) : En u v (Ar.cst n j : F) (Ar.cst n j : α) := En.cst n j
theorem Ezr : En u v (zr : F) (zr : α) := Ecst 0 0
structure JR (u v : α) (a : J F) (b : J α) : Prop where
  e : En u v a.v b.v
  ex : En u v a.x b.x
  ey : En u v a.y b.y
  exx : En u v a.xx b.xx
  exy : En u v a.xy b.xy
  eyy : En u v a.yy b.yy
structure CR (u v : α) (a : C2 F) (b : C2 α) : Prop where
  re : JR u v a.re b.re
  im : JR u v a.im b.im
/-- closes goals built from enclosures in the context -/
macro "rel" : tactic => `(tactic| repeat (first | assumption | exact Ezr | apply Ecst | apply Eadd | apply Esub | apply Emul | apply Eneg | apply Esc | apply Ed2 | apply Ed3 | apply Ed4 | apply Ed5 | apply Ed6 | apply Es1 | apply Es2 | apply Es3))
section
variable (hu : Bd u 1) (hv : Bd v 1)
theorem JR.cst {t : F} {x : α} (h : En u v t x) : JR u v (J.cst t) (J.cst x) := ⟨h, Ezr, Ezr, Ezr, Ezr, Ezr⟩
include hu hv
theorem JR.add {a b : J F} {x y : J α} (h : JR u v a x) (k : JR u v b y) : JR u v (a + b) (x + y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rel
theorem JR.sub {a b : J F} {x y : J α} (h : JR u v a x) (k : JR u v b y) : JR u v (a - b) (x - y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rel
theorem JR.neg {a : J F} {x : J α} (h : JR u v a x) : JR u v (-a) (-x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rel
theorem JR.sc {a : J F} {x : J α} (h : JR u v a x) (k j : Int) : JR u v (a.sc k j) (x.sc k j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rel
theorem JR.mul {a b : J F} {x y : J α} (h : JR u v a x) (k : JR u v b y) : JR u v (a * b) (x * y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rel
theorem JR.div {a b : J F} {x y : J α} {i : F} {t : α} (h : JR u v a x) (k : JR u v b y) (hi : En u v i t) :
    JR u v (a.div b i) (x.div y t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rel
end
macro "relJ" : tactic => `(tactic| repeat (first | assumption | exact JR.cst (by rel) | apply JR.add | apply JR.sub | apply JR.neg | apply JR.mul | apply JR.sc | apply JR.cst))
section
variable (hu : Bd u 1) (hv : Bd v 1)
include hu hv
theorem CR.add {a b : C2 F} {x y : C2 α} (h : CR u v a x) (k : CR u v b y) : CR u v (a + b) (x + y) :=
  ⟨h.re.add hu hv k.re, h.im.add hu hv k.im⟩
theorem CR.sub {a b : C2 F} {x y : C2 α} (h : CR u v a x) (k : CR u v b y) : CR u v (a - b) (x - y) :=
  ⟨h.re.sub hu hv k.re, h.im.sub hu hv k.im⟩
theorem CR.mul {a b : C2 F} {x y : C2 α} (h : CR u v a x) (k : CR u v b y) : CR u v (a * b) (x * y) := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨k1, k2⟩ := k; constructor <;> relJ
theorem CR.mi {a : C2 F} {x : C2 α} (h : CR u v a x) : CR u v a.mi x.mi := by
  obtain ⟨h1, h2⟩ := h; constructor <;> relJ
theorem CR.half {a : C2 F} {x : C2 α} (h : CR u v a x) : CR u v a.half x.half := by
  obtain ⟨h1, h2⟩ := h; constructor <;> relJ
theorem dotR {a b : C2 F} {x y : C2 α} (h : CR u v a x) (k : CR u v b y) : JR u v (dotC a b) (dotC x y) := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨k1, k2⟩ := k; unfold dotC; relJ
theorem chartR (k : Nat) {a b : J F} {x y : J α} (h : JR u v a x) (h' : JR u v b y) :
    CR u v (chart k a b).1 (chart k x y).1 ∧ CR u v (chart k a b).2 (chart k x y).2 := by
  have o : JR u v (J.cst (Ar.cst 1 0 : F)) (J.cst (Ar.cst 1 0 : α)) := JR.cst (Ecst 1 0)
  have z' : JR u v (J.cst (zr : F)) (J.cst (zr : α)) := JR.cst Ezr
  unfold chart; simp only
  split
  · exact ⟨⟨h, h'⟩, ⟨o, z'⟩⟩
  split
  · exact ⟨⟨o, z'⟩, ⟨h, h'⟩⟩
  split <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> relJ
structure R3 (u v : α) (a : J F × J F × J F) (b : J α × J α × J α) : Prop where
  h1 : JR u v a.1 b.1
  h2 : JR u v a.2.1 b.2.1
  h3 : JR u v a.2.2 b.2.2
theorem psiR {r : F} {ρ : α} (hr : En u v r ρ) {ab : C2 F × C2 F} {xy : C2 α × C2 α} (h1 : CR u v ab.1 xy.1) (h2 : CR u v ab.2 xy.2) :
    R3 u v (psiND r ab).1 (psiND ρ xy).1 ∧ JR u v (psiND r ab).2 (psiND ρ xy).2 := by
  have a2 := h1.mul hu hv h1; have b2 := h2.mul hu hv h2; have p := h1.mul hu hv h2
  have a4 := a2.mul hu hv a2; have b4 := b2.mul hu hv b2; have q := p.mul hu hv p
  have r2 : JR u v (J.cst (Ar.sc r 2 0)) (J.cst (Ar.sc ρ 2 0)) := JR.cst (Esc hu hv hr 2 0)
  have m : CR u v ⟨(ab.1 * ab.2 * (ab.1 * ab.2)).re * J.cst (Ar.sc r 2 0), (ab.1 * ab.2 * (ab.1 * ab.2)).im * J.cst (Ar.sc r 2 0)⟩
      ⟨(xy.1 * xy.2 * (xy.1 * xy.2)).re * J.cst (Ar.sc ρ 2 0), (xy.1 * xy.2 * (xy.1 * xy.2)).im * J.cst (Ar.sc ρ 2 0)⟩ :=
    ⟨q.re.mul hu hv r2, q.im.mul hu hv r2⟩
  have df := a4.sub hu hv b4
  have d := df.add hu hv m; have ds := df.sub hu hv m
  have n1 := (p.mul hu hv (a2.sub hu hv b2)).mi hu hv
  have n2 := p.mul hu hv (a2.add hu hv b2)
  have n3 := ((a4.add hu hv b4).mi hu hv).half hu hv
  have dd := dotR hu hv d d; have nd := dotR hu hv n3 d
  have x1 := dotR hu hv n1 d; have x2 := dotR hu hv n2 d
  have y1 := dotR hu hv n1 n1; have y2 := dotR hu hv n2 n2; have y3 := dotR hu hv n3 n3; have y4 := dotR hu hv ds d
  refine ⟨⟨x1, x2, nd.add hu hv (dd.sc hu hv 1 1)⟩, ?_⟩
  exact ((((y1.add hu hv y2).add hu hv y3).sc hu hv 1 1).sub hu hv (y4.sc hu hv 1 3)).add hu hv nd |>.add hu hv (dd.sc hu hv 1 2)
theorem sphR {ab : C2 F × C2 F} {xy : C2 α × C2 α} (h1 : CR u v ab.1 xy.1) (h2 : CR u v ab.2 xy.2) :
    R3 u v (sphND ab).1 (sphND xy).1 ∧ JR u v (sphND ab).2 (sphND xy).2 := by
  have aa := dotR hu hv h1 h1; have bb := dotR hu hv h2 h2; have ab' := dotR hu hv h1 h2
  exact ⟨⟨ab'.sc hu hv 2 0, ((h1.im.mul hu hv h2.re).sub hu hv (h1.re.mul hu hv h2.im)).sc hu hv 2 0, bb.sub hu hv aa⟩, aa.add hu hv bb⟩
end
end Cert
end
section
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v : α}
attribute [local instance] arA
attribute [local irreducible] F.add F.sub F.mul F.neg F.sc F.cst En q1 q2 q3 q4 q5 q6
universe a1 a2
inductive LL {A : Type a1} {B : Type a2} (R : A → B → Prop) : List A → List B → Prop
  | nil : LL R [] []
  | cons {a b as bs} : R a b → LL R as bs → LL R (a :: as) (b :: bs)
structure DR (u v : α) (a : D5 F) (b : D5 α) : Prop where
  ex : En u v a.x b.x
  ey : En u v a.y b.y
  exx : En u v a.xx b.xx
  exy : En u v a.xy b.xy
  eyy : En u v a.yy b.yy
theorem JR.d5 {a : J F} {b : J α} (h : JR u v a b) : DR u v a.d5 b.d5 := ⟨h.ex, h.ey, h.exx, h.exy, h.eyy⟩
structure QR (u v : α) (a : Cub F) (b : Cub α) : Prop where
  h0 : DR u v a.q0 b.q0
  h1 : DR u v a.q1 b.q1
  h2 : DR u v a.q2 b.q2
  h3 : DR u v a.q3 b.q3
/-- a selector of one of the five derivatives -/
def Sel (fF : D5 F → F) (fα : D5 α → α) : Prop := ∀ (u v : α) a b, DR u v a b → En u v (fF a) (fα b)
theorem sx : Sel (α := α) D5.x D5.x := fun _ _ _ _ h => h.ex
theorem sy : Sel (α := α) D5.y D5.y := fun _ _ _ _ h => h.ey
theorem sxx : Sel (α := α) D5.xx D5.xx := fun _ _ _ _ h => h.exx
theorem sxy : Sel (α := α) D5.xy D5.xy := fun _ _ _ _ h => h.exy
theorem syy : Sel (α := α) D5.yy D5.yy := fun _ _ _ _ h => h.eyy
section
variable (hu : Bd u 1) (hv : Bd v 1)
include hu hv
theorem lin0R {fF : D5 F → F} {fα : D5 α → α} (hf : Sel fF fα) : ∀ (cs : List Int) {ms : List (D5 F)} {ns : List (D5 α)},
    LL (DR u v) ms ns → En u v (lin0 fF cs ms) (lin0 fα cs ns)
  | [], _, _, _ => by unfold lin0; exact Ezr
  | c :: cs, _, _, .nil => by unfold lin0; exact Ezr
  | c :: cs, _, _, .cons h hs => by
    unfold lin0; by_cases c0 : c = 0
    · rw [decide_eq_true c0]; exact lin0R hf cs hs
    · rw [decide_eq_false c0]; exact Eadd hu hv (Esc hu hv (hf _ _ _ _ h) _ _) (lin0R hf cs hs)
theorem linR {fF : D5 F → F} {fα : D5 α → α} (hf : Sel fF fα) (cs : List Int) {ms : List (D5 F)} {ns : List (D5 α)}
    (h : LL (DR u v) ms ns) : En u v (lin fF cs ms) (lin fα cs ns) := Esc hu hv (lin0R hu hv hf cs h) 1 16
theorem linDR (cs : List Int) {ms : List (D5 F)} {ns : List (D5 α)} (h : LL (DR u v) ms ns) : DR u v (linD cs ms) (linD cs ns) :=
  ⟨linR hu hv sx cs h, linR hu hv sy cs h, linR hu hv sxx cs h, linR hu hv sxy cs h, linR hu hv syy cs h⟩
theorem monosR {X Y Z : J F} {x y z : J α} (hx : JR u v X x) (hy : JR u v Y y) (hz : JR u v Z z) :
    LL (JR u v) (monos X Y Z) (monos x y z) := by
  have o : JR u v (J.cst (Ar.cst 1 0 : F)) (J.cst (Ar.cst 1 0 : α)) := JR.cst (Ecst 1 0)
  have yz := hy.mul hu hv hz; have yy := hy.mul hu hv hy; have xz := hx.mul hu hv hz; have xy := hx.mul hu hv hy; have xx := hx.mul hu hv hx
  exact .cons o (.cons hz (.cons hy (.cons yz (.cons yy (.cons (yy.mul hu hv hz) (.cons (yy.mul hu hv hy) (.cons hx (.cons xz (.cons xy
    (.cons (xy.mul hu hv hz) (.cons (xy.mul hu hv hy) (.cons xx (.cons (xx.mul hu hv hz) (.cons (xx.mul hu hv hy) (.cons (xx.mul hu hv hx) .nil)))))))))))))))
theorem mapD5 : ∀ {a : List (J F)} {b : List (J α)}, LL (JR u v) a b → LL (DR u v) (a.map J.d5) (b.map J.d5)
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h.d5 (mapD5 hs)
structure QQs (u v : α) (a : Cub F × Cub F × Cub F) (b : Cub α × Cub α × Cub α) : Prop where
  h1 : QR u v a.1 b.1
  h2 : QR u v a.2.1 b.2.1
  h3 : QR u v a.2.2 b.2.2
theorem cubsR {p q : J F × J F × J F} {p' q' : J α × J α × J α} (h : R3 u v p p') (k : R3 u v q q') : QQs u v (cubs p q) (cubs p' q') := by
  have m := mapD5 hu hv (monosR hu hv k.h1 k.h2 k.h3)
  exact ⟨⟨h.h1.d5, linDR hu hv _ m, linDR hu hv _ m, linDR hu hv _ m⟩, ⟨h.h2.d5, linDR hu hv _ m, linDR hu hv _ m, linDR hu hv _ m⟩,
    ⟨h.h3.d5, linDR hu hv _ m, linDR hu hv _ m, linDR hu hv _ m⟩⟩

end
end Cert
end
