/- Lemma 2.3 of the proof by hand, put together: the cut-off, the new height, the touching sphere. -/
import Cat
open Lean Lean.Grind Std Spec Cert
open Cert hiding dot
universe w
namespace Hand
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
theorem xy_le {x y ρ : α} (r0 : 0 < ρ) (e : ρ ^ 2 = x ^ 2 + y ^ 2) : Bd (x * ρ⁻¹) 1 ∧ Bd (y * ρ⁻¹) 1 := by
  have i := inv1 r0; have p := inv_pos r0
  have f : ∀ x y : α, ρ ^ 2 = x ^ 2 + y ^ 2 → Bd (x * ρ⁻¹) 1 := fun x y e => by
    have a : Bd x ρ := by
      have := sqs y
      constructor <;> refine Classical.byContradiction fun n => ?_
      · have := OrderedRing.mul_pos (show 0 < -ρ - x by grind) (show 0 < ρ - x by grind); grind
      · have := OrderedRing.mul_pos (show 0 < x - ρ by grind) (show 0 < x + ρ by grind); grind
    have := a.mul (Bd.self (lle p)); rw [i] at this; exact this
  exact ⟨f x y e, f y x (by grind)⟩
/-- catenoid minus (w log ρ + d) -/
noncomputable def rcat (w x y : α) : Jt α := let n := x ^ 2 + y ^ 2; let s := 1 - w ^ 2 * n⁻¹; let Q := q2 s
  ⟨w * lg ((1 + q1 s) / 2), w * x * n⁻¹ * (Q - 1), w * y * n⁻¹ * (Q - 1), w * n⁻¹ * (Q - 1) - w * x ^ 2 * n⁻¹ ^ 2 * (Q + Q ^ 3 - 2), -(w * x * y * n⁻¹ ^ 2 * (Q + Q ^ 3 - 2)),
    w * n⁻¹ * (Q - 1) - w * y ^ 2 * n⁻¹ ^ 2 * (Q + Q ^ 3 - 2)⟩
/-- its derivatives of order i are at most 14w³/ρ^(2+i) -/
theorem rcat_le (H : Complete α) {w d x y ρ : α} (w0 : 0 < w) (r0 : 0 < ρ) (e : ρ ^ 2 = x ^ 2 + y ^ 2) (h : 2 * w ≤ ρ) :
    jcat w d x y = (jlog w d x y).add (rcat w x y) ∧ (rcat w x y).Le (14 * w ^ 3 * ρ⁻¹ ^ 2) (14 * w ^ 3 * ρ⁻¹ ^ 3) (14 * w ^ 3 * ρ⁻¹ ^ 4) := by
  have i := inv1 r0; have p := inv_pos r0
  have ni : (x ^ 2 + y ^ 2)⁻¹ = ρ⁻¹ ^ 2 := by rw [← e]; exact inv_eq (by grind)
  have ni2 : ((x ^ 2 + y ^ 2) ^ 2)⁻¹ = ρ⁻¹ ^ 4 := by rw [← e]; exact inv_eq (by grind)
  obtain ⟨bx, by'⟩ := xy_le r0 e
  have t : w * ρ⁻¹ ≤ 1 / 2 := by have := OrderedRing.mul_le_mul_of_nonneg_right h (lle p); grind
  have t0 := OrderedRing.mul_pos w0 p
  have t2 : w ^ 2 * ρ⁻¹ ^ 2 ≤ 1 / 4 := by have := mul_nn (show 0 ≤ 1 / 2 - w * ρ⁻¹ by grind) (show 0 ≤ 1 / 2 + w * ρ⁻¹ by grind); grind
  have t3 : 0 < w ^ 2 * ρ⁻¹ ^ 2 := by have := OrderedRing.mul_pos t0 t0; grind
  obtain ⟨o1, o2, o3⟩ := q_ok H (show 0 < 1 - w ^ 2 * ρ⁻¹ ^ 2 by grind)
  have L := lg_lo H (x := (1 + q1 (1 - w ^ 2 * ρ⁻¹ ^ 2)) / 2) (by grind)
  have N : ∀ m, 0 ≤ w * ρ⁻¹ ^ m := fun m => mul_nn (lle w0) (lle (pow_ps p m))
  refine ⟨?_, ?_⟩
  · simp only [jcat, jlog, rcat, Jt.add, Field.div_eq_mul_inv, ni, ni2, Jt.mk.injEq]
    clear L N; generalize q2 (1 - w ^ 2 * ρ⁻¹ ^ 2) = Q at *; clear o1 o2 o3 t0 t2 t3 t bx by' h p ni ni2
    have e1 : x ^ 2 * ρ⁻¹ ^ 4 + y ^ 2 * ρ⁻¹ ^ 4 = ρ⁻¹ ^ 2 := by generalize ρ⁻¹ = R at *; grind
    generalize ρ⁻¹ = R at *; clear i e; and_intros <;> grind
  simp only [rcat, ni]; generalize q1 (1 - w ^ 2 * ρ⁻¹ ^ 2) = q at *; generalize q2 (1 - w ^ 2 * ρ⁻¹ ^ 2) = Q at *
  generalize eE : w ^ 2 * ρ⁻¹ ^ 2 = E at *
  have q3 : 3 / 4 ≤ q := Classical.byContradiction fun n => by have := OrderedRing.mul_pos (show 0 < 3 / 4 - q by grind) (show 0 < 3 / 4 + q by grind); grind
  have qle : q ≤ 1 := Classical.byContradiction fun n => by have := OrderedRing.mul_pos (show 0 < q - 1 by grind) (show 0 < q + 1 by grind); grind
  have q4 : 1 - q ≤ E := by have := mul_nn (show 0 ≤ 1 - q by grind) (lle o1); grind
  have Q0 : 0 < Q := Classical.byContradiction fun n => by have := mul_nn (lle o1) (show 0 ≤ -Q by grind); grind
  have Q4 : Q ≤ 4 / 3 := by have := mul_nn (show 0 ≤ q - 3 / 4 by grind) (lle Q0); grind
  have Q1 : 0 ≤ Q - 1 ∧ Q - 1 ≤ 2 * E := by
    have a := mul_nn (show 0 ≤ 1 - q by grind) (lle Q0); have b := mul_nn (show 0 ≤ E - (1 - q) by grind) (lle Q0); have c := mul_nn (lle t3) (show 0 ≤ 4 / 3 - Q by grind); constructor <;> grind
  have Q3 : 0 ≤ Q + Q ^ 3 - 2 ∧ Q + Q ^ 3 - 2 ≤ 12 * E := by
    have a := mul_nn Q1.1 (show 0 ≤ Q ^ 2 + Q + 2 by have := OrderedRing.mul_pos Q0 Q0; grind)
    have b := mul_nn Q1.1 (show 0 ≤ 6 - (Q ^ 2 + Q + 2) by have := mul_nn (show 0 ≤ 4 / 3 - Q by grind) (show 0 ≤ 4 / 3 + Q by grind); grind); constructor <;> grind
  have l : Bd (lg ((1 + q) / 2)) E := by
    obtain ⟨a, b⟩ := L (by grind); have j := inv1 (show 0 < (1 + q) / 2 by grind); have jp := inv_pos (show 0 < (1 + q) / 2 by grind)
    generalize ((1 + q) / 2)⁻¹ = J at *
    have J2 : J ≤ 4 / 3 := by have := mul_nn (show 0 ≤ (1 + q) / 2 - 3 / 4 by grind) (lle jp); grind
    have c := mul_nn (show 0 ≤ 1 - q by grind) (show 0 ≤ 4 / 3 - J by grind); constructor <;> grind
  have bQ : Bd (Q - 1) (2 * E) := ⟨by grind, by grind⟩; have bQ3 : Bd (Q + Q ^ 3 - 2) (12 * E) := ⟨by grind, by grind⟩
  have bw : ∀ m, Bd (w * ρ⁻¹ ^ m) (w * ρ⁻¹ ^ m) := fun m => Bd.self (N m)
  have w3 : ∀ m, w * ρ⁻¹ ^ m * E = w ^ 3 * ρ⁻¹ ^ (m + 2) := fun m => by rw [← eE]; grind
  have W : ∀ m, 0 ≤ w ^ 3 * ρ⁻¹ ^ m := fun m => mul_nn (lle (pow_ps w0 3)) (lle (pow_ps p m))
  have a0 := (bw 0).mul l; have b1 := bx.mul ((bw 1).mul bQ); have b2 := by'.mul ((bw 1).mul bQ)
  have c0 := (bw 2).mul bQ; have c1 := (bx.mul bx).mul ((bw 2).mul bQ3); have c2 := (bx.mul by').mul ((bw 2).mul bQ3); have c3 := (by'.mul by').mul ((bw 2).mul bQ3)
  have w0' := w3 0; have w1 := w3 1; have w2 := w3 2; have W2 := W 2; have W3 := W 3; have W4 := W 4
  clear bw w3 W L N Q3 Q1 bQ bQ3 q4 qle q3 Q4 Q0 l o1 o2 o3 t t0 t2 t3 h i ni ni2 e r0 w0 eE
  constructor
  · exact cast (by congr 1; grind) (a0.mono (show _ ≤ 14 * w ^ 3 * ρ⁻¹ ^ 2 by grind))
  · exact cast (by congr 1; grind) (b1.mono (show _ ≤ 14 * w ^ 3 * ρ⁻¹ ^ 3 by grind))
  · exact cast (by congr 1; grind) (b2.mono (show _ ≤ 14 * w ^ 3 * ρ⁻¹ ^ 3 by grind))
  · exact cast (by congr 1; grind) ((c0.add c1.neg).mono (show _ ≤ 14 * w ^ 3 * ρ⁻¹ ^ 4 by grind))
  · exact cast (by congr 1; grind) (c2.neg.mono (show _ ≤ 14 * w ^ 3 * ρ⁻¹ ^ 4 by grind))
  · exact cast (by congr 1; grind) ((c0.add c3.neg).mono (show _ ≤ 14 * w ^ 3 * ρ⁻¹ ^ 4 by grind))
/-! ## The cut-off
χ = 1 - 3t² + 2t³ with t = (4ρ²/ρ₁² - 1)/3: from 1 at ρ = ρ₁/2 to 0 at ρ = ρ₁, with the derivative 0 at both ends. K = 1/ρ₁² -/
def cut (K x y : α) : Jt α := let t := (4 * ((x ^ 2 + y ^ 2) * K) - 1) / 3; let p := 8 * (t ^ 2 - t); let r := 32 / 3 * (2 * t - 1)
  ⟨1 - 3 * t ^ 2 + 2 * t ^ 3, 2 * x * K * p, 2 * y * K * p, 2 * K * p + 4 * x ^ 2 * K ^ 2 * r, 4 * x * y * K ^ 2 * r, 2 * K * p + 4 * y ^ 2 * K ^ 2 * r⟩
theorem cut_jet (K x y : α) : IsJet (cut K) x y := fun X Y p q s e e' a b => by
  subst e e'
  have S := ((((a.mul a).add (b.mul b)).smul (4 * K / 3)).sub (.cst (1 / 3) s)).congr (g := fun t => (4 * ((X t ^ 2 + Y t ^ 2) * K) - 1) / 3) (fun _ => by grind) rfl
  have S2 := S.mul S; have S3 := S2.mul S; have P := (S2.sub S).smul 8
  refine ⟨(((HasD.cst 1 s).sub (S2.smul 3)).add (S3.smul 2)).congr (fun _ => by simp only [cut]; grind) ?_, ((a.smul (2 * K)).mul P).congr (fun _ => by simp only [cut]; grind) ?_,
    ((b.smul (2 * K)).mul P).congr (fun _ => by simp only [cut]; grind) ?_⟩ <;> simp only [cut] <;> clear S S2 S3 P a b <;> grind
theorem step {t : α} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ 1 - 3 * t ^ 2 + 2 * t ^ 3 ∧ 1 - 3 * t ^ 2 + 2 * t ^ 3 ≤ 1 := by
  have a := mul_nn (sqs (1 - t)) (show 0 ≤ 1 + 2 * t by grind); have b := mul_nn (sqs t) (show 0 ≤ 3 - 2 * t by grind)
  clear h0 h1; constructor <;> grind
theorem cut_ok {ρ1 : α} (h : 0 < ρ1) : Cut 47 (ρ1 / 2) ρ1 (cut (ρ1⁻¹ ^ 2)) := fun x y ρ r0 e h1 h2 => by
  refine ⟨?_, by simp only [cut, show (-x) ^ 2 = x ^ 2 by grind, show (-y) ^ 2 = y ^ 2 by grind, Jt.mk.injEq]; and_intros <;> grind⟩
  obtain ⟨bx, by'⟩ := xy_le r0 e; have i := inv1 r0; have p := inv_pos r0; have i1 := inv1 h; have p1 := inv_pos h
  have s1 : ρ * ρ1⁻¹ ≤ 1 := by have := OrderedRing.mul_le_mul_of_nonneg_right h2 (lle p1); grind
  have s2 : 1 / 2 ≤ ρ * ρ1⁻¹ := by have := OrderedRing.mul_le_mul_of_nonneg_right h1 (lle p1); grind
  have e1 : (x ^ 2 + y ^ 2) * ρ1⁻¹ ^ 2 = (ρ * ρ1⁻¹) ^ 2 := by rw [← e]; grind
  simp only [cut, e1]; generalize eS : ρ * ρ1⁻¹ = S at *
  have k : ρ1⁻¹ = S * ρ⁻¹ := by rw [← eS]; grind
  have S0 : 0 ≤ S := by grind
  have t0 : 0 ≤ (4 * S ^ 2 - 1) / 3 := by have := mul_nn (show 0 ≤ S - 1 / 2 by grind) (show 0 ≤ S + 1 / 2 by grind); grind
  have t1 : (4 * S ^ 2 - 1) / 3 ≤ 1 := by have := mul_nn (show 0 ≤ 1 - S by grind) (show 0 ≤ 1 + S by grind); grind
  rw [k]; generalize (4 * S ^ 2 - 1) / 3 = t at *
  have u := mul_nn t0 (show 0 ≤ 1 - t by grind)
  have bp : Bd (8 * (t ^ 2 - t)) 2 := by have := sqs (2 * t - 1); constructor <;> grind
  have br : Bd (32 / 3 * (2 * t - 1)) (32 / 3) := by constructor <;> grind
  have bv : Bd (1 - 3 * t ^ 2 + 2 * t ^ 3) 47 := by have := step t0 t1; constructor <;> grind
  have bS : Bd (S ^ 2) 1 := by have := mul_nn (show 0 ≤ 1 - S by grind) (show 0 ≤ 1 + S by grind); have := sqs S; constructor <;> grind
  have b2 := Bd.self (show (0 : α) ≤ 2 by grind); have b4 := Bd.self (show (0 : α) ≤ 4 by grind)
  have R1 := Bd.self (lle p); have R2 := Bd.self (lle (pow_ps p 2)); have o := lle p; have o2 := lle (pow_ps p 2)
  have a1 := (((b2.mul bx).mul bS).mul bp).mul R1; have a2 := (((b2.mul by').mul bS).mul bp).mul R1
  have d := ((b2.mul bS).mul bp).mul R2; have d4 := (b4.mul (bS.mul bS)).mul br
  have c1 := (d4.mul (bx.mul bx)).mul R2; have c2 := (d4.mul (bx.mul by')).mul R2; have c3 := (d4.mul (by'.mul by')).mul R2
  clear d4 R1 R2 b2 b4 bS bp br u t1 t0 S0 k eS e1 s1 s2 i1 p1 i p bx by' e h1 h2 r0 h
  constructor
  · exact bv
  · exact cast (by congr 1; grind) (a1.mono (show _ ≤ 47 * ρ⁻¹ by grind))
  · exact cast (by congr 1; grind) (a2.mono (show _ ≤ 47 * ρ⁻¹ by grind))
  · exact cast (by congr 1; grind) ((d.add c1).mono (show _ ≤ 47 * ρ⁻¹ ^ 2 by grind))
  · exact cast (by congr 1; grind) (c2.mono (show _ ≤ 47 * ρ⁻¹ ^ 2 by grind))
  · exact cast (by congr 1; grind) ((d.add c3).mono (show _ ≤ 47 * ρ⁻¹ ^ 2 by grind))
/-! ## The new height -/
theorem Tail.mono {C C' w d a b : α} {U : α → α → Jt α} (h : Tail C w d a b U) (c : C ≤ C') : Tail C' w d a b U := by
  obtain ⟨o, r, h⟩ := h; refine ⟨o, r, fun x y ρ p e a b => ?_⟩
  obtain ⟨E, ho, hr, ev⟩ := h x y ρ p e a b
  have m : ∀ n, C * ρ⁻¹ ^ n ≤ C' * ρ⁻¹ ^ n := fun n => OrderedRing.mul_le_mul_of_nonneg_right c (lle (pow_ps (inv_pos p) n))
  exact ⟨E, ho.mono (by have := m 1; grind) (m 2) (m 3), hr.mono (m 2) (m 3) (m 4), ev⟩
/-- the new height on the ring: χU + (1 - χ)(catenoid) -/
noncomputable def newh (w d ρ1 : α) (U : α → α → Jt α) : α → α → Jt α := mix (cut (ρ1⁻¹ ^ 2)) U (jcat w d)
def C2 (C : α) : α := 377 * (C + 14 * C ^ 3)
theorem newh_tail (H : Complete α) {C w d ρ1 R : α} {U : α → α → Jt α} (hU : Tail C w d (ρ1 / 2) R U) (w0 : 0 < w) (wC : w ≤ C) (h : 4 * w ≤ ρ1) (hR : ρ1 ≤ R) :
    Tail (C2 C) w d (ρ1 / 2) ρ1 (newh w d ρ1 U) := by
  have C3 : w ^ 3 ≤ C ^ 3 := by
    have a := mul_nn (show 0 ≤ C - w by grind) (show 0 ≤ C * C + C * w + w * w by have := sqs C; have := sqs w; have := mul_nn (show 0 ≤ C by grind) (lle w0); grind); grind
  have w3 := pow_ps w0 3; have r0 : 0 < ρ1 := by grind
  have E : C2 C = (1 + 8 * 47) * (C + 14 * C ^ 3) := by unfold C2; grind
  rw [E]; refine Tail.mix (cut_ok r0) (by grind) (by grind) ?_ ⟨rcat w, fun x y ρ p e a b => ?_⟩
  · obtain ⟨o, r, h'⟩ := hU.mono (show C ≤ C + 14 * C ^ 3 by grind); exact ⟨o, r, fun x y ρ p e a b => h' x y ρ p e a (by grind)⟩
  · obtain ⟨A, B⟩ := rcat_le H (d := d) w0 p e (by grind)
    have m : ∀ n, 14 * w ^ 3 * ρ⁻¹ ^ n ≤ (C + 14 * C ^ 3) * ρ⁻¹ ^ n := fun n => OrderedRing.mul_le_mul_of_nonneg_right (by grind) (lle (pow_ps (inv_pos p) n))
    exact ⟨A, B.mono (m 2) (m 3) (m 4)⟩
/-- it is U to first order at ρ = ρ₁/2 and the catenoid to first order at ρ = ρ₁ -/
theorem newh_ends {w d ρ1 x y : α} (U : α → α → Jt α) (r0 : 0 < ρ1) : let V := newh w d ρ1 U x y
    (x ^ 2 + y ^ 2 = (ρ1 / 2) ^ 2 → V.v = (U x y).v ∧ V.x = (U x y).x ∧ V.y = (U x y).y) ∧
    (x ^ 2 + y ^ 2 = ρ1 ^ 2 → V.v = (jcat w d x y).v ∧ V.x = (jcat w d x y).x ∧ V.y = (jcat w d x y).y) := by
  have i := inv1 r0; constructor <;> intro e
  · have k : (x ^ 2 + y ^ 2) * ρ1⁻¹ ^ 2 = 1 / 4 := by rw [e]; grind
    simp only [newh, mix, Jt.add, Jt.mul, Jt.co, cut, k]; clear e k i; and_intros <;> grind
  · have k : (x ^ 2 + y ^ 2) * ρ1⁻¹ ^ 2 = 1 := by rw [e]; grind
    simp only [newh, mix, Jt.add, Jt.mul, Jt.co, cut, k]; clear e k i; and_intros <;> grind
end Hand
