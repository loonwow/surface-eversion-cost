/- What a model says about a function value, and soundness of the operations. -/
import Nrm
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
