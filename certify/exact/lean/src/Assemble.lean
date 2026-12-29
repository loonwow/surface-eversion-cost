/- The complete last step (assemble.py) as a Lean function `checkAll`, and what `checkAll = true` implies. -/
import Interp
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
namespace Cert

/-! ## Executable -/
/-- Machin, partial sums: at n m = (S_m, S_(m+1)) sorted; atan(1/n) lies between -/
def atS (n m : Nat) : Rat :=
  (List.range m).foldl (fun s k => s + (if k % 2 = 0 then 1 else -1) / (((2 * k + 1) * n ^ (2 * k + 1) : Nat) : Rat)) 0
def piLo : Rat := 16 * min (atS 5 30) (atS 5 31) - 4 * max (atS 239 12) (atS 239 13)
def piHi : Rat := 16 * max (atS 5 30) (atS 5 31) - 4 * min (atS 239 12) (atS 239 13)
/-- pair each plan line (id, h) with its job; none if one is missing -/
def resolve (jobs : List Job) : List (Int × Rat) → Option (List (Job × Rat))
  | [] => some []
  | (i, h) :: ps =>
    match jobs.find? (·.id == i), resolve jobs ps with
    | some j, some r => some ((j, h) :: r)
    | _, _ => none
def slopePairs (ps : List (Job × Rat)) : List (Job × Rat) := ps.filter (fun p => p.2 != 0)
/-- everything except the slope bounds -/
def frame (PL : Rat) (ps : List (Job × Rat)) : Bool :=
  (slopePairs ps).all (fun p => jobPre p.1 p.2) &&
  covers 0 ((slopePairs ps).map fun p => (p.1.c - p.2, p.1.c + p.2)) &&
  covers (-1 / 100) ((slopePairs ps).map fun p => (p.1.c - p.1.r, p.1.c + p.1.r)) &&
  ps.any (fun p => p.1.nodes.any fun n => n.1 == 1 && decide (n.2.2 ≤ 771 / 100 * PL))
def checkPairs (PL PH : Rat) (ps : List (Job × Rat)) : Bool :=
  frame PL ps && (slopePairs ps).all (fun p => jobOk p.1 p.2 PL PH)
def checkAll (PL PH : Rat) (plan : List (Int × Rat)) (jobs : List Job) : Bool :=
  match resolve jobs plan with
  | none => false
  | some ps => checkPairs PL PH ps

/-! ## Meaning -/
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- W is given on |s-c| < r by a power series whose coefficients satisfy Cauchy's bound |w_k| r^k ≤ B,
    and dW by the termwise derivative. (METHOD B9(b) + Cauchy + termwise differentiation: NOT proved here.) -/
def Disc (W dW : α → α) (c r B : α) : Prop :=
  ∃ w : Nat → α, (∀ k, Bd (w k * r ^ k) B) ∧
    ∀ s, -r < s - c → s - c < r →
      Lim (fun k => w k * (s - c) ^ k) (W s) ∧ Lim (fun k => ((k : Int) : α) * w k * (s - c) ^ (k - 1)) (dW s)

theorem mpow (a b : α) : ∀ k : Nat, (a * b) ^ k = a ^ k * b ^ k
  | 0 => by simp only [Semiring.pow_zero]; grind
  | k + 1 => by simp only [Semiring.pow_succ, mpow a b k]; grind
theorem mpow_one {a b : α} (h : a * b = 1) (k : Nat) : a ^ k * b ^ k = 1 := by
  rw [← mpow, h]
  induction k with
  | zero => exact Semiring.pow_zero _
  | succ k ih => rw [Semiring.pow_succ, ih]; grind
theorem neg_of_mul_neg {a c : α} (hc : 0 < c) (h : a * c < 0) : a < 0 := by
  by_cases k : a < 0
  · exact k
  · have := mul_nn (a := a) (b := c) (by grind) (lle hc); grind

theorem job_sound {W dW : α → α} {pi : α} {PL PH h : Rat} {j : Job} (hpi : rc PL ≤ pi ∧ pi ≤ rc PH)
    (W0 : W 0 = 16 * pi) (dW0 : dW 0 = 0) (hD : Disc W dW (rc j.c) (rc j.r) (rc j.B))
    (hN : ∀ n ∈ j.nodes, rc n.2.1 ≤ W (rc n.1) ∧ W (rc n.1) ≤ rc n.2.2)
    (hok : jobPre j h = true)
    (hneg : Neg α (j.c == 0) (mkNodes (j.c == 0) j h PL PH) (h / j.r) (jobB j)) {s : α} (h1 : rc (j.c - h) ≤ s) (h2 : s ≤ rc (j.c + h)) (h3 : j.c = 0 → 0 < s) :
    dW s < 0 := by
  simp only [jobPre, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨h0, hhr⟩, hB⟩, hxs⟩ := hok
  obtain ⟨w, hw, hser⟩ := hD
  have hr0 : 0 < j.r := by grind
  have ah : 0 < (rc h : α) := rc_zero (α := α) ▸ rc_lt h0
  have ar : 0 < (rc j.r : α) := rc_zero (α := α) ▸ rc_lt hr0
  have ahr : (rc h : α) < rc j.r := rc_lt hhr
  have ahi := inv_pos ah
  have ahh : (rc h : α) * (rc h)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have hrI : (0:Rat) < j.r⁻¹ := inv_pos hr0
  have hrr : j.r * j.r⁻¹ = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hr0)
  have hq0 : 0 ≤ h / j.r := by rw [Rat.div_def]; exact lle (OrderedRing.mul_pos h0 hrI)
  have hqr : h / j.r * j.r = h := Rat.div_mul_cancel (Rat.ne_of_gt hr0)
  have hq1 : h / j.r < 1 := by
    have := OrderedRing.mul_pos (show 0 < j.r - h by grind) hrI
    rw [Rat.div_def]; grind
  have aqr : (rc (h / j.r) : α) * rc j.r = rc h := by rw [← rc_mul, hqr]
  rw [rc_sub] at h1; rw [rc_add] at h2
  -- x = (s-c)/h
  have hxh : (s - rc j.c) * (rc h)⁻¹ * rc h = s - rc j.c := by grind
  have hxb : Bd ((s - rc j.c) * (rc h)⁻¹) 1 := by
    constructor
    · exact le_of_mul_le (c := rc h) (by rw [hxh]; grind) ah
    · exact le_of_mul_le (c := rc h) (by rw [hxh]; grind) ah
  -- nodes
  have hnx : ∀ n ∈ j.nodes, (rc ((n.1 - j.c) / h) : α) * rc h = rc n.1 - rc j.c ∧ Bd (rc ((n.1 - j.c) / h) : α) 1 := by
    intro n hn
    have := hxs n hn
    refine ⟨by rw [rc_div (Rat.ne_of_gt h0), rc_sub], ?_⟩
    have h5 := rc_le (α := α) this.1; rw [rc_one] at h5
    exact (rabs_bd _).mono h5
  have hin : ∀ y t : α, Bd y 1 → y * rc h = t → -rc j.r < t ∧ t < rc j.r := by
    intro y t hy ht
    have := hy.mul (Bd.self (lle ah)); rw [ht, Semiring.one_mul] at this
    obtain ⟨_, _⟩ := this; constructor <;> grind
  obtain ⟨b1, b2⟩ := hin _ _ hxb hxh
  obtain ⟨sW, sD⟩ := hser s b1 b2
  have hmid : ∀ a b : Rat, ∀ v : α, rc a ≤ v → v ≤ rc b → Bd (v - rc ((a + b) / 2)) (rc ((b - a) / 2)) := by
    intro a b v ha hb
    have e3 : (rc 2 : α) = 2 := (rc_int (α := α) 2).trans (Ring.intCast_ofNat 2)
    have t1 := rc_div (α := α) (a := a + b) (b := 2) (by decide)
    have t2 := rc_div (α := α) (a := b - a) (b := 2) (by decide)
    rw [e3] at t1 t2; rw [rc_add] at t1; rw [rc_sub] at t2
    constructor <;> grind
  unfold jobB at hneg
  by_cases hc : j.c = 0
  · -- the disc at 0
    have hz : (j.c == 0) = true := by simp [hc]
    simp only [hz, ite_true] at hneg
    have ac : (rc j.c : α) = 0 := by rw [hc, rc_zero]
    have es : ∀ y : α, y - rc j.c = y := by intro y; rw [ac]; grind
    have hs := h3 hc
    have hsi := inv_pos hs
    have hss : s * s⁻¹ = 1 := Field.mul_inv_cancel (by grind)
    -- w 0 = 16 pi, w 1 = 0
    obtain ⟨l0, l1⟩ := hser 0 (by rw [es]; grind) (by rw [es]; grind)
    rw [es] at l0 l1
    have z0 : ∀ k : Nat, (0:α) ^ (k + 1) = 0 := by intro k; rw [Semiring.pow_succ]; grind
    have w0 : w 0 = 16 * pi := by
      have := Lim_first l0 (by intro k; rw [z0]; grind)
      rw [Semiring.pow_zero] at this; rw [← W0, this]; grind
    have w1 : w 1 = 0 := by
      have l2 := Lim_tail l1
      have := Lim_first l2 (by intro k; simp only [Nat.add_sub_cancel]; rw [z0]; grind)
      have c0 : (((0:Nat):Int):α) = 0 := Ring.intCast_zero
      have c1 : (((0+1:Nat):Int):α) = 1 := Ring.intCast_one
      simp only [c0, c1, Nat.add_sub_cancel, Semiring.pow_zero] at this
      rw [dW0] at this; grind
    have rr : (0:Rat) < j.r * j.r := OrderedRing.mul_pos hr0 hr0
    have hB' : 0 ≤ j.B / (j.r * j.r) := by
      rw [Rat.div_def]; exact mul_nn hB (lle (inv_pos rr))
    have hBr : (rc (j.B / (j.r * j.r)) : α) * (rc j.r * rc j.r) = rc j.B := by
      rw [← rc_mul, rc_div (Rat.ne_of_gt rr)]
    let sI : Nd → α := fun n => rc n.x * rc h
    have key : dW s * s⁻¹ < 0 := by
      apply hneg ((s - rc j.c) * (rc h)⁻¹) _ (fun k => w (k + 2) * rc h ^ k)
        (fun n => (W (sI n) - 16 * pi) * (sI n * sI n)⁻¹)
      · simp only [ite_true, rc_zero]; rw [es]; exact lle (OrderedRing.mul_pos hs ahi)
      · exact hxb.2
      · intro n hn
        simp only [mkNodes, List.mem_map] at hn
        obtain ⟨⟨s', lo, hi⟩, hn', rfl⟩ := hn
        exact (hnx _ hn').2
      · intro k
        have b := hw (k + 2)
        have r2 : 0 < (rc j.r * rc j.r : α) := OrderedRing.mul_pos ar ar
        have r3 : (rc j.r * rc j.r : α) * (rc j.r * rc j.r)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
        have b' := (b.mul (Bd.self (lle (inv_pos r2)))).mul (Bd.self (pow_nn (rc_zero (α := α) ▸ rc_le hq0) k))
        have e1 : w (k + 2) * rc j.r ^ (k + 2) * (rc j.r * rc j.r)⁻¹ * rc (h / j.r) ^ k = w (k + 2) * rc h ^ k := by
          rw [← aqr, mpow, Semiring.pow_succ, Semiring.pow_succ]; grind
        have e2 : rc j.B * (rc j.r * rc j.r)⁻¹ = (rc (j.B / (j.r * j.r)) : α) := by rw [← hBr]; grind
        rwa [e1, e2] at b'
      · intro n hn
        simp only [mkNodes, List.mem_map] at hn
        obtain ⟨⟨s', lo, hi⟩, hn', rfl⟩ := hn
        obtain ⟨n1, n2⟩ := hnx _ hn'
        have hsn : s' ≠ 0 := by have := (hxs _ hn').2; simpa [hc] using this
        have n3 : (rc ((s' - j.c) / h) : α) * rc h = rc s' := by rw [n1, es]
        have n4 : (rc s' : α) ≠ 0 := by
          intro h9
          have := rc_mul (α := α) s' s'⁻¹
          rw [Rat.mul_inv_cancel _ hsn, h9, rc_one] at this
          have : (0:α) < 1 := OrderedRing.zero_lt_one
          grind
        have n5 : 0 < (rc s' * rc s' : α) := by have := OrderedRing.sq_pos n4; grind
        have n6 := inv_pos n5
        have n7 : (rc s' * rc s' : α) * (rc s' * rc s')⁻¹ = 1 := Field.mul_inv_cancel (by grind)
        obtain ⟨i1, i2⟩ := hin _ _ n2 n1
        obtain ⟨l3, _⟩ := hser (rc s') i1 i2
        have l4 := Lim_mul n6 (Lim_tail (Lim_tail l3))
        simp only [sI, n3]
        constructor
        · have e : W (rc s') - w 0 * (rc s' - rc j.c) ^ 0 - w (0 + 1) * (rc s' - rc j.c) ^ (0 + 1) = W (rc s') - 16 * pi := by
            rw [w0, show (0 + 1) = 1 from rfl, w1, Semiring.pow_zero]; grind
          rw [e] at l4
          refine Lim_congr ?_ l4
          intro k
          have e4 : (rc s' : α) ^ k = rc h ^ k * rc ((s' - j.c) / h) ^ k := by rw [← n3, mpow]; grind
          rw [es, Semiring.pow_succ, Semiring.pow_succ, e4]
          show w (k + 2) * _ * _ = _
          have e2 : ∀ a b c d i : α, a * (b * c * d * d) * i = a * b * c * (d * d * i) := by intros; grind
          rw [e2, n7, Semiring.mul_one]
        · have m1 := hN _ hn'
          simp only at m1
          have hss' : s' * s' ≠ 0 := by intro h9; exact hsn (by cases Rat.mul_eq_zero.mp h9 <;> assumption)
          have c16 : (rc 16 : α) = 16 := (rc_int (α := α) 16).trans (Ring.intCast_ofNat 16)
          have d1 := rc_div (α := α) (a := lo - 16 * PH) hss'
          have d2 := rc_div (α := α) (a := hi - 16 * PL) hss'
          rw [rc_sub, rc_mul, rc_mul, c16] at d1 d2
          simp only [ite_true]
          apply hmid
          · refine le_of_mul_le (c := rc s' * rc s') ?_ n5
            rw [d1]; have : ∀ y : α, y * (rc s' * rc s')⁻¹ * (rc s' * rc s') = y := by intro y; grind
            rw [this]; grind
          · refine le_of_mul_le (c := rc s' * rc s') ?_ n5
            rw [d2]; have : ∀ y : α, y * (rc s' * rc s')⁻¹ * (rc s' * rc s') = y := by intro y; grind
            rw [this]; grind
      · have l4 := Lim_mul hsi (Lim_tail (Lim_tail sD))
        have c0 : (((0:Nat):Int):α) = 0 := Ring.intCast_zero
        have e : dW s - ((0:Nat):Int) * w 0 * (s - rc j.c) ^ (0 - 1) - ((0 + 1 : Nat):Int) * w (0 + 1) * (s - rc j.c) ^ (0 + 1 - 1) = dW s := by
          rw [show (0 + 1) = 1 from rfl, w1, c0]; grind
        rw [e] at l4
        refine Lim_congr ?_ l4
        intro k
        simp only [Lmon, ite_true, mpow, es]
        rw [show k + 1 + 1 - 1 = k + 1 from rfl, Semiring.pow_succ]
        have e2 : (rc h : α) ^ k * (rc h)⁻¹ ^ k = 1 := mpow_one ahh k
        have e3 : ∀ a b c d e f g : α, a * b * (c * d) * e = b * f * (a * (c * g)) + a * b * c * (d * e - f * g) := by intros; grind
        rw [e3 _ _ _ _ _ (rc h ^ k) ((rc h)⁻¹ ^ k), hss, e2]; grind
    exact neg_of_mul_neg hsi key
  · have hz : (j.c == 0) = false := by simp [hc]
    simp only [hz, Bool.false_eq_true, ite_false] at hneg
    have key : dW s * rc h < 0 := by
      apply hneg ((s - rc j.c) * (rc h)⁻¹) _ (fun k => w k * rc h ^ k)
        (fun n => W (rc n.x * rc h + rc j.c))
      · simp only [Bool.false_eq_true, ite_false, rc_neg, rc_one]; exact hxb.1
      · exact hxb.2
      · intro n hn
        simp only [mkNodes, List.mem_map] at hn
        obtain ⟨⟨s', lo, hi⟩, hn', rfl⟩ := hn
        exact (hnx _ hn').2
      · intro k
        have b := (hw k).mul (Bd.self (pow_nn (rc_zero (α := α) ▸ rc_le hq0) k))
        have e1 : w k * rc j.r ^ k * rc (h / j.r) ^ k = w k * rc h ^ k := by rw [← aqr, mpow]; grind
        rwa [e1] at b
      · intro n hn
        simp only [mkNodes, List.mem_map] at hn
        obtain ⟨⟨s', lo, hi⟩, hn', rfl⟩ := hn
        obtain ⟨n1, n2⟩ := hnx _ hn'
        obtain ⟨i1, i2⟩ := hin _ _ n2 n1
        obtain ⟨l3, _⟩ := hser (rc s') i1 i2
        have e : (rc ((s' - j.c) / h) : α) * rc h + rc j.c = rc s' := by rw [n1]; grind
        simp only [e]
        constructor
        · refine Lim_congr ?_ l3
          intro k; rw [← n1, mpow]; grind
        · have m1 := hN _ hn'
          simp only [Bool.false_eq_true, ite_false] at m1 ⊢
          exact hmid _ _ _ m1.1 m1.2
      · refine Lim_congr ?_ (Lim_mul ah sD)
        intro k
        simp only [Lmon, Bool.false_eq_true, ite_false]
        cases k with
        | zero =>
          have c0 : (((0:Nat):Int):α) = 0 := Ring.intCast_zero
          rw [c0]; grind
        | succ k =>
          rw [Nat.add_sub_cancel]
          have : (s - rc j.c) ^ k = ((s - rc j.c) * (rc h)⁻¹) ^ k * rc h ^ k := by rw [← mpow, hxh]
          rw [this, Semiring.pow_succ]; grind
    exact neg_of_mul_neg ah key

theorem resolve_mem {jobs : List Job} : ∀ {pl : List (Int × Rat)} {ps : List (Job × Rat)}, resolve jobs pl = some ps →
    ∀ p ∈ ps, p.1 ∈ jobs
  | [], ps, h, p, hp => by simp only [resolve, Option.some.injEq] at h; subst h; cases hp
  | (i, x) :: pl, ps, h, p, hp => by
    simp only [resolve] at h
    split at h
    · rename_i j r hj hr
      simp only [Option.some.injEq] at h; subst h
      cases hp with
      | head => exact List.mem_of_find?_eq_some hj
      | tail _ hp => exact resolve_mem hr p hp
    · cases h

/-- the rational computation delivers Neg -/
theorem Neg_of_job {j : Job} {h PL PH : Rat} (hok : jobPre j h = true) (hneg : ∀ u ∈ jobUbs j h PL PH, u < 0) :
    Neg α (j.c == 0) (mkNodes (j.c == 0) j h PL PH) (h / j.r) (jobB j) := by
  simp only [jobPre, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨h0, hhr⟩, hB⟩, _⟩ := hok
  have hr0 : 0 < j.r := by grind
  have hrI : (0:Rat) < j.r⁻¹ := inv_pos hr0
  have hrr : j.r * j.r⁻¹ = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hr0)
  have hq0 : 0 ≤ h / j.r := by rw [Rat.div_def]; exact lle (OrderedRing.mul_pos h0 hrI)
  have hq1 : h / j.r < 1 := by
    have := OrderedRing.mul_pos (show 0 < j.r - h by grind) hrI
    rw [Rat.div_def]; grind
  refine Neg_of_ubs MAXK hq0 hq1 ?_ (n := NJ) (by decide) hneg
  unfold jobB; split
  · rw [Rat.div_def]; exact mul_nn hB (lle (inv_pos (OrderedRing.mul_pos hr0 hr0)))
  · exact hB

/-- MAIN THEOREM of the last step. If the frame conditions hold and the slope computation succeeded on every job (Neg), then in every ordered field α
    (in particular ℝ), for every function W with "derivative" dW and every number pi in [piLo, piHi] such that
    W 0 = 16 pi, dW 0 = 0, every job's disc statement and node enclosures hold, and Imm holds on each disc's real interval:
    (M) dW s < 0 for all s in (0,1];  (E) W 1 ≤ 7.71 pi;  (I) Imm s for all s in [0,1]. -/
theorem certificate_core {PL PH : Rat} {plan : List (Int × Rat)} {jobs : List Job} {ps : List (Job × Rat)}
    (hps : resolve jobs plan = some ps) (hchk : frame PL ps = true)
    (hneg : ∀ p ∈ slopePairs ps, Neg α (p.1.c == 0) (mkNodes (p.1.c == 0) p.1 p.2 PL PH) (p.2 / p.1.r) (jobB p.1))
    (W dW : α → α) (Imm : α → Prop) (pi : α) (hpi : rc PL ≤ pi ∧ pi ≤ rc PH)
    (W0 : W 0 = 16 * pi) (dW0 : dW 0 = 0)
    (hD : ∀ j ∈ jobs, 0 < j.r → Disc W dW (rc j.c) (rc j.r) (rc j.B))
    (hI : ∀ j ∈ jobs, 0 < j.r → ∀ s, rc (j.c - j.r) ≤ s → s ≤ rc (j.c + j.r) → Imm s)
    (hN : ∀ j ∈ jobs, ∀ n ∈ j.nodes, rc n.2.1 ≤ W (rc n.1) ∧ W (rc n.1) ≤ rc n.2.2) :
    (∀ s, 0 < s → s ≤ 1 → dW s < 0) ∧ W 1 * 100 ≤ 771 * pi ∧ (∀ s, 0 ≤ s → s ≤ 1 → Imm s) := by
  · skip
    have hmem := resolve_mem hps
    simp only [frame, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨k1, k2⟩, k3⟩, p, hp, n, hn, hn1, hn2⟩ := hchk
    have hr : ∀ p ∈ slopePairs ps, 0 < p.1.r := by
      intro p hp
      have := k1 p hp
      simp only [jobPre, Bool.and_eq_true, decide_eq_true_eq] at this
      have h1 := this.1.1.1; have h2 := this.1.1.2; grind
    have hm : ∀ p ∈ slopePairs ps, p.1 ∈ jobs := fun p hp => hmem p (List.mem_filter.mp hp).1
    refine ⟨?_, ?_, ?_⟩
    · intro s s0 s1
      cases covers_sound k2 s s1 (by rw [rc_zero]; exact lle s0) with
      | inl h => rw [rc_zero] at h; grind
      | inr h =>
        obtain ⟨q, hq, c1, c2⟩ := h
        simp only [List.mem_map] at hq
        obtain ⟨p, hp, rfl⟩ := hq
        exact job_sound hpi W0 dW0 (hD _ (hm p hp) (hr p hp)) (hN _ (hm p hp)) (k1 p hp) (hneg p hp) c1 c2 (fun _ => s0)
    · have h1 := (hN _ (hmem p hp) n hn).2
      rw [hn1, rc_one] at h1
      have h2 := rc_le (α := α) hn2
      have h3 := rc_div (α := α) (a := 771) (b := 100) (by decide)
      have c1 : (rc 771 : α) = 771 := (rc_int (α := α) 771).trans (Ring.intCast_ofNat 771)
      have c2 : (rc 100 : α) = 100 := (rc_int (α := α) 100).trans (Ring.intCast_ofNat 100)
      rw [rc_mul] at h2; rw [c1, c2] at h3
      have h4 := hpi.1
      have h5 := OrderedRing.mul_le_mul_of_nonneg_left h4 (show (0:α) ≤ 771 by grind)
      have h6 : (rc (771 / 100) : α) * rc PL * 100 = 771 * rc PL := by rw [← h3]; grind
      grind
    · intro s s0 s1
      have hm1 : (rc (-1 / 100) : α) < 0 := rc_zero (α := α) ▸ rc_lt (by decide +kernel)
      cases covers_sound k3 s s1 (by grind) with
      | inl h => grind
      | inr h =>
        obtain ⟨q, hq, c1, c2⟩ := h
        simp only [List.mem_map] at hq
        obtain ⟨p, hp, rfl⟩ := hq
        exact hI _ (hm p hp) (hr p hp) s c1 c2

/-- the same from the single computation `checkAll` (exact rationals, as in assemble.py) -/
theorem certificate {PL PH : Rat} {plan : List (Int × Rat)} {jobs : List Job}
    (hchk : checkAll PL PH plan jobs = true)
    (W dW : α → α) (Imm : α → Prop) (pi : α) (hpi : rc PL ≤ pi ∧ pi ≤ rc PH)
    (W0 : W 0 = 16 * pi) (dW0 : dW 0 = 0)
    (hD : ∀ j ∈ jobs, 0 < j.r → Disc W dW (rc j.c) (rc j.r) (rc j.B))
    (hI : ∀ j ∈ jobs, 0 < j.r → ∀ s, rc (j.c - j.r) ≤ s → s ≤ rc (j.c + j.r) → Imm s)
    (hN : ∀ j ∈ jobs, ∀ n ∈ j.nodes, rc n.2.1 ≤ W (rc n.1) ∧ W (rc n.1) ≤ rc n.2.2) :
    (∀ s, 0 < s → s ≤ 1 → dW s < 0) ∧ W 1 * 100 ≤ 771 * pi ∧ (∀ s, 0 ≤ s → s ≤ 1 → Imm s) := by
  unfold checkAll at hchk
  split at hchk
  · cases hchk
  · rename_i ps hps
    simp only [checkPairs, Bool.and_eq_true, List.all_eq_true] at hchk
    refine certificate_core hps hchk.1 ?_ W dW Imm pi hpi W0 dW0 hD hI hN
    intro p hp
    have := hchk.2 p hp
    simp only [jobOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    exact Neg_of_job this.1 this.2

/-! ## Reading the two data files -/
def words (s : String) : List String := (s.splitOn " ").filter (· ≠ "")
def lines (s : String) : List (List String) := ((s.splitOn "\n").map words).filter (· ≠ [])
def triples : Nat → List String → Option (List (Rat × Rat × Rat) × List String)
  | 0, r => some ([], r)
  | k + 1, a :: b :: c :: r => do
    let s ← a.toInt?; let lo ← b.toInt?; let hi ← c.toInt?
    let (t, r') ← triples k r
    if lo ≤ hi then some ((mkRat s (2 ^ 26), mkRat lo (2 ^ 60), mkRat hi (2 ^ 60)) :: t, r') else none
  | _, _ => none
def parseNodes : List String → Option (List (Rat × Rat × Rat))
  | "NODES" :: k :: r => do
    let k ← k.toNat?
    match ← triples k r with
    | (t, ["cells", _, "secs", _, _, "END"]) => some t
    | _ => none
  | _ => none
def parseJob : List String → Option Job
  | "JOB" :: i :: "c" :: c :: "r" :: r :: rest => do
    let i ← i.toInt?; let c ← c.toInt?; let r ← r.toInt?
    let (b, rest) ← match rest with
      | "DISC" :: b :: "cells" :: _ :: rest => do let b ← b.toInt?; some (b, rest)
      | rest => if r = 0 then some (0, rest) else none
    let ns ← parseNodes rest
    some ⟨i, mkRat c (2 ^ 26), mkRat r (2 ^ 26), mkRat b (2 ^ 40), ns⟩
  | _ => none
def parsePlan : List String → Option (Int × Rat)
  | [i, h] => do let i ← i.toInt?; let h ← h.toInt?; some (i, mkRat h (2 ^ 26))
  | _ => none
def jobsOf (s : String) : Option (List Job) := (lines s).mapM parseJob
def planOf (s : String) : Option (List (Int × Rat)) := (lines s).mapM parsePlan
/-- the whole last step from the text of plan.txt and main.txt -/
def checkText (plan main : String) : Bool :=
  match planOf plan, jobsOf main with
  | some p, some j => checkAll piLo piHi p j
  | _, _ => false
end Cert
