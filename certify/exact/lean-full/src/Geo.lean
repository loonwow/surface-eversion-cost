/- METHOD B2, B7, B8 (algebraic parts), A7, and the machine-size invariant (I0). -/
import TM
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast

/-! ## (I0) and the clipped shift of the Rust code -/
theorem lt_blen (n : Nat) : n < 2 ^ blen n := by
  unfold blen; split
  · omega
  · exact Nat.lt_log2_self
theorem shr_small {c : Int} {b m : Nat} (h : c.natAbs < 2 ^ b) (hb : b ≤ m + (b - m)) : (c / 2 ^ (b - m)).natAbs ≤ 2 ^ m := by
  have hp : (0:Int) < 2 ^ (b - m) := Int.pow_pos (by omega)
  have hc : (c.natAbs : Int) < 2 ^ m * 2 ^ (b - m) := by
    have : (2:Nat) ^ b ≤ 2 ^ (m + (b - m)) := Nat.pow_le_pow_right (by omega) hb
    rw [Nat.pow_add] at this
    exact_mod_cast (Nat.lt_of_lt_of_le h this)
  have h1 : c / 2 ^ (b - m) < 2 ^ m := by apply Int.ediv_lt_of_lt_mul hp; omega
  have h2 : -(2 ^ m : Int) ≤ c / 2 ^ (b - m) := by
    apply Int.le_ediv_of_mul_le hp; rw [Int.neg_mul]; omega
  have : ((2 ^ m : Nat) : Int) = 2 ^ m := by simp
  omega
def RowSmall (m : Nat) (a : Poly) : Prop := ∀ r ∈ a, ∀ c ∈ r, c.natAbs ≤ 2 ^ m
theorem rmax_mem : ∀ {r : Row} {c : Int}, c ∈ r → c.natAbs ≤ rmax r
  | _ :: _, _, h => by
    cases h with
    | head => simp only [rmax]; omega
    | tail _ h => have := rmax_mem h; simp only [rmax]; omega
theorem pmax_mem : ∀ {a : Poly} {r : Row}, r ∈ a → rmax r ≤ pmax a
  | _ :: _, _, h => by
    cases h with
    | head => simp only [pmax]; omega
    | tail _ h => have := pmax_mem h; simp only [pmax]; omega
/-- METHOD A2, second half: after `norm` all coefficients are ≤ 2^54 and the error ≤ 2^54+1+nc. -/
theorem norm_I0 (acc : Poly) (e s : Int) :
    RowSmall 54 (norm acc e s).c ∧ (norm acc e s).e ≤ 2 ^ 54 + 1 + ncoef acc := by
  unfold norm; simp only; split
  · refine ⟨?_, by simp only [T.zero]; omega⟩
    intro r hr c hc
    simp only [T.zero, List.mem_singleton] at hr
    subst hr; simp only [List.mem_singleton] at hc; subst hc; simp
  · have hb := lt_blen (max (pmax acc) e.natAbs)
    generalize blen (max (pmax acc) e.natAbs) = b at *
    constructor
    · intro r hr c hc
      simp only [normK, shr, List.mem_map] at hr
      obtain ⟨r', hr', rfl⟩ := hr
      simp only [List.mem_map] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      have := rmax_mem hc'; have := pmax_mem hr'
      exact shr_small (by omega) (by omega)
    · have := shr_small (c := e) (b := b) (m := 54) (by omega) (by omega)
      simp only [normK]; split <;> omega
/-- tm.rs clips the right shift in `addsub` at 63; for 64-bit numbers this changes nothing. -/
theorem clip_shift (c : Int) (k : Nat) (h : c.natAbs < 2 ^ 63) : c / 2 ^ (min k 63) = c / 2 ^ k := by
  by_cases hk : k ≤ 63
  · rw [Nat.min_eq_left hk]
  · rw [Nat.min_eq_right (by omega)]
    have h1 : (2:Int) ^ 63 ≤ 2 ^ k := by exact_mod_cast Nat.pow_le_pow_right (n := 2) (by omega) (by omega : 63 ≤ k)
    have h2 : (c.natAbs : Int) < 2 ^ 63 := by exact_mod_cast h
    by_cases hc : 0 ≤ c
    · rw [Int.ediv_eq_zero_of_lt hc (by omega), Int.ediv_eq_zero_of_lt hc (by omega)]
    · have e : ∀ M : Int, 2 ^ 63 ≤ M → c / M = -1 := by
        intro M hM
        have a1 : c / M < 0 := by apply Int.ediv_lt_of_lt_mul (by omega); omega
        have a2 : -1 ≤ c / M := by apply Int.le_ediv_of_mul_le (by omega); omega
        omega
      rw [e _ (by omega), e _ h1]

variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-- A model with its side conditions; closed under all operations. -/
structure Model (u v : α) (t : T) (f : α) : Prop where
  wf : Wf 0 t.c
  e0 : 0 ≤ t.e
  enc : Enc u v t f
section closure
variable {u v f g : α} (hu : Bd u 1) (hv : Bd v 1) {a b : T}
include hu hv
theorem Model.mul (h : Model u v a f) (k : Model u v b g) (n : Nat) : Model u v (a.mul b n) (f * g) :=
  ⟨Wf_mul h.wf k.wf n, mul_e_nn h.e0 k.e0 n, mul_sound hu hv h.wf k.wf h.enc k.enc n⟩
theorem Model.add (h : Model u v a f) (k : Model u v b g) : Model u v (a.add b) (f + g) :=
  ⟨Wf_tadd h.wf k.wf, add_e_nn h.e0 k.e0, add_sound hu hv h.wf k.wf h.enc k.enc⟩
theorem Model.sub (h : Model u v a f) (k : Model u v b g) : Model u v (a.sub b) (f - g) :=
  ⟨Wf_tsub h.wf k.wf, sub_e_nn h.e0 k.e0, sub_sound hu hv h.wf k.wf h.enc k.enc⟩
theorem Model.scale (h : Model u v a f) (k j : Int) : Model u v (a.scale k j) (f * (k : α) * P j) :=
  ⟨Wf_scale h.wf k j, scale_e_nn h.e0 k j, scale_sound hu hv h.enc k j⟩
end closure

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

/-! ## B7 -/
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

/-- The integrand of B6/B7: G = g^(5/2) (G>0, G²=g⁵), F = M²/(4G), F0 = (M p²)² p. Then |4F - F0| ≤ k F0. -/
theorem integrand_rel {g p d M G F c : α} (hp : 0 < p) (h : Bd (1 - g * (p * p)) d) (hd : d < 1)
    (hc : 1 ≤ c * (1 - d)) (hG : 0 < G) (hG2 : G * G = g ^ 5) (hF : 4 * F * G = M * M) :
    0 ≤ (M * (p * p)) * (M * (p * p)) * p ∧
    Bd (4 * F - (M * (p * p)) * (M * (p * p)) * p) ((c * c * c - 1) * ((M * (p * p)) * (M * (p * p)) * p)) := by
  have hF0 : 0 ≤ (M * (p * p)) * (M * (p * p)) * p := by
    have := OrderedRing.sq_nonneg (a := M * (p * p)); exact mul_nn (by grind) (lle hp)
  refine ⟨hF0, ?_⟩
  have hGp : 0 < G * p ^ 5 := OrderedRing.mul_pos hG (pow_ps hp 5)
  have hi : G * p ^ 5 * (G * p ^ 5)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have hy := inv_pos hGp
  generalize (G * p ^ 5)⁻¹ = y at *
  have hy2 : y * y * (1 - (1 - g * (p * p))) ^ 5 = 1 := by grind
  have b := (rel_bound h hd hc hy hy2).mul (Bd.self hF0)
  have hGi : G * G⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have e : 4 * F = (M * (p * p)) * (M * (p * p)) * p * y := by
    have : 4 * F * G * (p ^ 5 * y) = M * M * (p ^ 5 * y) := by rw [hF]
    grind
  have e' : (y - 1) * ((M * (p * p)) * (M * (p * p)) * p) = 4 * F - (M * (p * p)) * (M * (p * p)) * p := by rw [e]; grind
  rwa [e'] at b

/-! ## B8: complex numbers as pairs -/
structure Cx (α : Type w) where
  re : α
  im : α
namespace Cx
def add (a b : Cx α) : Cx α := ⟨a.re + b.re, a.im + b.im⟩
def mul (a b : Cx α) : Cx α := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def ofR (a : α) : Cx α := ⟨a, 0⟩
/-- |z|² -/
def N (a : Cx α) : α := a.re * a.re + a.im * a.im
/-- |z| ≤ b -/
def Le (a : Cx α) (b : α) : Prop := 0 ≤ b ∧ a.N ≤ b * b
/-- Σ a_k x^k for real a_k and complex x -/
def cev : List α → Cx α → Cx α
  | [], _ => ofR 0
  | a :: as, x => (ofR a).add (x.mul (cev as x))
end Cx
open Cx
theorem sqs (a : α) : 0 ≤ a * a := by have := OrderedRing.sq_nonneg (a := a); grind
theorem N_nn (a : Cx α) : 0 ≤ a.N := by have := sqs a.re; have := sqs a.im; unfold N; grind
theorem N_mul (a b : Cx α) : (a.mul b).N = a.N * b.N := by unfold N mul; simp only; grind
theorem Le_mul {a b : Cx α} {x y : α} (h : a.Le x) (k : b.Le y) : (a.mul b).Le (x * y) := by
  refine ⟨mul_nn h.1 k.1, ?_⟩
  rw [N_mul]; have := mle h.2 k.2 (N_nn a) (mul_nn k.1 k.1); grind
theorem Le_add {a b : Cx α} {x y : α} (h : a.Le x) (k : b.Le y) : (a.add b).Le (x + y) := by
  refine ⟨by have := h.1; have := k.1; grind, ?_⟩
  -- (Re a conj b)² ≤ |a|²|b|² ≤ (xy)²
  have cs : (a.re * b.re + a.im * b.im) * (a.re * b.re + a.im * b.im) ≤ x * y * (x * y) := by
    have h1 := mle h.2 k.2 (N_nn a) (mul_nn k.1 k.1)
    have h2 := sqs (a.re * b.im - a.im * b.re)
    unfold N at h1; grind
  have := sq_le cs (mul_nn h.1 k.1)
  have h1 := h.2; have h2 := k.2
  unfold N at *; unfold add; simp only; grind
theorem Le_ofR {a b : α} (h : Bd a b) : (ofR a).Le b := by
  refine ⟨h.nonneg, ?_⟩
  have := h.mul h; obtain ⟨_, h2⟩ := this; unfold N ofR; simp only; grind
/-- Σ b_k r^k -/
def rsum (r : α) : List α → α
  | [] => 0
  | b :: bs => b + r * rsum r bs
/-- entrywise |a_k| ≤ b_k for two lists of the same length -/
inductive All2 : List α → List α → Prop
  | nil : All2 [] []
  | cons {a b : α} {as bs : List α} : Bd a b → All2 as bs → All2 (a :: as) (b :: bs)
/-- triangle inequality for a polynomial on the disc |x| ≤ r -/
theorem cev_bd {x : Cx α} {r : α} (hx : x.Le r) : ∀ {as bs : List α}, All2 as bs → (cev as x).Le (rsum r bs)
  | _, _, .nil => by unfold cev rsum; exact Le_ofR Bd.zero
  | _, _, .cons h t => by unfold cev rsum; exact Le_add (Le_ofR h) (Le_mul hx (cev_bd hx t))

/-- B8, first half. w = Σ_k (g_k p²) x^k, |g_0p² - 1| ≤ d0, |g_k p²| ≤ b_k, G = d0 + Σ_{k≥1} b_k r^k < 1:
    then |w - 1| ≤ G, Re w ≥ 1-G > 0 and |w| ≥ 1-G. -/
theorem disc_nonzero {x : Cx α} {r d0 w0 : α} {ws bs : List α} (hx : x.Le r) (h0 : Bd (w0 - 1) d0)
    (hs : All2 ws bs) (hG : d0 + r * rsum r bs < 1) :
    let w := cev (w0 :: ws) x; let l := 1 - (d0 + r * rsum r bs)
    0 < l ∧ l ≤ w.re ∧ l * l ≤ w.N := by
  have h := cev_bd hx (.cons h0 hs)
  simp only [cev, rsum] at h ⊢
  generalize hq : x.mul (cev ws x) = q at *
  generalize d0 + r * rsum r bs = B at *
  have hl : 0 < 1 - B := by grind
  have key : 1 - B ≤ w0 + q.re := by
    -- (Re(w)-1)² ≤ B²
    have h1 := h.2
    unfold N add ofR at h1; simp only at h1
    have h2 := sqs (q.im)
    have h3 : (1 - (w0 + q.re)) * (1 - (w0 + q.re)) ≤ B * B := by grind
    have := sq_le h3 h.1; grind
  refine ⟨hl, by unfold add ofR; exact key, ?_⟩
  have h4 := mle key key (lle hl) (by grind)
  have h5 := sqs q.im
  unfold N add ofR; simp only; grind

/-- a complex number g with p² g = w ≠ 0 is nonzero -/
theorem disc_g_ne {g w : Cx α} {p l : α} (hw : w = (ofR (p * p)).mul g) (hl : 0 < l) (h : l * l ≤ w.N) : g.N ≠ 0 := by
  intro h0; rw [hw, N_mul, h0] at h; have := OrderedRing.mul_pos hl hl; grind

/-- B8, second half: bound of 4|F| for any complex F, S with S² = g⁵ and 4F·S = M². -/
theorem disc_bound {g M S F4 : Cx α} {p l ms ip i g0 a d0 sl : α} (hp : 0 < p) (hl : 0 < l)
    (hS : S.mul S = g.mul (g.mul (g.mul (g.mul g)))) (hF : F4.mul S = M.mul M)
    (hw : l * l ≤ ((ofR (p * p)).mul g).N) (hM : ((ofR (p * p * p)).mul M).Le ms)
    (hd0 : d0 < 1) (h0 : 1 - d0 ≤ g0 * (p * p)) (ha : p * g0 ≤ a) (hip : a ≤ ip * (1 - d0))
    (_hsl : 0 < sl) (hsl2 : sl * sl ≤ l) (hi0 : 0 ≤ i) (hi : 1 ≤ i * (l * l) * sl) :
    F4.Le (ms * ms * ip * i) := by
  -- 1 ≤ ip p
  have h1 : 1 ≤ ip * p := by
    have e1 : 1 * (1 - d0) ≤ ip * p * (1 - d0) := by
      have := OrderedRing.mul_le_mul_of_nonneg_right hip (lle hp)
      have := OrderedRing.mul_le_mul_of_nonneg_right ha (lle hp)
      grind
    exact le_of_mul_le e1 (by grind)
  have hip0 : 0 ≤ ip := by
    by_cases c : 0 ≤ ip
    · exact c
    · have := mul_nn (a := -ip) (b := p) (by grind) (lle hp)
      have : (0:α) < 1 := OrderedRing.zero_lt_one
      grind
  have hms := hM.1
  refine ⟨mul_nn (mul_nn (mul_nn hms hms) hip0) hi0, ?_⟩
  have nS := congrArg N hS; have nF := congrArg N hF
  have hM2 := hM.2
  rw [N_mul] at hM2 hw
  simp only [N_mul] at nS nF
  have ep : (ofR (p * p)).N = p ^ 4 := by unfold N ofR; simp only; grind
  have ep3 : (ofR (p * p * p)).N = p ^ 6 := by unfold N ofR; simp only; grind
  rw [ep] at hw; rw [ep3] at hM2
  have gS := N_nn S; have gF := N_nn F4; have gM := N_nn M; have gg := N_nn g
  generalize S.N = s at *; generalize F4.N = f at *; generalize M.N = m at *; generalize g.N = γ at *
  -- s p^10 ≥ l^5
  have hll : 0 < l * l := OrderedRing.mul_pos hl hl
  have q2 := mle hw hw (lle hll) (by grind)
  have q4 := mle q2 q2 (lle (OrderedRing.mul_pos hll hll)) (mul_nn (mul_nn (pow_nn (lle hp) 4) gg) (mul_nn (pow_nn (lle hp) 4) gg))
  have q5 := mle q4 hw (lle (OrderedRing.mul_pos (OrderedRing.mul_pos hll hll) (OrderedRing.mul_pos hll hll))) (by grind)
  have hs : l ^ 5 ≤ s * p ^ 10 := by
    apply sq_le _ (mul_nn gS (pow_nn (lle hp) 10))
    have : s * p ^ 10 * (s * p ^ 10) = (s * s) * p ^ 20 := by grind
    rw [this, nS]; grind
  -- f l^5 ≤ m² p^10, and m² p^12 ≤ ms⁴
  have r1 := OrderedRing.mul_le_mul_of_nonneg_left hs gF
  have r2 : f * (s * p ^ 10) = m * m * p ^ 10 := by grind
  rw [r2] at r1
  have r3 := mle hM2 hM2 (mul_nn (pow_nn (lle hp) 6) gM) (mul_nn hms hms)
  have r4 : f * l ^ 5 * p ^ 2 ≤ ms ^ 4 := by
    have := OrderedRing.mul_le_mul_of_nonneg_right r1 (pow_nn (lle hp) 2); grind
  -- 1 ≤ i² l⁵
  have hsl4 : 1 ≤ i * i * l ^ 5 := by
    have a1 := mle hi hi (by grind) (by grind)
    have a2 := OrderedRing.mul_le_mul_of_nonneg_left hsl2 (mul_nn (mul_nn hi0 hi0) (pow_nn (lle hl) 4))
    grind
  have h11 := mle h1 h1 (by grind) (by grind)
  have r5 := mle hsl4 h11 (by grind) (mul_nn (mul_nn hip0 (lle hp)) (mul_nn hip0 (lle hp)))
  have r6 := OrderedRing.mul_le_mul_of_nonneg_left r5 gF
  have r7 := OrderedRing.mul_le_mul_of_nonneg_left r4 (mul_nn (mul_nn hi0 hi0) (mul_nn hip0 hip0))
  have e1 : ∀ f i l ip p : α, f * (i * i * l ^ 5 * (ip * p * (ip * p))) = i * i * (ip * ip) * (f * l ^ 5 * p ^ 2) := by
    intros; grind
  have e2 : ∀ ms ip i : α, ms * ms * ip * i * (ms * ms * ip * i) = i * i * (ip * ip) * ms ^ 4 := by intros; grind
  have e3 : f * (1 * (1 * 1)) = f := by rw [Semiring.mul_one, Semiring.mul_one, Semiring.mul_one]
  rw [e1, e3] at r6; rw [e2]; exact Std.le_trans r6 r7

/-! ## A7: integer square root -/
theorem isqrt_sound {r n : Int} {x : α} (hr : 0 ≤ r) (h1 : r * r ≤ n) (h2 : n < (r + 1) * (r + 1)) (hx : 0 ≤ x)
    (h : x * x = (n : α)) : (r : α) ≤ x ∧ x ≤ (r : α) + 1 := by
  have k1 := cast_le (α := α) h1; have k2 := cast_lt (α := α) h2
  have k3 := OrderedRing.nonneg_intCast_of_nonneg (R := α) r hr
  simp only [Ring.intCast_mul, Ring.intCast_add, Ring.intCast_one] at k1 k2
  exact ⟨sq_le (by grind) hx, sq_le (by grind) (by grind)⟩

/-! ## B2: the partition -/
/-- 1/(1-it) = (1+it)/(1+t²) and q/(1-it) = ρ(1+it), ρ = q/(1+t²) -/
theorem b2_chart (q t : α) : (Cx.mul ⟨1, -t⟩ ⟨q / (1 + t * t), q / (1 + t * t) * t⟩ : Cx α) = ofR q := by
  have h : (1 + t * t) * (1 + t * t)⁻¹ = 1 := Field.mul_inv_cancel (by have := sqs t; grind)
  unfold Cx.mul ofR; simp only [Field.div_eq_mul_inv]; congr 1 <;> grind
def qf (m t : α) : α := 2 * m + (1 - m) * ((1 + t * t) * (2:α)⁻¹)
/-- for |t| ≤ 1 the map m ↦ q is strictly increasing (difference quotient (3-t²)/2 > 0), from (1+t²)/2 to 2 -/
theorem b2_mono {t m m' : α} (ht : Bd t 1) (h : m < m') : qf m t < qf m' t ∧ qf 0 t = (1 + t * t) * (2:α)⁻¹ ∧ qf 1 t = 2 := by
  have h2 : (2:α) * (2:α)⁻¹ = 1 := Field.mul_inv_cancel (by have := two_pos (α := α); grind)
  have ht2 : t * t ≤ 1 := by obtain ⟨_, k⟩ := ht.mul ht; grind
  have h3 := OrderedRing.mul_pos (OrderedRing.mul_pos (show 0 < m' - m by grind) (show 0 < 3 - t * t by grind)) (inv_pos (two_pos (α := α)))
  unfold qf; refine ⟨by grind, by grind, by grind⟩
/-- every q between the two end values is hit by exactly one m ∈ [0,1] -/
theorem b2_surj {t q : α} (ht : Bd t 1) (h1 : (1 + t * t) * (2:α)⁻¹ ≤ q) (h2 : q ≤ 2) : ∃ m, 0 ≤ m ∧ m ≤ 1 ∧ qf m t = q := by
  have hi : (2:α) * (2:α)⁻¹ = 1 := Field.mul_inv_cancel (by have := two_pos (α := α); grind)
  have ht2 : t * t ≤ 1 := by obtain ⟨_, k⟩ := ht.mul ht; grind
  have hip := inv_pos (two_pos (α := α))
  have hD : 0 < (3 - t * t) * (2:α)⁻¹ := OrderedRing.mul_pos (by grind) hip
  have hDi : (3 - t * t) * (2:α)⁻¹ * ((3 - t * t) * (2:α)⁻¹)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have hDp := inv_pos hD
  refine ⟨(q - (1 + t * t) * (2:α)⁻¹) * ((3 - t * t) * (2:α)⁻¹)⁻¹, mul_nn (by grind) (lle hDp), ?_, ?_⟩
  · have := OrderedRing.mul_le_mul_of_nonneg_right (show q - (1 + t * t) * (2:α)⁻¹ ≤ (3 - t * t) * (2:α)⁻¹ by grind) (lle hDp)
    rwa [hDi] at this
  · unfold qf; grind
theorem bd_last {x y : α} (c1 : ¬ Bd y x) (c2 : ¬ Bd (-x) y) (c3 : ¬ Bd (-y) (-x)) : Bd x (-y) := by
  have a1 : -x ≤ y → ¬ y ≤ x := fun h k => c1 ⟨h, k⟩
  have a2 : -y ≤ -x → ¬ -x ≤ y := fun h k => c2 ⟨h, k⟩
  have a3 : -(-x) ≤ -y → ¬ -y ≤ -x := fun h k => c3 ⟨h, k⟩
  have b1 : y ≤ x := by
    by_cases k : y ≤ x
    · exact k
    · have k1 : -y ≤ -x := by grind
      have := a2 k1; have k2 : -(-x) ≤ -y := by grind
      exact absurd k1 (a3 k2)
  have b2 : x ≤ -y := by
    by_cases k : x ≤ -y
    · exact k
    · exact absurd b1 (a1 (by grind))
  constructor
  · grind
  · exact b2
/-- Every z ≠ 0 lies in one of the four sectors i^k ρ(1+it), ρ>0, |t| ≤ 1. -/
theorem b2_sectors (x y : α) (h : x ≠ 0 ∨ y ≠ 0) : ∃ r t : α, 0 < r ∧ Bd t 1 ∧
    ((x = r ∧ y = r * t) ∨ (x = -(r * t) ∧ y = r) ∨ (x = -r ∧ y = -(r * t)) ∨ (x = r * t ∧ y = -r)) := by
  have key : ∀ a b : α, 0 < a → Bd b a → Bd (b / a) 1 ∧ a * (b / a) = b := by
    intro a b ha hb
    have hi : a * a⁻¹ = 1 := Field.mul_inv_cancel (by grind)
    have := hb.mul (Bd.self (lle (inv_pos ha))); rw [hi] at this
    rw [Field.div_eq_mul_inv]; exact ⟨this, by grind⟩
  by_cases c1 : Bd y x
  · have hx : 0 < x := by have := c1.nonneg; obtain ⟨_, _⟩ := c1; grind
    obtain ⟨b, e⟩ := key x y hx c1; exact ⟨x, y / x, hx, b, .inl ⟨rfl, e.symm⟩⟩
  · by_cases c2 : Bd (-x) y
    · have hy : 0 < y := by have := c2.nonneg; obtain ⟨_, _⟩ := c2; grind
      obtain ⟨b, e⟩ := key y (-x) hy c2; exact ⟨y, -x / y, hy, b, .inr (.inl ⟨by grind, rfl⟩)⟩
    · by_cases c3 : Bd (-y) (-x)
      · have hx : 0 < -x := by have := c3.nonneg; obtain ⟨_, _⟩ := c3; grind
        obtain ⟨b, e⟩ := key (-x) (-y) hx c3; exact ⟨-x, -y / -x, hx, b, .inr (.inr (.inl ⟨by grind, by grind⟩))⟩
      · have c4 : Bd x (-y) := bd_last c1 c2 c3
        have hy : 0 < -y := by have := c4.nonneg; obtain ⟨_, _⟩ := c4; grind
        obtain ⟨b, e⟩ := key (-y) x hy c4; exact ⟨-y, x / -y, hy, b, .inr (.inr (.inr ⟨by grind, by grind⟩))⟩
/-- In a sector z = ρ(1+it): |z|_∞ ≤ 1/2 ⇔ ρ ≤ 1/2 ; |1/z|_∞ ≤ 1/2 ⇔ ρ(1+t²) ≥ 2 (1/z = (1-it)/(ρ(1+t²))). So the rest
    is (1+t²)/2 ≤ q ≤ 2 for q = ρ(1+t²), which b2_surj parametrises by m ∈ [0,1]; the pieces meet only in ρ=1/2 or q=2. -/
theorem b2_cover {r t : α} (hr : 0 < r) (ht : Bd t 1) :
    ((Bd r (2:α)⁻¹ ∧ Bd (r * t) (2:α)⁻¹) ↔ r ≤ (2:α)⁻¹) ∧
    ((Bd (r * (1 + t * t))⁻¹ (2:α)⁻¹ ∧ Bd (-t * (r * (1 + t * t))⁻¹) (2:α)⁻¹) ↔ 2 ≤ r * (1 + t * t)) ∧
    (r ≤ (2:α)⁻¹ ∨ 2 ≤ r * (1 + t * t) ∨ ∃ m, 0 ≤ m ∧ m ≤ 1 ∧ qf m t = r * (1 + t * t)) ∧
    ¬ (r ≤ (2:α)⁻¹ ∧ 2 ≤ r * (1 + t * t)) ∧
    (∀ m, 0 ≤ m → m ≤ 1 → qf m t = r * (1 + t * t) → (2:α)⁻¹ ≤ r ∧ r * (1 + t * t) ≤ 2) := by
  have hi : (2:α) * (2:α)⁻¹ = 1 := Field.mul_inv_cancel (by have := two_pos (α := α); grind)
  have ht2 : t * t ≤ 1 := by obtain ⟨_, k⟩ := ht.mul ht; grind
  have ht0 := sqs t
  have hip := inv_pos (two_pos (α := α))
  have hq : 0 < r * (1 + t * t) := OrderedRing.mul_pos hr (by grind)
  have hqi : r * (1 + t * t) * (r * (1 + t * t))⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have hqp := inv_pos hq
  have bnd : ∀ a s b : α, 0 < a → Bd s 1 → a ≤ b → Bd a b ∧ Bd (s * a) b := by
    intro a s b ha hs hb
    refine ⟨by constructor <;> grind, ?_⟩
    have := hs.mul (Bd.self (lle ha)); rw [Semiring.one_mul] at this; exact this.mono hb
  refine ⟨⟨fun h => h.1.2, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ?_, ?_, ?_⟩
  · have := bnd r t _ hr ht h; exact ⟨this.1, by rw [CommRing.mul_comm]; exact this.2⟩
  · have := OrderedRing.mul_le_mul_of_nonneg_left h.1.2 (lle hq)
    rw [hqi] at this; have := OrderedRing.mul_le_mul_of_nonneg_right this (lle (two_pos (α := α))); grind
  · apply bnd _ _ _ hqp ht.neg
    have := OrderedRing.mul_le_mul_of_nonneg_right h (mul_nn (lle hqp) (lle hip)); grind
  · by_cases c : r ≤ (2:α)⁻¹
    · exact .inl c
    · by_cases c' : 2 ≤ r * (1 + t * t)
      · exact .inr (.inl c')
      · refine .inr (.inr (b2_surj ht ?_ (by grind)))
        have := OrderedRing.mul_le_mul_of_nonneg_right (show (2:α)⁻¹ ≤ r by grind) (show 0 ≤ 1 + t * t by grind); grind
  · intro ⟨h1, h2⟩
    have := mle h1 (show 1 + t * t ≤ 2 by grind) (lle hr) (by grind); grind
  · intro m m0 m1 he
    have hD := mul_nn (mul_nn m0 (show 0 ≤ 3 - t * t by grind)) (lle hip)
    have hE := mul_nn (mul_nn (show 0 ≤ 1 - m by grind) (show 0 ≤ 3 - t * t by grind)) (lle hip)
    unfold qf at he
    refine ⟨le_of_mul_le (c := 1 + t * t) (by grind) (by grind), by grind⟩
end Cert
