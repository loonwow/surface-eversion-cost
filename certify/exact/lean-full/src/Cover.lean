/- The four parameter rectangles cover every point of the projective plane {z,-z}, and interior points only once. (Not used by the main theorem.) -/
import SW
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-- the points a/b and a'/b' of the Riemann sphere are equal or opposite -/
def SameUpToSign (a b a' b' : Co α) : Prop :=
  Co.mul a b' = Co.mul a' b ∨ Co.mul a b' = Co.mul ⟨-a'.re, -a'.im⟩ b
/-- (x,y) is in the open rectangle k -/
def InOpen (k : Fin 4) (x y : α) : Prop := cx k - hx k < x ∧ x < cx k + hx k ∧ -hy k < y ∧ y < hy k

theorem q_eq (x y : α) : 2 * x + (1 - x) * (1 + y ^ 2) / 2 = qf x y := by
  unfold qf; rw [Field.div_eq_mul_inv]; grind
theorem half_i : (2:α) * (2:α)⁻¹ = 1 := Field.mul_inv_cancel (by have := two_pos (α := α); grind)

/-- every finite z = X+iY -/
theorem cover_fin (X Y : α) : ∃ k x y, InRect k x y ∧ SameUpToSign (⟨X, Y⟩ : Co α) ⟨1, 0⟩ (za k x y) (zb k x y) := by
  have h2 := half_i (α := α)
  have hp := inv_pos (two_pos (α := α))
  have h1 : (0:α) < 1 := OrderedRing.zero_lt_one
  -- rectangle 0
  have R0 : ∀ X Y : α, Bd X (2:α)⁻¹ → Bd Y (2:α)⁻¹ → ∃ k x y, InRect k x y ∧ SameUpToSign (⟨X, Y⟩ : Co α) ⟨1, 0⟩ (za k x y) (zb k x y) := by
    intro X Y hX hY
    obtain ⟨a1, a2⟩ := hX; obtain ⟨b1, b2⟩ := hY
    by_cases c : 0 ≤ X
    · refine ⟨0, X, Y, ?_, .inl ?_⟩
      · simp only [InRect, cx, hx, hy]; refine ⟨by grind, by grind, by grind, by grind⟩
      · simp only [za, zb, Co.mul]
    · refine ⟨0, -X, -Y, ?_, .inr ?_⟩
      · simp only [InRect, cx, hx, hy]; refine ⟨by grind, by grind, by grind, by grind⟩
      · simp only [za, zb, Co.mul]; congr 1 <;> grind
  -- rectangle 1: w = 1/z
  have R1 : ∀ X Y U V : α, X * U - Y * V = 1 → X * V + Y * U = 0 → Bd U (2:α)⁻¹ → Bd V (2:α)⁻¹ →
      ∃ k x y, InRect k x y ∧ SameUpToSign (⟨X, Y⟩ : Co α) ⟨1, 0⟩ (za k x y) (zb k x y) := by
    intro X Y U V e1 e2 hU hV
    obtain ⟨a1, a2⟩ := hU; obtain ⟨b1, b2⟩ := hV
    by_cases c : 0 ≤ U
    · refine ⟨1, U, V, ?_, .inl ?_⟩
      · simp only [InRect, cx, hx, hy]; refine ⟨by grind, by grind, by grind, by grind⟩
      · simp only [za, zb, Co.mul]; congr 1 <;> grind
    · refine ⟨1, -U, -V, ?_, .inr ?_⟩
      · simp only [InRect, cx, hx, hy]; refine ⟨by grind, by grind, by grind, by grind⟩
      · simp only [za, zb, Co.mul]; congr 1 <;> grind
  by_cases h0 : X ≠ 0 ∨ Y ≠ 0
  · obtain ⟨r, t, hr, ht, hs⟩ := b2_sectors X Y h0
    obtain ⟨c1, c2, c3, _⟩ := b2_cover hr ht
    have hq : 0 < r * (1 + t * t) := OrderedRing.mul_pos hr (by have := sqs t; grind)
    have hqi : r * (1 + t * t) * (r * (1 + t * t))⁻¹ = 1 := Field.mul_inv_cancel (by grind)
    rcases c3 with c | c | ⟨m, m0, m1, hm⟩
    · obtain ⟨b1, b2⟩ := c1.mpr c
      rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
      · exact R0 _ _ b1 b2
      · exact R0 _ _ b2.neg b1
      · exact R0 _ _ b1.neg b2.neg
      · exact R0 _ _ b2 b1.neg
    · obtain ⟨b1, b2⟩ := c2.mpr c
      revert hqi b1 b2
      generalize (r * (1 + t * t))⁻¹ = u
      intro hqi b1 b2
      rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
      · exact R1 _ _ u (-t * u) (by grind) (by grind) b1 b2
      · exact R1 _ _ (-t * u) (-u) (by grind) (by grind) b2 b1.neg
      · exact R1 _ _ (-u) (-(-t * u)) (by grind) (by grind) b1.neg b2.neg
      · exact R1 _ _ (-(-t * u)) u (by grind) (by grind) b2.neg b1
    · obtain ⟨t1, t2⟩ := ht
      have I2 : InRect 2 m t := by simp only [InRect, cx, hx, hy]; refine ⟨by grind, by grind, by grind, by grind⟩
      have I3 : InRect 3 m t := by simp only [InRect, cx, hx, hy]; refine ⟨by grind, by grind, by grind, by grind⟩
      rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
      · refine ⟨2, m, t, I2, .inl ?_⟩
        simp only [za, zb, Co.mul, q_eq, hm]; congr 1 <;> grind
      · refine ⟨3, m, t, I3, .inl ?_⟩
        simp only [za, zb, Co.mul, q_eq, hm]; congr 1 <;> grind
      · refine ⟨2, m, t, I2, .inr ?_⟩
        simp only [za, zb, Co.mul, q_eq, hm]; congr 1 <;> grind
      · refine ⟨3, m, t, I3, .inr ?_⟩
        simp only [za, zb, Co.mul, q_eq, hm]; congr 1 <;> grind
  · have e1 : X = 0 := by grind
    have e2 : Y = 0 := by grind
    rw [e1, e2]; exact R0 0 0 (Bd.zero.mono (lle hp)) (Bd.zero.mono (lle hp))

/-- Every point a/b of the sphere (b = 0 is ∞) is, up to sign, the point za/zb of one of the closed rectangles. -/
theorem chart_cover (a b : Co α) (h : a.re ≠ 0 ∨ a.im ≠ 0 ∨ b.re ≠ 0 ∨ b.im ≠ 0) :
    ∃ k x y, InRect k x y ∧ SameUpToSign a b (za k x y) (zb k x y) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  by_cases hb : b1 = 0 ∧ b2 = 0
  · have hp := inv_pos (two_pos (α := α)); have h2 := half_i (α := α)
    refine ⟨1, 0, 0, ?_, .inl ?_⟩
    · simp only [InRect, cx, hx, hy]; refine ⟨by grind, by grind, by grind, by grind⟩
    · rw [hb.1, hb.2]; simp only [za, zb, Co.mul]; congr 1 <;> grind
  · have hn : b1 * b1 + b2 * b2 ≠ 0 := by
      intro e
      have s1 := sqs b1; have s2 := sqs b2
      have f1 : b1 * b1 = 0 := by grind
      have f2 : b2 * b2 = 0 := by grind
      apply hb; constructor <;> grind
    have hi := Field.mul_inv_cancel hn
    revert hi; generalize (b1 * b1 + b2 * b2)⁻¹ = n; intro hi
    obtain ⟨k, x, y, hR, H⟩ := cover_fin ((a1 * b1 + a2 * b2) * n) ((a2 * b1 - a1 * b2) * n)
    refine ⟨k, x, y, hR, ?_⟩
    revert H; generalize za k x y = A; generalize zb k x y = B
    obtain ⟨A1, A2⟩ := A; obtain ⟨B1, B2⟩ := B
    intro H
    have k1 : a1 = (a1 * b1 + a2 * b2) * n * b1 - (a2 * b1 - a1 * b2) * n * b2 := by grind
    have k2 : a2 = (a1 * b1 + a2 * b2) * n * b2 + (a2 * b1 - a1 * b2) * n * b1 := by grind
    revert H k1 k2
    generalize (a1 * b1 + a2 * b2) * n = X; generalize (a2 * b1 - a1 * b2) * n = Y
    unfold SameUpToSign Co.mul; simp only [Co.mk.injEq]
    intro H k1 k2
    rw [k1, k2]
    rcases H with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · left; constructor <;> grind
    · right; constructor <;> grind

/-! ## interior points are met once -/
theorem open_q {x y : α} (h1 : 0 < x) (h2 : x < 1) (h3 : Bd y 1) : 1 + y * y < 2 * qf x y ∧ qf x y < 2 := by
  have i2 := half_i (α := α)
  obtain ⟨a1, a2, a3⟩ := b2_mono h3 h1
  obtain ⟨b1, _, b3⟩ := b2_mono h3 h2
  constructor <;> grind
theorem sq_lt {x c : α} (h1 : -c < x) (h2 : x < c) : x * x < c * c := by
  have := OrderedRing.mul_pos (show 0 < c - x by grind) (show 0 < c + x by grind); grind
theorem qf_inj {m m' t : α} (ht : Bd t 1) (e : qf m t = qf m' t) : m = m' := by
  by_cases c : m < m'
  · have := (b2_mono ht c).1; grind
  · by_cases c' : m' < m
    · have := (b2_mono ht c').1; grind
    · grind
/-- Two interior parameter points with the same or opposite z are the same parameter point. -/
theorem chart_unique {k k' : Fin 4} {x y x' y' : α} (h : InOpen k x y) (h' : InOpen k' x' y')
    (H : SameUpToSign (za k x y) (zb k x y) (za k' x' y') (zb k' x' y')) : k = k' ∧ x = x' ∧ y = y' := by
  have h2 := half_i (α := α)
  have hp := inv_pos (two_pos (α := α))
  have h1 : (0:α) < 1 := OrderedRing.zero_lt_one
  have small : ∀ {k : Fin 4} {x y : α}, k = 0 ∨ k = 1 → InOpen k x y → 0 < x ∧ x < (2:α)⁻¹ ∧ -(2:α)⁻¹ < y ∧ y < (2:α)⁻¹ := by
    intro k x y hk h
    rcases hk with rfl | rfl <;> (simp only [InOpen, cx, hx, hy] at h; obtain ⟨c1, c2, c3, c4⟩ := h; refine ⟨by grind, by grind, by grind, by grind⟩)
  have big : ∀ {k : Fin 4} {x y : α}, k = 2 ∨ k = 3 → InOpen k x y → Bd y 1 ∧ -1 < y ∧ y < 1 ∧ 0 < qf x y ∧ 1 + y * y < 2 * qf x y ∧ qf x y < 2 := by
    intro k x y hk h
    have : 0 < x ∧ x < 1 ∧ -1 < y ∧ y < 1 := by
      rcases hk with rfl | rfl <;> (simp only [InOpen, cx, hx, hy] at h; obtain ⟨c1, c2, c3, c4⟩ := h; refine ⟨by grind, by grind, by grind, by grind⟩)
    obtain ⟨c1, c2, c3, c4⟩ := this
    have b : Bd y 1 := ⟨lle c3, lle c4⟩
    obtain ⟨q1, q2⟩ := open_q c1 c2 b
    exact ⟨b, c3, c4, by have := sqs y; grind, q1, q2⟩
  -- facts for the mixed cases
  have m01 : ∀ x y u v : α, 0 < x ∧ x < (2:α)⁻¹ ∧ -(2:α)⁻¹ < y ∧ y < (2:α)⁻¹ → 0 < u ∧ u < (2:α)⁻¹ ∧ -(2:α)⁻¹ < v ∧ v < (2:α)⁻¹ →
      ∀ e : α, e * e = 1 → x * u - y * v = e → False := by
    intro x y u v ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ e he h
    have B1 : Bd (x * u) ((2:α)⁻¹ * (2:α)⁻¹) := Bd.mul ⟨by grind, by grind⟩ ⟨by grind, by grind⟩
    have B2 : Bd (y * v) ((2:α)⁻¹ * (2:α)⁻¹) := Bd.mul ⟨by grind, by grind⟩ ⟨by grind, by grind⟩
    have B := B1.sub B2
    rw [h] at B
    have := B.mul B
    obtain ⟨_, k⟩ := this; rw [he] at k; grind
  -- z = x+iy with |x|,|y|<1/2 against q/(1-it): x(1+t²) = ±q, or y instead of x
  have m02 : ∀ x t q e : α, -(2:α)⁻¹ < x → x < (2:α)⁻¹ → 1 + t * t < 2 * q → e * e = 1 → x * (1 + t * t) = e * q → False := by
    intro x t q e a1 a2 h he h3
    have p : 0 < 1 + t * t := by have := sqs t; grind
    have k1 := OrderedRing.mul_lt_mul_of_pos_right a1 p; have k2 := OrderedRing.mul_lt_mul_of_pos_right a2 p
    have : e = 1 ∨ e = -1 := by
      have : (e - 1) * (e + 1) = 0 := by grind
      by_cases c : e - 1 = 0
      · left; grind
      · right; grind
    rcases this with rfl | rfl <;> grind
  -- 1/z = u+iv with |u|,|v|<1/2 against q/(1-it), q<2: q u = ±1
  have m12 : ∀ u q e : α, -(2:α)⁻¹ < u → u < (2:α)⁻¹ → 0 < q → q < 2 → e * e = 1 → q * u = e → False := by
    intro u q e a1 a2 q0 q2 he h3
    have k1 := OrderedRing.mul_lt_mul_of_pos_left a1 q0; have k2 := OrderedRing.mul_lt_mul_of_pos_left a2 q0
    have k3 := OrderedRing.mul_lt_mul_of_pos_right q2 hp
    have := sq_lt (x := e) (c := 1) (by grind) (by grind)
    grind
  have m22 : ∀ m t m' t' e : α, Bd t 1 → 0 < qf m t → 0 < qf m' t' → e * e = 1 → qf m t = e * qf m' t' → qf m t * t' = e * (qf m' t' * t) → m = m' ∧ t = t' := by
    intro m t m' t' e ht q0 q0' he e1 e2
    have : e = 1 := by
      have k : (e - 1) * (e + 1) = 0 := by grind
      by_cases c : e - 1 = 0
      · grind
      · have : e = -1 := by grind
        rw [this] at e1; grind
    rw [this] at e1 e2
    have e3 : t = t' := by
      have k : qf m t * (t' - t) = 0 := by grind
      by_cases c : t' - t = 0
      · grind
      · grind
    refine ⟨?_, e3⟩
    rw [← e3] at e1; exact qf_inj ht (by grind)
  have m23 : ∀ q t q' t' e : α, 0 < q → 0 < q' → -1 < t → t < 1 → -1 < t' → t' < 1 → e * e = 1 → q = e * (q' * t) → q * t' = -(e * q') → False := by
    intro q t q' t' e q0 q0' a1 a2 b1 b2 he h1 h2
    have s1 := sq_lt a1 a2; have s2 := sq_lt b1 b2
    have p1 := OrderedRing.mul_pos q0' q0'; have p2 := OrderedRing.mul_pos q0 q0
    have k1 := OrderedRing.mul_lt_mul_of_pos_left s1 p1; have k2 := OrderedRing.mul_lt_mul_of_pos_left s2 p2
    have e1 : q * q = q' * q' * (t * t) := by rw [h1]; grind
    have e2 : q * q * (t' * t') = q' * q' := by grind
    grind
  have H' : ∃ e : α, e * e = 1 ∧ (Co.mul (za k x y) (zb k' x' y')).re = e * (Co.mul (za k' x' y') (zb k x y)).re ∧
      (Co.mul (za k x y) (zb k' x' y')).im = e * (Co.mul (za k' x' y') (zb k x y)).im := by
    rcases H with H | H
    · exact ⟨1, by grind, by rw [H]; grind, by rw [H]; grind⟩
    · refine ⟨-1, by grind, by rw [H]; simp only [Co.mul]; grind, by rw [H]; simp only [Co.mul]; grind⟩
  clear H
  obtain ⟨e, he, r1, r2⟩ := H'
  have he1 : e = 1 ∨ e = -1 := by
    have : (e - 1) * (e + 1) = 0 := by grind
    by_cases c : e - 1 = 0
    · left; grind
    · right; grind
  match k, k' with
  | 0, 0 =>
    have a := small (.inl rfl) h; have b := small (.inl rfl) h'
    simp only [za, zb, Co.mul] at r1 r2
    refine ⟨rfl, ?_, ?_⟩ <;> rcases he1 with rfl | rfl <;> grind
  | 1, 1 =>
    have a := small (.inr rfl) h; have b := small (.inr rfl) h'
    simp only [za, zb, Co.mul] at r1 r2
    refine ⟨rfl, ?_, ?_⟩ <;> rcases he1 with rfl | rfl <;> grind
  | 0, 1 =>
    have a := small (.inl rfl) h; have b := small (.inr rfl) h'
    simp only [za, zb, Co.mul] at r1 r2
    exact (m01 _ _ _ _ a b e he (by grind)).elim
  | 1, 0 =>
    have a := small (.inr rfl) h; have b := small (.inl rfl) h'
    simp only [za, zb, Co.mul] at r1 r2
    exact (m01 _ _ _ _ b a e he (by grind)).elim
  | 0, 2 =>
    obtain ⟨a1, a2, a3, a4⟩ := small (.inl rfl) h; obtain ⟨b1, b2, b3, b4, b5, b6⟩ := big (.inl rfl) h'
    simp only [za, zb, Co.mul, q_eq] at r1 r2
    exact (m02 x y' _ e (by grind) a2 b5 he (by grind)).elim
  | 0, 3 =>
    obtain ⟨a1, a2, a3, a4⟩ := small (.inl rfl) h; obtain ⟨b1, b2, b3, b4, b5, b6⟩ := big (.inr rfl) h'
    simp only [za, zb, Co.mul, q_eq] at r1 r2
    exact (m02 y y' _ e a3 a4 b5 he (by grind)).elim
  | 2, 0 =>
    obtain ⟨a1, a2, a3, a4⟩ := small (.inl rfl) h'; obtain ⟨b1, b2, b3, b4, b5, b6⟩ := big (.inl rfl) h
    simp only [za, zb, Co.mul, q_eq] at r1 r2
    exact (m02 x' y _ e (by grind) a2 b5 he (by grind)).elim
  | 3, 0 =>
    obtain ⟨a1, a2, a3, a4⟩ := small (.inl rfl) h'; obtain ⟨b1, b2, b3, b4, b5, b6⟩ := big (.inr rfl) h
    simp only [za, zb, Co.mul, q_eq] at r1 r2
    exact (m02 y' y _ e a3 a4 b5 he (by grind)).elim
  | 1, 2 =>
    obtain ⟨a1, a2, a3, a4⟩ := small (.inr rfl) h; obtain ⟨b1, b2, b3, b4, b5, b6⟩ := big (.inl rfl) h'
    simp only [za, zb, Co.mul, q_eq] at r1 r2
    exact (m12 x _ e (by grind) a2 b4 b6 he (by grind)).elim
  | 1, 3 =>
    obtain ⟨a1, a2, a3, a4⟩ := small (.inr rfl) h; obtain ⟨b1, b2, b3, b4, b5, b6⟩ := big (.inr rfl) h'
    simp only [za, zb, Co.mul, q_eq] at r1 r2
    exact (m12 y _ (-e) a3 a4 b4 b6 (by grind) (by grind)).elim
  | 2, 1 =>
    obtain ⟨a1, a2, a3, a4⟩ := small (.inr rfl) h'; obtain ⟨b1, b2, b3, b4, b5, b6⟩ := big (.inl rfl) h
    simp only [za, zb, Co.mul, q_eq] at r1 r2
    exact (m12 x' _ e (by grind) a2 b4 b6 he (by grind)).elim
  | 3, 1 =>
    obtain ⟨a1, a2, a3, a4⟩ := small (.inr rfl) h'; obtain ⟨b1, b2, b3, b4, b5, b6⟩ := big (.inr rfl) h
    simp only [za, zb, Co.mul, q_eq] at r1 r2
    exact (m12 y' _ (-e) a3 a4 b4 b6 (by grind) (by grind)).elim
  | 2, 2 =>
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := big (.inl rfl) h; obtain ⟨c1, c2, c3, c4, c5, c6⟩ := big (.inl rfl) h'
    simp only [za, zb, Co.mul, q_eq] at r1 r2
    exact ⟨rfl, m22 _ _ _ _ e b1 b4 c4 he (by grind) (by grind)⟩
  | 3, 3 =>
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := big (.inr rfl) h; obtain ⟨c1, c2, c3, c4, c5, c6⟩ := big (.inr rfl) h'
    simp only [za, zb, Co.mul, q_eq] at r1 r2
    exact ⟨rfl, m22 _ _ _ _ e b1 b4 c4 he (by grind) (by grind)⟩
  | 2, 3 =>
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := big (.inl rfl) h; obtain ⟨c1, c2, c3, c4, c5, c6⟩ := big (.inr rfl) h'
    simp only [za, zb, Co.mul, q_eq] at r1 r2
    exact (m23 _ y _ y' e b4 c4 b2 b3 c2 c3 he (by grind) (by grind)).elim
  | 3, 2 =>
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := big (.inr rfl) h; obtain ⟨c1, c2, c3, c4, c5, c6⟩ := big (.inl rfl) h'
    simp only [za, zb, Co.mul, q_eq] at r1 r2
    exact (m23 _ y _ y' (-e) b4 c4 b2 b3 c2 c3 (by grind) (by grind) (by grind)).elim

/-! ## z and -z give points that differ by the half turn diag(-1,-1,1): the reason for the factor 2 in `Spec.total` -/
def neg (a : Co α) : Co α := ⟨-a.re, -a.im⟩
/-- the diagonal of the half turn about the third axis -/
def turn : Fin 3 → α
  | 0 => -1 | 1 => -1 | 2 => 1
theorem mul_re (a b : Co α) : (a*b).re = a.re*b.re - a.im*b.im := rfl
theorem mul_im (a b : Co α) : (a*b).im = a.re*b.im + a.im*b.re := rfl
theorem add_re (a b : Co α) : (a+b).re = a.re+b.re := rfl
theorem add_im (a b : Co α) : (a+b).im = a.im+b.im := rfl
theorem sub_re (a b : Co α) : (a-b).re = a.re-b.re := rfl
theorem sub_im (a b : Co α) : (a-b).im = a.im-b.im := rfl
theorem co_ext {a b : Co α} (h : a.re = b.re) (k : a.im = b.im) : a = b := by cases a; cases b; simp only at h k; rw [h, k]
theorem D_neg (r3 : α) (a b : Co α) : D r3 (neg a) b = D r3 a b := by
  apply co_ext <;> simp only [D, neg, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real] <;> grind
theorem Dst_neg (r3 : α) (a b : Co α) : Dst r3 (neg a) b = Dst r3 a b := by
  apply co_ext <;> simp only [Dst, neg, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real] <;> grind
theorem N_neg (a b : Co α) : N (neg a) b 0 = neg (N a b 0) ∧ N (neg a) b 1 = neg (N a b 1) ∧ N (neg a) b 2 = N a b 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> apply co_ext <;> simp only [N, neg, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real, Co.i] <;> grind
theorem C_neg (r3 : α) (a b : Co α) : C r3 (neg a) b = C r3 a b := by
  obtain ⟨n0, n1, n2⟩ := N_neg a b
  unfold C; rw [n0, n1, n2, D_neg, Dst_neg]; simp only [neg, Co.reConj]; grind
theorem Psi_neg (r3 : α) (a b : Co α) (c : Fin 3) : Psi r3 (neg a) b c = turn c * Psi r3 a b c := by
  obtain ⟨n0, n1, n2⟩ := N_neg a b
  unfold Psi; rw [C_neg]; simp only [Field.div_eq_mul_inv]
  match c with
  | 0 => simp only [A, turn]; rw [n0, D_neg]; simp only [neg, Co.reConj]; grind
  | 1 => simp only [A, turn]; rw [n1, D_neg]; simp only [neg, Co.reConj]; grind
  | 2 => simp only [A, turn]; rw [n2, D_neg]; grind
theorem sph_neg (a b : Co α) (c : Fin 3) : sph (neg a) b c = turn c * sph a b c := by
  match c with
  | 0 | 1 | 2 =>
    simp only [sph, turn, neg, Co.reConj, Field.div_eq_mul_inv]
    rw [show -a.re * -a.re + -a.im * -a.im = a.re * a.re + a.im * a.im by grind]; grind
/-- in the table: components 0, 1 have odd, component 2 even degree in (X,Y) -/
theorem parity : ∀ t ∈ coeffs, ∀ c : Fin 3, sel t.2.2.2.2 c = 0 ∨ ((t.2.1 + t.2.2.1) % 2 = 1 ↔ c ≠ 2) := by decide
theorem neg_pow (x : α) (n : Nat) : (-1 * x) ^ n = (if n % 2 = 1 then -1 else 1) * x ^ n := by
  induction n with
  | zero => rw [ite_eq_right (by decide)]; simp only [Semiring.pow_zero]; grind
  | succ n ih =>
    rw [Semiring.pow_succ, ih, Semiring.pow_succ]
    by_cases h : n % 2 = 1
    · rw [ite_eq_left h, ite_eq_right (by omega)]; grind
    · rw [ite_eq_right h, ite_eq_left (by omega)]; grind
theorem corr_neg (k : Nat) {p p' : Vec α} (h : ∀ c, p' c = turn c * p c) (c : Fin 3) : corr k p' c = turn c * corr k p c := by
  unfold corr
  have := parity
  revert this; generalize coeffs = L
  induction L with
  | nil => intro _; simp only [List.foldr]; grind
  | cons t L ih =>
    intro H
    have ih := ih fun t ht => H t (List.mem_cons_of_mem _ ht)
    have Ht := H t (List.mem_cons_self ..) c
    simp only [List.foldr]
    rw [ih]
    by_cases hk : t.1 = k
    · rw [ite_eq_left hk, ite_eq_left hk]
      rw [h 0, h 1, h 2]
      simp only [show (turn 0 : α) = -1 from rfl, show (turn 1 : α) = -1 from rfl, show (turn 2 : α) = 1 from rfl]
      rw [neg_pow, neg_pow, Semiring.one_mul]
      rcases Ht with e | e
      · rw [e, Ring.intCast_zero, Field.div_eq_mul_inv]; grind
      · have T : ((if t.2.1 % 2 = 1 then -1 else 1) * (if t.2.2.1 % 2 = 1 then -1 else 1) : α) = turn c := by
          have tc : (turn c : α) = if (t.2.1 + t.2.2.1) % 2 = 1 then -1 else 1 := by
            by_cases hc : c = 2
            · rw [ite_eq_right (fun q => (e.mp q) hc), hc]; rfl
            · rw [ite_eq_left (e.mpr hc)]
              match c, hc with
              | 0, _ => rfl
              | 1, _ => rfl
              | 2, hc => exact absurd rfl hc
          rw [tc]
          by_cases h1 : t.2.1 % 2 = 1 <;> by_cases h2 : t.2.2.1 % 2 = 1
          · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right (by omega)]; grind
          · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (by omega)]; grind
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (by omega)]; grind
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega)]; grind
        rw [← T]; grind
    · rw [ite_eq_right hk, ite_eq_right hk]
/-- P_s(-z) = diag(-1,-1,1) P_s(z) -/
theorem P_neg (r3 : α) (a b : Co α) (s : α) (c : Fin 3) : Spec.P r3 (neg a) b s c = turn c * Spec.P r3 a b s c := by
  unfold Spec.P; rw [Psi_neg, corr_neg 1 (sph_neg a b), corr_neg 2 (sph_neg a b), corr_neg 3 (sph_neg a b)]; grind
/-- two of the common edges: left edge of rectangle 2 = right edge of 0, right edge of 2 = right edge of 1 (reversed) -/
theorem edge02 (y : α) : Co.mul (za 2 0 y) (zb 0 (1/2) (y/2)) = Co.mul (za 0 (1/2) (y/2)) (zb 2 0 y) := by
  apply co_ext <;> simp only [za, zb, Co.mul] <;> grind
theorem edge12 (y : α) : Co.mul (za 2 1 y) (zb 1 (1/2) (-y/2)) = Co.mul (za 1 (1/2) (-y/2)) (zb 2 1 y) := by
  apply co_ext <;> simp only [za, zb, Co.mul] <;> grind
end Cert
