/- Three facts that connect `Spec.lean` with geometry. The theorems in `Result.lean` do not need them.
   1. The integrand is H² times the area element. 2. The four rectangles cover the sphere up to z → -z, and interior points only once.
   3. The surfaces depend only on the point of the sphere, and z → -z is a half turn of space. -/
import Path
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Geo
open Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

theorem _root_.Cert.Bd.sub {x y a b : α} (h : Bd x a) (k : Bd y b) : Bd (x - y) (a + b) := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨k1, k2⟩ := k; constructor <;> grind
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
/-- the half turn: the surface at -z is diag(-1,-1,1) times the surface at z. So the four rectangles, which contain one of each pair z, -z, give half of the energy. -/
theorem _root_.path_half (r3 u v : α) (a b : Co α) (c : Fin 3) : Path r3 u v (neg a) b c = turn c * Path r3 u v a b c := by
  have h := sph_neg a b
  unfold Path; rw [Psi_neg]
  match c with
  | 0 | 1 | 2 => simp only [U1, U2, U3, h, turn]; grind
def four (c : Co α) : Co α := c*c*c*c
theorem D_scale (r3 : α) (c a b : Co α) : D r3 (c*a) (c*b) = four c * D r3 a b := by
  apply co_ext <;> simp only [D, four, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real] <;> grind
theorem Dst_scale (r3 : α) (c a b : Co α) : Dst r3 (c*a) (c*b) = four c * Dst r3 a b := by
  apply co_ext <;> simp only [Dst, four, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real] <;> grind
theorem N_scale (c a b : Co α) (j : Fin 3) : N (c*a) (c*b) j = four c * N a b j := by
  match j with
  | 0 | 1 | 2 => apply co_ext <;> simp only [N, four, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real, Co.i] <;> grind
theorem rc_scale (p u v : Co α) : Co.reConj (p*u) (p*v) = Co.reConj p p * Co.reConj u v := by
  simp only [Co.reConj, mul_re, mul_im]; grind
theorem rc_pos (c : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) : Co.reConj c c ≠ 0 := by
  have q : ∀ x : α, 0 ≤ x * x := fun x => by have := OrderedRing.sq_nonneg (a := x); grind
  have p : ∀ x : α, x ≠ 0 → 0 < x * x := fun x hx => by
    have : x * x ≠ 0 := by intro e; have := Field.of_mul_eq_zero e; grind
    have := q x; grind
  simp only [Co.reConj]
  have := q c.re; have := q c.im
  rcases h with h | h <;> have := p _ h <;> grind
theorem four_ne (c : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) : Co.reConj (four c) (four c) ≠ 0 := by
  have n := rc_pos c h
  have : Co.reConj (four c) (four c) = Co.reConj c c ^ 4 := by simp only [four, Co.reConj, mul_re, mul_im]; grind
  rw [this]; generalize Co.reConj c c = x at n; intro e
  have e' : (x*x)*(x*x) = 0 := by grind
  rcases Field.of_mul_eq_zero e' with e | e <;> rcases Field.of_mul_eq_zero e with e | e <;> exact n e
theorem cancel {l x y : α} (h : l ≠ 0) : l * x / (l * y) = x / y := by
  by_cases hy : y = 0
  · rw [hy]; simp only [Field.div_eq_mul_inv, Semiring.mul_zero, Field.inv_zero]
  · grind
theorem Psi_scale (r3 : α) (c a b : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) (j : Fin 3) : Psi r3 (c*a) (c*b) j = Psi r3 a b j := by
  have l := four_ne c h
  have eC : C r3 (c*a) (c*b) = Co.reConj (four c) (four c) * C r3 a b := by
    unfold C; simp only [N_scale, D_scale, Dst_scale, rc_scale]; grind
  have eA : A r3 (c*a) (c*b) j = Co.reConj (four c) (four c) * A r3 a b j := by
    match j with
    | 0 | 1 | 2 => simp only [A, N_scale, D_scale, rc_scale]; try grind
  unfold Psi; rw [eC, eA, cancel l]
theorem sph_scale (c a b : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) : sph (c*a) (c*b) = sph a b := by
  have l := rc_pos c h
  funext j
  match j with
  | 0 => simp only [sph, rc_scale]; rw [← cancel l (x := 2 * Co.reConj a b)]; congr 1 <;> grind
  | 1 => simp only [sph, rc_scale]; rw [← cancel l (x := 2 * (a.im * b.re - a.re * b.im))]; congr 1
         · simp only [mul_re, mul_im, Co.reConj]; grind
         · grind
  | 2 => simp only [sph, rc_scale]; rw [← cancel l (x := Co.reConj b b - Co.reConj a a)]; congr 1 <;> grind
/-- multiplying a and b by the same complex number c ≠ 0 changes nothing, so the surface depends only on z = a/b -/
theorem _root_.path_depends_on_z (r3 u v : α) (c a b : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) : Path r3 u v (c*a) (c*b) = Path r3 u v a b := by
  funext j; unfold Path; rw [Geo.Psi_scale r3 c a b h, Geo.sph_scale c a b h]
end Geo
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- EG - F² is the squared length of P_x × P_y (Lagrange) -/
theorem _root_.area_is_cross {r3 : α} {F : Fin 4 → α → α → α → Vec α} (d : PartialsOf r3 F) (k : Fin 4) (s x y : α) :
    g d k s x y = dot (normal d k s x y) (normal d k s x y) := by
  simp only [g, E1, F1, G1, normal, dot, cross]; grind

/-- Let w > 0 be the area element (w² = EG - F²), ν = (P_x × P_y)/w the unit normal, and k1, k2 the principal curvatures: the two numbers for which
    det(II - k I) = (EG - F²)(k - k1)(k - k2) for all k, where I = (E, F, G) and II = (P_xx·ν, P_xy·ν, P_yy·ν) are the two fundamental forms.
    Then ((k1 + k2)/2)² w, that is H² dA, is the integrand `h`. -/
theorem _root_.integrand_is_H2dA {r3 : α} {F : Fin 4 → α → α → α → Vec α} (d : PartialsOf r3 F) (k : Fin 4) (s x y : α)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (w : α) (hw : 0 < w) (hg : w ^ 2 = g d k s x y) (ν : Vec α) (hν : ∀ c, ν c = normal d k s x y c / w)
    (k1 k2 : α)
    (hk : ∀ κ : α, (dot (d.xx k s x y) ν - κ * E1 d k s x y) * (dot (d.yy k s x y) ν - κ * G1 d k s x y)
        - (dot (d.xy k s x y) ν - κ * F1 d k s x y) ^ 2 = g d k s x y * (κ - k1) * (κ - k2)) :
    ((k1 + k2) / 2) ^ 2 * w = h d k s x y rt := by
  have hgpos : 0 < g d k s x y := by rw [← hg]; have := OrderedRing.mul_pos hw hw; grind
  obtain ⟨r0, r1⟩ := hrt _ hgpos
  rw [← hg] at r1
  have dv : ∀ u : Vec α, dot u ν * w = dot u (normal d k s x y) := fun u => by
    simp only [dot, hν]; have : w ≠ 0 := by grind
    grind
  have e := dv (d.xx k s x y); have f := dv (d.xy k s x y); have g' := dv (d.yy k s x y)
  have a := hk 1; have b := hk (-1)
  -- the middle coefficient: (k1 + k2) (EG - F²) = e G - 2 f F + g E
  have c : 2 * (g d k s x y * (k1 + k2)) = 2 * (E1 d k s x y * dot (d.yy k s x y) ν - 2 * F1 d k s x y * dot (d.xy k s x y) ν + G1 d k s x y * dot (d.xx k s x y) ν) := by grind
  have m : (k1 + k2) * w ^ 3 = M d k s x y := by
    simp only [M]; rw [← e, ← f, ← g']; rw [← hg] at c; grind
  have p5 : 0 < rt (w ^ 2) * w ^ 5 := by
    have h2 := OrderedRing.mul_pos hw hw; have h4 := OrderedRing.mul_pos h2 h2; have h5 := OrderedRing.mul_pos h4 hw
    rw [← hg] at r0; have := OrderedRing.mul_pos r0 h5; grind
  have one : rt (w ^ 2) * w ^ 5 = 1 := by
    generalize rt (w ^ 2) = q at p5 r1
    have sq : (q * w ^ 5) * (q * w ^ 5) = 1 := by grind
    generalize q * w ^ 5 = z at p5 sq
    have : (z - 1) * (z + 1) = 0 := by grind
    have hz : z + 1 ≠ 0 := by grind
    grind
  simp only [h]; rw [← m, ← hg]; generalize rt (w ^ 2) = q at one ⊢; generalize k1 + k2 = T; grind

#print axioms integrand_is_H2dA
#print axioms Geo.chart_cover
#print axioms Geo.chart_unique
#print axioms path_half
#print axioms path_depends_on_z
