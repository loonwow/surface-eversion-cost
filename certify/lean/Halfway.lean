/- Exact algebra behind the 16π draft, checked in core Lean (no Mathlib). 29 Dec 2026.
   z, w stand for a complex number and its conjugate; s for √3; i for the imaginary unit.
   Everything is proved in an arbitrary commutative ring, so it holds in ℂ. Denominators are cleared. -/
open Lean.Grind
variable {R : Type} [CommRing R]

def D  (s z : R) : R := z^4 + 2*s*z^2 - 1
def Ds (s z : R) : R := z^4 - 2*s*z^2 - 1
/-- twice the numerator N of the paper; pass `-i` for `i` to get the conjugate -/
def M1 (i z : R) : R := 2*i*(z^3 - z)
def M2 (z : R) : R := 2*(z^3 + z)
def M3 (i z : R) : R := i*(z^4 + 1)
/- derivatives in z -/
def D'  (s z : R) : R := 4*z^3 + 4*s*z
def M1' (i z : R) : R := 2*i*(3*z^2 - 1)
def M2' (z : R) : R := 2*(3*z^2 + 1)
def M3' (i z : R) : R := 4*i*z^3

/-- N·N = -¼ D D* -/
theorem N_dot_N (i s z : R) (hi : i^2 = -1) (hs : s^2 = 3) :
    M1 i z^2 + M2 z^2 + M3 i z^2 = -(D s z * Ds s z) := by
  simp only [M1, M2, M3, D, Ds]; grind

/-- Φ'·Φ' = 0 for Φ = N/D (multiplied by 4 D⁴): Re Φ is conformal, and harmonic, so minimal -/
theorem null_curve (i s z : R) (hi : i^2 = -1) (hs : s^2 = 3) :
    (M1' i z * D s z - M1 i z * D' s z)^2 + (M2' z * D s z - M2 z * D' s z)^2
      + (M3' i z * D s z - M3 i z * D' s z)^2 = 0 := by
  simp only [M1, M2, M3, M1', M2', M3', D, D']; grind

/-- N has no zero in common with D (nor any two of its first parts): 1 is a combination of them -/
theorem no_common_zero (s z : R) (h1 : z^3 - z = 0) (h2 : z^3 + z = 0) (hD : D s z = 0) :
    (2:R) = 0 := by
  simp only [D] at hD; grind

/-- D has only simple zeros (√3 ± 2 are nonzero): a common zero of D and D' forces 16 = 0 -/
theorem simple_zeros (s z : R) (hs : s^2 = 3) (h : D s z = 0) (h' : D' s z = 0) : (16:R) = 0 := by
  simp only [D] at h; simp only [D'] at h'; grind

/-- A·A = |D|² C (Lemma 3.1(2)), so A/C = X/|X|². Left: (4A)·(4A). Right: |D|² times 16C. -/
theorem A_dot_A (i s z w : R) (hi : i^2 = -1) (hs : s^2 = 3) :
    (M1 i z * D s w + M1 (-i) w * D s z)^2 + (M2 z * D s w + M2 w * D s z)^2
      + (M3 i z * D s w + M3 (-i) w * D s z + 2 * D s z * D s w)^2
    = D s z * D s w * (2*(M1 i z * M1 (-i) w + M2 z * M2 w + M3 i z * M3 (-i) w)
        - (Ds s z * D s w + Ds s w * D s z)
        + 4*(M3 i z * D s w + M3 (-i) w * D s z) + 4 * D s z * D s w) := by
  simp only [M1, M2, M3, D, Ds]; grind

/-- Quarter-turn symmetry, σ(z) = i/z̄. With u·w = 1 and z' = i·u: D(z') = -u⁴ D(w), and
    N(z') = u⁴·(N̄₂, -N̄₁, -N̄₃), so Φ(σz) = (-Φ̄₂, Φ̄₁, Φ̄₃) = R Φ̄. -/
theorem sigma_symmetry (i s u w : R) (hi : i^2 = -1) (hu : u*w = 1) :
    D s (i*u) = -(u^4 * D s w) ∧ M1 i (i*u) = u^4 * M2 w ∧
    M2 (i*u) = -(u^4 * M1 (-i) w) ∧ M3 i (i*u) = -(u^4 * M3 (-i) w) := by
  have h4 : u^4*w^4 = 1 := by grind
  have h3 : u^4*w^3 = u := by grind
  have h2 : u^4*w^2 = u^2 := by grind
  have h1 : u^4*w = u^3 := by grind
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [M1, M2, M3, D] <;> grind

/-- Half-turn symmetry -/
theorem half_turn (i s z : R) :
    D s (-z) = D s z ∧ M1 i (-z) = -M1 i z ∧ M2 (-z) = -M2 z ∧ M3 i (-z) = M3 i z := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [M1, M2, M3, D] <;> grind

/-- Second-order coefficient of (H-eK)²/(1-2eH+e²K), and its rewriting by principal curvatures
    (H = h/2 with h = k1+k2). The paper's Lemma on c; not used in the argument. -/
theorem second_order (k1 k2 : R) :
    4*((k1+k2)^4 - 5*(k1+k2)^2*(k1*k2) + 4*(k1*k2)^2)
      = 4*((k1-k2)^2*(k1^2 + k1*k2 + k2^2)) := by grind
theorem parallel_expansion (H K e : R) :
    ∃ r : R, (H - e*K)^2 = (1 - 2*e*H + e^2*K) *
      (H^2 + e*(2*H^3 - 2*H*K) + e^2*(4*H^4 - 5*H^2*K + K^2)) + e^3*r :=
  ⟨-( (2*H^3-2*H*K)*K - 2*H*(4*H^4-5*H^2*K+K^2)) - e*K*(4*H^4-5*H^2*K+K^2), by grind⟩

/-- Jorge-Meeks/Osserman count: 4 embedded ends, genus 0, plus Gauss-Bonnet, in units of π -/
theorem sixteen : -(2*((2-4:Int) - 4)) + 4 = 16 := by decide

/-! ### The halfway surface is smooth and has no pinch point (exact, no computer bounds)
    Up to a constant change of basis Φ is (z³/D, z/D, (z⁴+1)/D). -/

/-- numerator of (z/D)': D - z D' = -(√3 z² + 1)² -/
theorem deriv_g (s z : R) (hs : s^2 = 3) : D s z - z * D' s z = -(s*z^2 + 1)^2 := by
  simp only [D, D']; grind
/-- numerator of (z³/D)': 3z² D - z³ D' = -z² (z² - √3)² -/
theorem deriv_f (s z : R) (hs : s^2 = 3) : 3*z^2 * D s z - z^3 * D' s z = -(z^2 * (z^2 - s)^2) := by
  simp only [D, D']; grind
/-- They have no common zero, so Φ' ≠ 0 wherever D ≠ 0 -/
theorem phi'_ne (s z : R) (hs : s^2 = 3) (h1 : s*z^2 + 1 = 0) (h2 : z^2 * (z^2 - s)^2 = 0) :
    (48:R) = 0 := by grind

/-- X = 0 forces |z| = 1 or z = 0. Here p, q are real with (z³-z)/D = p and (z³+z)/D = i q, written as
    z³ - z = p D, z³ + z = i q D and the conjugates. Then z³ w = ... gives (z w)³ = z w up to the factor D D̄. -/
theorem unit_circle (i s z w p q : R)
    (h1 : z^3 - z = p * D s z) (h2 : z^3 + z = i*q * D s z)
    (h3 : w^3 - w = p * D s w) (h4 : w^3 + w = -(i*q) * D s w) :
    4*(z^3 * w^3) = 4*(z * w) := by
  have a : 2*z^3 = (p + i*q) * D s z := by grind
  have b : 2*w^3 = (p - i*q) * D s w := by grind
  have c : 2*z = (i*q - p) * D s z := by grind
  have d : 2*w = (-(i*q) - p) * D s w := by grind
  have e : (2*z^3)*(2*w^3) = (2*z)*(2*w) := by rw [a, b, c, d]; grind
  grind

/-- On |z| = 1 put z² = c + i t with c² + t² = 1. Then D z̄² = 2(√3 + i t), z̄²(z⁴+1) = 2c -/
theorem on_circle (i s c t : R) (hi : i^2 = -1) (h : c^2 + t^2 = 1) :
    ((c + i*t)^2 + 2*s*(c + i*t) - 1) * (c - i*t) = 2*(s + i*t) ∧
    ((c + i*t)^2 + 1) * (c - i*t) = 2*c := by
  constructor <;> grind
/-- so Re Φ₃ = Re( i c / (2(√3 + i t)) ) = c t / (2(3 + t²)), and Re Φ₃ + 1/2 has the sign of
    2(c t + 3 + t²) = (c + t)² + 2t² + 5 > 0 -/
theorem re_phi3 (i s c t : R) (hi : i^2 = -1) (hs : s^2 = 3) :
    i*c*(s - i*t) = c*t + i*(s*c) ∧ (s + i*t)*(s - i*t) = 3 + t^2 := by constructor <;> grind
theorem positive_form (c t : R) (h : c^2 + t^2 = 1) :
    2*(c*t + 3 + t^2) = (c + t)^2 + 2*t^2 + 5 := by grind

/- The Gauss map of the minimal surface X = Re Φ, Φ = N/D: a second way to the energy 16π.
   With φ = Φ' the three numerators below are complete products, so g = φ₃/(φ₁ - iφ₂) = z(z²-√3)/(√3z²+1),
   of degree 3. Added 30 Dec 2026. -/
/-- 2D²(φ₁ - iφ₂) = 4i(√3z²+1)² , with φ = Φ' -/
theorem gauss_minus (i s z : R) (hi : i^2 = -1) (hs : s^2 = 3) :
    (M1' i z * D s z - M1 i z * D' s z) - i*(M2' z * D s z - M2 z * D' s z) = 4*i*(s*z^2 + 1)^2 := by
  simp only [M1, M2, M1', M2', D, D']; grind
/-- 2D²(φ₁ + iφ₂) = -4i z²(z²-√3)² -/
theorem gauss_plus (i s z : R) (hi : i^2 = -1) (hs : s^2 = 3) :
    (M1' i z * D s z - M1 i z * D' s z) + i*(M2' z * D s z - M2 z * D' s z) = -4*i*(z*(z^2 - s))^2 := by
  simp only [M1, M2, M1', M2', D, D']; grind
/-- 2D²φ₃ = 4iz(z²-√3)(√3z²+1) -/
theorem gauss_three (i s z : R) (hs : s^2 = 3) :
    M3' i z * D s z - M3 i z * D' s z = 4*i*(z*(z^2 - s))*(s*z^2 + 1) := by
  simp only [M3, M3', D, D']; grind
/-- numerator z(z²-√3) and denominator √3z²+1 have no common zero, so the degree of g is exactly 3 -/
theorem gauss_degree (s z : R) (hs : s^2 = 3) (h1 : z*(z^2 - s) = 0) (h2 : s*z^2 + 1 = 0) : (4:R) = 0 := by
  grind

#print axioms N_dot_N
#print axioms null_curve
#print axioms no_common_zero
#print axioms simple_zeros
#print axioms A_dot_A
#print axioms sigma_symmetry
#print axioms half_turn
#print axioms second_order
#print axioms parallel_expansion
#print axioms sixteen
#print axioms deriv_g
#print axioms deriv_f
#print axioms phi'_ne
#print axioms unit_circle
#print axioms on_circle
#print axioms re_phi3
#print axioms positive_form
#print axioms gauss_minus
#print axioms gauss_plus
#print axioms gauss_three
#print axioms gauss_degree
