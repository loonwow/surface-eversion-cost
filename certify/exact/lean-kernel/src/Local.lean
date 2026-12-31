/- Each sheet of a surface that passes through c adds at least π to the limit, for ε → 0, of ∫ ε k² dA, k = 1/(|F - c|² + ε):
   near the sheet |F - c|² is at most 1 + κ times a quadratic form, whose integral is `bump`; elsewhere the integrand of `bump` is at most C ε.
   So no subdivision of the square is needed: ε k² dA + C ε is at least the sum of these integrands on the whole square. -/
import Bump
open Lean Lean.Grind Std Spec
open Cert hiding dot
universe w
namespace Local
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- F is a surface over the square with partial derivatives X, Y and area element w; all are bounded and Lipschitz -/
structure Piece (F X Y : α → α → Vec α) (w : α → α → α) : Prop where
  sF : ∀ i, Sq fun u v => F u v i
  sX : ∀ i, Sq fun u v => X u v i
  sY : ∀ i, Sq fun u v => Y u v i
  sw : Sq w
  dX : ∀ i u v, Bd u 1 → Bd v 1 → HasD (fun t => F t v i) (X u v i) u
  dY : ∀ i u v, Bd u 1 → Bd v 1 → HasD (fun t => F u t i) (Y u v i) v
  pos : ∀ u v, Bd u 1 → Bd v 1 → 0 < w u v ∧ w u v ^ 2 = dot (X u v) (X u v) * dot (Y u v) (Y u v) - dot (X u v) (Y u v) ^ 2
/-- |F - c|² -/
def dist2 (F : α → α → Vec α) (c : Vec α) (u v : α) : α := dot (fun i => F u v i - c i) fun i => F u v i - c i
/-- ε k² dA with k = 1/(|F - c|² + ε) -/
def conc (F : α → α → Vec α) (w : α → α → α) (c : Vec α) (ε u v : α) : α := ε * (dist2 F c u v + ε)⁻¹ ^ 2 * w u v
/-- the Lipschitz condition without the parameter s -/
theorem _root_.Cert.Sq.lip {f : α → α → α} (h : Sq f) : ∃ K, 0 ≤ K ∧
    ∀ u v u' v' r, Bd u 1 → Bd v 1 → Bd u' 1 → Bd v' 1 → Bd (u' - u) r → Bd (v' - v) r → Bd (f u' v' - f u v) (K * r) := by
  obtain ⟨δ, K, d0, h⟩ := h; exact ⟨K, h.1, fun u v u' v' r a b c d e f => h.uv (.z (lle d0)) a b c d e f⟩
/-- the same for a vector -/
theorem lip3 {f : α → α → Vec α} (h : ∀ i, Sq fun u v => f u v i) :
    ∃ K, 0 ≤ K ∧ ∀ i u v u' v' r, Bd u 1 → Bd v 1 → Bd u' 1 → Bd v' 1 → Bd (u' - u) r → Bd (v' - v) r → Bd (f u' v' i - f u v i) (K * r) := by
  obtain ⟨A, a, h0⟩ := (h 0).lip; obtain ⟨B, b, h1⟩ := (h 1).lip; obtain ⟨C, c, h2⟩ := (h 2).lip
  refine ⟨A + B + C, by grind, fun i u v u' v' r p q p' q' x y => ?_⟩
  have m : ∀ {t K}, Bd t (K * r) → K ≤ A + B + C → Bd t ((A + B + C) * r) := fun h l => h.mono (OrderedRing.mul_le_mul_of_nonneg_right l x.nonneg)
  match i with
  | 0 => exact m (h0 u v u' v' r p q p' q' x y) (by grind)
  | 1 => exact m (h1 u v u' v' r p q p' q' x y) (by grind)
  | 2 => exact m (h2 u v u' v' r p q p' q' x y) (by grind)
/-- the larger of |s| and |t| -/
theorem max_abs (s t : α) : ∃ r, Bd s r ∧ Bd t r ∧ r ^ 2 ≤ s ^ 2 + t ^ 2 ∧ ∀ q, Bd s q → Bd t q → r ≤ q := by
  obtain ⟨a, ha, ea⟩ := abs_ex s; obtain ⟨b, hb, eb⟩ := abs_ex t
  have := sqs s; have := sqs t
  have : a ^ 2 = s ^ 2 := by rcases ea with rfl | rfl <;> grind
  have : b ^ 2 = t ^ 2 := by rcases eb with rfl | rfl <;> grind
  by_cases c : a ≤ b
  · exact ⟨b, ha.mono c, hb, by grind, fun q _ k => by grind [Bd]⟩
  · exact ⟨a, ha, hb.mono (by grind), by grind, fun q k _ => by grind [Bd]⟩
variable (H : Complete α)
include H
/-- the mean value inequality on [-1,1] in either direction -/
theorem mean2 {f f' : α → α} {a b r e : α} (ha : Bd a 1) (hb : Bd b 1) (hr : Bd (b - a) r) (h : ∀ t, Bd t 1 → Bd (t - a) r → HasD f (f' t) t ∧ Bd (f' t) e) :
    Bd (f b - f a) (e * r) := by
  have e0 := (h a ha (.z hr.nonneg)).2.nonneg
  by_cases c : a ≤ b
  · exact (mean H c fun s _ _ => h s (by grind [Bd]) (by grind [Bd])).mono (OrderedRing.mul_le_mul_of_nonneg_left (by grind [Bd]) e0)
  · exact cast (by congr 1; grind) ((mean H (show b ≤ a by grind) fun s _ _ => h s (by grind [Bd]) (by grind [Bd])).mono
      (OrderedRing.mul_le_mul_of_nonneg_left (by grind [Bd]) e0)).neg
variable {F X Y : α → α → Vec α} {w : α → α → α} (S : Piece F X Y w)
include S
/-- the first order expansion at (a, b) with a quadratic error -/
theorem Piece.taylor : ∃ K, 0 ≤ K ∧ ∀ i a b u v r, Bd a 1 → Bd b 1 → Bd u 1 → Bd v 1 → Bd (u - a) r → Bd (v - b) r →
    Bd (F u v i - F a b i - ((u - a) * X a b i + (v - b) * Y a b i)) (K * r * r) := by
  obtain ⟨A, a0, hA⟩ := lip3 S.sX; obtain ⟨B, b0, hB⟩ := lip3 S.sY
  refine ⟨A + B, by grind, fun i a b u v r ha hb hu hv hs ht => ?_⟩
  have z := Bd.z (x := a) hs.nonneg
  have p := mean2 H (f := fun t => F t v i - X a b i * t) (e := A * r) ha hu hs fun t t1 t2 => ⟨(S.dX i t v t1 hv).sub ((HasD.id t).smul _), by
    have := hA i a b t v r ha hb t1 hv t2 ht; exact cast (by congr 1; grind) this⟩
  have q := mean2 H (f := fun t => F a t i - Y a b i * t) (e := B * r) hb hv ht fun t t1 t2 => ⟨(S.dY i a t ha t1).sub ((HasD.id t).smul _), by
    have := hB i a b a t r ha hb ha t1 z t2; exact cast (by congr 1; grind) this⟩
  exact cast (by congr 1 <;> grind) (p.add q)
omit H in
/-- the first fundamental form at one point -/
theorem Piece.form {a b : α} (ha : Bd a 1) (hb : Bd b 1) : Form (dot (X a b) (X a b)) (dot (X a b) (Y a b)) (dot (Y a b) (Y a b)) (w a b) := by
  obtain ⟨p, e⟩ := S.pos a b ha hb
  have nn : ∀ x : Vec α, 0 ≤ dot x x := fun x => by have := sqs (x 0); have := sqs (x 1); have := sqs (x 2); unfold dot; grind
  have := nn (X a b); have := nn (Y a b); have := pow_ps p 2; have := OrderedRing.sq_nonneg (a := dot (X a b) (Y a b))
  generalize dot (X a b) (X a b) = E at *; generalize dot (Y a b) (Y a b) = G at *
  have : E ≠ 0 := fun h => by rw [h] at e; grind
  have : G ≠ 0 := fun h => by rw [h] at e; grind
  exact ⟨p, by grind, by grind, by grind⟩
/-- near (a, b) the squared distance is at most 1 + κ times the quadratic form, and the area element at least 1 - κ times its value there -/
theorem Piece.near {a b κ : α} (ha : Bd a 1) (hb : Bd b 1) (hκ : 0 < κ) : ∃ r0, 0 < r0 ∧
    ∀ u v, Bd u 1 → Bd v 1 → Bd (u - a) r0 → Bd (v - b) r0 → (1 - κ) * w a b ≤ w u v ∧
    dist2 F (F a b) u v ≤ (1 + κ) * (dot (X a b) (X a b) * (u - a) ^ 2 + 2 * dot (X a b) (Y a b) * (u - a) * (v - b) + dot (Y a b) (Y a b) * (v - b) ^ 2) := by
  obtain ⟨K, k0, T⟩ := S.taylor H; obtain ⟨L, l0, hL⟩ := S.sw.lip
  have f := S.form ha hb; have w0 := f.w0
  have κ2 := half_pos' hκ; have i := inv1 κ2; have i0 := lle (inv_pos κ2)
  have low := f.low
  have m0 : 0 < w a b ^ 2 * (dot (X a b) (X a b) + dot (Y a b) (Y a b))⁻¹ := OrderedRing.mul_pos (pow_ps w0 2) (inv_pos (by have := f.E0; have := f.G0; grind))
  generalize w a b ^ 2 * (dot (X a b) (X a b) + dot (Y a b) (Y a b))⁻¹ = m at *
  have C0 : 0 ≤ (1 + (κ / 2)⁻¹) * (3 * (K * K)) := mul_nn (by have := OrderedRing.zero_lt_one (R := α); grind) (by have := mul_nn k0 k0; grind)
  obtain ⟨r1, p1, h1⟩ := small C0 (OrderedRing.mul_pos κ2 m0); obtain ⟨r2, p2, h2⟩ := small l0 (OrderedRing.mul_pos hκ w0)
  obtain ⟨r3, p3, l1, l2⟩ := min2 p1 p2; obtain ⟨r0, p0, l3, l4⟩ := min2 p3 (OrderedRing.zero_lt_one (R := α))
  refine ⟨r0, p0, fun u v hu hv hs ht => ⟨?_, ?_⟩⟩
  · have := (hL a b u v r0 ha hb hu hv hs ht).1; have := OrderedRing.mul_le_mul_of_nonneg_left (show r0 ≤ r2 by grind) l0; grind
  obtain ⟨r, a1, a2, a3, a4⟩ := max_abs (u - a) (v - b)
  have T := fun i => T i a b u v r ha hb hu hv a1 a2
  have r0' := a1.nonneg; have rr := a4 _ hs ht
  have Q := low (u - a) (v - b)
  -- (p + e)² ≤ (1 + κ/2) p² + (1 + 2/κ) e²
  have sq : ∀ p e, Bd e (K * r * r) → (p + e) ^ 2 ≤ (1 + κ / 2) * p ^ 2 + (1 + (κ / 2)⁻¹) * (K * r * r) ^ 2 := fun p e h => by
    have h1 : e ^ 2 ≤ (K * r * r) ^ 2 := by have := mul_nn (show 0 ≤ K * r * r - e by grind [Bd]) (show 0 ≤ K * r * r + e by grind [Bd]); grind
    have := mul_nn i0 (show 0 ≤ (K * r * r) ^ 2 - e ^ 2 by grind); have := mul_nn (lle κ2) (sqs (p - (κ / 2)⁻¹ * e))
    clear T Q low hL C0; generalize (κ / 2)⁻¹ = I at *; generalize κ / 2 = k at *; generalize K * r * r = z at *; clear h a1 a2 a3 a4
    have : k * ((p - I * e) * (p - I * e)) = k * p ^ 2 - 2 * p * e + I * e ^ 2 := by grind
    grind
  have s0 := sq ((u - a) * X a b 0 + (v - b) * Y a b 0) _ (T 0); have s1 := sq ((u - a) * X a b 1 + (v - b) * Y a b 1) _ (T 1)
  have s2 := sq ((u - a) * X a b 2 + (v - b) * Y a b 2) _ (T 2)
  have R : (1 + (κ / 2)⁻¹) * (3 * (K * K)) * r ^ 2 ≤ κ / 2 * m := by
    have := OrderedRing.mul_le_mul_of_nonneg_left (show r ^ 2 ≤ r1 by
      have := mul_nn r0' (show 0 ≤ 1 - r by grind); clear T Q low hL C0 s0 s1 s2 sq h1 h2 i i0 a1 a2 a3 a4 hs ht; grind) C0; exact Std.le_trans this h1
  have R := OrderedRing.mul_le_mul_of_nonneg_right R (OrderedRing.sq_nonneg (a := r))
  have Q' := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left a3 (lle m0)) Q) (lle κ2)
  rw [show ∀ p e : α, p + (e - p) = e by intros; grind] at s0 s1 s2
  clear T low hL C0 Q sq i i0 h1 h2 l1 l2 l3 l4 hs ht a1 a2 a3 a4 f rr
  unfold dist2 dot at *; dsimp only; generalize (κ / 2)⁻¹ = I at *
  generalize F u v 0 - F a b 0 = f0 at *; generalize F u v 1 - F a b 1 = f1 at *; generalize F u v 2 - F a b 2 = f2 at *
  generalize X a b 0 = x0 at *; generalize X a b 1 = x1 at *; generalize X a b 2 = x2 at *
  generalize Y a b 0 = y0 at *; generalize Y a b 1 = y1 at *; generalize Y a b 2 = y2 at *; generalize u - a = s at *; generalize v - b = t at *
  grind
variable {c : Vec α}
omit H S in
/-- a squared distance is not negative -/
theorem dist2_nn (F : α → α → Vec α) (u v : α) : 0 ≤ dist2 F c u v := by
  have := sqs (F u v 0 - c 0); have := sqs (F u v 1 - c 1); have := sqs (F u v 2 - c 2); unfold dist2 dot; dsimp only; grind
/-- ε k² dA may be integrated -/
theorem Piece.conc_sq {ε : α} (he : 0 < ε) : Sq (conc F w c ε) := by
  have h := S.sF; have h0 := h 0; have h1 := h 1; have h2 := h 2; have hw := S.sw
  unfold Sq conc dist2 dot at *
  exact ((Near.cst ε).mul ((Near.inv H (by near) fun u v _ _ => by have := dist2_nn F (c := c) u v; unfold dist2 dot at this; grind).pow 2)).mul hw
/-- p and (u, v) differ by at most r in each coordinate -/
def Close (r : α) (p : α × α) (u v : α) : Prop := Bd (u - p.1) r ∧ Bd (v - p.2) r
/-- Around one point p with F(p) = c, ε k² dA is, up to C ε, at least a function with integral π - η that is at most C ε away from p. -/
theorem Piece.peak {p : α × α} (p0 : -1 < p.1 ∧ p.1 < 1 ∧ -1 < p.2 ∧ p.2 < 1) (e : F p.1 p.2 = c) {η r : α} (hη : 0 < η) (hr : 0 < r) :
    ∃ ε0 C, 0 < ε0 ∧ 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ ε0 → ∃ P, Sq P ∧ pi - η ≤ integral2 P ∧ ∀ u v, Bd u 1 → Bd v 1 →
      P u v ≤ conc F w c ε u v + C * ε ∧ (¬ Close r p u v → P u v ≤ C * ε) := by
  obtain ⟨a, b⟩ := p; dsimp only at p0 e; subst e
  have ha : Bd a 1 := by grind [Bd]
  have hb : Bd b 1 := by grind [Bd]
  have f := S.form ha hb; have w0 := f.w0; have low := f.low
  have π0 : 0 < (pi : α) := by have := pi_low H; have := OrderedRing.zero_lt_one (R := α); grind
  obtain ⟨κ', k', l⟩ := small (show 0 ≤ 3 * (pi : α) by grind) (half_pos' hη)
  obtain ⟨κ, k0, k1, k2⟩ := min2 k' (show (0 : α) < 1 / 3 by have := OrderedRing.zero_lt_one (R := α); grind)
  obtain ⟨r0, q0, N⟩ := S.near H ha hb k0; obtain ⟨r1, q1, l1, l2⟩ := min2 q0 hr
  obtain ⟨ε0, e0, B⟩ := bump H f p0.1 p0.2.1 p0.2.2.1 p0.2.2.2 (half_pos' hη)
  have m0 : 0 < w a b ^ 2 * (dot (X a b) (X a b) + dot (Y a b) (Y a b))⁻¹ := OrderedRing.mul_pos (pow_ps w0 2) (inv_pos (by have := f.E0; have := f.G0; grind))
  have nn := f.nn
  generalize w a b ^ 2 * (dot (X a b) (X a b) + dot (Y a b) (Y a b))⁻¹ = m at *
  have M := OrderedRing.mul_pos m0 (pow_ps q1 2)
  have C0 : 0 ≤ w a b * ((m * r1 ^ 2)⁻¹ * (m * r1 ^ 2)⁻¹) := mul_nn (lle w0) (sqs _)
  refine ⟨ε0, _, e0, C0, fun ε he hl => ?_⟩
  obtain ⟨sP, iP⟩ := B ε he hl
  refine ⟨_, ((rules H).smul (1 - 3 * κ) _ sP).1, ?_, fun u v hu hv => ?_⟩
  · rw [((rules H).smul (1 - 3 * κ) _ sP).2]
    have := OrderedRing.mul_le_mul_of_nonneg_left iP (show 0 ≤ 1 - 3 * κ by grind); have := OrderedRing.mul_le_mul_of_nonneg_left k1 (show 0 ≤ 3 * (pi : α) by grind)
    have := OrderedRing.mul_pos k0 hη; clear B N low nn sP iP; grind
  have far : ¬ Close r1 (a, b) u v → (1 - 3 * κ) * (ε * w a b * (dot (X a b) (X a b) * (u - a) ^ 2 + 2 * dot (X a b) (Y a b) * (u - a) * (v - b) +
      dot (Y a b) (Y a b) * (v - b) ^ 2 + ε)⁻¹ ^ 2) ≤ w a b * ((m * r1 ^ 2)⁻¹ * (m * r1 ^ 2)⁻¹) * ε := fun n => by
    obtain ⟨q, a1, a2, a3, a4⟩ := max_abs (u - a) (v - b)
    have : r1 ≤ q := Classical.byContradiction fun h => n ⟨a1.mono (by grind), a2.mono (by grind)⟩
    have := mul_nn (show 0 ≤ q - r1 by grind) (show 0 ≤ q + r1 by grind)
    have := OrderedRing.mul_le_mul_of_nonneg_left (show r1 ^ 2 ≤ (u - a) ^ 2 + (v - b) ^ 2 by clear low nn N B; grind) (lle m0)
    have L := Std.le_trans this (low (u - a) (v - b))
    clear low nn N B sP iP
    generalize dot (X a b) (X a b) * (u - a) ^ 2 + 2 * dot (X a b) (Y a b) * (u - a) * (v - b) + dot (Y a b) (Y a b) * (v - b) ^ 2 = Q at *
    have i := inv_le M (show m * r1 ^ 2 ≤ Q + ε by grind)
    generalize (Q + ε)⁻¹ = J at *; generalize (m * r1 ^ 2)⁻¹ = I at *
    have e0 := mul_nn (lle he) (lle w0)
    have := mul_nn e0 (show 0 ≤ I * I - J * J by have := (i.mul i).2; grind); have := mul_nn e0 (mul_nn (lle k0) (sqs J))
    clear i M m0 L; grind
  have Cε := mul_nn C0 (lle he)
  refine ⟨?_, fun n => far fun h => n ⟨h.1.mono l2, h.2.mono l2⟩⟩
  have pos := dist2_nn F (c := F a b) u v
  by_cases h : Close r1 (a, b) u v
  · obtain ⟨A, D⟩ := N u v hu hv (h.1.mono l1) (h.2.mono l1)
    refine Std.le_trans ?_ (show conc F w (F a b) ε u v ≤ _ by grind)
    have nn := nn (u - a) (v - b)
    unfold conc; clear low N B sP iP far Cε C0 M
    generalize dist2 F (F a b) u v = d at *; generalize w u v = z at *; generalize w a b = w0' at *
    generalize dot (X a b) (X a b) * (u - a) ^ 2 + 2 * dot (X a b) (Y a b) * (u - a) * (v - b) + dot (Y a b) (Y a b) * (v - b) ^ 2 = Q at *
    have i := inv1 (show 0 < d + ε by grind); have j := inv1 (show 0 < Q + ε by grind)
    have i0 := inv_pos (show 0 < d + ε by grind); have j0 := inv_pos (show 0 < Q + ε by grind)
    -- 1/(Q + ε) ≤ (1 + κ)/(d + ε)
    have le : (Q + ε)⁻¹ ≤ (1 + κ) * (d + ε)⁻¹ := by
      have := mul_nn (mul_nn (lle i0) (lle j0)) (show 0 ≤ (1 + κ) * (Q + ε) - (d + ε) by have := OrderedRing.mul_pos k0 he; grind)
      generalize (d + ε)⁻¹ = I at *; generalize (Q + ε)⁻¹ = J at *
      have : I * J * ((1 + κ) * (Q + ε) - (d + ε)) = (1 + κ) * I - J := by grind
      grind
    generalize (d + ε)⁻¹ = I at *; generalize (Q + ε)⁻¹ = J at *; clear i j
    have s1 : J ^ 2 ≤ (1 + κ) ^ 2 * I ^ 2 := by
      have := mul_nn (show 0 ≤ (1 + κ) * I - J by grind) (show 0 ≤ (1 + κ) * I + J by grind); grind
    have t1 := OrderedRing.mul_le_mul_of_nonneg_left s1 (mul_nn (show 0 ≤ 1 - 3 * κ by grind) (mul_nn (lle he) (lle w0)))
    have t2 := OrderedRing.mul_le_mul_of_nonneg_left A (mul_nn (lle he) (OrderedRing.sq_nonneg (a := I)))
    have t3 := mul_nn (mul_nn (mul_nn (lle he) (lle w0)) (OrderedRing.sq_nonneg (a := I)))
      (show 0 ≤ 5 * κ ^ 2 + 3 * κ ^ 3 by have := pow_ps k0 2; have := pow_ps k0 3; grind)
    grind
  · refine Std.le_trans (far h) ?_
    have := mul_nn (mul_nn (lle he) (OrderedRing.sq_nonneg (a := (dist2 F (F a b) u v + ε)⁻¹))) (lle (S.pos u v hu hv).1); unfold conc; clear far low nn N B; grind
omit H S in
/-- some r > 0 separates a point from the points of a list -/
theorem apart (p : α × α) (l : List (α × α)) (n : p ∉ l) : ∃ r, 0 < r ∧ ∀ q ∈ l, ∀ u v, Close r p u v → ¬ Close r q u v := by
  induction l with
  | nil => exact ⟨1, OrderedRing.zero_lt_one, by simp⟩
  | cons q l ih =>
    simp only [List.mem_cons, _root_.not_or] at n
    obtain ⟨r, r0, h⟩ := ih n.2
    obtain ⟨m, a1, a2, _, a4⟩ := max_abs (p.1 - q.1) (p.2 - q.2)
    have m0 : 0 < m := Classical.byContradiction fun k => n.1 (Prod.ext (by have := a1; grind [Bd]) (by have := a2; grind [Bd]))
    obtain ⟨d, d0, d1, d2⟩ := min2 r0 (show 0 < m / 3 by grind)
    refine ⟨d, d0, fun x hx u v a b => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · have := a4 (2 * d) (by have := a.1; have := b.1; grind [Bd]) (by have := a.2; have := b.2; grind [Bd]); grind
    · exact h x hx u v ⟨a.1.mono d1, a.2.mono d1⟩ ⟨b.1.mono d1, b.2.mono d1⟩
/-- p lies inside the square and F(p) = c -/
def Over (F : α → α → Vec α) (c : Vec α) (p : α × α) : Prop := (-1 < p.1 ∧ p.1 < 1 ∧ -1 < p.2 ∧ p.2 < 1) ∧ F p.1 p.2 = c
/-- the same as `peak` for a list of different points -/
theorem Piece.peaks (l : List (α × α)) (nd : l.Nodup) (hl : ∀ p ∈ l, Over F c p) : ∀ η r : α, 0 < η → 0 < r →
    ∃ ε0 C, 0 < ε0 ∧ 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ ε0 → ∃ P, Sq P ∧ (l.length : α) * pi - η ≤ integral2 P ∧ ∀ u v, Bd u 1 → Bd v 1 →
      P u v ≤ conc F w c ε u v + C * ε ∧ ((∀ p ∈ l, ¬ Close r p u v) → P u v ≤ C * ε) := by
  induction l with
  | nil =>
    intro η r hη _
    refine ⟨1, 0, OrderedRing.zero_lt_one, Std.le_refl _, fun ε he _ => ⟨_, ((rules H).smul 0 _ S.sw).1, ?_, fun u v hu hv => ⟨?_, fun _ => by grind⟩⟩⟩
    · rw [((rules H).smul 0 _ S.sw).2, List.length_nil, show ((0 : Nat) : α) = 0 from Semiring.natCast_zero]; grind
    · have := mul_nn (mul_nn (lle he) (OrderedRing.sq_nonneg (a := (dist2 F c u v + ε)⁻¹))) (lle (S.pos u v hu hv).1); unfold conc; grind
  | cons p l ih =>
    intro η r hη hr
    obtain ⟨n, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨d, d0, sep⟩ := apart p l n; obtain ⟨q, q0, l1, l2⟩ := min2 d0 hr
    obtain ⟨e1, C1, p1, c1, A⟩ := ih nd (fun p h => hl p (List.mem_cons_of_mem _ h)) (η / 2) q (half_pos' hη) q0
    obtain ⟨o, e⟩ := hl p List.mem_cons_self
    obtain ⟨e2, C2, p2, c2, B⟩ := S.peak H o e (half_pos' hη) q0
    obtain ⟨ε0, e0, m1, m2⟩ := min2 p1 p2
    refine ⟨ε0, C1 + C2, e0, by grind, fun ε he h => ?_⟩
    obtain ⟨P, sP, iP, hP⟩ := A ε he (by grind); obtain ⟨Q, sQ, iQ, hQ⟩ := B ε he (by grind)
    refine ⟨_, ((rules H).add _ _ sP sQ).1, ?_, fun u v hu hv => ?_⟩
    · rw [((rules H).add _ _ sP sQ).2, List.length_cons, Semiring.natCast_succ]; grind
    obtain ⟨a1, a2⟩ := hP u v hu hv; obtain ⟨b1, b2⟩ := hQ u v hu hv
    have mono : ∀ x, Close q x u v → Close d x u v ∧ Close r x u v := fun x h => ⟨⟨h.1.mono l1, h.2.mono l1⟩, h.1.mono l2, h.2.mono l2⟩
    constructor
    · by_cases k : Close q p u v
      · have := a2 fun x hx k' => sep x hx u v (mono p k).1 (mono x k').1; grind
      · have := b2 k; grind
    · intro k
      have := a2 fun x hx k' => k x (List.mem_cons_of_mem _ hx) (mono x k').2
      have := b2 fun k' => k p List.mem_cons_self (mono p k').2
      grind
omit H S in
/-- the area of the square -/
theorem mom0 : (mom 0 : α) * mom 0 = 4 := by unfold mom; grind
/-- C and D: every sheet of the piece that passes through c adds at least π to the limit of ∫ ε k² dA for ε → 0 -/
theorem Piece.sheets (l : List (α × α)) (nd : l.Nodup) (hl : ∀ p ∈ l, Over F c p) {η : α} (hη : 0 < η) :
    ∃ ε0, 0 < ε0 ∧ ∀ ε, 0 < ε → ε ≤ ε0 → Sq (conc F w c ε) ∧ (l.length : α) * pi - η ≤ integral2 (conc F w c ε) := by
  obtain ⟨e1, C, p1, c0, A⟩ := S.peaks H l nd hl (η / 2) 1 (half_pos' hη) OrderedRing.zero_lt_one
  obtain ⟨e2, p2, B⟩ := small (show 0 ≤ C * (mom 0 * mom 0) by rw [mom0]; grind) (half_pos' hη)
  obtain ⟨ε0, e0, m1, m2⟩ := min2 p1 p2
  refine ⟨ε0, e0, fun ε he h => ?_⟩
  obtain ⟨P, sP, iP, hP⟩ := A ε he (by grind)
  have s := S.conc_sq H (c := c) he; have R := rules H; have k := R.smul (C * ε) _ (R.mon 0 0).1; have t := R.add _ _ s k.1
  have := R.mono _ _ sP t.1 fun u v a b c d => by have := (hP u v ⟨a, b⟩ ⟨c, d⟩).1; grind
  rw [t.2, k.2, (R.mon 0 0).2] at this
  have := OrderedRing.mul_le_mul_of_nonneg_left (show ε ≤ e2 by grind) (show 0 ≤ C * (mom 0 * mom 0) by rw [mom0]; grind)
  exact ⟨s, by grind⟩
end Local
