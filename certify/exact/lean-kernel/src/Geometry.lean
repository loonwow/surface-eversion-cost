/- The surfaces and the sphere.
   1. The integrand is H² times the area element. 2. The four rectangles cover the sphere up to z → -z, and interior points only once.
   3. The surfaces depend only on the point of the sphere; z → -z is a half turn of space, and z → i/conj z a quarter turn and a change of the sign of time. -/
import Calculus
open Lean Lean.Grind Std Spec
namespace Geo
open Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
theorem _root_.Cert.Bd.sub {x y a b : α} (h : Bd x a) (k : Bd y b) : Bd (x - y) (a + b) := by grind [Bd]
/-- the points a/b and a'/b' of the Riemann sphere are equal or opposite -/
def SameUpToSign (a b a' b' : Co α) : Prop :=
  Co.mul a b' = Co.mul a' b ∨ Co.mul a b' = Co.mul ⟨-a'.re, -a'.im⟩ b
/-- (x,y) is in the open rectangle k -/
def InOpen (k : Fin 4) (x y : α) : Prop := cx k - hx k < x ∧ x < cx k + hx k ∧ -hy k < y ∧ y < hy k
/-- a point X + iY with |Y| ≤ X outside the squares of the rectangles 0 and 1 is q/(1 - it) with (m, t) in rectangle 2 -/
theorem strip {X Y : α} (h1 : Bd Y X) (h3 : 1 < 2 * X) (h4 : X * X + Y * Y < 2 * X) :
    ∃ m t, InRect 2 m t ∧ Y = X * t ∧ 2 * m + (1 - m) * (1 + t ^ 2) / 2 = X * (1 + t * t) := by
  have h : 0 < X := by grind
  have i := inv1 h; have p := inv_pos h
  have b := h1.mul (Bd.self (lle p)); have e : Y = X * (Y * X⁻¹) := by grind
  rw [i] at b; generalize Y * X⁻¹ = t at *; clear p i; subst e
  have T := (b.mul b).2
  have j := inv1 (show 0 < 3 - t * t by grind); have jp := inv_pos (show 0 < 3 - t * t by grind)
  have q : X * (1 + t * t) ≤ 2 := le_of_mul_le (c := X) (by grind) h
  have l := OrderedRing.mul_pos (show 0 < 2 * X - 1 by grind) (show 0 < 1 + t * t by have := sqs t; grind)
  refine ⟨(2 * (X * (1 + t * t)) - (1 + t * t)) * (3 - t * t)⁻¹, t, ⟨?_, ?_, ?_, ?_⟩, rfl, ?_⟩ <;> (try simp only [cx, hx, hy])
  · have := mul_nn (show 0 ≤ 2 * (X * (1 + t * t)) - (1 + t * t) by grind) (lle jp); grind
  · have := OrderedRing.mul_le_mul_of_nonneg_right (show 2 * (X * (1 + t * t)) - (1 + t * t) ≤ 3 - t * t by grind) (lle jp); grind
  all_goals grind [Bd]
/-- z = X + iY is the point (x,y) of a closed rectangle -/
def Cov (X Y : α) : Prop := ∃ k x y, InRect k x y ∧ Co.mul ⟨X, Y⟩ (zb k x y) = za k x y
/-- z is in rectangle 0, 1, 2 or 3 when z, 1/z, neither and |Y| ≤ X, or neither and |X| ≤ Y, is in the right half of the square |x|, |y| ≤ 1/2 -/
theorem cov (X Y : α) : let s := X * X + Y * Y
    (0 ≤ X → 2 * X ≤ 1 → Bd (2 * Y) 1 → Cov X Y) ∧ (0 < s → 0 ≤ X → 2 * X ≤ s → Bd (2 * Y) s → Cov X Y) ∧
    (Bd Y X → 1 < 2 * X → s < 2 * X → Cov X Y) ∧ (Bd X Y → 1 < 2 * Y → s < 2 * Y → Cov X Y) := by
  refine ⟨fun a b c => ⟨0, X, Y, ?_, ?_⟩, fun h a b c => ?_, fun a b c => ?_, fun a b c => ?_⟩
  · simp only [InRect, cx, hx, hy]; grind [Bd]
  · simp only [Co.mul, za, zb]; grind
  · have i := inv1 h; have p := lle (inv_pos h)
    have := mul_nn a p; have := OrderedRing.mul_le_mul_of_nonneg_right b p; have := c.mul (Bd.self p)
    refine ⟨1, X * (X * X + Y * Y)⁻¹, -Y * (X * X + Y * Y)⁻¹, ?_, ?_⟩
    · simp only [InRect, cx, hx, hy]; grind [Bd]
    · simp only [Co.mul, za, zb]; grind
  · obtain ⟨m, t, h, h1, h2⟩ := strip a b c
    exact ⟨2, m, t, h, by simp only [Co.mul, za, zb]; grind⟩
  · obtain ⟨m, t, h, h1, h2⟩ := strip a.neg b (by grind)
    exact ⟨3, m, t, h, by simp only [Co.mul, za, zb]; grind⟩
theorem rc_pos (c : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) : 0 < Co.reConj c c := by
  have := sqs c.re; have := sqs c.im; have : c.re * c.re ≠ 0 ∨ c.im * c.im ≠ 0 := by grind
  unfold Co.reConj; grind
/-- for b ≠ 0 there is z with a = z b -/
theorem div_ex (a b : Co α) (h : b.re ≠ 0 ∨ b.im ≠ 0) : ∃ z, a = Co.mul z b := by
  have i := inv1 (rc_pos b h); obtain ⟨a1, a2⟩ := a; generalize (Co.reConj b b)⁻¹ = n at i
  refine ⟨⟨(a1 * b.re + a2 * b.im) * n, (a2 * b.re - a1 * b.im) * n⟩, ?_⟩; simp only [Co.reConj, Co.mul, Co.mk.injEq] at *; grind
/-- Every point a/b of the sphere (b = 0 is ∞) is, up to sign, the point za/zb of one of the closed rectangles. -/
theorem chart_cover (a b : Co α) (h : a.re ≠ 0 ∨ a.im ≠ 0 ∨ b.re ≠ 0 ∨ b.im ≠ 0) :
    ∃ k x y, InRect k x y ∧ SameUpToSign a b (za k x y) (zb k x y) := by
  by_cases hb : b.re ≠ 0 ∨ b.im ≠ 0
  · obtain ⟨⟨X, Y⟩, rfl⟩ := div_ex a b hb
    have : Cov X Y ∨ Cov (-X) (-Y) := by
      have p := cov X Y; have q := cov (-X) (-Y); have := sqs X; have := sqs Y
      simp only [show -X * -X + -Y * -Y = X * X + Y * Y by grind] at p q
      generalize X * X + Y * Y = s at *
      grind [Bd]
    rcases this with ⟨k, x, y, h, H⟩ | ⟨k, x, y, h, H⟩ <;> refine ⟨k, x, y, h, ?_⟩ <;> rw [← H] <;> simp only [SameUpToSign, Co.mul, Co.mk.injEq] <;> grind
  · refine ⟨1, 0, 0, by simp only [InRect, cx, hx, hy]; grind, .inl ?_⟩
    simp only [Co.mul, za, zb]; grind
/-! ## interior points are met once -/
/-- where z = X + iY is for the interior points of rectangle k, s = |z|², and that z determines (x,y) -/
def Loc (k : Fin 4) (x y X Y s : α) : Prop := match k with
  | 0 => 0 < X ∧ 2 * X < 1 ∧ -1 < 2 * Y ∧ 2 * Y < 1 ∧ 2 * s < 1 ∧ x = X ∧ y = Y
  | 1 => 0 < X ∧ 2 * X < s ∧ -s < 2 * Y ∧ 2 * Y < s ∧ 2 < s ∧ x = X * s⁻¹ ∧ y = -Y * s⁻¹
  | 2 => 1 < 2 * X ∧ s < 2 * X ∧ -X < Y ∧ Y < X ∧ y = Y * X⁻¹ ∧ x = (2 * s * X⁻¹ - 1 - y * y) * (3 - y * y)⁻¹
  | 3 => Loc 2 x y Y (-X) s
theorem sq_lt {x c : α} (h1 : -c < x) (h2 : x < c) : x * x < c * c := by
  have := OrderedRing.mul_pos (show 0 < c - x by grind) (show 0 < c + x by grind); grind
/-- `Loc` for rectangle 2, which gives rectangle 3 by a quarter turn -/
theorem loc2 {x y X : α} (h : InOpen 2 x y) (e : 2 * x + (1 - x) * (1 + y ^ 2) / 2 = X * (1 + y * y)) : Loc 2 x y X (X * y) (X * X + X * y * (X * y)) := by
  simp only [InOpen, cx, hx, hy, Loc] at *
  have y1 := sq_lt h.2.2.1 h.2.2.2; have := sqs y
  have a := OrderedRing.mul_pos (show 0 < 1 - x by grind) (show 0 < 3 - y * y by grind)
  have b := OrderedRing.mul_pos (show 0 < x by grind) (show 0 < 3 - y * y by grind)
  have c : 1 < 2 * X := by have := mul_nn (a := 1 - 2 * X) (b := 1 + y * y); grind
  have d := OrderedRing.mul_pos (show 0 < X by grind) (show 0 < 2 - X * (1 + y * y) by grind)
  have p := OrderedRing.mul_pos (show 0 < X by grind) (show 0 < 1 - y by grind); have q := OrderedRing.mul_pos (show 0 < X by grind) (show 0 < 1 + y by grind)
  have i := inv1 (show 0 < 3 - y * y by grind); have j := inv1 (show 0 < X by grind)
  refine ⟨c, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
/-- an interior point has a finite z ≠ 0, and it lies where `Loc` says -/
theorem loc {k : Fin 4} {x y : α} (h : InOpen k x y) : ∃ X Y, za k x y = Co.mul ⟨X, Y⟩ (zb k x y) ∧ ((zb k x y).re ≠ 0 ∨ (zb k x y).im ≠ 0) ∧
    Loc k x y X Y (X * X + Y * Y) := by
  have n : (zb k x y).re ≠ 0 ∨ (zb k x y).im ≠ 0 := by
    match k with | 0 | 1 | 2 | 3 => simp only [InOpen, cx, hx, hy, zb] at *; grind
  obtain ⟨⟨X, Y⟩, e⟩ := div_ex (za k x y) _ n
  refine ⟨X, Y, e, n, ?_⟩
  match k with
  | 2 => simp only [za, zb, Co.mul, Co.mk.injEq] at e; rw [show Y = X * y by grind]; exact loc2 h (by grind)
  | 3 => simp only [za, zb, Co.mul, Co.mk.injEq] at e; have := loc2 (X := Y) h (by grind); unfold Loc; rw [show X = -(Y * y) by grind]; grind
  | 0 | 1 =>
    simp only [InOpen, cx, hx, hy] at h; simp only [za, zb, Co.mul, Co.mk.injEq] at e
    have x1 := sq_lt (x := x) (c := 1/2) (by grind) (by grind); have y1 := sq_lt (x := y) (c := 1/2) (by grind) (by grind)
    simp only [Loc]
    first
    | grind
    | have n : 0 < x * x + y * y := by have := OrderedRing.mul_pos (a := x) (b := x); have := sqs y; grind
      have i := inv1 n; have hs := inv_pos n
      rw [show (x * x + y * y)⁻¹ = X * X + Y * Y by grind] at i hs
      have M := fun a (h : 0 < a) => OrderedRing.mul_pos h hs
      have := inv1 hs; have := M x (by grind); have := M (1 - 2 * x) (by grind); have := M (1 - 2 * y) (by grind); have := M (1 + 2 * y) (by grind)
      have := M (1 - 2 * (x * x + y * y)) (by grind)
      have : x * (X * X + Y * Y) = X ∧ y * (X * X + Y * Y) = -Y := by grind
      clear M e h x1 y1; generalize X * X + Y * Y = s at *; grind
/-- Two interior parameter points with the same or opposite z are the same parameter point. -/
theorem chart_unique {k k' : Fin 4} {x y x' y' : α} (h : InOpen k x y) (h' : InOpen k' x' y')
    (H : SameUpToSign (za k x y) (zb k x y) (za k' x' y') (zb k' x' y')) : k = k' ∧ x = x' ∧ y = y' := by
  obtain ⟨X, Y, e, n, l⟩ := loc h; obtain ⟨X', Y', e', n', l'⟩ := loc h'
  have E : X' = X ∧ Y' = Y ∨ X' = -X ∧ Y' = -Y := by
    obtain ⟨w, f⟩ := div_ex ⟨1, 0⟩ _ n; obtain ⟨w', f'⟩ := div_ex ⟨1, 0⟩ _ n'
    rw [e, e'] at H; clear e e' n n' l l' h h'; generalize zb k x y = b at *; generalize zb k' x' y' = b' at *
    simp only [SameUpToSign, Co.mul, Co.mk.injEq] at *; rcases H with H | H
    · left; constructor <;> grind
    · right; constructor <;> grind
  have s : X' * X' + Y' * Y' = X * X + Y * Y := by grind
  rw [s] at l'; clear s H e e' n n' h h'
  generalize X * X + Y * Y = s at *
  revert l l'
  match k with | 0 | 1 | 2 | 3 => match k' with | 0 | 1 | 2 | 3 => simp only [Loc]; grind
/-! ## z and -z give points that differ by the half turn diag(-1,-1,1): the reason for the factor 2 in `Spec.total` -/
def neg (a : Co α) : Co α := ⟨-a.re, -a.im⟩
/-- the diagonal of the half turn about the third axis -/
def turn : Fin 3 → α
  | 0 => -1 | 1 => -1 | 2 => 1
def conj (a : Co α) : Co α := ⟨a.re, -a.im⟩
def imul (a : Co α) : Co α := ⟨-a.im, a.re⟩
/-- the quarter turn R(x1,x2,x3) = (-x2, x1, x3) -/
def quart (p : Vec α) : Vec α
  | 0 => - p 1
  | 1 => p 0
  | 2 => p 2
/-- writes the formulas of Spec out in real and imaginary parts -/
macro "coords" : tactic => `(tactic| (simp only [A, C, D, Dst, N, sph, neg, conj, imul, turn, quart, mre, mim, are, aim, sre, sim, Co.real, Co.i, Co.reConj]; try grind))
theorem frac {q x y X Y : α} (hx : X = q * x) (hy : Y = y) : X / Y = q * (x / y) := by subst hx hy; simp only [Field.div_eq_mul_inv]; grind
theorem neg_frac {x y X Y : α} (hx : X = -x) (hy : Y = y) : X / Y = -(x / y) := by subst hx hy; simp only [Field.div_eq_mul_inv]; grind
theorem same_frac {x y X Y : α} (hx : X = x) (hy : Y = y) : X / Y = x / y := hx ▸ hy ▸ rfl
theorem Psi_neg (r3 : α) (a b : Co α) (c : Fin 3) : Psi r3 (neg a) b c = turn c * Psi r3 a b c := by
  match c with | 0 | 1 | 2 => exact frac (by coords) (by coords)
theorem sph_neg (a b : Co α) (c : Fin 3) : sph (neg a) b c = turn c * sph a b c := by
  match c with | 0 | 1 | 2 => exact frac (by coords) (by coords)
/-- the half turn: the surface at -z is diag(-1,-1,1) times the surface at z. So the four rectangles, which contain one of each pair z, -z, give half of the energy. -/
theorem _root_.path_half (r3 u v : α) (a b : Co α) (c : Fin 3) : Path r3 u v (neg a) b c = turn c * Path r3 u v a b c := by
  have h := sph_neg a b
  unfold Path; rw [Psi_neg]
  match c with
  | 0 | 1 | 2 => simp only [U1, U2, U3, h, turn]; grind
/-- σ(z) = i/z̄ : (a,b) ↦ (i b̄, ā); on the sphere (X,Y,Z) ↦ (-Y, X, -Z) -/
theorem sph_sig (a b : Co α) : sph (imul (conj b)) (conj a) 0 = - sph a b 1 ∧ sph (imul (conj b)) (conj a) 1 = sph a b 0 ∧
    sph (imul (conj b)) (conj a) 2 = - sph a b 2 := by
  refine ⟨neg_frac ?_ ?_, same_frac ?_ ?_, neg_frac ?_ ?_⟩ <;> coords
theorem Psi_sig (r3 : α) (a b : Co α) (c : Fin 3) : Psi r3 (imul (conj b)) (conj a) c = quart (Psi r3 a b) c := by
  match c with
  | 0 => exact neg_frac (by coords) (by coords)
  | 1 | 2 => exact same_frac (by coords) (by coords)
def four (c : Co α) : Co α := c*c*c*c
/-- the formulas are homogeneous of degree 4 in (a,b) -/
theorem scale (r3 : α) (c a b : Co α) : D r3 (c*a) (c*b) = four c * D r3 a b ∧ Dst r3 (c*a) (c*b) = four c * Dst r3 a b ∧
    ∀ j, N (c*a) (c*b) j = four c * N a b j := by
  refine ⟨?_, ?_, fun j => match j with | 0 | 1 | 2 => ?_⟩ <;> apply ce <;>
    simp only [D, Dst, N, four, mre, mim, are, aim, sre, sim, Co.real, Co.i] <;> grind
theorem rc_scale (p u v : Co α) : Co.reConj (p*u) (p*v) = Co.reConj p p * Co.reConj u v := by
  simp only [Co.reConj, mre, mim]; grind
theorem cancel {l x y X Y : α} (h : 0 < l) (hx : X = l * x) (hy : Y = l * y) : X / Y = x / y := by
  subst hx hy; by_cases hy : y = 0
  · rw [hy]; simp only [Field.div_eq_mul_inv, Semiring.mul_zero, Field.inv_zero]
  · grind
theorem Psi_scale (r3 : α) (c a b : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) (j : Fin 3) : Psi r3 (c*a) (c*b) j = Psi r3 a b j := by
  obtain ⟨d, e, n⟩ := scale r3 c a b
  refine cancel (pow_ps (rc_pos c h) 4) ?_ ?_
  · match j with | 0 | 1 | 2 => simp only [A, n, d, rc_scale]; simp only [four, rc_scale]; grind
  · simp only [C, n, d, e, rc_scale]; simp only [four, rc_scale]; grind
theorem sph_scale (c a b : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) : sph (c*a) (c*b) = sph a b := by
  funext j; match j with | 0 | 1 | 2 => refine cancel (rc_pos c h) ?_ ?_ <;> simp only [rc_scale, mre, mim] <;> (try unfold Co.reConj) <;> grind
/-- multiplying a and b by the same complex number c ≠ 0 changes nothing, so the surface depends only on z = a/b -/
theorem _root_.path_depends_on_z (r3 u v : α) (c a b : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) : Path r3 u v (c*a) (c*b) = Path r3 u v a b := by
  funext j; unfold Path; rw [Geo.Psi_scale r3 c a b h, Geo.sph_scale c a b h]
/-- (1,0) is the halfway surface, (0,1) the round sphere (Y, X, -Z), and (0,-1) the same sphere with every point sent to its opposite -/
theorem _root_.path_ends (r3 : α) (a b : Co α) (c : Fin 3) :
    Path r3 1 0 a b c = Psi r3 a b c ∧ Path r3 0 1 a b c = U3 (sph a b) c ∧ Path r3 0 (-1) a b c = - U3 (sph a b) c := by
  unfold Path; refine ⟨?_, ?_, ?_⟩ <;> grind
/-- negative times: the surface at (u,-v) at the point i/conj(z) is the surface at (u,v) at z, turned by 90 degrees about the axis:
    quart (x,y,z) = (-y,x,z); conj and imul are conjugation and multiplication by i -/
theorem _root_.path_mirror (r3 u v : α) (a b : Co α) (c : Fin 3) :
    Path r3 u (-v) (Geo.imul (Geo.conj b)) (Geo.conj a) c = Geo.quart (Path r3 u v a b) c := by
  obtain ⟨s0, s1, s2⟩ := Geo.sph_sig a b
  unfold Path; rw [Geo.Psi_sig]
  match c with
  | 0 | 1 | 2 => simp only [U1, U2, U3, s0, s1, s2, Geo.quart]; grind
theorem rt_sq {rt : α → α} (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1) {w : α} (hw : 0 < w) : rt (w ^ 2) * w ^ 5 = 1 := by
  have h2 := OrderedRing.mul_pos hw hw
  obtain ⟨a, b⟩ := hrt (w ^ 2) (by grind)
  have := OrderedRing.mul_pos a (pow_ps hw 5)
  generalize rt (w ^ 2) = q at *
  have : (q * w ^ 5 - 1) * (q * w ^ 5 + 1) = 0 := by grind
  have := Field.of_mul_eq_zero this; grind
/-- Let w > 0 be the area element (w² = EG - F²), ν = (P_x × P_y)/w the unit normal, and k1, k2 the principal curvatures: the two numbers for which
    det(II - k I) = (EG - F²)(k - k1)(k - k2) for all k, where I = (E, F, G) and II = (P_xx·ν, P_xy·ν, P_yy·ν) are the two fundamental forms.
    Then ((k1 + k2)/2)² w, that is H² dA, is the integrand `h`. -/
theorem _root_.integrand_is_H2dA {P : α → α → Vec α} {dom : α → α → Prop} (d : Partials P dom) (x y : α)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (w : α) (hw : 0 < w) (hg : w ^ 2 = g d x y) (ν : Vec α) (hν : ∀ c, ν c = normal d x y c / w)
    (k1 k2 : α)
    (hk : ∀ κ : α, (dot (d.xx x y) ν - κ * E1 d x y) * (dot (d.yy x y) ν - κ * G1 d x y)
        - (dot (d.xy x y) ν - κ * F1 d x y) ^ 2 = g d x y * (κ - k1) * (κ - k2)) :
    ((k1 + k2) / 2) ^ 2 * w = h d x y rt := by
  have dv : ∀ u : Vec α, dot u ν * w = dot u (normal d x y) := fun u => by
    simp only [Spec.dot, hν]; have : w ≠ 0 := by grind
    grind
  have e := dv (d.xx x y); have f := dv (d.xy x y); have g' := dv (d.yy x y)
  have a := hk 1; have b := hk (-1)
  -- the middle coefficient: (k1 + k2) (EG - F²) = e G - 2 f F + g E
  have c : 2 * (g d x y * (k1 + k2)) = 2 * (E1 d x y * dot (d.yy x y) ν - 2 * F1 d x y * dot (d.xy x y) ν + G1 d x y * dot (d.xx x y) ν) := by grind
  have m : (k1 + k2) * w ^ 3 = M d x y := by
    simp only [M]; rw [← e, ← f, ← g']; rw [← hg] at c; grind
  have one := rt_sq hrt hw
  simp only [h]; rw [← m, ← hg]; generalize rt (w ^ 2) = q at one ⊢; generalize k1 + k2 = T; grind
end Geo
