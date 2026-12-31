/- The surfaces and the sphere.
   1. The integrand is H² times the area element. 2. The six faces cover the sphere, and interior points only once.
   3. The surfaces depend only on the point of the sphere; z → -z is a half turn of space, and z → i/conj z a quarter turn and a change of the sign of time. -/
import Calculus
open Lean Lean.Grind Std Spec
namespace Geo
open Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
theorem _root_.Cert.Bd.sub {x y a b : α} (h : Bd x a) (k : Bd y b) : Bd (x - y) (a + b) := by grind [Bd]
/-- a point X + iY with |Y| ≤ X outside the squares of the faces 0 and 1 is q/(1 - iv) with (u, v) in face 2 -/
theorem strip {X Y : α} (h1 : Bd Y X) (h3 : 1 < 2 * X) (h4 : X * X + Y * Y < 2 * X) :
    ∃ u v, Bd u 1 ∧ Bd v 1 ∧ Y = X * v ∧ 1 + u + (1 - u) * (1 + v ^ 2) / 4 = X * (1 + v * v) := by
  have h : 0 < X := by grind
  have i := inv1 h; have p := inv_pos h
  have b := h1.mul (Bd.self (lle p)); have e : Y = X * (Y * X⁻¹) := by grind
  rw [i] at b; generalize Y * X⁻¹ = t at *; clear p i; subst e
  have T := (b.mul b).2
  have j := inv1 (show 0 < 3 - t * t by grind); have jp := lle (inv_pos (show 0 < 3 - t * t by grind))
  have q : X * (1 + t * t) ≤ 2 := le_of_mul_le (c := X) (by grind) h
  have l := OrderedRing.mul_pos (show 0 < 2 * X - 1 by grind) (show 0 < 1 + t * t by have := sqs t; grind)
  have := mul_nn (show 0 ≤ 2 * (X * (1 + t * t)) - (1 + t * t) by grind) jp
  have := OrderedRing.mul_le_mul_of_nonneg_right (show 2 * (X * (1 + t * t)) - (1 + t * t) ≤ 3 - t * t by grind) jp
  exact ⟨2 * ((2 * (X * (1 + t * t)) - (1 + t * t)) * (3 - t * t)⁻¹) - 1, t, ⟨by grind, by grind⟩, b, rfl, by grind⟩
/-- z = X + iY is the point (u, v) of a closed face -/
def Cov (X Y : α) : Prop := ∃ i u v, Bd u 1 ∧ Bd v 1 ∧ Co.mul ⟨X, Y⟩ (face i u v).2 = (face i u v).1
/-- writes the complex products out -/
macro "cof" : tactic => `(tactic| (simp only [Co.mul, face, Co.mk.injEq]; grind))
/-- z is in face 0, 1, or one of the others when z, 1/z, or neither is in the square |x|, |y| ≤ 1/2 -/
theorem cov (X Y : α) : Cov X Y := by
  have S : ∀ {X Y : α}, Bd Y X → 1 < 2 * X → X * X + Y * Y < 2 * X → Cov X Y ∧ Cov (-Y) X ∧ Cov (-X) (-Y) ∧ Cov Y (-X) := fun a b c => by
    obtain ⟨u, v, hu, hv, h1, h2⟩ := strip a b c
    exact ⟨⟨2, u, v, hu, hv, by cof⟩, ⟨3, u, v, hu, hv, by cof⟩, ⟨4, u, v, hu, hv, by cof⟩, ⟨5, u, v, hu, hv, by cof⟩⟩
  have s1 := @S X Y; have s2 := @S Y (-X); have s3 := @S (-X) (-Y); have s4 := @S (-Y) X; clear S
  have := sqs X; have := sqs Y
  by_cases a : Bd (2 * X) 1 ∧ Bd (2 * Y) 1
  · exact ⟨0, 2 * X, 2 * Y, a.1, a.2, by cof⟩
  by_cases b : 0 < X * X + Y * Y ∧ Bd (2 * X) (X * X + Y * Y) ∧ Bd (2 * Y) (X * X + Y * Y)
  · obtain ⟨h, a, b⟩ := b
    have i := inv1 h; have p := Bd.self (lle (inv_pos h)); have a := a.mul p; have b := (b.mul p).neg; rw [i] at a b
    exact ⟨1, _, _, a, b, by cof⟩
  simp only [show - -X = X by grind, show - -Y = Y by grind, show -X * -X = X * X by grind, show -Y * -Y = Y * Y by grind] at *
  generalize X * X = x at *; generalize Y * Y = y at *; grind [Bd]
theorem rc_pos (c : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) : 0 < Co.reConj c c := by
  have := sqs c.re; have := sqs c.im; have : c.re * c.re ≠ 0 ∨ c.im * c.im ≠ 0 := by grind
  unfold Co.reConj; grind
/-- for b ≠ 0 there is z with a = z b -/
theorem div_ex (a b : Co α) (h : b.re ≠ 0 ∨ b.im ≠ 0) : ∃ z, a = Co.mul z b := by
  have i := inv1 (rc_pos b h); obtain ⟨a1, a2⟩ := a; generalize (Co.reConj b b)⁻¹ = n at i
  refine ⟨⟨(a1 * b.re + a2 * b.im) * n, (a2 * b.re - a1 * b.im) * n⟩, ?_⟩; simp only [Co.reConj, Co.mul, Co.mk.injEq] at *; grind
/-- Every point a/b of the sphere (b = 0 is ∞) is a point of one of the closed faces. -/
theorem face_cover (a b : Co α) (h : a.re ≠ 0 ∨ a.im ≠ 0 ∨ b.re ≠ 0 ∨ b.im ≠ 0) :
    ∃ i u v, Bd u 1 ∧ Bd v 1 ∧ Co.mul a (face i u v).2 = Co.mul (face i u v).1 b := by
  by_cases hb : b.re ≠ 0 ∨ b.im ≠ 0
  · obtain ⟨⟨X, Y⟩, rfl⟩ := div_ex a b hb
    obtain ⟨i, u, v, hu, hv, H⟩ := cov X Y; refine ⟨i, u, v, hu, hv, ?_⟩; rw [← H]; simp only [Co.mul, Co.mk.injEq]; grind
  · exact ⟨1, 0, 0, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩, by simp only [Co.mul, face, Co.mk.injEq]; grind⟩
/-! ## interior points are met once -/
/-- (u, v) is in the open square -/
def Inner (u v : α) : Prop := -1 < u ∧ u < 1 ∧ -1 < v ∧ v < 1
/-- where z = X + iY is for the interior points of face i, s = |z|², and that z determines (u, v) -/
def Loc2 (u v X Y s : α) : Prop := 1 < 2 * X ∧ s < 2 * X ∧ -X < Y ∧ Y < X ∧ v = Y * X⁻¹ ∧ u = 2 * ((2 * s * X⁻¹ - 1 - v * v) * (3 - v * v)⁻¹) - 1
def Loc (i : Fin 6) (u v X Y s : α) : Prop := match i with
  | 0 => -1 < 2 * X ∧ 2 * X < 1 ∧ -1 < 2 * Y ∧ 2 * Y < 1 ∧ 2 * s < 1 ∧ u = 2 * X ∧ v = 2 * Y
  | 1 => -s < 2 * X ∧ 2 * X < s ∧ -s < 2 * Y ∧ 2 * Y < s ∧ 2 < s ∧ u = 2 * X * s⁻¹ ∧ v = -2 * Y * s⁻¹
  | 2 => Loc2 u v X Y s | 3 => Loc2 u v Y (-X) s | 4 => Loc2 u v (-X) (-Y) s | 5 => Loc2 u v (-Y) X s
theorem sq_lt {x c : α} (h1 : -c < x) (h2 : x < c) : x * x < c * c := by
  have := OrderedRing.mul_pos (show 0 < c - x by grind) (show 0 < c + x by grind); grind
theorem loc2 {u v X Y : α} (h : Inner u v) (e : 1 + u + (1 - u) * (1 + v ^ 2) / 4 = X * (1 + v * v)) (hY : Y = X * v) : Loc2 u v X Y (X * X + Y * Y) := by
  obtain ⟨u1, u2, v1, v2⟩ := h; subst hY; unfold Loc2
  have y1 := sq_lt v1 v2; have := sqs v
  have a := OrderedRing.mul_pos (show 0 < 1 - u by grind) (show 0 < 3 - v * v by grind)
  have b := OrderedRing.mul_pos (show 0 < 1 + u by grind) (show 0 < 3 - v * v by grind)
  have c : 1 < 2 * X := by have := mul_nn (a := 1 - 2 * X) (b := 1 + v * v); grind
  have d := OrderedRing.mul_pos (show 0 < X by grind) (show 0 < 2 - X * (1 + v * v) by grind)
  have p := OrderedRing.mul_pos (show 0 < X by grind) (show 0 < 1 - v by grind); have q := OrderedRing.mul_pos (show 0 < X by grind) (show 0 < 1 + v by grind)
  have i := inv1 (show 0 < 3 - v * v by grind); have j := inv1 (show 0 < X by grind)
  refine ⟨c, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
/-- an interior point is z = 0 on face 0, z = ∞ on face 1, or has a finite z ≠ 0 where `Loc` says -/
theorem loc {i : Fin 6} {u v : α} (h : Inner u v) (n : ((face i u v).2.re ≠ 0 ∨ (face i u v).2.im ≠ 0)) : ∃ X Y, (face i u v).1 = Co.mul ⟨X, Y⟩ (face i u v).2 ∧
    Loc i u v X Y (X * X + Y * Y) := by
  obtain ⟨⟨X, Y⟩, e⟩ := div_ex (face i u v).1 _ n
  refine ⟨X, Y, e, ?_⟩
  match i with
  | 2 => simp only [face, Co.mul, Co.mk.injEq] at e; exact loc2 h (by grind) (by grind)
  | 3 => simp only [face, Co.mul, Co.mk.injEq] at e; have := loc2 (X := Y) (Y := -X) h (by grind) (by grind); unfold Loc; rwa [show X * X + Y * Y = Y * Y + -X * -X by grind]
  | 4 => simp only [face, Co.mul, Co.mk.injEq] at e; have := loc2 (X := -X) (Y := -Y) h (by grind) (by grind); unfold Loc; rwa [show X * X + Y * Y = -X * -X + -Y * -Y by grind]
  | 5 => simp only [face, Co.mul, Co.mk.injEq] at e; have := loc2 (X := -Y) (Y := X) h (by grind) (by grind); unfold Loc; rwa [show X * X + Y * Y = -Y * -Y + X * X by grind]
  | 0 =>
    obtain ⟨u1, u2, v1, v2⟩ := h; simp only [face, Co.mul, Co.mk.injEq] at e
    have a := sq_lt u1 u2; have b := sq_lt v1 v2; obtain ⟨rfl, rfl⟩ : u = 2 * X ∧ v = 2 * Y := by constructor <;> grind
    simp only [Loc]; clear e n; and_intros <;> grind
  | 1 =>
    obtain ⟨u1, u2, v1, v2⟩ := h; simp only [face, Co.mul, Co.mk.injEq] at e
    have x1 := sq_lt u1 u2; have y1 := sq_lt v1 v2; have := sqs X; have := sqs Y
    obtain ⟨s, hs⟩ : ∃ s, s = X * X + Y * Y := ⟨_, rfl⟩
    have a : u * s = 2 * X := by grind
    have b : v * s = -2 * Y := by grind
    have c : (u * u + v * v) * s = 4 := by clear hs; rw [show (u * u + v * v) * s = u * (u * s) + v * (v * s) by grind, a, b]; grind
    have s1 : 0 ≤ s := by rw [hs]; grind
    have s2 : s ≠ 0 := fun z => by rw [z, Semiring.mul_zero] at c; clear hs e a b; grind
    have s0 : 0 < s := by clear hs e a b c; grind
    simp only [Loc]; rw [← hs]; have i := inv1 s0; clear hs e n
    have M := fun a (h : 0 < a) => OrderedRing.mul_pos h s0
    have := M (1 - u) (by grind); have := M (1 + u) (by grind); have := M (1 - v) (by grind); have := M (1 + v) (by grind)
    have := M (2 - (u * u + v * v)) (by grind)
    clear M; and_intros <;> grind
/-- Two interior points of faces with the same z are the same point of the same face. -/
theorem face_unique {i i' : Fin 6} {u v u' v' : α} (h : Inner u v) (h' : Inner u' v')
    (H : Co.mul (face i u v).1 (face i' u' v').2 = Co.mul (face i' u' v').1 (face i u v).2) : i = i' ∧ u = u' ∧ v = v' := by
  have Z : ∀ {i i' : Fin 6} {u v u' v' : α}, Inner u v → Inner u' v' → Co.mul (face i u v).1 (face i' u' v').2 = Co.mul (face i' u' v').1 (face i u v).2 →
      ((face i u v).2.re ≠ 0 ∨ (face i u v).2.im ≠ 0) → i = i' ∧ u = u' ∧ v = v' := fun {i i' u v u' v'} h h' H n => by
    obtain ⟨X, Y, e, l⟩ := loc h n
    have n' : (face i' u' v').2.re ≠ 0 ∨ (face i' u' v').2.im ≠ 0 := Classical.byContradiction fun k => by
      have a : (face i' u' v').1.re ≠ 0 ∨ (face i' u' v').1.im ≠ 0 := by match i' with | 0 | 1 | 2 | 3 | 4 | 5 => simp only [face] at k ⊢; grind
      have := rc_pos _ a; have := rc_pos _ n; have := OrderedRing.mul_pos (rc_pos _ a) (rc_pos _ n); simp only [Co.mul, Co.mk.injEq, Co.reConj] at *; grind
    obtain ⟨X', Y', e', l'⟩ := loc h' n'
    have E : X' = X ∧ Y' = Y := by
      obtain ⟨w, f⟩ := div_ex ⟨1, 0⟩ _ n; obtain ⟨w', f'⟩ := div_ex ⟨1, 0⟩ _ n'
      rw [e, e'] at H; clear e e' n n' l l' h h'; generalize (face i u v).2 = b at *; generalize (face i' u' v').2 = b' at *
      simp only [Co.mul, Co.mk.injEq] at *; constructor <;> grind
    rw [E.1, E.2] at l'; clear E e e' n n' h h' H; revert l l'
    generalize X * X + Y * Y = s
    match i with | 0 | 1 | 2 | 3 | 4 | 5 => match i' with | 0 | 1 | 2 | 3 | 4 | 5 => simp only [Loc, Loc2]; grind
  by_cases n : (face i u v).2.re ≠ 0 ∨ (face i u v).2.im ≠ 0
  · exact Z h h' H n
  by_cases n' : (face i' u' v').2.re ≠ 0 ∨ (face i' u' v').2.im ≠ 0
  · have := Z h' h H.symm n'; exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
  match i with | 0 | 1 | 2 | 3 | 4 | 5 => match i' with | 0 | 1 | 2 | 3 | 4 | 5 => simp only [face] at n n'; grind
/-! ## z and -z give points that differ by the half turn diag(-1,-1,1): the faces 4 and 5 are the faces 2 and 3 after a half turn -/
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
theorem C_scale (r3 : α) (c a b : Co α) : C r3 (c*a) (c*b) = Co.reConj c c ^ 4 * C r3 a b := by
  obtain ⟨d, e, n⟩ := scale r3 c a b
  simp only [C, n, d, e, rc_scale]; simp only [four, rc_scale]; grind
theorem Psi_scale (r3 : α) (c a b : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) (j : Fin 3) : Psi r3 (c*a) (c*b) j = Psi r3 a b j := by
  obtain ⟨d, _, n⟩ := scale r3 c a b
  refine cancel (pow_ps (rc_pos c h) 4) ?_ ?_
  · match j with | 0 | 1 | 2 => simp only [A, n, d, rc_scale]; simp only [four, rc_scale]; grind
  · exact C_scale ..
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
theorem _root_.integrand_is_H2dA (d : Parts α)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (w : α) (hw : 0 < w) (hg : w ^ 2 = g d) (ν : Vec α) (hν : ∀ c, ν c = normal d c / w)
    (k1 k2 : α)
    (hk : ∀ κ : α, (dot d.xx ν - κ * E1 d) * (dot d.yy ν - κ * G1 d)
        - (dot d.xy ν - κ * F1 d) ^ 2 = g d * (κ - k1) * (κ - k2)) :
    ((k1 + k2) / 2) ^ 2 * w = h d rt := by
  have dv : ∀ u : Vec α, dot u ν * w = dot u (normal d) := fun u => by
    simp only [Spec.dot, hν]; have : w ≠ 0 := by grind
    grind
  have e := dv d.xx; have f := dv d.xy; have g' := dv d.yy
  have a := hk 1; have b := hk (-1)
  -- the middle coefficient: (k1 + k2) (EG - F²) = e G - 2 f F + g E
  have c : 2 * (g d * (k1 + k2)) = 2 * (E1 d * dot d.yy ν - 2 * F1 d * dot d.xy ν + G1 d * dot d.xx ν) := by grind
  have m : (k1 + k2) * w ^ 3 = M d := by
    simp only [M]; rw [← e, ← f, ← g']; rw [← hg] at c; grind
  have one := rt_sq hrt hw
  simp only [h]; rw [← m, ← hg]; generalize rt (w ^ 2) = q at one ⊢; generalize k1 + k2 = T; grind
end Geo
