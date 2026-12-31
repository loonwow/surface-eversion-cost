/- The halfway surface costs 16π. Over the z-plane, z = x + iy, it is Ψ = A/C with polynomials A, C. Lean checks: C > 0, Ψ is an immersion,
   H² dA = Δ log C dx dy, and C is a polynomial with top part (3/16)² |z|⁸. The rest is the divergence theorem, the hypothesis `flux` below:
   the integral of Δ log C over the plane is 2π · 8 = 16π. -/
import Geometry
open Lean Lean.Grind Std Spec
open Cert hiding dot
universe w
namespace Half
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
/-- jets of the numerators A and of the denominator C at z = x + iy -/
abbrev An (r x y : α) (c : Fin 3) : J α := pc c (nd r 0 x y).1
abbrev Cn (r x y : α) : J α := (nd r 0 x y).2
/-- D = z⁴ + 2√3 z² - 1 and dD/dz; Q = |D|², its two derivatives and its Laplacian -/
def D0 (r x y : α) : Co α := ⟨(x^2-y^2)^2 - (2*x*y)^2 + 2*r*(x^2-y^2) - 1, 4*(x^2-y^2)*x*y + 4*r*x*y⟩
def D1 (r x y : α) : Co α := ⟨4*(x^3-3*x*y^2) + 4*r*x, 4*(3*x^2*y-y^3) + 4*r*y⟩
def Q (r x y : α) : α := (D0 r x y).re^2 + (D0 r x y).im^2
def Qx (r x y : α) : α := 2 * ((D0 r x y).re * (D1 r x y).re + (D0 r x y).im * (D1 r x y).im)
def Qy (r x y : α) : α := 2 * ((D0 r x y).im * (D1 r x y).re - (D0 r x y).re * (D1 r x y).im)
def QL (r x y : α) : α := 4 * ((D1 r x y).re^2 + (D1 r x y).im^2)
/-- p = √3 z² + 1, q = z(z² - √3); the normal of X is V/S and its support function is B/S -/
def p (r x y : α) : Co α := ⟨r*(x^2-y^2) + 1, 2*r*x*y⟩
def q (r x y : α) : Co α := ⟨x^3-3*x*y^2 - r*x, 3*x^2*y-y^3 - r*y⟩
def S (r x y : α) : α := (p r x y).re^2 + (p r x y).im^2 + ((q r x y).re^2 + (q r x y).im^2)
def V (r x y : α) : Vec α
  | 0 => 2 * ((q r x y).re * (p r x y).re + (q r x y).im * (p r x y).im)
  | 1 => 2 * ((q r x y).im * (p r x y).re - (q r x y).re * (p r x y).im)
  | 2 => (q r x y).re^2 + (q r x y).im^2 - ((p r x y).re^2 + (p r x y).im^2)
def B (r x y : α) : α := 3/16 * V r x y 2 + 2*r*x*y*(1 + x^2 + y^2)
/-- writes everything out as polynomials in r, x, y -/
macro "un" : tactic => `(tactic| (simp only [An, Cn, pc, nd, ch, bx, by', Q, QL, Qy, Qx, D0, D1, S, V, B, p, q, dot]; jets; grind (ringSteps := 10000000)))
theorem sq2 {a b : α} (k : a*a + b*b ≤ 0) : a = 0 ∧ b = 0 := by
  have := sqs a; have := sqs b; have : a*a = 0 := by grind
  have : b*b = 0 := by grind
  grind
/-- if W is orthogonal to u and v, |u|² = |v|² = l and u·v = 0, then u × v = ± l W/|W| -/
theorem gram {u v W : Vec α} {l : α} (l0 : l ≠ 0) (h1 : dot u u = l) (h2 : dot v v = l) (h3 : dot u v = 0) (h4 : dot W u = 0) (h5 : dot W v = 0) (w : Vec α) :
    dot W W * dot w (cross u v) ^ 2 = l ^ 2 * dot W w ^ 2 := by
  have k : ∀ w, dot W (cross u v) * dot w (cross u v) = dot W w * l ^ 2 := fun w => by
    have : dot W (cross u v) * dot w (cross u v) = dot W w * (dot u u * dot v v - dot u v ^ 2) - dot W u * (dot w u * dot v v - dot u v * dot w v) +
      dot W v * (dot w u * dot u v - dot u u * dot w v) := by simp only [Spec.dot, cross]; grind
    rw [this, h1, h2, h3, h4, h5]; grind
  have a := k W; have b := k w; clear k h1 h2 h3 h4 h5
  generalize dot W (cross u v) = p at *; generalize dot w (cross u v) = q at *; generalize dot W w = m at *; generalize dot W W = n at *
  have : l ^ 2 * (n * q ^ 2 - l ^ 2 * m ^ 2) = 0 := by grind
  grind
theorem dc (u v : Vec α) : dot u v = dot v u := by simp only [Spec.dot]; grind
theorem da (u v w : Vec α) : dot (fun k => u k + v k) w = dot u w + dot v w := by simp only [Spec.dot]; grind
theorem ds (u v w : Vec α) : dot (fun k => u k - v k) w = dot u w - dot v w := by simp only [Spec.dot]; grind
theorem dm (u w : Vec α) (s : α) : dot (fun k => u k * s) w = dot u w * s := by simp only [Spec.dot]; grind
theorem da' (u v w : Vec α) : dot w (fun k => u k + v k) = dot w u + dot w v := by simp only [Spec.dot]; grind
theorem ds' (u v w : Vec α) : dot w (fun k => u k - v k) = dot w u - dot w v := by simp only [Spec.dot]; grind
theorem dm' (u w : Vec α) (s : α) : dot w (fun k => u k * s) = dot w u * s := by simp only [Spec.dot]; grind
theorem quad {C i Q Cx Cy Qx Qy K : α} {A Ax Ay : Vec α} (hi : C * i = 1) (j0 : dot A A = Q * C) (j3 : 2 * dot Ax Ay = Cx * Qy + Cy * Qx + 2 * K)
    (j5 : 2 * dot A Ax = Qx * C + Q * Cx) (j6 : 2 * dot A Ay = Qy * C + Q * Cy) :
    dot (fun k => (Ax k - A k * i * Cx) * i) (fun k => (Ay k - A k * i * Cy) * i) = K * i^2 := by
  simp only [ds, ds', dm, dm', dc Ax A]; grind
theorem perp {C i Q B Cx Qx : α} {A Ax V : Vec α} (hi : C * i = 1) (j0 : dot A A = Q * C) (j5 : 2 * dot A Ax = Qx * C + Q * Cx) (i2 : dot V A = Q * B)
    (i3 : dot V Ax = B * Qx) : dot (fun k => V k - A k * (2 * B * i)) (fun k => (Ax k - A k * i * Cx) * i) = 0 := by
  simp only [ds, ds', dm, dm']; grind
/-- everything the density needs, at one point: P = A/C with its derivatives, i = 1/C, PL = ΔP, and the identities i1 to j7;
    W is S times the unit normal -/
theorem alg {C Cx Cy CL Q Qx Qy QL S B i : α} {A Ax Ay AL V Px Py PL : Vec α} (hi : C * i = 1) (l0 : S^2 * i^2 ≠ 0)
    (px : Px = fun k => (Ax k - A k * i * Cx) * i) (py : Py = fun k => (Ay k - A k * i * Cy) * i)
    (pL : PL = fun k => (AL k - (Px k * Cx + Py k * Cy) * 2 - A k * i * CL) * i)
    (i1 : dot V V = S ^ 2) (i2 : dot V A = Q * B) (i3 : dot V Ax = B * Qx) (i4 : dot V Ay = B * Qy) (i5 : dot V AL = B * QL)
    (j0 : dot A A = Q * C) (j1 : dot Ax Ax = Cx * Qx + S ^ 2) (j2 : dot Ay Ay = Cy * Qy + S ^ 2) (j3 : 2 * dot Ax Ay = Cx * Qy + Cy * Qx)
    (j5 : 2 * dot A Ax = Qx * C + Q * Cx) (j6 : 2 * dot A Ay = Qy * C + Q * Cy) (j7 : 2 * dot A AL = QL * C + Q * CL - 4 * S ^ 2) :
    dot Px Px = S^2 * i^2 ∧ dot Py Py = S^2 * i^2 ∧ dot Px Py = 0 ∧ S^2 * dot PL (cross Px Py) ^ 2 = 16 * B^2 * (S^2 * i^2)^4 := by
  have x : dot Px Px = S^2 * i^2 := px ▸ quad hi j0 (by rw [j1]; grind) j5 j5
  have y : dot Py Py = S^2 * i^2 := py ▸ quad hi j0 (by rw [j2]; grind) j6 j6
  have z : dot Px Py = 0 := by rw [px, py, quad (K := 0) hi j0 (by rw [j3]; grind) j5 j6]; grind
  let W : Vec α := fun k => V k - A k * (2 * B * i)
  have w : dot W W = S^2 := by simp only [W, ds, ds', dm, dm', dc A V, i1, i2, j0]; grind
  have wx : dot W Px = 0 := px ▸ perp hi j0 j5 i2 i3
  have wy : dot W Py = 0 := py ▸ perp hi j0 j6 i2 i4
  have wL : dot W PL = 4 * B * (S^2 * i^2) := by
    simp only [pL, da', ds', dm', wx, wy]; simp only [W, ds, dm, i2, j0, i5]; rw [show dot A AL = (QL * C + Q * CL - 4 * S^2) / 2 by grind]; grind
  exact ⟨x, y, z, by rw [← w, gram l0 x y z wx wy, wL]; grind⟩
/-- the Laplacian of a quotient -/
theorem lap (a c : J α) (i : α) : letI := arA (α := α); (a.div c i).xx + (a.div c i).yy =
    (a.xx + a.yy - ((a.div c i).x * c.x + (a.div c i).y * c.y) * 2 - a.v * i * (c.xx + c.yy)) * i := by
  jets; grind
/-- M²/(4 g^(5/2)) = 4B²/C² -/
theorem cost {C i L S B l t a b m X Y : α} (hi : C * i = 1) (hS : 0 < S) (hl : S ^ 2 * i ^ 2 = l) (N : S ^ 2 * (a + b) ^ 2 = 16 * B ^ 2 * l ^ 4)
    (R : t * l ^ 5 = 1) (j : C * L = X ^ 2 + Y ^ 2 + 4 * B ^ 2) : (l * b - 2 * 0 * m + l * a) ^ 2 * t / 4 = (C * L - X ^ 2 - Y ^ 2) / C ^ 2 := by
  have e : S ^ 2 * ((l * b - 2 * 0 * m + l * a) ^ 2 * t / 4) = S ^ 2 * (4 * B ^ 2 * i ^ 2) := by
    rw [show S ^ 2 * ((l * b - 2 * 0 * m + l * a) ^ 2 * t / 4) = S ^ 2 * (a + b) ^ 2 * (l ^ 2 * t) / 4 by clear hl N R; grind, N,
      show 16 * B ^ 2 * l ^ 4 * (l ^ 2 * t) / 4 = 4 * B ^ 2 * l * (t * l ^ 5) by clear hl N R; grind, R, ← hl]; grind
  have ii : (C ^ 2)⁻¹ = i ^ 2 := by clear N R hl j e; have := Field.mul_inv_cancel (show C ^ 2 ≠ 0 by grind); grind
  rw [j, Field.div_eq_mul_inv _ (C ^ 2), ii]
  generalize (l * b - 2 * 0 * m + l * a) ^ 2 * t / 4 = z at *; clear N R hl j
  have := Field.of_mul_eq_zero (show S * (S * (z - 4 * B ^ 2 * i ^ 2)) = 0 by grind); have := @Field.of_mul_eq_zero _ _ S; grind
theorem C_eq (r x y : α) : C r ⟨x, y⟩ ⟨1, 0⟩ = (Cn r x y).v := (nd_den r 0 x y).symm
section
variable (r x y : α) (h : r^2 = 3)
include h
/- V/S is the unit normal of X = A/Q, S/Q its conformal factor, B/S its distance function X·n. All of it as polynomial identities. -/
theorem i1 : dot (V r x y) (V r x y) = S r x y ^ 2 := by un
theorem i2 : dot (V r x y) (fun c => (An r x y c).v) = Q r x y * B r x y := by un
theorem i3 : dot (V r x y) (fun c => (An r x y c).x) = B r x y * Qx r x y := by un
theorem i4 : dot (V r x y) (fun c => (An r x y c).y) = B r x y * Qy r x y := by un
theorem i5 : dot (V r x y) (fun c => (An r x y c).xx + (An r x y c).yy) = B r x y * QL r x y := by un
theorem j0 : dot (fun c => (An r x y c).v) (fun c => (An r x y c).v) = Q r x y * (Cn r x y).v := by un
theorem j1 : dot (fun c => (An r x y c).x) (fun c => (An r x y c).x) = (Cn r x y).x * Qx r x y + S r x y ^ 2 := by un
theorem j2 : dot (fun c => (An r x y c).y) (fun c => (An r x y c).y) = (Cn r x y).y * Qy r x y + S r x y ^ 2 := by un
theorem j3 : 2 * dot (fun c => (An r x y c).x) (fun c => (An r x y c).y) = (Cn r x y).x * Qy r x y + (Cn r x y).y * Qx r x y := by un
theorem j4 : (Cn r x y).v * ((Cn r x y).xx + (Cn r x y).yy) = (Cn r x y).x ^ 2 + (Cn r x y).y ^ 2 + 4 * B r x y ^ 2 := by un
theorem j5 : 2 * dot (fun c => (An r x y c).v) (fun c => (An r x y c).x) = Qx r x y * (Cn r x y).v + Q r x y * (Cn r x y).x := by un
theorem j6 : 2 * dot (fun c => (An r x y c).v) (fun c => (An r x y c).y) = Qy r x y * (Cn r x y).v + Q r x y * (Cn r x y).y := by un
theorem j7 : 2 * dot (fun c => (An r x y c).v) (fun c => (An r x y c).xx + (An r x y c).yy) =
    QL r x y * (Cn r x y).v + Q r x y * ((Cn r x y).xx + (Cn r x y).yy) - 4 * S r x y ^ 2 := by un
end
theorem Spos (r x y : α) (h : r^2 = 3) : 0 < S r x y := by
  have := sqs (p r x y).re; have := sqs (p r x y).im; have := sqs (q r x y).re; have := sqs (q r x y).im
  by_cases c : 0 < S r x y
  · exact c
  unfold S at c
  obtain ⟨p1, p2⟩ := sq2 (a := (p r x y).re) (b := (p r x y).im) (by grind)
  obtain ⟨q1, q2⟩ := sq2 (a := (q r x y).re) (b := (q r x y).im) (by grind)
  simp only [p, q] at p1 p2 q1 q2; grind
theorem Cpos (r x y : α) (h : r^2 = 3) : 0 < (Cn r x y).v := by
  by_cases c : 0 < (Cn r x y).v
  · exact c
  exfalso
  have q0 : 0 ≤ Q r x y := by have := sqs (D0 r x y).re; have := sqs (D0 r x y).im; unfold Q; grind
  -- C ≤ 0 makes A = 0, hence (|z|⁶ - |z|²) |D|² = 0
  have j := j0 r x y h; have := mul_nn q0 (show 0 ≤ -(Cn r x y).v by grind)
  have := sqs (An r x y 0).v; have := sqs (An r x y 1).v; have := sqs (An r x y 2).v; simp only [Spec.dot] at j
  have a0 : (An r x y 0).v = 0 := (sq2 (b := 0) (by grind)).1
  have a1 : (An r x y 1).v = 0 := (sq2 (b := 0) (by grind)).1
  have m : ((x^2+y^2)^3 - (x^2+y^2)) * Q r x y = 0 := by revert a0 a1; un
  have e : ∃ u v, (Cn r x y).v = u*u + v*v - ((x^2+y^2)^4 - 4*(x^2+y^2)^3 - 6*(x^2+y^2)^2 - 4*(x^2+y^2) + 1)/4 :=
    ⟨3/16*(D0 r x y).re - 2*(x^2-y^2)*x*y, 3/16*(D0 r x y).im + ((x^2-y^2)^2-(2*x*y)^2+1)/2, by un⟩
  obtain ⟨u, v, e⟩ := e
  have hu := sqs u; have hv := sqs v; have hx := sqs x; have hy := sqs y
  rcases Field.of_mul_eq_zero m with m | m
  · clear a0 a1 j
    by_cases z : x^2+y^2 = 0
    · obtain ⟨rfl, rfl⟩ := sq2 (show x*x+y*y ≤ 0 by clear e m; grind)
      clear e m z; revert c; un
    · have : x^2+y^2 = 1 := by
        clear e
        have : 0 ≤ x^2+y^2 := by grind
        generalize x^2+y^2 = s at *; have : s*((s - 1)*(s+1)) = 0 := by grind
        have := (Field.of_mul_eq_zero this).resolve_left z; have := Field.of_mul_eq_zero this; grind
      rw [this] at e; grind
  · clear a0 a1 j e
    obtain ⟨d1, d2⟩ := sq2 (a := (D0 r x y).re) (b := (D0 r x y).im) (by unfold Q at m; grind)
    have e : (Cn r x y).v = ((x^2+y^2)^2 - 1)^2/4 + (x^2+y^2)*((x^2+y^2) - 1)^2 + (x^2+y^2)^2 := by revert d1 d2; un
    have s0 : 0 ≤ x^2+y^2 := by grind
    rw [e] at c; clear hx hy hu hv m d1 d2 e q0
    generalize x^2+y^2 = s at *
    have := sqs (s^2-1); have := mul_nn s0 (sqs (s-1)); have := sqs s
    have : s^2 = 0 := by grind
    obtain rfl : s = 0 := by grind
    grind
/-- The halfway surface over the z-plane is an immersion, and H² dA = Δ log C dx dy, where Δ log C = (C ΔC - |∇C|²)/C². -/
theorem density (r x y : α) (h : r ^ 2 = 3) (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1) :
    0 < g (parts r 0 0 0) x y ∧ Spec.h (parts r 0 0 0) x y rt =
      ((Cn r x y).v * ((Cn r x y).xx + (Cn r x y).yy) - (Cn r x y).x ^ 2 - (Cn r x y).y ^ 2) / (Cn r x y).v ^ 2 := by
  have c := Cpos r x y h; have s := Spos r x y h
  have hi : (Cn r x y).v * (Cn r x y).v⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have ip := inv_pos c
  have l0 : 0 < S r x y ^ 2 * (Cn r x y).v⁻¹ ^ 2 := by have := OrderedRing.mul_pos s ip; have := OrderedRing.mul_pos this this; grind
  have q0 : ∀ a b c d : α, cub3 1 0 a b c d = a := by intros; unfold cub3; grind
  obtain ⟨X, Y, Z, N⟩ := alg (V := V r x y) (Px := (parts r 0 0 0).x x y) (Py := (parts r 0 0 0).y x y)
    (PL := fun k => (parts r 0 0 0).xx x y k + (parts r 0 0 0).yy x y k) hi (by grind)
    (funext fun k => (q0 ..).trans (by match k with | 0 | 1 | 2 => rfl)) (funext fun k => (q0 ..).trans (by match k with | 0 | 1 | 2 => rfl))
    (funext fun k => by
      show cub3 1 0 _ _ _ _ + cub3 1 0 _ _ _ _ = (_ - (cub3 1 0 _ _ _ _ * _ + cub3 1 0 _ _ _ _ * _) * 2 - _) * _
      simp only [q0]
      match k with | 0 | 1 | 2 => exact lap _ _ _)
    (i1 r x y h) (i2 r x y h) (i3 r x y h) (i4 r x y h) (i5 r x y h)
    (j0 r x y h) (j1 r x y h) (j2 r x y h) (j3 r x y h) (j5 r x y h) (j6 r x y h) (j7 r x y h)
  have j := j4 r x y h
  have R := Geo.rt_sq hrt l0
  rw [da] at N
  simp only [Spec.h, M, g, E1, F1, G1, normal]
  generalize parts r 0 0 0 = d at *
  rw [X, Y, Z]
  generalize dot (d.xx x y) (cross (d.x x y) (d.y x y)) = a at *; generalize dot (d.yy x y) (cross (d.x x y) (d.y x y)) = b at *
  generalize hl : S r x y ^ 2 * (Cn r x y).v⁻¹ ^ 2 = l at *
  rw [show l * l - 0 ^ 2 = l ^ 2 by grind]
  refine ⟨by have := OrderedRing.mul_pos l0 l0; grind, ?_⟩
  exact cost hi s hl N R j
/-- a real function with its first and second partial derivatives -/
structure J2 (f fx fy fxx fyy : α → α → α) : Prop where
  x : ∀ x y, HasD (fun t => f t y) (fx x y) x
  y : ∀ x y, HasD (fun t => f x t) (fy x y) y
  xx : ∀ x y, HasD (fun t => fx t y) (fxx x y) x
  yy : ∀ x y, HasD (fun t => fy x t) (fyy x y) y
/-- polynomials in x, y of degree less than n -/
inductive Low (n : Nat) : (α → α → α) → Prop
  | zero : Low n fun _ _ => 0
  | term (c : α) (i j : Nat) (g : α → α → α) : i + j < n → Low n g → Low n fun x y => g x y + c * x ^ i * y ^ j
/-- Textbook fact about the integral `Pl` over the whole plane: if f > 0 is a polynomial whose part of highest degree is k (x² + y²)^m, k > 0, then the
    integral of Δ log f = (f Δf - |∇f|²)/f² is 4πm. (By the divergence theorem the integral over a disc of radius R is the flux of ∇ log f through
    its edge, about 2πR · 2m/R.) -/
def LogFlux (Pl : (α → α → α) → α) (pi : α) : Prop :=
  ∀ (m : Nat) (k : α) (f fx fy fxx fyy : α → α → α), 0 < k → Low (2 * m) (fun x y => f x y - k * (x ^ 2 + y ^ 2) ^ m) →
    (∀ x y, 0 < f x y) → J2 f fx fy fxx fyy →
    Pl (fun x y => (f x y * (fxx x y + fyy x y) - fx x y ^ 2 - fy x y ^ 2) / f x y ^ 2) = 4 * pi * (m : α)
theorem Low.list {n : Nat} : (l : List (α × Nat × Nat)) → l.all (fun t => t.2.1 + t.2.2 < n) → {f : α → α → α} →
    (∀ x y, f x y = l.foldr (fun t s => s + t.1 * x ^ t.2.1 * y ^ t.2.2) 0) → Low n f
  | [], _, _, e => (funext fun x => funext (e x)) ▸ .zero
  | t :: l, h, _, e => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h; exact (funext fun x => funext (e x)) ▸ .term _ _ _ _ h.1 (Low.list l h.2 fun _ _ => rfl)
/-- C is a polynomial of degree 8 with top part (3/16)² |z|⁸ -/
theorem C_top (r : α) (h : r ^ 2 = 3) : Low (2 * 4) (fun x y => (Cn r x y).v - (3/16) ^ 2 * (x ^ 2 + y ^ 2) ^ 4) := by
  refine Low.list [(1+9/64*r, 6, 0), (-3/4*r, 5, 1), (3+9/64*r, 4, 2), (-3/2*r, 3, 3), (3-9/64*r, 2, 4), (-3/4*r, 1, 5), (1-9/64*r, 0, 6), (301/128, 4, 0), (3/2, 3, 1),
    (81/64, 2, 2), (-3/2, 1, 3), (301/128, 0, 4), (1-9/64*r, 2, 0), (3/4*r, 1, 1), (1+9/64*r, 0, 2), (9/256, 0, 0)] rfl ?_
  intro x y; simp only [List.foldr]; un
/-- The halfway surface costs 16π. E is the energy; `plane`: rectangle 0 with all (x, y) allowed is the z-plane, the sphere without the point z = ∞.
    If the halfway surface is an immersion there, its energy is the integral of H² dA over that plane. -/
theorem halfway_16pi (r3 pi : α) (hr3 : r3 ^ 2 = 3) (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (Pl : (α → α → α) → α) (flux : LogFlux Pl pi) (W : α)
    (plane : (∀ x y, C r3 ⟨x, y⟩ ⟨1, 0⟩ ≠ 0 ∧ 0 < g (Cert.parts r3 0 0 0) x y) → W = Pl fun x y => Spec.h (Cert.parts r3 0 0 0) x y rt) : W = 16 * pi := by
  have D := fun x y => density r3 x y hr3 rt hrt
  have c := fun x y => Cpos r3 x y hr3
  have j := fun x y => (chD 0 x y).elim fun a b => (psiD r3 (ab := ch 0) a b).2
  have := flux 4 ((3/16) ^ 2) _ _ _ _ _ (by have := OrderedRing.zero_lt_one (R := α); grind) (C_top r3 hr3) c
    ⟨fun x y => (j x y).dx, fun x y => (j x y).dy, fun x y => (j x y).dxx, fun x y => (j x y).dyy⟩
  rw [plane fun x y => ⟨by rw [C_eq]; have := c x y; grind, (D x y).1⟩]; simp only [D]
  exact this.trans (by grind)
end Half
