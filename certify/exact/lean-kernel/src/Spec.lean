/- What is claimed, in ordinary notation over an arbitrary ordered field α (the reals are an instance).
   Nothing in this file mentions the checker. -/
open Lean Lean.Grind Std
namespace Spec
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-! ## Vectors and complex numbers -/
abbrev Vec (α : Type w) := Fin 3 → α
def dot (u v : Vec α) : α := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
def cross (u v : Vec α) : Vec α
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0
structure Co (α : Type w) where
  re : α
  im : α
namespace Co
def add (a b : Co α) : Co α := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : Co α) : Co α := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : Co α) : Co α := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
instance : Add (Co α) := ⟨add⟩
instance : Sub (Co α) := ⟨sub⟩
instance : Mul (Co α) := ⟨mul⟩
def real (r : α) : Co α := ⟨r, 0⟩
def i : Co α := ⟨0, 1⟩
/-- Re(a · conj b); in particular reConj a a = |a|² -/
def reConj (a b : Co α) : α := a.re * b.re + a.im * b.im
end Co
open Co
/-! ## The surfaces
A point of the sphere is z = a/b (z = ∞ is b = 0). With b = 1 the formulas are the usual ones in z; for general b they are
the same formulas with numerators and denominators multiplied by |b|⁸ (Psi) and |b|² (p). r3 stands for the square root of 3. -/
/-- D = z⁴ + 2√3 z² - 1 -/
def D (r3 : α) (a b : Co α) : Co α := a*a*a*a + real (2 * r3) * (a*a*b*b) - b*b*b*b
/-- D* = z⁴ - 2√3 z² - 1 -/
def Dst (r3 : α) (a b : Co α) : Co α := a*a*a*a - real (2 * r3) * (a*a*b*b) - b*b*b*b
/-- N = ( i(z³ - z), z³ + z, (i/2)(z⁴ + 1) ) -/
def N (a b : Co α) : Fin 3 → Co α
  | 0 => i * (a*a*a*b - a*b*b*b)
  | 1 => a*a*a*b + a*b*b*b
  | 2 => i * real (1/2) * (a*a*a*a + b*b*b*b)
/-- A = Re(N conj D) + h|D|² e₃ with h = 3/16 -/
def A (r3 : α) (a b : Co α) : Vec α
  | 0 => reConj (N a b 0) (D r3 a b)
  | 1 => reConj (N a b 1) (D r3 a b)
  | 2 => reConj (N a b 2) (D r3 a b) + 3/16 * reConj (D r3 a b) (D r3 a b)
/-- C = (1/2)|N|² - (1/8) Re(D* conj D) + 2h Re(N₃ conj D) + h²|D|² -/
def C (r3 : α) (a b : Co α) : α :=
  1/2 * (reConj (N a b 0) (N a b 0) + reConj (N a b 1) (N a b 1) + reConj (N a b 2) (N a b 2))
  - 1/8 * reConj (Dst r3 a b) (D r3 a b) + 3/8 * reConj (N a b 2) (D r3 a b) + 9/256 * reConj (D r3 a b) (D r3 a b)
/-- the halfway surface -/
def Psi (r3 : α) (a b : Co α) (j : Fin 3) : α := A r3 a b j / C r3 a b
/-- p = (2x, 2y, 1 - |z|²)/(1 + |z|²) -/
def sph (a b : Co α) : Vec α
  | 0 => 2 * reConj a b / (reConj a a + reConj b b)
  | 1 => 2 * (a.im * b.re - a.re * b.im) / (reConj a a + reConj b b)
  | 2 => (reConj b b - reConj a a) / (reConj a a + reConj b b)
/-- first order in time: with w = X + iY and ζ = Z this is ( (7 - 5|w|²) conj w + w³/4 , 4ζ - Im(w²)/2 ) -/
def U1 (p : Vec α) : Vec α
  | 0 => (7 - 5 * (p 0 ^ 2 + p 1 ^ 2)) * p 0 + (p 0 ^ 3 - 3 * p 0 * p 1 ^ 2) / 4
  | 1 => -(7 - 5 * (p 0 ^ 2 + p 1 ^ 2)) * p 1 + (3 * p 0 ^ 2 * p 1 - p 1 ^ 3) / 4
  | 2 => 4 * p 2 - p 0 * p 1
/-- second order: ( -3i conj w ζ , -5|w|² ) -/
def U2 (p : Vec α) : Vec α
  | 0 => -3 * p 1 * p 2
  | 1 => -3 * p 0 * p 2
  | 2 => -5 * (p 0 ^ 2 + p 1 ^ 2)
/-- third order: the round sphere ( i conj w , -ζ ) -/
def U3 (p : Vec α) : Vec α
  | 0 => p 1
  | 1 => p 0
  | 2 => -p 2
/-- THE WHOLE PATH. Up to the size factor u³ this is Psi + t U1 + t² U2 + t³ U3 at the time t = v/u, at the point z = a/b of the sphere.
    t = 0 is the halfway surface; t = ±∞ (u = 0) is the round sphere U3. -/
def Path (r3 : α) (u v : α) (a b : Co α) : Vec α := fun c =>
  u^3 * Psi r3 a b c + u^2 * v * U1 (sph a b) c + u * v^2 * U2 (sph a b) c + v^3 * U3 (sph a b) c
/-! ## Four parameter rectangles
 0: z = x+iy;  1: 1/z = x+iy;  on [0,1/2]×[-1/2,1/2]
 2: z = q/(1-iy); 3: z = iq/(1-iy);  q = 2x + (1-x)(1+y²)/2, on [0,1]×[-1,1]
 Together they contain exactly one point of each pair {z,-z}, except on edges (`chart_cover`, `chart_unique` in Geometry.lean). -/
def za (k : Fin 4) (x y : α) : Co α :=
  match k with
  | 0 => ⟨x, y⟩ | 1 => ⟨1, 0⟩
  | 2 => ⟨2*x + (1 - x) * (1 + y^2) / 2, 0⟩ | 3 => ⟨0, 2*x + (1 - x) * (1 + y^2) / 2⟩
def zb (k : Fin 4) (x y : α) : Co α :=
  match k with
  | 0 => ⟨1, 0⟩ | 1 => ⟨x, y⟩ | 2 => ⟨1, -y⟩ | 3 => ⟨1, -y⟩
/-- centre and half widths of rectangle k -/
def cx (k : Fin 4) : α := match k with | 0 => 1/4 | 1 => 1/4 | 2 => 1/2 | 3 => 1/2
def hx (k : Fin 4) : α := match k with | 0 => 1/4 | 1 => 1/4 | 2 => 1/2 | 3 => 1/2
def hy (k : Fin 4) : α := match k with | 0 => 1/2 | 1 => 1/2 | 2 => 1 | 3 => 1
def InRect (k : Fin 4) (x y : α) : Prop := cx k - hx k ≤ x ∧ x ≤ cx k + hx k ∧ -hy k ≤ y ∧ y ≤ hy k
/-- the two pieces of the second half of the path in rectangle k: j = 0: (u,v) = (1,s), and j = 1: (u,v) = (s,1), both for 0 ≤ s ≤ 1 -/
def O (r3 : α) (j : Nat) (k : Fin 4) (s x y : α) : Vec α :=
  if j = 1 then Path r3 s 1 (za k x y) (zb k x y) else Path r3 1 s (za k x y) (zb k x y)
/-! ## Derivatives and integrals, by their properties -/
/-- f has derivative f' at x: |f(x+t) - f(x) - t f'| ≤ ε|t| for |t| < δ -/
def HasD (f : α → α) (f' x : α) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ t r, -δ < t → t < δ → -r ≤ t → t ≤ r → 
    -(ε * r) ≤ f (x + t) - f x - t * f' ∧ f (x + t) - f x - t * f' ≤ ε * r
/-- ∫ u^n over [-1,1] -/
def mom (n : Nat) : α := (if n % 2 = 0 then 2 else 0) / ((n + 1 : Nat) : α)
/-- J is an integral over [-1,1]² on a class K of functions: linear, monotone, right on monomials, and additive under
    halving the square in either direction. (Riemann integral, K = functions continuous on the closed square [-1,1]².) -/
structure IsInt (K : (α → α → α) → Prop) (J : (α → α → α) → α) : Prop where
  add : ∀ f g, K f → K g → K (fun u v => f u v + g u v) ∧ J (fun u v => f u v + g u v) = J f + J g
  smul : ∀ c f, K f → K (fun u v => c * f u v) ∧ J (fun u v => c * f u v) = c * J f
  mono : ∀ f g, K f → K g → (∀ u v, -1 ≤ u → u ≤ 1 → -1 ≤ v → v ≤ 1 → f u v ≤ g u v) → J f ≤ J g
  mon : ∀ i j, K (fun u v => u ^ i * v ^ j) ∧ J (fun u v => u ^ i * v ^ j) = mom i * mom j
  halfu : ∀ f, K f → K (fun u v => f ((u - 1) / 2) v) ∧ K (fun u v => f ((u + 1) / 2) v) ∧
    J f = (J (fun u v => f ((u - 1) / 2) v) + J (fun u v => f ((u + 1) / 2) v)) / 2
  halfv : ∀ f, K f → K (fun u v => f u ((v - 1) / 2)) ∧ K (fun u v => f u ((v + 1) / 2)) ∧
    J f = (J (fun u v => f u ((v - 1) / 2)) + J (fun u v => f u ((v + 1) / 2))) / 2
/-- f on rectangle k, pulled back to [-1,1]² -/
def pull (k : Fin 4) (f : α → α → α) : α → α → α := fun u v => f (cx k + hx k * u) (hy k * v)
/-- 2 · Σ over the four rectangles of ∫ f_k dx dy  (2 because of the symmetry z → -z) -/
def total (J : (α → α → α) → α) (f : Fin 4 → α → α → α) : α :=
  2 * (hx 0 * hy 0 * J (pull 0 (f 0)) + hx 1 * hy 1 * J (pull 1 (f 1)) + hx 2 * hy 2 * J (pull 2 (f 2)) + hx 3 * hy 3 * J (pull 3 (f 3)))
/-! ## Geometry of the surfaces -/
/-- the first and second partial derivatives of a surface P given over the plane, at the points of `dom`; elsewhere x, y, xx, xy, yy are not constrained -/
structure Partials (P : α → α → Vec α) (dom : α → α → Prop) where
  x : α → α → Vec α
  y : α → α → Vec α
  xx : α → α → Vec α
  xy : α → α → Vec α
  yy : α → α → Vec α
  hx : ∀ u v c, dom u v → HasD (fun t => P t v c) (x u v c) u
  hy : ∀ u v c, dom u v → HasD (fun t => P u t c) (y u v c) v
  hxx : ∀ u v c, dom u v → HasD (fun t => x t v c) (xx u v c) u
  hxy : ∀ u v c, dom u v → HasD (fun t => x u t c) (xy u v c) v
  hyy : ∀ u v c, dom u v → HasD (fun t => y u t c) (yy u v c) v
section
variable {P : α → α → Vec α} {dom : α → α → Prop} (d : Partials P dom) (x y : α)
def normal : Vec α := cross (d.x x y) (d.y x y)
def E1 : α := dot (d.x x y) (d.x x y)
def F1 : α := dot (d.x x y) (d.y x y)
def G1 : α := dot (d.y x y) (d.y x y)
/-- squared area element EG - F² -/
def g : α := E1 d x y * G1 d x y - F1 d x y ^ 2
/-- E (P_yy·n) - 2F (P_xy·n) + G (P_xx·n), n = P_x × P_y; the average of the principal curvatures is H = M/(2 g^(3/2)) -/
def M : α := E1 d x y * dot (d.yy x y) (normal d x y) - 2 * F1 d x y * dot (d.xy x y) (normal d x y) + G1 d x y * dot (d.xx x y) (normal d x y)
/-- H² dA = M²/(4 g^(5/2)) dx dy; `rt t` stands for t^(-5/2) -/
def h (rt : α → α) : α := M d x y ^ 2 * rt (g d x y) / 4
end
/-- the partial derivatives of the piece j of the path, on all four rectangles at all times, where the denominator C is not 0 -/
abbrev PathPartials (r3 : α) (j : Nat) := (k : Fin 4) → (s : α) → Partials (O r3 j k s) fun x y => C r3 (za k x y) (zb k x y) ≠ 0
/-- the surface at s is an immersion (and Psi has a nonzero denominator) on all four rectangles -/
def Immersed {r3 : α} {j : Nat} (d : PathPartials r3 j) (s : α) : Prop := ∀ k x y, InRect k x y → C r3 (za k x y) (zb k x y) ≠ 0 ∧ 0 < g (d k s) x y
/-- W is the energy: the integral of the density h = H² dA -/
structure Energy {r3 : α} {j : Nat} (d : PathPartials r3 j) (rt : α → α) (J : (α → α → α) → α) (K : (α → α → α) → Prop) (W : α → α) : Prop where
  k0 : ∀ k s, 0 ≤ s → s ≤ 1 → K (pull k fun x y => h (d k s) x y rt)
  W_eq : ∀ s, 0 ≤ s → s ≤ 1 → W s = total J fun k x y => h (d k s) x y rt
/-- Differentiation under the integral sign, twice: if f1 and f2 are the first and second derivatives in s of the density f, then the integral W of f
    has a first derivative W1 and a second derivative W2, and W2 is the integral of f2. (True for the densities here,
    which are smooth up to and slightly beyond the edges; nothing is said outside the rectangles. The derivatives at s = 0 and s = 1 are two-sided.) -/
def UnderIntegral (J : (α → α → α) → α) (K : (α → α → α) → Prop) (W : α → α) (f : Fin 4 → α → α → α → α) : Prop :=
  ∀ f1 f2 : Fin 4 → α → α → α → α, (∀ k s x y, 0 ≤ s → s ≤ 1 → InRect k x y → HasD (fun t => f k t x y) (f1 k s x y) s ∧ HasD (fun t => f1 k t x y) (f2 k s x y) s) →
    ∃ W1 W2 : α → α, ∀ s, 0 ≤ s → s ≤ 1 → HasD W (W1 s) s ∧ HasD W1 (W2 s) s ∧ (∀ k, K (pull k (f2 k s))) ∧ W2 s = total J fun k => f2 k s
/-! ## The real numbers -/
/-- Every nonempty set with an upper bound has a least one. The ordered field with this property is ℝ. -/
def Complete (α : Type w) [LE α] : Prop :=
  ∀ S : α → Prop, (∃ x, S x) → (∃ b, ∀ x, S x → x ≤ b) → ∃ m, (∀ x, S x → x ≤ m) ∧ ∀ b, (∀ x, S x → x ≤ b) → m ≤ b
open Classical in
/-- the square root of a positive number (0 if there is none; `sqrt_ok` in Reals.lean excludes that) -/
noncomputable def sqrt (x : α) : α := if h : ∃ y, 0 < y ∧ y ^ 2 = x then h.choose else 0
/-- t^(-5/2) -/
noncomputable def pow52 (t : α) : α := (sqrt (t ^ 5))⁻¹
end Spec
