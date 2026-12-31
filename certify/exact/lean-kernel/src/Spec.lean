/- What is claimed, in ordinary notation over an arbitrary ordered field α (the reals are an instance).
   Nothing in this file mentions the checker. The coefficient table is the exact one that defines the family. -/
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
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

/-! ## The surfaces P_s = Psi + s C1(p) + s² C2(p) + s³ C3(p)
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
/-- A = Re(N conj D) + (1/2)|D|² e₃ -/
def A (r3 : α) (a b : Co α) : Vec α
  | 0 => reConj (N a b 0) (D r3 a b)
  | 1 => reConj (N a b 1) (D r3 a b)
  | 2 => reConj (N a b 2) (D r3 a b) + 1/2 * reConj (D r3 a b) (D r3 a b)
/-- C = (1/2)|N|² - (1/8) Re(D* conj D) + Re(N₃ conj D) + (1/4)|D|² -/
def C (r3 : α) (a b : Co α) : α :=
  1/2 * (reConj (N a b 0) (N a b 0) + reConj (N a b 1) (N a b 1) + reConj (N a b 2) (N a b 2))
  - 1/8 * reConj (Dst r3 a b) (D r3 a b) + reConj (N a b 2) (D r3 a b) + 1/4 * reConj (D r3 a b) (D r3 a b)
def Psi (r3 : α) (a b : Co α) (j : Fin 3) : α := A r3 a b j / C r3 a b
/-- p = (2x, 2y, 1 - |z|²)/(1 + |z|²) -/
def sph (a b : Co α) : Vec α
  | 0 => 2 * reConj a b / (reConj a a + reConj b b)
  | 1 => 2 * (a.im * b.re - a.re * b.im) / (reConj a a + reConj b b)
  | 2 => (reConj b b - reConj a a) / (reConj a a + reConj b b)
/-- (k,i,j,l,c0,c1,c2) means that (c0,c1,c2)/65536 · X^i Y^j Z^l is a term of C_k -/
def coeffs : List (Nat × Nat × Nat × Nat × Int × Int × Int) := [
  (1, 0, 1, 0, 326986, -165492, 0),
  (1, 0, 2, 0, 0, 0, -102621),
  (1, 0, 3, 0, -179674, 21280, 0),
  (1, 1, 0, 0, 165492, 326986, 0),
  (1, 1, 1, 0, 0, 0, -196302),
  (1, 1, 2, 0, -289105, -258214, 0),
  (1, 2, 0, 0, 0, 0, 102621),
  (1, 2, 1, 0, -258214, 289105, 0),
  (1, 3, 0, 0, -21280, -179674, 0),
  (1, 0, 0, 1, 0, 0, -163951),
  (1, 0, 1, 1, -87566, 26055, 0),
  (1, 0, 2, 1, 0, 0, 356746),
  (1, 1, 0, 1, 26055, 87566, 0),
  (1, 2, 0, 1, 0, 0, 356746),
  (2, 0, 0, 0, 0, 0, 627305),
  (2, 0, 1, 0, 215210, 26714, 0),
  (2, 0, 2, 0, 0, 0, -1018306),
  (2, 0, 3, 0, 1212, -24461, 0),
  (2, 1, 0, 0, 26714, -215210, 0),
  (2, 1, 2, 0, -475, 380205, 0),
  (2, 2, 0, 0, 0, 0, -1018306),
  (2, 2, 1, 0, -380205, -475, 0),
  (2, 3, 0, 0, -24461, -1212, 0),
  (2, 0, 1, 1, -1024947, -208950, 0),
  (2, 0, 2, 1, 0, 0, 116527),
  (2, 1, 0, 1, 208950, -1024947, 0),
  (2, 1, 1, 1, 0, 0, -155853),
  (2, 2, 0, 1, 0, 0, -116527),
  (3, 0, 1, 0, 760802, -80765, 0),
  (3, 0, 2, 0, 0, 0, 18897),
  (3, 0, 3, 0, -327017, -132043, 0),
  (3, 1, 0, 0, 80765, 760802, 0),
  (3, 1, 1, 0, 0, 0, -189736),
  (3, 1, 2, 0, 353266, -203451, 0),
  (3, 2, 0, 0, 0, 0, -18897),
  (3, 2, 1, 0, -203451, -353266, 0),
  (3, 3, 0, 0, 132043, -327017, 0),
  (3, 0, 0, 1, 0, 0, -374506),
  (3, 0, 1, 1, 180925, -41700, 0),
  (3, 0, 2, 1, 0, 0, 127496),
  (3, 1, 0, 1, -41700, -180925, 0),
  (3, 2, 0, 1, 0, 0, 127496)]
def sel (c : Int × Int × Int) : Fin 3 → Int
  | 0 => c.1
  | 1 => c.2.1
  | 2 => c.2.2
/-- component c of C_k at the point p -/
def corr (k : Nat) (p : Vec α) (c : Fin 3) : α :=
  coeffs.foldr (fun t sum => if t.1 = k then
    ((sel t.2.2.2.2 c : Int) : α) / 65536 * (p 0 ^ t.2.1 * p 1 ^ t.2.2.1 * p 2 ^ t.2.2.2.1) + sum else sum) 0
/-- the point of the surface P_s belonging to z = a/b -/
def P (r3 : α) (a b : Co α) (s : α) (c : Fin 3) : α :=
  Psi r3 a b c + s * corr 1 (sph a b) c + s^2 * corr 2 (sph a b) c + s^3 * corr 3 (sph a b) c

/-! ## Four parameter rectangles
 0: z = x+iy;  1: 1/z = x+iy;  on [0,1/2]×[-1/2,1/2]
 2: z = q/(1-iy); 3: z = iq/(1-iy);  q = 2x + (1-x)(1+y²)/2, on [0,1]×[-1,1]
 Together they contain exactly one point of each pair {z,-z}, except on edges (`chart_cover`, `chart_unique` in Cover.lean). -/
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
/-- the surface in rectangle k -/
def S (r3 : α) (k : Fin 4) (s x y : α) (c : Fin 3) : α := P r3 (za k x y) (zb k x y) s c

/-! ## The straight line from P_1 to a round sphere -/
/-- Q(p) = (44950/65536) (8X + 15Y, 15X - 8Y, -17Z): 44950·17/65536 times a rotation (a half turn), since 8² + 15² = 17² -/
def Q (p : Vec α) : Vec α
  | 0 => 44950 / 65536 * (8 * p 0 + 15 * p 1)
  | 1 => 44950 / 65536 * (15 * p 0 - 8 * p 1)
  | 2 => 44950 / 65536 * (-17 * p 2)
/-- (1 - t) P_1 + t Q, 0 ≤ t ≤ 1, in rectangle k -/
def L (r3 : α) (k : Fin 4) (t x y : α) (c : Fin 3) : α :=
  (1 - t) * S r3 k 1 x y c + t * Q (sph (za k x y) (zb k x y)) c

/-! ## One formula for the whole path -/
/-- F_s = (1 - s²) P_(3s/2) + 6 s⁵ (Y, X, -Z), -1 ≤ s ≤ 1, at the point z = a/b -/
def Flip (r3 : α) (a b : Co α) (s : α) : Vec α
  | 0 => (1 - s^2) * P r3 a b (3/2 * s) 0 + 6 * s^5 * sph a b 1
  | 1 => (1 - s^2) * P r3 a b (3/2 * s) 1 + 6 * s^5 * sph a b 0
  | 2 => (1 - s^2) * P r3 a b (3/2 * s) 2 - 6 * s^5 * sph a b 2
/-- the same in rectangle k -/
def O (r3 : α) (k : Fin 4) (s x y : α) (c : Fin 3) : α := Flip r3 (za k x y) (zb k x y) s c

/-! ## Derivatives and integrals, by their properties -/
/-- f has derivative f' at x: |f(x+t) - f(x) - t f'| ≤ ε|t| for |t| < δ -/
def HasD (f : α → α) (f' x : α) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ t r, -δ < t → t < δ → -r ≤ t → t ≤ r → 
    -(ε * r) ≤ f (x + t) - f x - t * f' ∧ f (x + t) - f x - t * f' ≤ ε * r
/-- ∫ u^n over [-1,1] -/
def mom (n : Nat) : α := (if n % 2 = 0 then 2 else 0) / ((n + 1 : Nat) : α)
/-- J is an integral over [-1,1]² on a class K of functions: linear, monotone, right on monomials, and additive under
    halving the square in either direction. (Riemann integral, K = continuous functions.) -/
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
/-- first and second parameter derivatives of a family F of surfaces at the points of the closed rectangles where the
    denominator C is not 0; elsewhere the fields x, y, xx, xy, yy are not constrained. Arguments k s x y -/
structure PartialsOf (r3 : α) (F : Fin 4 → α → α → α → Vec α) where
  x : Fin 4 → α → α → α → Vec α
  y : Fin 4 → α → α → α → Vec α
  xx : Fin 4 → α → α → α → Vec α
  xy : Fin 4 → α → α → α → Vec α
  yy : Fin 4 → α → α → α → Vec α
  hx : ∀ k s u v c, InRect k u v → C r3 (za k u v) (zb k u v) ≠ 0 → HasD (fun t => F k s t v c) (x k s u v c) u
  hy : ∀ k s u v c, InRect k u v → C r3 (za k u v) (zb k u v) ≠ 0 → HasD (fun t => F k s u t c) (y k s u v c) v
  hxx : ∀ k s u v c, InRect k u v → C r3 (za k u v) (zb k u v) ≠ 0 → HasD (fun t => x k s t v c) (xx k s u v c) u
  hxy : ∀ k s u v c, InRect k u v → C r3 (za k u v) (zb k u v) ≠ 0 → HasD (fun t => x k s u t c) (xy k s u v c) v
  hyy : ∀ k s u v c, InRect k u v → C r3 (za k u v) (zb k u v) ≠ 0 → HasD (fun t => y k s u t c) (yy k s u v c) v
/-- the family P_s -/
abbrev Partials (r3 : α) := PartialsOf r3 (S r3)
section
variable {r3 : α} {F : Fin 4 → α → α → α → Vec α} (d : PartialsOf r3 F) (k : Fin 4) (s x y : α)
def normal : Vec α := cross (d.x k s x y) (d.y k s x y)
def E1 : α := dot (d.x k s x y) (d.x k s x y)
def F1 : α := dot (d.x k s x y) (d.y k s x y)
def G1 : α := dot (d.y k s x y) (d.y k s x y)
/-- squared area element EG - F² -/
def g : α := E1 d k s x y * G1 d k s x y - F1 d k s x y ^ 2
/-- E (P_yy·n) - 2F (P_xy·n) + G (P_xx·n), n = P_x × P_y; the average of the principal curvatures is H = M/(2 g^(3/2)) -/
def M : α := E1 d k s x y * dot (d.yy k s x y) (normal d k s x y) - 2 * F1 d k s x y * dot (d.xy k s x y) (normal d k s x y)
  + G1 d k s x y * dot (d.xx k s x y) (normal d k s x y)
/-- H² dA = M²/(4 g^(5/2)) dx dy; `rt t` stands for t^(-5/2) -/
def h (rt : α → α) : α := M d k s x y ^ 2 * rt (g d k s x y) / 4
end
/-- the surface at s is an immersion (and Psi has a nonzero denominator) on all four rectangles -/
def Immersed {r3 : α} {F : Fin 4 → α → α → α → Vec α} (d : PartialsOf r3 F) (s : α) : Prop :=
  ∀ k x y, InRect k x y → C r3 (za k x y) (zb k x y) ≠ 0 ∧ 0 < g d k s x y

/-- The analysis taken from paper, for the family of immersions: the energy W, its first and second derivatives W1, W2 in s
    are the integrals of h and of its s-derivatives h1, h2 (continuity, differentiation under the integral sign), and
    W1(0) = 0 (for P_s because Psi is a critical point; for F_s because W(-s) = W(s), see `flip_mirror`; not used for the line L). At s = 0 and s = 1 the derivatives are two-sided: the surfaces are defined for all s and stay
    immersed for s slightly outside [0,1]. -/
structure Analysis {r3 : α} {F : Fin 4 → α → α → α → Vec α} (d : PartialsOf r3 F) (rt : α → α) (J : (α → α → α) → α) (K : (α → α → α) → Prop) (W W1 W2 : α → α) where
  h1 : Fin 4 → α → α → α → α
  h2 : Fin 4 → α → α → α → α
  d1 : ∀ k s x y, 0 ≤ s → s ≤ 1 → InRect k x y → HasD (fun t => h d k t x y rt) (h1 k s x y) s
  d2 : ∀ k s x y, 0 ≤ s → s ≤ 1 → InRect k x y → HasD (fun t => h1 k t x y) (h2 k s x y) s
  k0 : ∀ k s, 0 ≤ s → s ≤ 1 → K (pull k fun x y => h d k s x y rt)
  k1 : ∀ k s, 0 ≤ s → s ≤ 1 → K (pull k (h1 k s))
  k2 : ∀ k s, 0 ≤ s → s ≤ 1 → K (pull k (h2 k s))
  W_eq : ∀ s, 0 ≤ s → s ≤ 1 → W s = total J fun k x y => h d k s x y rt
  W1_eq : ∀ s, 0 ≤ s → s ≤ 1 → W1 s = total J fun k => h1 k s
  W2_eq : ∀ s, 0 ≤ s → s ≤ 1 → W2 s = total J fun k => h2 k s
  dW : ∀ s, 0 ≤ s → s ≤ 1 → HasD W (W1 s) s
  dW1 : ∀ s, 0 ≤ s → s ≤ 1 → HasD W1 (W2 s) s
  crit : W1 0 = 0
/-- Textbook consequence of the mean value theorem: a function with negative derivative on [a,b] is smaller at b than at a.
    True for the reals; together with roots, the integral and `Analysis` it is what is used about the reals beyond the axioms of an ordered field. -/
def NegDeriv (α : Type w) [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] : Prop :=
  ∀ (f f' : α → α) (a b : α), a < b → (∀ s, a ≤ s → s ≤ b → HasD f (f' s) s ∧ f' s < 0) → f b < f a
end Spec
