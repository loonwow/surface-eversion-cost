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
/-- first order in time: with w = X + iY and ζ = Z this is ( (7 - 5|w|²) conj w + w³/3 , 4ζ - 2 Im(w²)/3 ) -/
def U1 (p : Vec α) : Vec α
  | 0 => (7 - 5 * (p 0 ^ 2 + p 1 ^ 2)) * p 0 + (p 0 ^ 3 - 3 * p 0 * p 1 ^ 2) / 3
  | 1 => -(7 - 5 * (p 0 ^ 2 + p 1 ^ 2)) * p 1 + (3 * p 0 ^ 2 * p 1 - p 1 ^ 3) / 3
  | 2 => 4 * p 2 - 4 / 3 * (p 0 * p 1)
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
/-! ## Derivatives and integrals, by their properties -/
/-- f has derivative f' at x: |f(x+t) - f(x) - t f'| ≤ ε|t| for |t| < δ -/
def HasD (f : α → α) (f' x : α) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ t r, -δ < t → t < δ → -r ≤ t → t ≤ r → 
    -(ε * r) ≤ f (x + t) - f x - t * f' ∧ f (x + t) - f x - t * f' ≤ ε * r
/-- the integral of f from a to b: F(b) - F(a) for a function F whose derivative on [a,b] is f. (0 if there is no such F; `prim` in Integral.lean proves that
    there is one whenever |f(y) - f(x)| ≤ L|y - x|, which is so for all functions integrated here.) -/
noncomputable def integral (a b : α) (f : α → α) : α :=
  open Classical in if h : ∃ F : α → α, ∀ x, a ≤ x → x ≤ b → HasD F (f x) x then h.choose b - h.choose a else 0
/-- the integral over the square [-1,1]² -/
noncomputable def integral2 (f : α → α → α) : α := integral (-1) 1 fun u => integral (-1) 1 (f u)
/-- π = 4 arctan 1 -/
noncomputable def pi : α := integral (-1) 1 fun x => 2 / (1 + x ^ 2)
/-! ## Geometry of the surfaces -/
/-- the derivative of f at x (0 if there is none) -/
noncomputable def deriv (f : α → α) (x : α) : α :=
  open Classical in if h : ∃ d, HasD f d x then h.choose else 0
/-- the first and second partial derivatives at one point of a surface P(x, y) -/
structure Parts (α : Type w) where
  (x y xx xy yy : Vec α)
noncomputable def parts (P : α → α → Vec α) (x y : α) : Parts α :=
  let X := fun x y c => deriv (fun t => P t y c) x; let Y := fun x y c => deriv (fun t => P x t c) y
  ⟨X x y, Y x y, fun c => deriv (fun t => X t y c) x, fun c => deriv (fun t => X x t c) y, fun c => deriv (fun t => Y x t c) y⟩
section
variable (d : Parts α)
def normal : Vec α := cross d.x d.y
def E1 : α := dot d.x d.x
def F1 : α := dot d.x d.y
def G1 : α := dot d.y d.y
/-- squared area element EG - F² -/
def g : α := E1 d * G1 d - F1 d ^ 2
/-- E (P_yy·n) - 2F (P_xy·n) + G (P_xx·n), n = P_x × P_y; the average of the principal curvatures is H = M/(2 g^(3/2)) -/
def M : α := E1 d * dot d.yy (normal d) - 2 * F1 d * dot d.xy (normal d) + G1 d * dot d.xx (normal d)
/-- H² dA = M²/(4 g^(5/2)) dx dy; `rt t` stands for t^(-5/2) -/
def h (rt : α → α) : α := M d ^ 2 * rt (g d) / 4
end
/-! ## The real numbers -/
/-- Every nonempty set with an upper bound has a least one. The ordered field with this property is ℝ. -/
def Complete (α : Type w) [LE α] : Prop :=
  ∀ S : α → Prop, (∃ x, S x) → (∃ b, ∀ x, S x → x ≤ b) → ∃ m, (∀ x, S x → x ≤ m) ∧ ∀ b, (∀ x, S x → x ≤ b) → m ≤ b
open Classical in
/-- the square root of a positive number (0 if there is none; `sqrt_ok` in Reals.lean excludes that) -/
noncomputable def sqrt (x : α) : α := if h : ∃ y, 0 < y ∧ y ^ 2 = x then h.choose else 0
/-- t^(-5/2) -/
noncomputable def pow52 (t : α) : α := (sqrt (t ^ 5))⁻¹
/-! ## The energy of a surface
A map of the sphere to space is given in homogeneous coordinates, z = a/b. Like a cube, the sphere is cut into six faces, each parametrised by (u, v) in [-1,1]². -/
abbrev Surf (α : Type w) := Co α → Co α → Vec α
/-- 0: z = (u + iv)/2;  1: 1/z = (u + iv)/2;  2, 3, 4, 5: z = q/(1-iv) times 1, i, -1, -i, where q goes from (1 + v²)/2 to 2.
    They cover the sphere, and interior points only once (`face_cover`, `face_unique` in Geometry.lean). -/
def face (i : Fin 6) (u v : α) : Co α × Co α :=
  let q := 1 + u + (1 - u) * (1 + v ^ 2) / 4
  match i with
  | 0 => (⟨1/2 * u, 1/2 * v⟩, ⟨1, 0⟩) | 1 => (⟨1, 0⟩, ⟨1/2 * u, 1/2 * v⟩)
  | 2 => (⟨q, 0⟩, ⟨1, -v⟩) | 3 => (⟨0, q⟩, ⟨1, -v⟩) | 4 => (⟨-q, 0⟩, ⟨1, -v⟩) | 5 => (⟨0, -q⟩, ⟨1, -v⟩)
/-- the partial derivatives of the surface f on face i -/
noncomputable def on (f : Surf α) (i : Fin 6) : α → α → Parts α := parts fun u v => f (face i u v).1 (face i u v).2
/-- ∫ H² dA over face i -/
noncomputable def part (f : Surf α) (i : Fin 6) : α := integral2 fun u v => h (on f i u v) pow52
/-- THE ENERGY ∫ H² dA of the surface f -/
noncomputable def energy (f : Surf α) : α := part f 0 + part f 1 + part f 2 + part f 3 + part f 4 + part f 5
/-- f has no crease: its two first derivatives are independent at every point -/
def Immersed (f : Surf α) : Prop := ∀ i u v, -1 ≤ u → u ≤ 1 → -1 ≤ v → v ≤ 1 → 0 < g (on f i u v)
/-! ## Regular homotopies -/
/-- F(s, u, v) is continuous on [-1,1] × ℝ² -/
def Cont (F : α → α → α → α) : Prop := ∀ s u v ε, -1 ≤ s → s ≤ 1 → 0 < ε → ∃ δ, 0 < δ ∧ ∀ s' u' v', -1 ≤ s' → s' ≤ 1 →
  -δ < s' - s → s' - s < δ → -δ < u' - u → u' - u < δ → -δ < v' - v → v' - v < δ → -ε < F s' u' v' - F s u v ∧ F s' u' v' - F s u v < ε
/-- f(u, v) is C^∞: it belongs to a set of continuous functions that contains the two partial derivatives of each of its members -/
def Smooth (f : α → α → α) : Prop := ∃ S : (α → α → α) → Prop, S f ∧ ∀ g, S g → Cont (fun _ => g) ∧
  ∃ gu gv, S gu ∧ S gv ∧ ∀ u v, HasD (fun t => g t v) (gu u v) u ∧ HasD (g u) (gv u v) v
/-- p(s), -1 ≤ s ≤ 1, is a path of C^∞ immersions of the sphere that is continuous in the C¹ topology. The first condition says that p(s) is a function
    of the point z = a/b. The faces are smooth maps of ℝ² to the sphere, invertible near the closed squares; so the others can be checked on them. -/
structure Regular (p : α → Surf α) : Prop where
  point : ∀ s c a b, -1 ≤ s → s ≤ 1 → (c.re ≠ 0 ∨ c.im ≠ 0) → p s (c * a) (c * b) = p s a b
  smooth : ∀ s i c, -1 ≤ s → s ≤ 1 → Smooth fun u v => p s (face i u v).1 (face i u v).2 c
  immersed : ∀ s, -1 ≤ s → s ≤ 1 → Immersed (p s)
  cont : ∀ i c, Cont (fun s u v => p s (face i u v).1 (face i u v).2 c) ∧ Cont (fun s u v => (on (p s) i u v).x c) ∧ Cont fun s u v => (on (p s) i u v).y c
/-- a/b and c/d are different points of the sphere (this also excludes the meaningless pair a = b = 0) -/
def Differ (z w : Co α × Co α) : Prop := z.1 * w.2 ≠ w.1 * z.2
/-- four different points of the sphere are sent to the same point of space -/
def FourSheets (f : Surf α) : Prop :=
  ∃ z1 z2 z3 z4 : Co α × Co α, Differ z1 z2 ∧ Differ z1 z3 ∧ Differ z1 z4 ∧ Differ z2 z3 ∧ Differ z2 z4 ∧ Differ z3 z4 ∧
    f z1.1 z1.2 = f z2.1 z2.2 ∧ f z1.1 z1.2 = f z3.1 z3.2 ∧ f z1.1 z1.2 = f z4.1 z4.2
/-- the linear map with columns e0, e1, e2 -/
def frame (e0 e1 e2 : Vec α) (p : Vec α) : Vec α := fun c => p 0 * e0 c + p 1 * e1 c + p 2 * e2 c
/-- at time 1 the path p is a round sphere (the standard one, enlarged by r and rotated or reflected), at time -1 the same with every point at the opposite place -/
def OppositeEnds (p : α → Surf α) : Prop :=
  ∃ (r : α) (e0 e1 e2 : Vec α), 0 < r ∧ dot e0 e0 = r^2 ∧ dot e1 e1 = r^2 ∧ dot e2 e2 = r^2 ∧ dot e0 e1 = 0 ∧ dot e0 e2 = 0 ∧ dot e1 e2 = 0 ∧
    (∀ a b, p 1 a b = frame e0 e1 e2 (sph a b)) ∧ (∀ a b c, p (-1) a b c = - frame e0 e1 e2 (sph a b) c)
end Spec
