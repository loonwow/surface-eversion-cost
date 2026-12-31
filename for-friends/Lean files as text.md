# The Lean files as text

31 December 2026. For chats that cannot open `Lean check.zip`. AI-made, not reviewed by any mathematician.
These are the files that say what is claimed and that connect it with the geometry, copied unchanged. The zip holds the rest: the program inside Lean and the proof that its answers are right.

**What to check:** does `Spec.lean` describe the surface and the energy of the draft? Does the final theorem in `Result.lean` say what the draft says it says, with every assumption visible as a hypothesis?

# FILE TRUST.md

~~~~text
# What Lean proves here, and what is trusted

31 December 2026, by Claude (AI). Not reviewed by any mathematician. Names refer to the files in `src/`.

| Step | Lean's kernel | Taken from outside Lean |
|---|---|---|
| No crease along the formula | yes, on the four rectangles of `Spec.lean` | that this makes the whole surface an immersion (part of `reg`) |
| The four rectangles are half of the sphere, and the other half is its half turn | yes (`chart_cover`, `chart_unique`, `path_half`) | - |
| After the halfway moment the energy is at most 15.999π, or its second derivative is negative | yes, the whole computation included (`chainA`, `chainB`, `chainC`) | rules for integrals (`hJ`), what the energy is (`energy`), π ≥ 3.14159265 |
| The derivatives used are the derivatives of the surfaces, of the density in time, and W' = 0 at s = 0 | yes | that W may be differentiated under the integral (part of `energy`); for W' = 0 also `turn` and `relabel` |
| What is added up is H² dA | yes (`integrand_is_H2dA`), with the textbook formulas for the area element and the principal curvatures as definitions | - |
| Mirror half, both ends, four sheets meeting halfway | yes (`path_mirror`, `path_ends`, `flip_four_sheets`) | that the energy ignores a turn and a relabelling (`turn`, `relabel`) |
| The halfway surface costs 16π | the algebra: C > 0, no crease on the z-plane, H² dA = Δ log C dx dy, C has degree 8 with top part (3/16)²\|z\|⁸ (`Half.halfway_16pi`) | the integral of Δ log C over the plane (`flux`), and that the plane carries the whole energy (`plane`) |
| Four sheets through a point cost 16π | no | Li and Yau 1982 (`liYau`) |
| Every eversion has such a moment | no | Max and Banchoff, Hughes, Nowik, and a limit argument (`hughes`) |

**Axioms.** `propext`, `Classical.choice`, `Quot.sound`, Lean's three standard ones. `check.sh` prints them. No `sorry`, no compiled code.
**Software trusted.** Lean's kernel, and the GMP library to which it hands multiplications of large whole numbers. nanoda, a checker written separately from Lean's kernel, accepted the finished proof with the same three axioms (20 minutes on four cores).

## The hypotheses of `price_is_16pi` (`Result.lean`)
| Name | Content | Where it is justified |
|---|---|---|
| `H : Complete` | nonempty sets with an upper bound have a least one | this is what makes the ordered field the real numbers |
| `hpi` | π ≥ 3.14159265 | textbook |
| `hJ : IsInt K J` | an integral over the square: linear, monotone, right on u^i v^j, additive under halving | textbook (Riemann integral of functions continuous on the closed square) |
| `flux : LogFlux` | a positive polynomial f in x, y with top part k(x²+y²)^m, k > 0: the integral of Δ log f over the plane is 4πm | divergence theorem on a large disc (paper, end of Lemma 3.3) |
| `energy` | if the surfaces have no crease, their energy is 2 times the sum over the four rectangles of the integral of the density (the change of variables is part of this, and that the densities are continuous on the closed rectangles); at (1, s) it may be differentiated twice under the integral, two-sided also at s = 0 and 1, and the second derivative of the density is continuous on the closed rectangles too | paper, Lemma 4.3 |
| `plane` | if the halfway surface has no crease over the z-plane, its energy is the integral of H² dA over that plane. This is about that one surface, not a textbook fact | the plane is the sphere without one point |
| `turn`, `relabel` | the energy ignores a quarter turn of space and a relabelling of the sphere | the energy is defined by the shape alone |
| `reg` | the immersion statement makes the path a regular homotopy (`Regular`, and the energy `E` of a general surface, are not defined in Lean) | paper, Lemma 4.3 |
| `hughes` | every regular homotopy from a round sphere (of any size, turned or mirrored) to the same with every point at the opposite place has four sheets through a point at some time | paper, Section 5: Lemma 5.5, from the published theorem 5.1 |
| `liYau` | that costs at least 16π | Li and Yau 1982, Theorem 6 |

`r3 = sqrt 3` only gives √3 a name. No longer assumed, but proved: the other square roots, that the partial derivatives exist, the mean value theorem, the derivatives of the density in time, and W' = 0 at the halfway moment.
~~~~

# FILE Spec.lean

~~~~text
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
~~~~

# FILE Result.lean

~~~~text
/- THE FINAL THEOREM. Every bit of arithmetic is checked by Lean's kernel (no compiled code). -/
import Join
import Halfway
import Part1
import Part2
import Part3
import Part4
section
set_option maxRecDepth 100000
join_patches
namespace Cert
/-- second derivative of the energy < 0 at (1,s), 0 ≤ s ≤ 126000/2^20 -/
theorem chainA : Chain 2 Out.neg 0 126000 := chain_ok piece_0 piece_1 piece_2 piece_3 (by decide +kernel)
/-- energy ≤ 15.999 π at (1,s), 124000/2^20 ≤ s ≤ 1 -/
theorem chainB : Chain 0 Out.low 124000 1048576 := chain_ok piece_0 piece_1 piece_2 piece_3 (by decide +kernel)
/-- energy ≤ 15.999 π at (s,1), 0 ≤ s ≤ 1 -/
theorem chainC : Chain 1 Out.low 0 1048576 := chain_ok piece_0 piece_1 piece_2 piece_3 (by decide +kernel)
end Cert
end
open Lean Lean.Grind Std Spec
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- a map of the sphere to space, written in homogeneous coordinates z = a/b -/
abbrev Surf (α : Type w) := Co α → Co α → Vec α
open Classical in
/-- (u,v) for -1 ≤ s ≤ 1: from (0,-1) to (1,-1), then to (1,1), then to (0,1); s = 0 is (1,0) -/
noncomputable def corner (s : α) : α × α := if 2 * s < -1 then (2 + 2 * s, -1) else if 2 * s ≤ 1 then (1, 2 * s) else (2 - 2 * s, 1)
/-- the whole flip, -1 ≤ s ≤ 1 -/
noncomputable def flipAt (r3 s : α) : Surf α := Path r3 (corner s).1 (corner s).2
theorem corner_neg {s : α} (h : 0 ≤ s) : corner (-s) = ((corner s).1, -(corner s).2) := by
  have := OrderedRing.zero_lt_one (R := α)
  unfold corner
  by_cases c : 2 * s ≤ 1
  · rw [ite_eq_right (by grind), ite_eq_left (by grind), ite_eq_right (by grind), ite_eq_left c]; simp only [Prod.mk.injEq]; exact ⟨trivial, by grind⟩
  · rw [ite_eq_left (by grind), ite_eq_right (by grind), ite_eq_right c]; simp only [Prod.mk.injEq]; exact ⟨by grind, trivial⟩
theorem corner_0 : corner (0 : α) = (1, 0) := by
  have := OrderedRing.zero_lt_one (R := α)
  unfold corner; rw [ite_eq_right (by grind), ite_eq_left (by grind)]; simp only [Prod.mk.injEq]; exact ⟨trivial, by grind⟩
theorem corner_1 : corner (1 : α) = (0, 1) := by
  have := OrderedRing.zero_lt_one (R := α)
  unfold corner; rw [ite_eq_right (by grind), ite_eq_right (by grind)]; simp only [Prod.mk.injEq]; exact ⟨by grind, trivial⟩
/-- a/b and c/d are different points of the sphere (this also excludes the meaningless pair a = b = 0) -/
def Differ (z w : Co α × Co α) : Prop := z.1 * w.2 ≠ w.1 * z.2
/-- four different points of the sphere are sent to the same point of space -/
def FourSheets (f : Surf α) : Prop :=
  ∃ z1 z2 z3 z4 : Co α × Co α, Differ z1 z2 ∧ Differ z1 z3 ∧ Differ z1 z4 ∧ Differ z2 z3 ∧ Differ z2 z4 ∧ Differ z3 z4 ∧
    f z1.1 z1.2 = f z2.1 z2.2 ∧ f z1.1 z1.2 = f z3.1 z3.2 ∧ f z1.1 z1.2 = f z4.1 z4.2
/-- the linear map with columns e0, e1, e2 -/
def lin (e0 e1 e2 : Vec α) (p : Vec α) : Vec α := fun c => p 0 * e0 c + p 1 * e1 c + p 2 * e2 c
/-- at time 1 the path is a round sphere (the standard one, enlarged by r and rotated or reflected), at time -1 the same with every point at the opposite place -/
def OppositeEnds (p : α → Surf α) : Prop :=
  ∃ (r : α) (e0 e1 e2 : Vec α), 0 < r ∧ dot e0 e0 = r^2 ∧ dot e1 e1 = r^2 ∧ dot e2 e2 = r^2 ∧ dot e0 e1 = 0 ∧ dot e0 e2 = 0 ∧ dot e1 e2 = 0 ∧
    (∀ a b, p 1 a b = lin e0 e1 e2 (sph a b)) ∧ (∀ a b c, p (-1) a b c = - lin e0 e1 e2 (sph a b) c)
theorem flip_opposite_ends (r3 : α) : OppositeEnds (flipAt r3) := by
  have o := OrderedRing.zero_lt_one (R := α)
  refine ⟨1, (fun | 0 => 0 | 1 => 1 | 2 => 0), (fun | 0 => 1 | 1 => 0 | 2 => 0), (fun | 0 => 0 | 1 => 0 | 2 => -1), o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp only [dot]; grind)
  · intro a b; funext c; unfold flipAt; rw [corner_1]; refine (path_ends r3 a b c).2.1.trans ?_
    match c with | 0 | 1 | 2 => simp only [lin, U3]; grind
  · intro a b c; unfold flipAt; rw [corner_neg (by grind), corner_1]; refine (path_ends r3 a b c).2.2.trans ?_
    match c with | 0 | 1 | 2 => simp only [lin, U3]; grind
/-- where D = 0 the halfway surface passes through the origin -/
theorem psi_origin (r3 : α) (a b : Co α) (h : D r3 a b = ⟨0, 0⟩) : flipAt r3 0 a b = fun _ => 0 := by
  funext c
  unfold flipAt; rw [corner_0]; refine (path_ends r3 a b c).1.trans ?_
  match c with | 0 | 1 | 2 => simp only [Psi, A, h, Co.reConj, Field.div_eq_mul_inv]; grind
/-- At s = 0 four sheets of the flip pass through the origin: z = ±t and z = ±iu, where t and u are the square roots of 2 - √3 and 2 + √3. -/
theorem flip_four_sheets (r3 t u : α) (h3 : r3 ^ 2 = 3) (ht : t ^ 2 = 2 - r3) (hu : u ^ 2 = 2 + r3) : FourSheets (flipAt r3 0) := by
  have pr : t ^ 2 * u ^ 2 = 1 := by grind
  have t0 : t ≠ 0 := by intro e; rw [e] at pr; grind
  have u0 : u ≠ 0 := by intro e; rw [e] at pr; grind
  have zr : ∀ t : α, t ^ 2 = 2 - r3 → D r3 ⟨t, 0⟩ (Co.real 1) = ⟨0, 0⟩ := fun t ht => by
    apply Cert.ce <;> simp only [D, Cert.mre, Cert.mim, Cert.are, Cert.aim, Cert.sre, Cert.sim, Co.real] <;> grind
  have zi : ∀ t : α, t ^ 2 = 2 + r3 → D r3 ⟨0, t⟩ (Co.real 1) = ⟨0, 0⟩ := fun t ht => by
    apply Cert.ce <;> simp only [D, Cert.mre, Cert.mim, Cert.are, Cert.aim, Cert.sre, Cert.sim, Co.real] <;> grind
  have a := psi_origin r3 _ _ (zr t ht)
  have b := psi_origin r3 _ _ (zr (-t) (by grind))
  have c := psi_origin r3 _ _ (zi u hu)
  have d := psi_origin r3 _ _ (zi (-u) (by grind))
  refine ⟨(⟨t, 0⟩, Co.real 1), (⟨-t, 0⟩, Co.real 1), (⟨0, u⟩, Co.real 1), (⟨0, -u⟩, Co.real 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_7 => exact a.trans b.symm
  case refine_8 => exact a.trans c.symm
  case refine_9 => exact a.trans d.symm
  all_goals
    intro e
    have e1 := congrArg Co.re e
    have e2 := congrArg Co.im e
    simp only [Cert.mre, Cert.mim, Co.real] at e1 e2
    grind
/-- THE CLAIM. α is the field of real numbers: `H` says that bounded sets have least upper bounds. E f is the energy of the surface f, and `Regular p` says
    that p is a regular homotopy (a C¹-continuous path of smooth immersions of the sphere). Neither is defined here; what is used about them is in the hypotheses.
    `Cert.parts r3 j` are the partial derivatives of the two halves of the path, (1, s) and (s, 1); that they are the derivatives is part of their type.
    About integrals: `hJ` (J is the integral over a square), `flux` (a textbook integral over the plane), `hpi` (π is at least 3.14159265).
    About the energy: `energy` (the energy is the integral of H² dA over the sphere, and one may differentiate under the integral), `plane` (at s = 0 the sphere
    without one point serves as well), `turn`, `relabel` (it ignores a quarter turn of space and the relabelling z ↦ i/conj z of the sphere).
    From topology and geometry: `reg` (Lean's immersion statement gives a regular homotopy), `hughes` (every eversion has four sheets meeting at some time;
    paper, Section 5), `liYau` (that costs 16π; Li and Yau 1982).
    Conclusions: the flip is an eversion; it costs at most 16π, and 16π only at s = 0, where four sheets meet; no eversion has a lower peak. -/
theorem price_is_16pi (H : Complete α) (r3 pi : α) (hr3 : r3 = sqrt 3) (hpi : 314159265 / 100000000 ≤ pi)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J) (Pl : (α → α → α) → α) (flux : Half.LogFlux Pl pi) (E : Surf α → α)
    (energy : (∀ s, 0 ≤ s → s ≤ 1 → Immersed (Cert.parts r3 0) s ∧ Immersed (Cert.parts r3 1) s) →
      Energy (Cert.parts r3 0) pow52 J K (fun s => E (Path r3 1 s)) ∧ Energy (Cert.parts r3 1) pow52 J K (fun s => E (Path r3 s 1)) ∧
      UnderIntegral J K (fun s => E (Path r3 1 s)) fun k s x y => h (Cert.parts r3 0 k s) x y pow52)
    (plane : (∀ x y, C r3 ⟨x, y⟩ ⟨1, 0⟩ ≠ 0 ∧ 0 < g (Cert.parts r3 0 0 0) x y) → E (Path r3 1 0) = Pl fun x y => h (Cert.parts r3 0 0 0) x y pow52)
    (turn : ∀ f, E (fun a b => Geo.quart (f a b)) = E f)
    (relabel : ∀ f, E (fun a b => f (Geo.imul (Geo.conj b)) (Geo.conj a)) = E f)
    (Regular : (α → Surf α) → Prop)
    (reg : (∀ s, 0 ≤ s → s ≤ 1 → Immersed (Cert.parts r3 0) s ∧ Immersed (Cert.parts r3 1) s) → Regular (flipAt r3))
    (hughes : ∀ p, Regular p → OppositeEnds p → ∃ s, -1 ≤ s ∧ s ≤ 1 ∧ FourSheets (p s))
    (liYau : ∀ p s, Regular p → -1 ≤ s → s ≤ 1 → FourSheets (p s) → 16 * pi ≤ E (p s)) :
    (Regular (flipAt r3) ∧ OppositeEnds (flipAt r3)) ∧
    (∀ s, -1 ≤ s → s ≤ 1 → E (flipAt r3 s) ≤ 16 * pi ∧ (E (flipAt r3 s) = 16 * pi ↔ s = 0)) ∧
    FourSheets (flipAt r3 0) ∧
    (∀ p, Regular p → OppositeEnds p → ∀ b, (∀ s, -1 ≤ s → s ≤ 1 → E (p s) ≤ b) → 16 * pi ≤ b) := by
  have o := OrderedRing.zero_lt_one (R := α)
  obtain ⟨r0, r1⟩ : 0 < r3 ∧ r3 ^ 2 = 3 := hr3 ▸ Cert.sqrt_ok H (by grind)
  have r2 : 0 < 2 - r3 := by
    by_cases c : 0 < 2 - r3
    · exact c
    · have := Cert.mul_nn (show 0 ≤ r3 - 2 by grind) (show 0 ≤ r3 + 2 by grind); grind
  have rt := Cert.pow52_ok H
  have h0 : E (Path r3 1 0) = 16 * pi := Half.halfway_16pi r3 pi r1 pow52 rt Pl flux _ plane
  have mirror : ∀ u v, E (Path r3 u (-v)) = E (Path r3 u v) := fun u v => by
    rw [← relabel (Path r3 u (-v)), ← turn (Path r3 u v)]
    congr 1; funext a b c; exact path_mirror r3 u v a b c
  obtain ⟨imm, low, last⟩ := Cert.path_core Cert.chainA Cert.chainB Cert.chainC (by decide) (by decide) (by decide) H r3 pi ⟨Cert.lle r0, r1⟩ hpi pow52 rt K J hJ _ _
    (fun s => mirror 1 s) energy
  have key : ∀ s, 0 ≤ s → s ≤ 1 → E (flipAt r3 s) ≤ 16 * pi ∧ (E (flipAt r3 s) = 16 * pi ↔ s = 0) := fun s s0 s1 => by
    by_cases z : s = 0
    · subst z; unfold flipAt; rw [corner_0]; exact ⟨by grind, by grind⟩
    · unfold flipAt corner; rw [ite_eq_right (by grind)]
      by_cases c : 2 * s ≤ 1
      · rw [ite_eq_left c]; have := low (2 * s) (by grind) c; constructor <;> grind
      · rw [ite_eq_right c]; have := last (2 - 2 * s) (by grind) (by grind); constructor <;> grind
  refine ⟨⟨reg imm, flip_opposite_ends r3⟩, fun s a b => ?_, flip_four_sheets r3 (sqrt (2 - r3)) (sqrt (2 + r3)) r1 (Cert.sqrt_ok H r2).2 (Cert.sqrt_ok H (by grind)).2, fun p rp ep b hb => ?_⟩
  · by_cases c : 0 ≤ s
    · exact key s c b
    · obtain ⟨k1, k2⟩ := key (-s) (by grind) (by grind)
      have q : E (flipAt r3 s) = E (flipAt r3 (-s)) := by
        have := corner_neg (s := -s) (by grind)
        rw [show - -s = s by grind] at this
        unfold flipAt; rw [this]; exact mirror _ _
      rw [q]; exact ⟨k1, k2.trans ⟨by grind, by grind⟩⟩
  · obtain ⟨s, a, c, q⟩ := hughes p rp ep
    exact Std.le_trans (liYau p s rp a c q) (hb s a c)
#print axioms price_is_16pi
~~~~

# FILE Halfway.lean

~~~~text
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
~~~~

# FILE Geometry.lean

~~~~text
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
  unfold Bd at *; by_cases a : y ≤ x <;> by_cases b : x ≤ -y <;> grind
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
/-- In a sector z = ρ(1+it) let q = ρ(1+t²), so 1/z = (1-it)/q. If ρ ≤ 1/2, z is in the square |x|,|y| ≤ 1/2; if q ≥ 2, 1/z is; else (1+t²)/2 ≤ q ≤ 2. -/
theorem b2_cover {r t : α} (hr : 0 < r) (ht : Bd t 1) :
    (r ≤ (2:α)⁻¹ → Bd r (2:α)⁻¹ ∧ Bd (r * t) (2:α)⁻¹) ∧
    (2 ≤ r * (1 + t * t) → Bd (r * (1 + t * t))⁻¹ (2:α)⁻¹ ∧ Bd (-t * (r * (1 + t * t))⁻¹) (2:α)⁻¹) ∧
    (r ≤ (2:α)⁻¹ ∨ 2 ≤ r * (1 + t * t) ∨ ∃ m, 0 ≤ m ∧ m ≤ 1 ∧ qf m t = r * (1 + t * t)) := by
  have ht0 := sqs t
  have hq : 0 < r * (1 + t * t) := OrderedRing.mul_pos hr (by grind)
  have bnd : ∀ a s b : α, 0 < a → Bd s 1 → a ≤ b → Bd a b ∧ Bd (s * a) b := fun a s b ha hs hb =>
    ⟨by constructor <;> grind, by have := hs.mul (Bd.self (lle ha)); rw [Semiring.one_mul] at this; exact this.mono hb⟩
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have := bnd r t _ hr ht h; exact ⟨this.1, by rw [CommRing.mul_comm]; exact this.2⟩
  · exact bnd _ _ _ (inv_pos hq) ht.neg (inv_le two_pos h).2
  · by_cases c : r ≤ (2:α)⁻¹
    · exact .inl c
    · by_cases c' : 2 ≤ r * (1 + t * t)
      · exact .inr (.inl c')
      · refine .inr (.inr (b2_surj ht ?_ (by grind)))
        have := OrderedRing.mul_le_mul_of_nonneg_right (show (2:α)⁻¹ ≤ r by grind) (show 0 ≤ 1 + t * t by grind); grind
/-- the points a/b and a'/b' of the Riemann sphere are equal or opposite -/
def SameUpToSign (a b a' b' : Co α) : Prop :=
  Co.mul a b' = Co.mul a' b ∨ Co.mul a b' = Co.mul ⟨-a'.re, -a'.im⟩ b
/-- (x,y) is in the open rectangle k -/
def InOpen (k : Fin 4) (x y : α) : Prop := cx k - hx k < x ∧ x < cx k + hx k ∧ -hy k < y ∧ y < hy k
theorem q_eq (x y : α) : 2 * x + (1 - x) * (1 + y ^ 2) / 2 = qf x y := by
  unfold qf; rw [Field.div_eq_mul_inv]; grind
theorem half_i : (2:α) * (2:α)⁻¹ = 1 := Field.mul_inv_cancel (by have := two_pos (α := α); grind)
macro "rect" : tactic => `(tactic| (simp only [InRect, cx, hx, hy]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind))
macro "same" : tactic => `(tactic| (simp only [za, zb, Co.mul, q_eq] <;> congr 1 <;> grind))
/-- every finite z = X+iY -/
theorem cover_fin (X Y : α) : ∃ k x y, InRect k x y ∧ SameUpToSign (⟨X, Y⟩ : Co α) ⟨1, 0⟩ (za k x y) (zb k x y) := by
  have h2 := half_i (α := α)
  have hp := inv_pos (two_pos (α := α))
  have h1 : (0:α) < 1 := OrderedRing.zero_lt_one
  -- rectangles 0 and 1: z or 1/z = U + iV
  have R : ∀ (k : Fin 4) (U V : α), k = 0 ∨ k = 1 → Bd U (2:α)⁻¹ → Bd V (2:α)⁻¹ → Co.mul ⟨X, Y⟩ (zb k U V) = Co.mul (za k U V) ⟨1, 0⟩ →
      ∃ k x y, InRect k x y ∧ SameUpToSign (⟨X, Y⟩ : Co α) ⟨1, 0⟩ (za k x y) (zb k x y) := by
    intro k U V hk ⟨_, _⟩ ⟨_, _⟩ e
    by_cases c : 0 ≤ U
    · exact ⟨k, U, V, by rcases hk with rfl | rfl <;> rect, .inl e⟩
    · refine ⟨k, -U, -V, by rcases hk with rfl | rfl <;> rect, .inr ?_⟩
      rcases hk with rfl | rfl <;> simp only [za, zb, Co.mul, Co.mk.injEq] at e ⊢ <;> constructor <;> grind
  by_cases h0 : X ≠ 0 ∨ Y ≠ 0
  · obtain ⟨r, t, hr, ht, hs⟩ := b2_sectors X Y h0
    obtain ⟨c1, c2, c3⟩ := b2_cover hr ht
    have hq : 0 < r * (1 + t * t) := OrderedRing.mul_pos hr (by have := sqs t; grind)
    have hqi : r * (1 + t * t) * (r * (1 + t * t))⁻¹ = 1 := Field.mul_inv_cancel (by grind)
    rcases c3 with c | c | ⟨m, m0, m1, hm⟩
    · obtain ⟨b1, b2⟩ := c1 c
      rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> subst e1 <;> subst e2
      · exact R 0 _ _ (.inl rfl) b1 b2 (by same)
      · exact R 0 _ _ (.inl rfl) b2.neg b1 (by same)
      · exact R 0 _ _ (.inl rfl) b1.neg b2.neg (by same)
      · exact R 0 _ _ (.inl rfl) b2 b1.neg (by same)
    · obtain ⟨b1, b2⟩ := c2 c
      revert hqi b1 b2
      generalize (r * (1 + t * t))⁻¹ = u
      intro hqi b1 b2
      rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> subst e1 <;> subst e2
      · exact R 1 u (-t * u) (.inr rfl) b1 b2 (by same)
      · exact R 1 (-t * u) (-u) (.inr rfl) b2 b1.neg (by same)
      · exact R 1 (-u) (-(-t * u)) (.inr rfl) b1.neg b2.neg (by same)
      · exact R 1 (-(-t * u)) u (.inr rfl) b2.neg b1 (by same)
    · obtain ⟨t1, t2⟩ := ht
      have I2 : InRect 2 m t := by rect
      have I3 : InRect 3 m t := by rect
      rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
      · exact ⟨2, m, t, I2, .inl (by same)⟩
      · exact ⟨3, m, t, I3, .inl (by same)⟩
      · exact ⟨2, m, t, I2, .inr (by same)⟩
      · exact ⟨3, m, t, I3, .inr (by same)⟩
  · have e1 : X = 0 := by grind
    have e2 : Y = 0 := by grind
    subst e1; subst e2; exact R 0 0 0 (.inl rfl) (Bd.zero.mono (lle hp)) (Bd.zero.mono (lle hp)) (by same)
/-- Every point a/b of the sphere (b = 0 is ∞) is, up to sign, the point za/zb of one of the closed rectangles. -/
theorem chart_cover (a b : Co α) (h : a.re ≠ 0 ∨ a.im ≠ 0 ∨ b.re ≠ 0 ∨ b.im ≠ 0) :
    ∃ k x y, InRect k x y ∧ SameUpToSign a b (za k x y) (zb k x y) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  by_cases hb : b1 = 0 ∧ b2 = 0
  · have hp := inv_pos (two_pos (α := α)); have h2 := half_i (α := α)
    refine ⟨1, 0, 0, ?_, .inl ?_⟩
    · rect
    · rw [hb.1, hb.2]; same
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
    rcases hk with rfl | rfl <;> simp only [InOpen, cx, hx, hy] at h <;> grind
  have big : ∀ {k : Fin 4} {x y : α}, k = 2 ∨ k = 3 → InOpen k x y → Bd y 1 ∧ -1 < y ∧ y < 1 ∧ 0 < qf x y ∧ 1 + y * y < 2 * qf x y ∧ qf x y < 2 := by
    intro k x y hk h
    have : 0 < x ∧ x < 1 ∧ -1 < y ∧ y < 1 := by
      rcases hk with rfl | rfl <;> simp only [InOpen, cx, hx, hy] at h <;> grind
    obtain ⟨c1, c2, c3, c4⟩ := this
    have b : Bd y 1 := ⟨lle c3, lle c4⟩
    obtain ⟨q1, q2⟩ := open_q c1 c2 b
    exact ⟨b, c3, c4, by have := sqs y; grind, q1, q2⟩
  -- facts for the mixed cases
  have m01 : ∀ x y u v : α, 0 < x ∧ x < (2:α)⁻¹ ∧ -(2:α)⁻¹ < y ∧ y < (2:α)⁻¹ →
      0 < u ∧ u < (2:α)⁻¹ ∧ -(2:α)⁻¹ < v ∧ v < (2:α)⁻¹ → ∀ e : α, e * e = 1 → x * u - y * v = e → False := by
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
    have := Field.of_mul_eq_zero (show (e - 1) * (e + 1) = 0 by grind)
    have : e = 1 ∨ e = -1 := by grind
    rcases this with rfl | rfl <;> grind
  -- 1/z = u+iv with |u|,|v|<1/2 against q/(1-it), q<2: q u = ±1
  have m12 : ∀ u q e : α, -(2:α)⁻¹ < u → u < (2:α)⁻¹ → 0 < q → q < 2 → e * e = 1 → q * u = e → False := by
    intro u q e a1 a2 q0 q2 he h3
    have k1 := OrderedRing.mul_lt_mul_of_pos_left a1 q0; have k2 := OrderedRing.mul_lt_mul_of_pos_left a2 q0
    have k3 := OrderedRing.mul_lt_mul_of_pos_right q2 hp
    have := sq_lt (x := e) (c := 1) (by grind) (by grind)
    grind
  have m22 : ∀ m t m' t' e : α, Bd t 1 → 0 < qf m t → 0 < qf m' t' → e * e = 1 → qf m t = e * qf m' t' →
      qf m t * t' = e * (qf m' t' * t) → m = m' ∧ t = t' := by
    intro m t m' t' e ht q0 q0' he e1 e2
    obtain rfl : e = 1 := by
      have k : (e - 1) * (e + 1) = 0 := by grind
      rcases Field.of_mul_eq_zero k with c | c
      · grind
      · obtain rfl : e = -1 := by grind
        grind
    obtain rfl : t = t' := by have : qf m t * (t' - t) = 0 := by grind
                              grind
    exact ⟨qf_inj ht (by grind), rfl⟩
  have m23 : ∀ q t q' t' e : α, 0 < q → 0 < q' → -1 < t → t < 1 → -1 < t' → t' < 1 → e * e = 1 → q = e * (q' * t) → q * t' = -(e * q') → False := by
    intro q t q' t' e q0 q0' a1 a2 b1 b2 he h1 h2
    have s1 := sq_lt a1 a2; have s2 := sq_lt b1 b2
    have p1 := OrderedRing.mul_pos q0' q0'; have p2 := OrderedRing.mul_pos q0 q0
    have k1 := OrderedRing.mul_lt_mul_of_pos_left s1 p1; have k2 := OrderedRing.mul_lt_mul_of_pos_left s2 p2
    have e1 : q * q = q' * q' * (t * t) := by rw [h1]; grind
    have e2 : q * q * (t' * t') = q' * q' := by grind
    grind
  have main : ∀ (k k' : Fin 4) (x y x' y' e : α), k ≤ k' → InOpen k x y → InOpen k' x' y' → e * e = 1 → e = 1 ∨ e = -1 →
      (Co.mul (za k x y) (zb k' x' y')).re = e * (Co.mul (za k' x' y') (zb k x y)).re →
      (Co.mul (za k x y) (zb k' x' y')).im = e * (Co.mul (za k' x' y') (zb k x y)).im → k = k' ∧ x = x' ∧ y = y' := by
    intro k k' x y x' y' e le h h' he he1 r1 r2
    match k, k' with
    | 0, 0 | 1, 1 =>
      have a := small (by decide) h; have b := small (by decide) h'
      simp only [za, zb, Co.mul] at r1 r2
      refine ⟨rfl, ?_, ?_⟩ <;> rcases he1 with rfl | rfl <;> grind
    | 0, 1 =>
      have a := small (.inl rfl) h; have b := small (.inr rfl) h'
      simp only [za, zb, Co.mul] at r1 r2
      exact (m01 _ _ _ _ a b e he (by grind)).elim
    | 0, 2 =>
      obtain ⟨a1, a2, a3, a4⟩ := small (.inl rfl) h; obtain ⟨b1, b2, b3, b4, b5, b6⟩ := big (.inl rfl) h'
      simp only [za, zb, Co.mul, q_eq] at r1 r2
      exact (m02 x y' _ e (by grind) a2 b5 he (by grind)).elim
    | 0, 3 =>
      obtain ⟨a1, a2, a3, a4⟩ := small (.inl rfl) h; obtain ⟨b1, b2, b3, b4, b5, b6⟩ := big (.inr rfl) h'
      simp only [za, zb, Co.mul, q_eq] at r1 r2
      exact (m02 y y' _ e a3 a4 b5 he (by grind)).elim
    | 1, 2 =>
      obtain ⟨a1, a2, a3, a4⟩ := small (.inr rfl) h; obtain ⟨b1, b2, b3, b4, b5, b6⟩ := big (.inl rfl) h'
      simp only [za, zb, Co.mul, q_eq] at r1 r2
      exact (m12 x _ e (by grind) a2 b4 b6 he (by grind)).elim
    | 1, 3 =>
      obtain ⟨a1, a2, a3, a4⟩ := small (.inr rfl) h; obtain ⟨b1, b2, b3, b4, b5, b6⟩ := big (.inr rfl) h'
      simp only [za, zb, Co.mul, q_eq] at r1 r2
      exact (m12 y _ (-e) a3 a4 b4 b6 (by grind) (by grind)).elim
    | 2, 2 | 3, 3 =>
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := big (by decide) h; obtain ⟨c1, c2, c3, c4, c5, c6⟩ := big (by decide) h'
      simp only [za, zb, Co.mul, q_eq] at r1 r2
      exact ⟨rfl, m22 _ _ _ _ e b1 b4 c4 he (by grind) (by grind)⟩
    | 2, 3 =>
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := big (.inl rfl) h; obtain ⟨c1, c2, c3, c4, c5, c6⟩ := big (.inr rfl) h'
      simp only [za, zb, Co.mul, q_eq] at r1 r2
      exact (m23 _ y _ y' e b4 c4 b2 b3 c2 c3 he (by grind) (by grind)).elim
    | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 => exact absurd le (by decide)
  obtain ⟨e, he, he1, r1, r2⟩ : ∃ e : α, e * e = 1 ∧ (e = 1 ∨ e = -1) ∧ (Co.mul (za k x y) (zb k' x' y')).re = e * (Co.mul (za k' x' y') (zb k x y)).re ∧
      (Co.mul (za k x y) (zb k' x' y')).im = e * (Co.mul (za k' x' y') (zb k x y)).im := by
    rcases H with H | H <;> rw [H]
    · exact ⟨1, by grind, .inl rfl, by grind, by grind⟩
    · exact ⟨-1, by grind, .inr rfl, by simp only [Co.mul]; grind, by simp only [Co.mul]; grind⟩
  by_cases c : k ≤ k'
  · exact main k k' x y x' y' e c h h' he he1 r1 r2
  · obtain ⟨a, b, d⟩ := main k' k x' y' x y e (by omega) h' h he he1 (by grind) (by grind); exact ⟨a.symm, b.symm, d.symm⟩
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
theorem Psi_neg (r3 : α) (a b : Co α) (c : Fin 3) : Psi r3 (neg a) b c = turn c * Psi r3 a b c := by
  unfold Psi; rw [show C r3 (neg a) b = C r3 a b by coords, show A r3 (neg a) b c = turn c * A r3 a b c by match c with | 0 | 1 | 2 => coords]
  simp only [Field.div_eq_mul_inv]; grind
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
/-- σ(z) = i/z̄ : (a,b) ↦ (i b̄, ā); on the sphere (X,Y,Z) ↦ (-Y, X, -Z) -/
theorem sph_sig (a b : Co α) : sph (imul (conj b)) (conj a) 0 = - sph a b 1 ∧ sph (imul (conj b)) (conj a) 1 = sph a b 0 ∧
    sph (imul (conj b)) (conj a) 2 = - sph a b 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [sph, imul, conj, Co.reConj, Field.div_eq_mul_inv]
    rw [show - -b.im * - -b.im + b.re * b.re + (a.re * a.re + -a.im * -a.im) = a.re * a.re + a.im * a.im + (b.re * b.re + b.im * b.im) by grind]; grind
theorem Psi_sig (r3 : α) (a b : Co α) (c : Fin 3) : Psi r3 (imul (conj b)) (conj a) c = quart (Psi r3 a b) c := by
  have e : C r3 (imul (conj b)) (conj a) = C r3 a b := by coords
  match c with
  | 0 => refine .trans ?_ (show -A r3 a b 1 / C r3 a b = _ by simp only [quart, Psi, Field.div_eq_mul_inv]; grind); unfold Psi; rw [e]; congr 1; coords
  | 1 => show _ / _ = _ / _; rw [e]; congr 1; coords
  | 2 => show _ / _ = _ / _; rw [e]; congr 1; coords
theorem corr_sig {p p' : Vec α} (h0 : p' 0 = - p 1) (h1 : p' 1 = p 0) (h2 : p' 2 = - p 2) (c : Fin 3) :
    U1 p' c = - quart (U1 p) c ∧ U2 p' c = quart (U2 p) c ∧ U3 p' c = - quart (U3 p) c := by
  match c with
  | 0 | 1 | 2 => refine ⟨?_, ?_, ?_⟩ <;> simp only [quart, U1, U2, U3, h0, h1, h2] <;> grind
def four (c : Co α) : Co α := c*c*c*c
theorem D_scale (r3 : α) (c a b : Co α) : D r3 (c*a) (c*b) = four c * D r3 a b := by
  apply ce <;> simp only [D, four, mre, mim, are, aim, sre, sim, Co.real] <;> grind
theorem Dst_scale (r3 : α) (c a b : Co α) : Dst r3 (c*a) (c*b) = four c * Dst r3 a b := by
  apply ce <;> simp only [Dst, four, mre, mim, are, aim, sre, sim, Co.real] <;> grind
theorem N_scale (c a b : Co α) (j : Fin 3) : N (c*a) (c*b) j = four c * N a b j := by
  match j with
  | 0 | 1 | 2 => apply ce <;> simp only [N, four, mre, mim, are, aim, sre, sim, Co.real, Co.i] <;> grind
theorem rc_scale (p u v : Co α) : Co.reConj (p*u) (p*v) = Co.reConj p p * Co.reConj u v := by
  simp only [Co.reConj, mre, mim]; grind
theorem rc_pos (c : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) : 0 < Co.reConj c c := by
  have := sqs c.re; have := sqs c.im; have : c.re * c.re ≠ 0 ∨ c.im * c.im ≠ 0 := by grind
  unfold Co.reConj; grind
theorem four_ne (c : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) : Co.reConj (four c) (four c) ≠ 0 := by
  have := pow_ps (rc_pos c h) 4
  rw [show Co.reConj (four c) (four c) = Co.reConj c c ^ 4 by simp only [four, Co.reConj, mre, mim]; grind]; grind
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
  have l : Co.reConj c c ≠ 0 := by have := rc_pos c h; grind
  funext j
  match j with | 0 | 1 | 2 => simp only [sph, rc_scale]; refine Eq.trans ?_ (cancel l); congr 1 <;> (try simp only [mre, mim, Co.reConj]) <;> grind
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
  obtain ⟨k1, k2, k3⟩ := Geo.corr_sig s0 s1 s2 c
  unfold Path; rw [Geo.Psi_sig, k1, k2, k3]
  match c with
  | 0 | 1 | 2 => simp only [Geo.quart]; grind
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
~~~~
