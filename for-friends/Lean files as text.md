# The Lean files as text

31 December 2026. For chats that cannot open `Lean check.zip`. AI-made, not reviewed by any mathematician.
These are the files that say what is claimed and that connect it with the geometry, copied unchanged. The zip holds the rest: the program inside Lean and the proof that its answers are right.

**What to check:** does `Spec.lean` describe the surface and the energy of the draft? Do the theorems in `Result.lean` and at the end of `Halfway.lean` say what the draft says they say, with every assumption visible as a hypothesis?

# FILE TRUST.md

~~~~text
# What Lean proves here, and what is trusted

31 December 2026, by Claude (AI). Not reviewed by any mathematician. Names refer to the files in `src/`.

| Step | Lean's kernel | Taken from outside Lean |
|---|---|---|
| No crease along the formula | yes, on the four rectangles of `Spec.lean` (`path_energy`) | that the partial derivatives exist (`PartialsOf`) |
| The four rectangles are half of the sphere, and the other half is its half turn | yes (`chart_cover`, `chart_unique`, `path_half`) | that this makes the whole surface an immersion |
| The energy is below 16π after the halfway moment | yes, the whole computation included (`path_energy`) | calculus (`IsInt`, `Energy`, `Analysis`, `NegDeriv`, `rt`, π ≥ 3.14159265) |
| What is added up is H² dA | yes (`integrand_is_H2dA`) | - |
| Mirror half, both ends, four sheets meeting halfway | yes (`path_mirror`, `path_ends`, `flip_four_sheets`) | that the energy ignores a turn and a relabelling (`turn`, `relabel`) |
| The halfway surface costs 16π | the algebra: C > 0, no crease on the z-plane, H² dA = Δ log C dx dy, C has degree 8 with top part (3/16)²\|z\|⁸ (`Halfway.lean`) | the integral of Δ log C over the plane (`flux`), and that the plane carries the whole energy (`plane`) |
| Four sheets through a point cost 16π | no | Li and Yau 1982 (`liYau`) |
| Every eversion has such a moment | no | Max and Banchoff, Hughes, Nowik, and a limit argument (`hughes`) |

**Axioms.** `propext`, `Classical.choice`, `Quot.sound`, Lean's three standard ones. `check.sh` prints them. No `sorry`, no compiled code.
**Software trusted.** Lean's kernel, and the GMP library to which it hands multiplications of large whole numbers. The finished proof was also given to nanoda, a checker written separately from Lean's kernel. It accepted it, with the same three axioms (18 minutes on four cores).

## The hypotheses of `price_is_16pi_from_flux`
This is the final theorem (`Halfway.lean`). `price_is_16pi` (`Result.lean`) is the same with one hypothesis `half`, the value 16π itself, in place of `q`, `plane` and `flux`.
| Name | Content | Where it is justified |
|---|---|---|
| `r3`, `t`, `u`, `rt`, `hpi` | √3, √(2-√3), √(2+√3) and t^(-5/2) exist; π ≥ 3.14159265 | textbook |
| `hJ : IsInt K J` | an integral over the square: linear, monotone, right on u^i v^j, additive under halving | textbook (Riemann integral of continuous functions) |
| `d`, `e : PartialsOf` | the partial derivatives exist on the closed rectangles | quotients of polynomials with nonzero denominator |
| `mvt : NegDeriv` | negative derivative on [a,b] gives f(b) < f(a) | mean value theorem; true for the reals, false in some other ordered fields |
| `energy` | the energy is the integral of the integrand; at (1, s), 0 ≤ s ≤ 1, its first two derivatives in time exist, the second is the integral of the second derivative, and the first is 0 at s = 0 | differentiation under the integral; the energy is the same at -s and s |
| `turn`, `relabel` | the energy ignores a quarter turn of space and a relabelling of the sphere | the energy is defined by the shape alone |
| `q : PlanePartials` | the partial derivatives of the halfway surface exist in the z-plane | quotients of polynomials with positive denominator |
| `plane` | if the halfway surface has no crease over the z-plane, its energy is the integral of H² dA over that plane | the plane is the sphere without one point |
| `flux : LogFlux` | a positive polynomial f in x, y with top part k(x²+y²)^m, k > 0: the integral of Δ log f over the plane is 4πm | divergence theorem on a large disc (paper, end of Lemma 3.3) |
| `reg` | the immersion statement makes the path a regular homotopy (`Regular`, and the energy `E` of a general surface, are not defined in Lean) | paper, Lemma 4.3 |
| `hughes` | every eversion has four sheets through a point at some time | paper, Section 5: the published theorem and Lemma 5.6 |
| `liYau` | that costs at least 16π | Li and Yau 1982, Theorem 6 |
~~~~

# FILE Spec.lean

~~~~text
/- What is claimed, in ordinary notation over an arbitrary ordered field α (the reals are an instance).
   Nothing in this file mentions the checker. -/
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

/-- W is the energy: the integral of the density h = H² dA -/
structure Energy {r3 : α} {F : Fin 4 → α → α → α → Vec α} (d : PartialsOf r3 F) (rt : α → α) (J : (α → α → α) → α) (K : (α → α → α) → Prop) (W : α → α) : Prop where
  k0 : ∀ k s, 0 ≤ s → s ≤ 1 → K (pull k fun x y => h d k s x y rt)
  W_eq : ∀ s, 0 ≤ s → s ≤ 1 → W s = total J fun k x y => h d k s x y rt
/-- The calculus taken from paper, for a family of immersions: the energy W has a first and a second derivative W1, W2 in s, W2 is the integral of the
    second s-derivative h2 of h (continuity, differentiation under the integral sign), and W1(0) = 0 (because the energy at -s is the energy at s,
    see `path_mirror`). At s = 0 and s = 1 the derivatives are two-sided: the surfaces are defined for all s and stay immersed for s slightly outside [0,1]. -/
structure Analysis {r3 : α} {F : Fin 4 → α → α → α → Vec α} (d : PartialsOf r3 F) (rt : α → α) (J : (α → α → α) → α) (K : (α → α → α) → Prop) (W W1 W2 : α → α) where
  h1 : Fin 4 → α → α → α → α
  h2 : Fin 4 → α → α → α → α
  d1 : ∀ k s x y, 0 ≤ s → s ≤ 1 → InRect k x y → HasD (fun t => h d k t x y rt) (h1 k s x y) s
  d2 : ∀ k s x y, 0 ≤ s → s ≤ 1 → InRect k x y → HasD (fun t => h1 k t x y) (h2 k s x y) s
  k2 : ∀ k s, 0 ≤ s → s ≤ 1 → K (pull k (h2 k s))
  W2_eq : ∀ s, 0 ≤ s → s ≤ 1 → W2 s = total J fun k => h2 k s
  dW : ∀ s, 0 ≤ s → s ≤ 1 → HasD W (W1 s) s
  dW1 : ∀ s, 0 ≤ s → s ≤ 1 → HasD W1 (W2 s) s
  crit : W1 0 = 0
/-- Textbook consequence of the mean value theorem: a function with negative derivative on [a,b] is smaller at b than at a.
    True for the reals; together with roots, the integral and `Analysis` it is what is used about the reals beyond the axioms of an ordered field. -/
def NegDeriv (α : Type w) [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] : Prop :=
  ∀ (f f' : α → α) (a b : α), a < b → (∀ s, a ≤ s → s ≤ b → HasD f (f' s) s ∧ f' s < 0) → f b < f a
end Spec
~~~~

# FILE Result.lean

~~~~text
/- THE FINAL THEOREMS. Every bit of arithmetic is checked by Lean's kernel (no compiled code). -/
import Join
import Part1
import Part2
import Part3
import Part4
section
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
namespace Cert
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
/-! ## the ends and the middle, and the symmetry that gives the other half -/
def conj (a : Co α) : Co α := ⟨a.re, -a.im⟩
def imul (a : Co α) : Co α := ⟨-a.im, a.re⟩
/-- the quarter turn R(x1,x2,x3) = (-x2, x1, x3) -/
def quart (p : Vec α) : Vec α
  | 0 => - p 1
  | 1 => p 0
  | 2 => p 2
/-- σ(z) = i/z̄ : (a,b) ↦ (i b̄, ā); on the sphere (X,Y,Z) ↦ (-Y, X, -Z) -/
theorem sph_sig (a b : Co α) : sph (imul (conj b)) (conj a) 0 = - sph a b 1 ∧ sph (imul (conj b)) (conj a) 1 = sph a b 0 ∧ sph (imul (conj b)) (conj a) 2 = - sph a b 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [sph, imul, conj, Co.reConj, Field.div_eq_mul_inv]
    rw [show - -b.im * - -b.im + b.re * b.re + (a.re * a.re + -a.im * -a.im) = a.re * a.re + a.im * a.im + (b.re * b.re + b.im * b.im) by grind]; grind
theorem D_sig (r3 : α) (a b : Co α) : D r3 (imul (conj b)) (conj a) = neg (conj (D r3 a b)) := by
  apply co_ext <;> simp only [D, neg, imul, conj, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real] <;> grind
theorem Dst_sig (r3 : α) (a b : Co α) : Dst r3 (imul (conj b)) (conj a) = neg (conj (Dst r3 a b)) := by
  apply co_ext <;> simp only [Dst, neg, imul, conj, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real] <;> grind
theorem N_sig (a b : Co α) : N (imul (conj b)) (conj a) 0 = conj (N a b 1) ∧ N (imul (conj b)) (conj a) 1 = neg (conj (N a b 0)) ∧
    N (imul (conj b)) (conj a) 2 = neg (conj (N a b 2)) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply co_ext <;> simp only [N, neg, imul, conj, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real, Co.i] <;> grind
theorem C_sig (r3 : α) (a b : Co α) : C r3 (imul (conj b)) (conj a) = C r3 a b := by
  obtain ⟨n0, n1, n2⟩ := N_sig a b
  unfold C; rw [n0, n1, n2, D_sig, Dst_sig]; simp only [neg, conj, Co.reConj]; grind
theorem Psi_sig (r3 : α) (a b : Co α) (c : Fin 3) : Psi r3 (imul (conj b)) (conj a) c = quart (Psi r3 a b) c := by
  obtain ⟨n0, n1, n2⟩ := N_sig a b
  match c with
  | 0 => simp only [quart]; unfold Psi; rw [C_sig]; simp only [Field.div_eq_mul_inv, A]; rw [n0, D_sig]; simp only [neg, conj, Co.reConj]; grind
  | 1 => simp only [quart]; unfold Psi; rw [C_sig]; simp only [Field.div_eq_mul_inv, A]; rw [n1, D_sig]; simp only [neg, conj, Co.reConj]; grind
  | 2 => simp only [quart]; unfold Psi; rw [C_sig]; simp only [Field.div_eq_mul_inv, A]; rw [n2, D_sig]; simp only [neg, conj, Co.reConj]; grind
theorem corr_sig {p p' : Vec α} (h0 : p' 0 = - p 1) (h1 : p' 1 = p 0) (h2 : p' 2 = - p 2) (c : Fin 3) :
    U1 p' c = - quart (U1 p) c ∧ U2 p' c = quart (U2 p) c ∧ U3 p' c = - quart (U3 p) c := by
  match c with
  | 0 | 1 | 2 => refine ⟨?_, ?_, ?_⟩ <;> simp only [quart, U1, U2, U3, h0, h1, h2] <;> grind
end Cert
/-- the vectors Re N(z) and Im N(z), which span the tangent plane of Psi at a zero of D (paper, proof that Psi is an immersion) -/
def reN (z : Co α) : Vec α := fun c => (N z (Co.real 1) c).re
def imN (z : Co α) : Vec α := fun c => (N z (Co.real 1) c).im

/-- real zeros: z = t with t² = 2 - √3. The point of the sphere is p = (X, 0, √3/3) with X² = 2/3, and p itself is normal to the sheet. -/
theorem zero_real (r3 t : α) (h3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (ht : t ^ 2 = 2 - r3) :
    D r3 ⟨t, 0⟩ (Co.real 1) = ⟨0, 0⟩ ∧ (sph ⟨t, 0⟩ (Co.real 1) 0) ^ 2 = 2/3 ∧ sph ⟨t, 0⟩ (Co.real 1) 1 = 0 ∧ sph ⟨t, 0⟩ (Co.real 1) 2 = r3 / 3 ∧
    dot (sph ⟨t, 0⟩ (Co.real 1)) (reN ⟨t, 0⟩) = 0 ∧ dot (sph ⟨t, 0⟩ (Co.real 1)) (imN ⟨t, 0⟩) = 0 := by
  obtain ⟨_, h3⟩ := h3
  have k : (3 - r3) * ((3 + r3) / 6) = 1 := by grind
  have d : t * t + 0 * 0 + (1 * 1 + 0 * 0) = 3 - r3 := by grind
  have i : (3 - r3)⁻¹ = (3 + r3) / 6 := by
    have : (3 - r3) ≠ 0 := by intro e; rw [e] at k; grind
    have := Field.mul_inv_cancel this; grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Cert.co_ext <;> simp only [D, Cert.mul_re, Cert.mul_im, Cert.add_re, Cert.add_im, Cert.sub_re, Cert.sub_im, Co.real] <;> grind
  all_goals simp only [dot, sph, reN, imN, N, Co.reConj, Co.real, Co.i, Cert.mul_re, Cert.mul_im, Cert.add_re, Cert.add_im, Cert.sub_re, Cert.sub_im, d, Field.div_eq_mul_inv, i]
  all_goals grind

/-- imaginary zeros: z = i t with t² = 2 + √3. The point is p = (0, Y, -√3/3) with Y² = 2/3, and (0, Y, √3/3) is normal to the sheet. -/
theorem zero_imag (r3 t : α) (h3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (ht : t ^ 2 = 2 + r3) :
    D r3 ⟨0, t⟩ (Co.real 1) = ⟨0, 0⟩ ∧ sph ⟨0, t⟩ (Co.real 1) 0 = 0 ∧ (sph ⟨0, t⟩ (Co.real 1) 1) ^ 2 = 2/3 ∧ sph ⟨0, t⟩ (Co.real 1) 2 = -(r3 / 3) ∧
    (sph ⟨0, t⟩ (Co.real 1) 1) * reN ⟨0, t⟩ 1 + r3 / 3 * reN ⟨0, t⟩ 2 = 0 ∧ (sph ⟨0, t⟩ (Co.real 1) 1) * imN ⟨0, t⟩ 1 + r3 / 3 * imN ⟨0, t⟩ 2 = 0 := by
  obtain ⟨_, h3⟩ := h3
  have k : (3 + r3) * ((3 - r3) / 6) = 1 := by grind
  have d : 0 * 0 + t * t + (1 * 1 + 0 * 0) = 3 + r3 := by grind
  have i : (3 + r3)⁻¹ = (3 - r3) / 6 := by
    have : (3 + r3) ≠ 0 := by intro e; rw [e] at k; grind
    have := Field.mul_inv_cancel this; grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Cert.co_ext <;> simp only [D, Cert.mul_re, Cert.mul_im, Cert.add_re, Cert.add_im, Cert.sub_re, Cert.sub_im, Co.real] <;> grind
  all_goals simp only [dot, sph, reN, imN, N, Co.reConj, Co.real, Co.i, Cert.mul_re, Cert.mul_im, Cert.add_re, Cert.add_im, Cert.sub_re, Cert.sub_im, d, Field.div_eq_mul_inv, i]
  all_goals grind
end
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
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-- From the halfway surface (1,0) to (1,1), and from there to the round sphere (0,1): all surfaces are immersions, and the energy is below that of
    the halfway surface or at most 15.999 π. W s and V s are the energies of the surfaces at (1,s) and (s,1). -/
theorem path_energy
    (r3 pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : PartialsOf r3 (O r3 0)) (e : PartialsOf r3 (O r3 1)) (W V W1 W2 : α → α)
    (mvt : NegDeriv α)
    (energy : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s ∧ Immersed e s) → Energy d rt J K W ∧ Energy e rt J K V ∧ Nonempty (Analysis d rt J K W W1 W2)) :
    (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s ∧ Immersed e s) ∧
    (∀ s, 0 < s → s ≤ 1 → W s < W 0 ∨ W s ≤ 15999 / 1000 * pi) ∧
    (∀ s, 0 ≤ s → s ≤ 1 → V s ≤ 15999 / 1000 * pi) :=
  Cert.path_core Cert.chainA Cert.chainB Cert.chainC (by decide) (by decide) (by decide) r3 pi hr3 hpi rt hrt K J hJ d e W V W1 W2 mvt energy

/-- (1,0) is the halfway surface, (0,1) the round sphere (Y, X, -Z), and (0,-1) the same sphere with every point sent to its opposite -/
theorem path_ends (r3 : α) (a b : Co α) (c : Fin 3) :
    Path r3 1 0 a b c = Psi r3 a b c ∧ Path r3 0 1 a b c = U3 (sph a b) c ∧ Path r3 0 (-1) a b c = - U3 (sph a b) c := by
  unfold Path; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- negative times: the surface at (u,-v) at the point i/conj(z) is the surface at (u,v) at z, turned by 90 degrees about the axis:
    quart (x,y,z) = (-y,x,z); conj and imul are conjugation and multiplication by i -/
theorem path_mirror (r3 u v : α) (a b : Co α) (c : Fin 3) :
    Path r3 u (-v) (Cert.imul (Cert.conj b)) (Cert.conj a) c = Cert.quart (Path r3 u v a b) c := by
  obtain ⟨s0, s1, s2⟩ := Cert.sph_sig a b
  obtain ⟨k1, k2, k3⟩ := Cert.corr_sig s0 s1 s2 c
  unfold Path; rw [Cert.Psi_sig, k1, k2, k3]
  match c with
  | 0 | 1 | 2 => simp only [Cert.quart]; grind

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

/-- At s = 0 four sheets of the flip pass through the origin. t and u are the square roots of 2 - √3 and 2 + √3. -/
theorem flip_four_sheets (r3 t u : α) (h3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (ht : t ^ 2 = 2 - r3) (hu : u ^ 2 = 2 + r3) :
    FourSheets (flipAt r3 0) := by
  have pr : t ^ 2 * u ^ 2 = 1 := by have := h3.2; grind
  have t0 : t ≠ 0 := by intro e; rw [e] at pr; grind
  have u0 : u ≠ 0 := by intro e; rw [e] at pr; grind
  have a := psi_origin r3 _ _ (zero_real r3 t h3 ht).1
  have b := psi_origin r3 _ _ (zero_real r3 (-t) h3 (by grind)).1
  have c := psi_origin r3 _ _ (zero_imag r3 u h3 hu).1
  have d := psi_origin r3 _ _ (zero_imag r3 (-u) h3 (by grind)).1
  refine ⟨(⟨t, 0⟩, Co.real 1), (⟨-t, 0⟩, Co.real 1), (⟨0, u⟩, Co.real 1), (⟨0, -u⟩, Co.real 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_7 => exact a.trans b.symm
  case refine_8 => exact a.trans c.symm
  case refine_9 => exact a.trans d.symm
  all_goals
    intro e
    have e1 := congrArg Co.re e
    have e2 := congrArg Co.im e
    simp only [Cert.mul_re, Cert.mul_im, Co.real] at e1 e2
    grind

/-- THE CLAIM. E f is the energy of the surface f; `Regular p`: p is a regular homotopy (a C¹-continuous path of smooth immersions of the sphere).
    Hypotheses about the energy: `turn`, `relabel` (it ignores a quarter turn of space and the relabelling z ↦ i/conj z of the sphere),
    `half` (the halfway surface costs 16π; paper, Section 3), `energy` (calculus, as in `path_energy`).
    Hypotheses from topology and geometry: `reg` (Lean's immersion statement gives a regular homotopy), `hughes` (every eversion has four sheets
    meeting at some time; paper, Section 5), `liYau` (that costs 16π; Li and Yau 1982).
    Conclusions: the flip is an eversion; it costs at most 16π, and 16π only at s = 0, where four sheets meet; no eversion has a lower peak. -/
theorem price_is_16pi
    (r3 t u pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (ht : t ^ 2 = 2 - r3) (hu : u ^ 2 = 2 + r3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : PartialsOf r3 (O r3 0)) (e : PartialsOf r3 (O r3 1)) (E : Surf α → α) (W1 W2 : α → α)
    (mvt : NegDeriv α)
    (energy : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s ∧ Immersed e s) →
      Energy d rt J K (fun s => E (Path r3 1 s)) ∧ Energy e rt J K (fun s => E (Path r3 s 1)) ∧ Nonempty (Analysis d rt J K (fun s => E (Path r3 1 s)) W1 W2))
    (turn : ∀ f, E (fun a b => Cert.quart (f a b)) = E f)
    (relabel : ∀ f, E (fun a b => f (Cert.imul (Cert.conj b)) (Cert.conj a)) = E f)
    (half : E (fun a b => Psi r3 a b) = 16 * pi)
    (Regular : (α → Surf α) → Prop)
    (reg : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s ∧ Immersed e s) → Regular (flipAt r3))
    (hughes : ∀ p, Regular p → OppositeEnds p → ∃ s, -1 ≤ s ∧ s ≤ 1 ∧ FourSheets (p s))
    (liYau : ∀ p s, Regular p → -1 ≤ s → s ≤ 1 → FourSheets (p s) → 16 * pi ≤ E (p s)) :
    (Regular (flipAt r3) ∧ OppositeEnds (flipAt r3)) ∧
    (∀ s, -1 ≤ s → s ≤ 1 → E (flipAt r3 s) ≤ 16 * pi ∧ (E (flipAt r3 s) = 16 * pi ↔ s = 0)) ∧
    FourSheets (flipAt r3 0) ∧
    (∀ p, Regular p → OppositeEnds p → ∀ b, (∀ s, -1 ≤ s → s ≤ 1 → E (p s) ≤ b) → 16 * pi ≤ b) := by
  have o := OrderedRing.zero_lt_one (R := α)
  have mirror : ∀ u v, E (Path r3 u (-v)) = E (Path r3 u v) := fun u v => by
    rw [← relabel (Path r3 u (-v)), ← turn (Path r3 u v)]
    congr 1; funext a b c; exact path_mirror r3 u v a b c
  have h0 : E (Path r3 1 0) = 16 * pi := by
    rw [← half]; congr 1; funext a b c; exact (path_ends r3 a b c).1
  obtain ⟨imm, low, last⟩ := path_energy r3 pi hr3 hpi rt hrt K J hJ d e _ _ W1 W2 mvt energy
  have key : ∀ s, 0 ≤ s → s ≤ 1 → E (flipAt r3 s) ≤ 16 * pi ∧ (E (flipAt r3 s) = 16 * pi ↔ s = 0) := fun s s0 s1 => by
    by_cases z : s = 0
    · subst z; unfold flipAt; rw [corner_0]; exact ⟨by grind, by grind⟩
    · unfold flipAt corner; rw [ite_eq_right (by grind)]
      by_cases c : 2 * s ≤ 1
      · rw [ite_eq_left c]; have := low (2 * s) (by grind) c; constructor <;> grind
      · rw [ite_eq_right c]; have := last (2 - 2 * s) (by grind) (by grind); constructor <;> grind
  refine ⟨⟨reg imm, flip_opposite_ends r3⟩, fun s a b => ?_, flip_four_sheets r3 t u hr3 ht hu, fun p rp ep b hb => ?_⟩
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
#print axioms path_energy
#print axioms price_is_16pi
~~~~

# FILE Halfway.lean

~~~~text
/- The halfway surface costs 16π. The theorems of Result.lean take this as the hypothesis `half`; here it is replaced by two more general statements,
   the hypotheses `plane` and `flux` of `price_is_16pi_from_flux` below.
   Over the z-plane, z = x + iy, the surface is Ψ = A/C with polynomials A, C. Lean checks: C > 0, Ψ is an immersion, H² dA = Δ log C dx dy, and C is a
   polynomial with top part (3/16)² |z|⁸. The rest is the divergence theorem: the integral of Δ log C over the plane is 2π · 8 = 16π. -/
import Result
open Lean Lean.Grind Std Spec
universe w
namespace Half
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-! ## Polynomials and identities
Each of D0, S0, N0, Q, A0, C0 is a function of z = x + iy; the suffixes 1, x, y, L stand for the complex derivative, ∂/∂x, ∂/∂y and the Laplacian. -/
/-- the point z = x + iy of the plane -/
def zz (x y : α) : Co α := ⟨x, y⟩
/-- one half, and the height 3/16. The identities i1 to j7 use only 2·e2 = 1 and nothing about hh -/
def e2 : α := 1/2
def hh : α := 3/16
theorem two_e2 : 2 * (e2 : α) = 1 := by unfold e2; grind
def one : Co α := ⟨1, 0⟩
def R (a b : Co α) : α := Co.reConj a b
def I (a : Co α) : Co α := ⟨-a.im, a.re⟩
def D0 (r x y : α) : Co α := ⟨(x^2-y^2)^2 - (2*x*y)^2 + 2*r*(x^2-y^2) - 1, 4*(x^2-y^2)*x*y + 4*r*x*y⟩
def D1 (r x y : α) : Co α := ⟨4*(x^3-3*x*y^2) + 4*r*x, 4*(3*x^2*y-y^3) + 4*r*y⟩
def D2 (r x y : α) : Co α := ⟨12*(x^2-y^2) + 4*r, 24*x*y⟩
def S0 (r x y : α) : Co α := ⟨(x^2-y^2)^2 - (2*x*y)^2 - 2*r*(x^2-y^2) - 1, 4*(x^2-y^2)*x*y - 4*r*x*y⟩
def S1 (r x y : α) : Co α := ⟨4*(x^3-3*x*y^2) - 4*r*x, 4*(3*x^2*y-y^3) - 4*r*y⟩
def N0 (x y : α) : Fin 3 → Co α
  | 0 => ⟨-(3*x^2*y-y^3-y), x^3-3*x*y^2-x⟩
  | 1 => ⟨x^3-3*x*y^2+x, 3*x^2*y-y^3+y⟩
  | 2 => ⟨-(2*(x^2-y^2)*x*y), ((x^2-y^2)^2 - (2*x*y)^2 + 1)*e2⟩
def N1 (x y : α) : Fin 3 → Co α
  | 0 => ⟨-(6*x*y), 3*(x^2-y^2)-1⟩
  | 1 => ⟨3*(x^2-y^2)+1, 6*x*y⟩
  | 2 => ⟨-(2*(3*x^2*y-y^3)), 2*(x^3-3*x*y^2)⟩
def Q (r x y : α) : α := R (D0 r x y) (D0 r x y)
def Qx (r x y : α) : α := 2 * R (D1 r x y) (D0 r x y)
def Qy (r x y : α) : α := 2 * R (I (D1 r x y)) (D0 r x y)
def QL (r x y : α) : α := 4 * R (D1 r x y) (D1 r x y)
def e3 : Fin 3 → α | 0 => 0 | 1 => 0 | 2 => hh
def A0 (r x y : α) (j : Fin 3) : α := R (N0 x y j) (D0 r x y) + e3 j * Q r x y
def Ax (r x y : α) (j : Fin 3) : α := R (N1 x y j) (D0 r x y) + R (N0 x y j) (D1 r x y) + e3 j * Qx r x y
def Ay (r x y : α) (j : Fin 3) : α := R (I (N1 x y j)) (D0 r x y) + R (N0 x y j) (I (D1 r x y)) + e3 j * Qy r x y
def AL (r x y : α) (j : Fin 3) : α := 4 * R (N1 x y j) (D1 r x y) + e3 j * QL r x y
def C0 (r x y : α) : α := e2*(R (N0 x y 0) (N0 x y 0) + R (N0 x y 1) (N0 x y 1) + R (N0 x y 2) (N0 x y 2)) - e2^3 * R (S0 r x y) (D0 r x y)
  + 2*hh * R (N0 x y 2) (D0 r x y) + hh^2 * Q r x y
def Cx (r x y : α) : α := R (N1 x y 0) (N0 x y 0) + R (N1 x y 1) (N0 x y 1) + R (N1 x y 2) (N0 x y 2)
  - e2^3 * (R (S1 r x y) (D0 r x y) + R (S0 r x y) (D1 r x y)) + 2*hh * (R (N1 x y 2) (D0 r x y) + R (N0 x y 2) (D1 r x y)) + hh^2 * Qx r x y
def Cy (r x y : α) : α := R (I (N1 x y 0)) (N0 x y 0) + R (I (N1 x y 1)) (N0 x y 1) + R (I (N1 x y 2)) (N0 x y 2)
  - e2^3 * (R (I (S1 r x y)) (D0 r x y) + R (S0 r x y) (I (D1 r x y))) + 2*hh * (R (I (N1 x y 2)) (D0 r x y) + R (N0 x y 2) (I (D1 r x y))) + hh^2 * Qy r x y
def CL (r x y : α) : α := 2*(R (N1 x y 0) (N1 x y 0) + R (N1 x y 1) (N1 x y 1) + R (N1 x y 2) (N1 x y 2))
  - e2 * R (S1 r x y) (D1 r x y) + 8*hh * R (N1 x y 2) (D1 r x y) + hh^2 * QL r x y
/-- p = √3 z² + 1, q = z(z² - √3); the normal of X is V/S and its support function is B/S -/
def p (r x y : α) : Co α := ⟨r*(x^2-y^2) + 1, 2*r*x*y⟩
def q (r x y : α) : Co α := ⟨x^3-3*x*y^2 - r*x, 3*x^2*y-y^3 - r*y⟩
def S (r x y : α) : α := R (p r x y) (p r x y) + R (q r x y) (q r x y)
def V (r x y : α) : Fin 3 → α
  | 0 => 2 * R (q r x y) (p r x y)
  | 1 => 2 * R (q r x y) (I (p r x y))
  | 2 => R (q r x y) (q r x y) - R (p r x y) (p r x y)
def B (r x y : α) : α := hh * V r x y 2 + 2*r*x*y*(1 + x^2 + y^2)

macro "un" : tactic => `(tactic| simp only [dot, A0, Ax, Ay, AL, C0, Cx, Cy, CL, Q, Qx, Qy, QL, S, V, B, p, q, e3, N0, N1, D0, D1, D2, S0, S1, I, R, Co.reConj])
variable (r x y : α) (h : r^2 = 3)
include h
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
/- V/S is the unit normal of X = A/Q, S/Q its conformal factor, B/S its distance function X·n. All of it as polynomial identities. -/
theorem i1 : dot (V r x y) (V r x y) = S r x y ^ 2 := by
  have t := two_e2 (α := α); un; generalize (e2 : α) = e at *; generalize (hh : α) = k at *; grind
theorem i2 : dot (V r x y) (A0 r x y) = Q r x y * B r x y := by
  have t := two_e2 (α := α); un; generalize (e2 : α) = e at *; generalize (hh : α) = k at *; grind
theorem i3 : dot (V r x y) (Ax r x y) = B r x y * Qx r x y := by
  have t := two_e2 (α := α); un; generalize (e2 : α) = e at *; generalize (hh : α) = k at *; grind
theorem i4 : dot (V r x y) (Ay r x y) = B r x y * Qy r x y := by
  have t := two_e2 (α := α); un; generalize (e2 : α) = e at *; generalize (hh : α) = k at *; grind
theorem i5 : dot (V r x y) (AL r x y) = B r x y * QL r x y := by
  have t := two_e2 (α := α); un; generalize (e2 : α) = e at *; generalize (hh : α) = k at *; grind
theorem j0 : dot (A0 r x y) (A0 r x y) = Q r x y * C0 r x y := by
  have t := two_e2 (α := α); un; generalize (e2 : α) = e at *; generalize (hh : α) = k at *; grind
theorem j1 : dot (Ax r x y) (Ax r x y) = Cx r x y * Qx r x y + S r x y ^ 2 := by
  have t := two_e2 (α := α); un; generalize (e2 : α) = e at *; generalize (hh : α) = k at *; grind
theorem j2 : dot (Ay r x y) (Ay r x y) = Cy r x y * Qy r x y + S r x y ^ 2 := by
  have t := two_e2 (α := α); un; generalize (e2 : α) = e at *; generalize (hh : α) = k at *; grind
theorem j3 : 2 * dot (Ax r x y) (Ay r x y) = Cx r x y * Qy r x y + Cy r x y * Qx r x y := by
  have t := two_e2 (α := α); un; generalize (e2 : α) = e at *; generalize (hh : α) = k at *; grind
theorem j4 : C0 r x y * CL r x y = Cx r x y ^ 2 + Cy r x y ^ 2 + 4 * B r x y ^ 2 := by
  have t := two_e2 (α := α); un; generalize (e2 : α) = e at *; generalize (hh : α) = k at *; grind (ringSteps := 10000000)
theorem j5 : 2 * dot (A0 r x y) (Ax r x y) = Qx r x y * C0 r x y + Q r x y * Cx r x y := by
  have t := two_e2 (α := α); un; generalize (e2 : α) = e at *; generalize (hh : α) = k at *; grind
theorem j6 : 2 * dot (A0 r x y) (Ay r x y) = Qy r x y * C0 r x y + Q r x y * Cy r x y := by
  have t := two_e2 (α := α); un; generalize (e2 : α) = e at *; generalize (hh : α) = k at *; grind
theorem j7 : 2 * dot (A0 r x y) (AL r x y) = QL r x y * C0 r x y + Q r x y * CL r x y - 4 * S r x y ^ 2 := by
  have t := two_e2 (α := α); un; generalize (e2 : α) = e at *; generalize (hh : α) = k at *; grind

omit h in
theorem sq2 {a b : α} (k : a*a + b*b ≤ 0) : a = 0 ∧ b = 0 := by
  have := Cert.sqs a; have := Cert.sqs b
  constructor
  · have : a*a = 0 := by grind
    grind
  · have : b*b = 0 := by grind
    grind
theorem Spos : 0 < S r x y := by
  have e : ∀ a : Co α, 0 ≤ R a a := fun a => by have := Cert.sqs a.re; have := Cert.sqs a.im; unfold R Co.reConj; grind
  have a := e (p r x y); have b := e (q r x y)
  by_cases c : 0 < S r x y
  · exact c
  have c1 : R (p r x y) (p r x y) ≤ 0 := by unfold S at c; grind
  have c2 : R (q r x y) (q r x y) ≤ 0 := by unfold S at c; grind
  obtain ⟨p1, p2⟩ := sq2 c1
  obtain ⟨q1, q2⟩ := sq2 c2
  simp only [p, q] at p1 p2 q1 q2
  have v : x * y = 0 := by grind
  have u : 3 * (x^2-y^2) = - r := by grind
  have q1' : x * (x^2 - 3*y^2 - r) = 0 := by grind
  have q2' : y * (3*x^2 - y^2 - r) = 0 := by grind
  exfalso
  by_cases x0 : x = 0
  · subst x0
    have : y * r = 0 := by grind
    have : y = 0 := by grind
    subst this; grind
  · have y0 : y = 0 := by grind
    subst y0
    have : x * r = 0 := by grind
    grind
omit h in
/-- if Re(i(c - z) D̄) = Re((c + z) D̄) = 0 then |c|²|D|² = |z|²|D|² -/
theorem mod_eq {a b x y d f : α} (h1 : -(b-y)*d + (a-x)*f = 0) (h2 : (a+x)*d + (b+y)*f = 0) : (a*a + b*b - x*x - y*y) * (d*d + f*f) = 0 := by grind
theorem Cpos : 0 < C0 r x y := by
  have hQ : 0 ≤ Q r x y := by
    have := Cert.sqs (D0 r x y).re; have := Cert.sqs (D0 r x y).im; unfold Q R Co.reConj; grind
  have two := two_e2 (α := α)
  by_cases c : 0 < C0 r x y
  · exact c
  exfalso
  by_cases q0 : Q r x y ≤ 0
  · obtain ⟨d1, d2⟩ := sq2 q0
    have Q0 : Q r x y = 0 := by grind
    have s0 : R (S0 r x y) (D0 r x y) = 0 := by unfold R Co.reConj; rw [d1, d2]; grind
    have n0 : R (N0 x y 2) (D0 r x y) = 0 := by unfold R Co.reConj; rw [d1, d2]; grind
    unfold C0 at c; rw [s0, n0, Q0] at c
    have e : ∀ a : Co α, 0 ≤ R a a := fun a => by have := Cert.sqs a.re; have := Cert.sqs a.im; unfold R Co.reConj; grind
    have a0 := e (N0 x y 0); have a1 := e (N0 x y 1); have a2 := e (N0 x y 2)
    obtain ⟨u1, u2⟩ := sq2 (show R (N0 x y 0) (N0 x y 0) ≤ 0 by unfold e2 at *; grind)
    obtain ⟨v1, v2⟩ := sq2 (show R (N0 x y 1) (N0 x y 1) ≤ 0 by unfold e2 at *; grind)
    simp only [N0] at u1 u2 v1 v2
    have x0 : x = 0 := by grind
    have y0 : y = 0 := by grind
    simp only [D0] at d1; subst x0; subst y0; grind
  · have aa := j0 r x y h
    have hC : 0 ≤ Q r x y * -C0 r x y := Cert.mul_nn hQ (by grind)
    have s0 := Cert.sqs (A0 r x y 0); have s1 := Cert.sqs (A0 r x y 1); have s2 := Cert.sqs (A0 r x y 2)
    unfold dot at aa
    have z0 : A0 r x y 0 = 0 := (sq2 (b := 0) (by grind)).1
    have z1 : A0 r x y 1 = 0 := (sq2 (b := 0) (by grind)).1
    have z2 : A0 r x y 2 = 0 := (sq2 (b := 0) (by grind)).1
    have m := mod_eq (a := x^3-3*x*y^2) (b := 3*x^2*y-y^3) (x := x) (y := y) (d := (D0 r x y).re) (f := (D0 r x y).im)
      (by simp only [A0, e3, R, Co.reConj, N0] at z0; grind) (by simp only [A0, e3, R, Co.reConj, N0] at z1; grind)
    have qn : (D0 r x y).re*(D0 r x y).re + (D0 r x y).im*(D0 r x y).im ≠ 0 := by intro k; unfold Q R Co.reConj at q0; grind
    have t : (x^3-3*x*y^2)*(x^3-3*x*y^2) + (3*x^2*y-y^3)*(3*x^2*y-y^3) - x*x - y*y = 0 := by grind
    have t' : (x*x+y*y) * ((x*x+y*y) - 1) * ((x*x+y*y) + 1) = 0 := by grind
    have tp : (x*x+y*y) + 1 ≠ 0 := by have := Cert.sqs x; have := Cert.sqs y; have := OrderedRing.zero_lt_one (R := α); grind
    have t2 : (x*x+y*y) * ((x*x+y*y) - 1) = 0 := by grind
    by_cases t0 : x*x+y*y = 0
    · obtain ⟨x0, y0⟩ := sq2 (show x*x+y*y ≤ 0 by grind)
      subst x0; subst y0
      simp only [A0, Q, D0, N0, e3, hh, R, Co.reConj, e2] at z2; grind
    · have t1 : x*x+y*y = 1 := by grind
      have f : A0 r x y 2 = 2*(x^2-y^2)*(2*x*y) + 3/4*(3 + (2*x*y)*(2*x*y)) := by
        have w : y*y = 1 - x*x := by grind
        simp only [A0, Q, D0, N0, e3, hh, R, Co.reConj, e2]; grind
      have := Cert.sqs ((x^2-y^2) + 2*x*y); have := Cert.sqs (2*x*y)
      have : (x^2-y^2)*(x^2-y^2) + (2*x*y)*(2*x*y) = 1 := by grind
      grind
omit h
theorem dD : D r (zz x y) one = D0 r x y := by simp only [D, D0, zz, one, Co.real]; apply Cert.ce <;> simp only [Cert.mre, Cert.mim, Cert.are, Cert.aim, Cert.sre, Cert.sim] <;> grind
theorem dS : Dst r (zz x y) one = S0 r x y := by simp only [Dst, S0, zz, one, Co.real]; apply Cert.ce <;> simp only [Cert.mre, Cert.mim, Cert.are, Cert.aim, Cert.sre, Cert.sim] <;> grind
theorem dN (j : Fin 3) : N (zz x y) one j = N0 x y j := by
  match j with | 0 | 1 | 2 => simp only [N, N0, zz, one, Co.real, Co.i, e2]; apply Cert.ce <;> simp only [Cert.mre, Cert.mim, Cert.are, Cert.aim, Cert.sre, Cert.sim] <;> grind
theorem dA (j : Fin 3) : A r (zz x y) one j = A0 r x y j := by
  match j with | 0 | 1 | 2 => simp only [A, A0, dD, dN, e3, Q, R, hh]; try grind
theorem dC : C r (zz x y) one = C0 r x y := by
  simp only [C, C0, dD, dN, dS, Q, R, hh, e2]; grind
/-! ## Derivatives -/
/-- F depends on z = x + iy with complex derivative F' -/
structure Hd (F F' : α → α → Co α) : Prop where
  xr : ∀ x y, HasD (fun t => (F t y).re) (F' x y).re x
  xi : ∀ x y, HasD (fun t => (F t y).im) (F' x y).im x
  yr : ∀ x y, HasD (fun t => (F x t).re) (-(F' x y).im) y
  yi : ∀ x y, HasD (fun t => (F x t).im) (F' x y).re y
omit h
theorem Hd.congr {F F' G G' : α → α → Co α} (h : Hd F F') (e : ∀ x y, G x y = F x y) (e' : ∀ x y, G' x y = F' x y) : Hd G G' := by
  have e : G = F := by funext x y; exact e x y
  have e' : G' = F' := by funext x y; exact e' x y
  subst e; subst e'; exact h
theorem Hd.z : Hd (α := α) zz (fun _ _ => one) := ⟨fun x _ => HasD.id x, fun _ _ => HasD.cst _ _, fun x y => (HasD.cst _ _).congr (fun _ => rfl) (by simp only [one]; grind), fun _ y => HasD.id y⟩
theorem Hd.c (c : Co α) : Hd (fun _ _ => c) (fun _ _ => ⟨0, 0⟩) := ⟨fun _ _ => HasD.cst _ _, fun _ _ => HasD.cst _ _, fun _ _ => (HasD.cst _ _).congr (fun _ => rfl) (by grind), fun _ _ => HasD.cst _ _⟩
theorem Hd.add {F F' G G' : α → α → Co α} (h : Hd F F') (k : Hd G G') : Hd (fun x y => F x y + G x y) (fun x y => F' x y + G' x y) :=
  ⟨fun x y => (h.xr x y).add (k.xr x y), fun x y => (h.xi x y).add (k.xi x y), fun x y => ((h.yr x y).add (k.yr x y)).congr (fun _ => rfl) (by simp only [Cert.aim]; grind), fun x y => (h.yi x y).add (k.yi x y)⟩
theorem Hd.mul {F F' G G' : α → α → Co α} (h : Hd F F') (k : Hd G G') : Hd (fun x y => F x y * G x y) (fun x y => F' x y * G x y + F x y * G' x y) := by
  constructor <;> intro x y
  · exact (((h.xr x y).mul (k.xr x y)).sub ((h.xi x y).mul (k.xi x y))).congr (fun _ => rfl) (by simp only [Cert.are, Cert.mre]; grind)
  · exact (((h.xr x y).mul (k.xi x y)).add ((h.xi x y).mul (k.xr x y))).congr (fun _ => rfl) (by simp only [Cert.aim, Cert.mim]; grind)
  · exact (((h.yr x y).mul (k.yr x y)).sub ((h.yi x y).mul (k.yi x y))).congr (fun _ => rfl) (by simp only [Cert.aim, Cert.mim]; grind)
  · exact (((h.yr x y).mul (k.yi x y)).add ((h.yi x y).mul (k.yr x y))).congr (fun _ => rfl) (by simp only [Cert.are, Cert.mre]; grind)
theorem Hd.I {F F' : α → α → Co α} (h : Hd F F') : Hd (fun x y => I (F x y)) (fun x y => I (F' x y)) :=
  ⟨fun x y => (h.xi x y).neg, h.xr, fun x y => (h.yi x y).neg, h.yr⟩
/-- a real function with its first and second partial derivatives -/
structure J2 (f fx fy fxx fyy : α → α → α) : Prop where
  x : ∀ x y, HasD (fun t => f t y) (fx x y) x
  y : ∀ x y, HasD (fun t => f x t) (fy x y) y
  xx : ∀ x y, HasD (fun t => fx t y) (fxx x y) x
  yy : ∀ x y, HasD (fun t => fy x t) (fyy x y) y
theorem J2.add {f fx fy fxx fyy g gx gy gxx gyy : α → α → α} (h : J2 f fx fy fxx fyy) (k : J2 g gx gy gxx gyy) :
    J2 (fun x y => f x y + g x y) (fun x y => fx x y + gx x y) (fun x y => fy x y + gy x y) (fun x y => fxx x y + gxx x y) (fun x y => fyy x y + gyy x y) :=
  ⟨fun x y => (h.x x y).add (k.x x y), fun x y => (h.y x y).add (k.y x y), fun x y => (h.xx x y).add (k.xx x y), fun x y => (h.yy x y).add (k.yy x y)⟩
theorem J2.smul {f fx fy fxx fyy : α → α → α} (c : α) (h : J2 f fx fy fxx fyy) :
    J2 (fun x y => c * f x y) (fun x y => c * fx x y) (fun x y => c * fy x y) (fun x y => c * fxx x y) (fun x y => c * fyy x y) :=
  ⟨fun x y => (h.x x y).smul c, fun x y => (h.y x y).smul c, fun x y => (h.xx x y).smul c, fun x y => (h.yy x y).smul c⟩
theorem Rx {F F' G G' : α → α → Co α} (h : Hd F F') (k : Hd G G') (x y : α) : HasD (fun t => R (F t y) (G t y)) (R (F' x y) (G x y) + R (F x y) (G' x y)) x :=
  (((h.xr x y).mul (k.xr x y)).add ((h.xi x y).mul (k.xi x y))).congr (fun _ => rfl) (by simp only [R, Co.reConj]; grind)
theorem Ry {F F' G G' : α → α → Co α} (h : Hd F F') (k : Hd G G') (x y : α) : HasD (fun t => R (F x t) (G x t)) (R (I (F' x y)) (G x y) + R (F x y) (I (G' x y))) y :=
  (((h.yr x y).mul (k.yr x y)).add ((h.yi x y).mul (k.yi x y))).congr (fun _ => rfl) (by simp only [R, I, Co.reConj]; grind)
theorem J2.R {F F' F'' G G' G'' : α → α → Co α} (h : Hd F F') (h' : Hd F' F'') (k : Hd G G') (k' : Hd G' G'') :
    J2 (fun x y => R (F x y) (G x y)) (fun x y => R (F' x y) (G x y) + R (F x y) (G' x y)) (fun x y => R (I (F' x y)) (G x y) + R (F x y) (I (G' x y)))
      (fun x y => 2 * R (F' x y) (G' x y) + (R (F'' x y) (G x y) + R (F x y) (G'' x y))) (fun x y => 2 * R (F' x y) (G' x y) - (R (F'' x y) (G x y) + R (F x y) (G'' x y))) :=
  ⟨Rx h k, Ry h k, fun x y => ((Rx h' k x y).add (Rx h k' x y)).congr (fun _ => rfl) (by grind),
   fun x y => ((Ry h'.I k x y).add (Ry h k'.I x y)).congr (fun _ => rfl) (by simp only [Half.R, Half.I, Co.reConj]; grind)⟩
theorem J2.ex {f fx fy fxx fyy gx gy gL : α → α → α} (h : J2 f fx fy fxx fyy) (e1 : ∀ x y, gx x y = fx x y) (e2 : ∀ x y, gy x y = fy x y) (e3 : ∀ x y, gL x y = fxx x y + fyy x y) {g : α → α → α} (e0 : ∀ x y, g x y = f x y) :
    ∃ gxx gyy, J2 g gx gy gxx gyy ∧ ∀ x y, gxx x y + gyy x y = gL x y := by
  have a : gx = fx := by funext x y; exact e1 x y
  have b : gy = fy := by funext x y; exact e2 x y
  have c : g = f := by funext x y; exact e0 x y
  subst a; subst b; subst c; exact ⟨fxx, fyy, h, fun x y => (e3 x y).symm⟩

def N2 (x y : α) : Fin 3 → Co α
  | 0 => ⟨-(6*y), 6*x⟩
  | 1 => ⟨6*x, 6*y⟩
  | 2 => ⟨-(12*x*y), 6*(x^2-y^2)⟩
abbrev z2 (x y : α) : Co α := zz x y * zz x y
macro "co" : tactic => `(tactic| (intro x y; apply Cert.ce <;> simp only [z2, N2, D0, D1, D2, S0, S1, N0, N1, Co.real, zz, one, I, Cert.mre, Cert.mim, Cert.are, Cert.aim] <;> grind))
theorem hz2 : Hd (α := α) z2 (fun x y => one * zz x y + zz x y * one) := Hd.z.mul Hd.z
theorem hz3 : Hd (α := α) (fun x y => z2 x y * zz x y) (fun x y => (one * zz x y + zz x y * one) * zz x y + z2 x y * one) := hz2.mul Hd.z
theorem hz4 : Hd (α := α) (fun x y => z2 x y * z2 x y) (fun x y => (one * zz x y + zz x y * one) * z2 x y + z2 x y * (one * zz x y + zz x y * one)) := hz2.mul hz2
theorem hD (r : α) : Hd (D0 r) (D1 r) := ((hz4.add ((Hd.c (Co.real (2*r))).mul hz2)).add (Hd.c (Co.real (-1)))).congr (by co) (by co)
theorem hD1 (r : α) : Hd (D1 r) (D2 r) := (((Hd.c (Co.real 4)).mul hz3).add ((Hd.c (Co.real (4*r))).mul Hd.z)).congr (by co) (by co)
theorem hS (r : α) : Hd (S0 r) (S1 r) := ((hz4.add ((Hd.c (Co.real (-(2*r)))).mul hz2)).add (Hd.c (Co.real (-1)))).congr (by co) (by co)
theorem hS1 (r : α) : Hd (S1 r) (fun x y => D2 (-r) x y) := (((Hd.c (Co.real 4)).mul hz3).add ((Hd.c (Co.real (-(4*r)))).mul Hd.z)).congr (by co) (by co)
theorem hN (j : Fin 3) : Hd (α := α) (fun x y => N0 x y j) (fun x y => N1 x y j) := by
  have t := two_e2 (α := α)
  match j with
  | 0 => exact (hz3.add ((Hd.c (Co.real (-1))).mul Hd.z)).I.congr (by co) (by co)
  | 1 => exact (hz3.add Hd.z).congr (by co) (by co)
  | 2 => exact ((Hd.c (Co.real e2)).mul (hz4.add (Hd.c (Co.real 1)))).I.congr (by co) (by co)
theorem hN1 (j : Fin 3) : Hd (α := α) (fun x y => N1 x y j) (fun x y => N2 x y j) := by
  match j with
  | 0 => exact (((Hd.c (Co.real 3)).mul hz2).add (Hd.c (Co.real (-1)))).I.congr (by co) (by co)
  | 1 => exact (((Hd.c (Co.real 3)).mul hz2).add (Hd.c (Co.real 1))).congr (by co) (by co)
  | 2 => exact ((Hd.c (Co.real 2)).mul hz3).I.congr (by co) (by co)

macro "rr" : tactic => `(tactic| (intro x y; simp only [Ax, Ay, AL, Cx, Cy, CL, Q, Qx, Qy, QL, I, R, Co.reConj]; grind))
theorem jQ (r : α) : ∃ xx yy, J2 (Q r) (Qx r) (Qy r) xx yy ∧ ∀ x y, xx x y + yy x y = QL r x y :=
  (J2.R (hD r) (hD1 r) (hD r) (hD1 r)).ex (by rr) (by rr) (by rr) (fun _ _ => rfl)
theorem jA (r : α) (j : Fin 3) : ∃ xx yy, J2 (fun x y => A0 r x y j) (fun x y => Ax r x y j) (fun x y => Ay r x y j) xx yy ∧ ∀ x y, xx x y + yy x y = AL r x y j := by
  obtain ⟨a, b, q, e⟩ := jQ r
  exact ((J2.R (hN j) (hN1 j) (hD r) (hD1 r)).add (q.smul (e3 j))).ex (by intro x y; rfl) (by intro x y; rfl) (by intro x y; unfold AL; have := e x y; grind) (fun _ _ => rfl)
theorem jC (r : α) : ∃ xx yy, J2 (C0 r) (Cx r) (Cy r) xx yy ∧ ∀ x y, xx x y + yy x y = CL r x y := by
  have t := two_e2 (α := α)
  obtain ⟨a, b, q, e⟩ := jQ r
  have n := fun j : Fin 3 => J2.R (hN (α := α) j) (hN1 j) (hN j) (hN1 j)
  have k := ((((((n 0).add (n 1)).add (n 2)).smul (e2 : α)).add ((J2.R (hS r) (hS1 r) (hD r) (hD1 r)).smul (-((e2 : α)^3)))).add ((J2.R (hN (α := α) 2) (hN1 2) (hD r) (hD1 r)).smul (2*(hh : α)))).add (q.smul ((hh : α)^2))
  exact k.ex (by intro x y; unfold Cx R Co.reConj; grind) (by intro x y; unfold Cy R Co.reConj; grind)
    (by intro x y; have := e x y; unfold CL; unfold R Co.reConj; grind) (by intro x y; unfold C0; grind)

/-! ## The density of the halfway surface -/
/-- partial derivatives of a surface given over the z-plane, z = x + iy -/
structure PlanePartials (P : α → α → Vec α) where
  x : α → α → Vec α
  y : α → α → Vec α
  xx : α → α → Vec α
  xy : α → α → Vec α
  yy : α → α → Vec α
  hx : ∀ u v c, HasD (fun t => P t v c) (x u v c) u
  hy : ∀ u v c, HasD (fun t => P u t c) (y u v c) v
  hxx : ∀ u v c, HasD (fun t => x t v c) (xx u v c) u
  hxy : ∀ u v c, HasD (fun t => x u t c) (xy u v c) v
  hyy : ∀ u v c, HasD (fun t => y u t c) (yy u v c) v
/-- squared area element, and H² times the area element, from the partial derivatives; the same formulas as `g` and `h` in Spec.lean, see `same_h` -/
def area2 (Px Py : Vec α) : α := dot Px Px * dot Py Py - dot Px Py ^ 2
def bend (rt : α → α) (Px Py Pxx Pxy Pyy : Vec α) : α :=
  (dot Px Px * dot Pyy (cross Px Py) - 2 * dot Px Py * dot Pxy (cross Px Py) + dot Py Py * dot Pxx (cross Px Py)) ^ 2 * rt (area2 Px Py) / 4
theorem same_h {r3 : α} {F : Fin 4 → α → α → α → Vec α} (d : PartialsOf r3 F) (k : Fin 4) (s x y : α) (rt : α → α) :
    g d k s x y = area2 (d.x k s x y) (d.y k s x y) ∧
    Spec.h d k s x y rt = bend rt (d.x k s x y) (d.y k s x y) (d.xx k s x y) (d.xy k s x y) (d.yy k s x y) := ⟨rfl, rfl⟩

theorem uniq {f : α → α} {a b x : α} (h : HasD f a x) (k : HasD f b x) : a = b :=
  Cert.HasD_inj (lo := x - 1) (hi := x + 1) (by have := OrderedRing.zero_lt_one (R := α); grind) (by have := OrderedRing.zero_lt_one (R := α); grind)
    (by have := OrderedRing.zero_lt_one (R := α); grind) (fun _ _ _ => rfl) h k
theorem gram (u v w W : Vec α) (l : α) (h1 : dot u u = l) (h2 : dot v v = l) (h3 : dot u v = 0) (h4 : dot W u = 0) (h5 : dot W v = 0) :
    dot W W * dot w (cross u v) ^ 2 = l ^ 2 * dot W w ^ 2 := by
  have a : dot W (cross u v) ^ 2 = dot W W * (l * l) := by
    have : dot W (cross u v) ^ 2 = dot W W * (dot u u * dot v v - dot u v ^ 2) - dot W u * (dot W u * dot v v - dot u v * dot W v) + dot W v * (dot W u * dot u v - dot u u * dot W v) := by
      simp only [dot, cross]; grind
    rw [this, h1, h2, h3, h4, h5]; grind
  have b : dot W (cross u v) * dot w (cross u v) = dot W w * (l * l) := by
    have : dot W (cross u v) * dot w (cross u v) = dot W w * (dot u u * dot v v - dot u v ^ 2) - dot W u * (dot w u * dot v v - dot u v * dot w v) + dot W v * (dot w u * dot u v - dot u u * dot w v) := by
      simp only [dot, cross]; grind
    rw [this, h1, h2, h3, h4, h5]; grind
  by_cases z : l = 0
  · rw [z] at a b ⊢
    by_cases w0 : dot w (cross u v) = 0
    · rw [w0]; grind
    · have u0 : u = fun _ => 0 := by
        have := Cert.sqs (u 0); have := Cert.sqs (u 1); have := Cert.sqs (u 2); rw [z] at h1; unfold dot at h1
        funext c; match c with | 0 | 1 | 2 => exact (sq2 (b := 0) (by grind)).1
      exfalso; apply w0; subst u0; simp only [dot, cross]; grind
  · generalize dot W (cross u v) = p at *; generalize dot w (cross u v) = q at *; generalize dot W w = m at *; generalize dot W W = n at *
    have : (n * (l * l)) * q ^ 2 = m ^ 2 * (l * l) ^ 2 := by rw [← a, show p ^ 2 * q ^ 2 = (p * q) ^ 2 by grind, b]; grind
    have k : (l * l) * (n * q ^ 2 - l ^ 2 * m ^ 2) = 0 := by grind
    have : l * l ≠ 0 := by grind
    grind
/-- scalar steps of `density_alg` -/
theorem quad {C a b Q Qa Qb d u v w K m : α} (h : m = C * C * d - C * b * u - a * C * v + a * b * w)
    (e1 : 2 * d = a * Qb + b * Qa + 2 * K) (e2 : 2 * u = Qa * C + Q * a) (e3 : 2 * v = Qb * C + Q * b) (e4 : w = Q * C) : m = C ^ 2 * K := by
  have : 2 * m = C * C * (2 * d) - C * b * (2 * u) - a * C * (2 * v) + 2 * (a * b * w) := by rw [h]; grind
  rw [e1, e2, e3, e4] at this
  have two : (2:α) ≠ 0 := by have := OrderedRing.zero_lt_one (R := α); grind
  have : 2 * (m - C ^ 2 * K) = 0 := by grind
  grind
theorem perp {C B Q Qa a s t u v m : α} (h : m = 1 * C * C * s - 1 * C * a * t - 2 * B * C * u + 2 * B * a * v)
    (e1 : s = B * Qa) (e2 : t = Q * B) (e3 : 2 * u = Qa * C + Q * a) (e4 : v = Q * C) : m = 0 := by
  have : m = 1 * C * C * s - 1 * C * a * t - B * C * (2 * u) + 2 * B * a * v := by rw [h]; grind
  rw [e1, e2, e3, e4] at this; grind
theorem last {C S l n m B : α} (c2 : C ^ 2 ≠ 0) (s2 : S ^ 2 ≠ 0) (G : C ^ 2 * S ^ 2 * n ^ 2 = l ^ 2 * m ^ 2) (P : C * m = 4 * B * S ^ 2) (X : C ^ 2 * l = S ^ 2) :
    C ^ 2 * n ^ 2 = 16 * l ^ 3 * B ^ 2 := by
  have a : C ^ 2 * (C ^ 2 * S ^ 2 * n ^ 2) = l ^ 2 * (C * m) ^ 2 := by rw [G]; clear G P X; grind
  rw [P] at a
  have b : S ^ 2 * (C ^ 2 * (C ^ 2 * n ^ 2)) = S ^ 2 * (16 * l ^ 2 * B ^ 2 * S ^ 2) := by clear G P X; grind
  rw [← X] at b
  have c : C ^ 2 * l * (C ^ 2 * (C ^ 2 * n ^ 2 - 16 * l ^ 3 * B ^ 2)) = 0 := by clear G P a; grind
  have d : C ^ 2 * l ≠ 0 := by rw [X]; exact s2
  have e := (Field.of_mul_eq_zero c).resolve_left d
  have := (Field.of_mul_eq_zero e).resolve_left c2
  clear a b c d e G P X; grind
/-- everything the density needs, at one point: C·P = A and its derivatives, and the identities i1 to j7 -/
theorem density_alg {C Cx Cy CL Q Qx Qy QL S B : α} {P Px Py Pxx Pyy A Ax Ay AL V : Vec α}
    (hC : 0 < C) (hS : 0 < S)
    (p0 : ∀ c, C * P c = A c) (px : ∀ c, Cx * P c + C * Px c = Ax c) (py : ∀ c, Cy * P c + C * Py c = Ay c)
    (pL : ∀ c, CL * P c + 2 * (Cx * Px c + Cy * Py c) + C * (Pxx c + Pyy c) = AL c)
    (i1 : dot V V = S ^ 2) (i2 : dot V A = Q * B) (i3 : dot V Ax = B * Qx) (i4 : dot V Ay = B * Qy) (i5 : dot V AL = B * QL)
    (j0 : dot A A = Q * C) (j1 : dot Ax Ax = Cx * Qx + S ^ 2) (j2 : dot Ay Ay = Cy * Qy + S ^ 2) (j3 : 2 * dot Ax Ay = Cx * Qy + Cy * Qx)
    (j5 : 2 * dot A Ax = Qx * C + Q * Cx) (j6 : 2 * dot A Ay = Qy * C + Q * Cy) (j7 : 2 * dot A AL = QL * C + Q * CL - 4 * S ^ 2) :
    C ^ 2 * dot Px Px = S ^ 2 ∧ C ^ 2 * dot Py Py = S ^ 2 ∧ dot Px Py = 0 ∧
    C ^ 2 * dot (fun c => Pxx c + Pyy c) (cross Px Py) ^ 2 = 16 * dot Px Px ^ 3 * B ^ 2 := by
  have dl : ∀ (a b a' b' : α) (u v u' v' : Vec α), dot (fun c => a * u c - b * v c) (fun c => a' * u' c - b' * v' c) =
      a * a' * dot u u' - a * b' * dot u v' - b * a' * dot v u' + b * b' * dot v v' := by intros; simp only [dot]; grind
  have dc : ∀ u v : Vec α, dot u v = dot v u := by intros; simp only [dot]; grind
  have ds : ∀ (a b : α) (u v : Vec α), dot (fun c => a * u c) (fun c => b * v c) = a * b * dot u v := by intros; simp only [dot]; grind
  have ex : (fun c => C ^ 2 * Px c) = fun c => C * Ax c - Cx * A c := by funext c; have := px c; have := p0 c; grind
  have ey : (fun c => C ^ 2 * Py c) = fun c => C * Ay c - Cy * A c := by funext c; have := py c; have := p0 c; grind
  have c1 : C ≠ 0 := by grind
  have c2 : C ^ 2 ≠ 0 := by grind
  have s2 : S ^ 2 ≠ 0 := by have s1 : S ≠ 0 := by grind
                            clear p0 px py pL i1 i2 i3 i4 i5 j0 j1 j2 j3 j5 j6 j7; grind
  have xx := ds (C ^ 2) (C ^ 2) Px Px; rw [ex, dl] at xx
  have yy := ds (C ^ 2) (C ^ 2) Py Py; rw [ey, dl] at yy
  have xy := ds (C ^ 2) (C ^ 2) Px Py; rw [ex, ey, dl] at xy
  have j5' := j5; rw [dc A Ax] at j5'
  have j6' := j6; rw [dc A Ay] at j6'
  have q1 := quad xx.symm (K := S ^ 2) (by grind) j5' j5 j0
  have q2 := quad yy.symm (K := S ^ 2) (by grind) j6' j6 j0
  have q3 := quad xy.symm (K := 0) (by rw [j3]; clear p0 px py pL ex ey xx yy xy q1 q2; grind) j5' j6 j0
  have cancel : ∀ {a b : α}, C ^ 2 * a = C ^ 2 * b → a = b := by intro a b k; have : C ^ 2 * (a - b) = 0 := by grind
                                                                 grind
  have X1 : C ^ 2 * dot Px Px = S ^ 2 := cancel (by rw [← q1]; grind)
  have Y1 : C ^ 2 * dot Py Py = S ^ 2 := cancel (by rw [← q2]; grind)
  have Z1 : dot Px Py = 0 := cancel (cancel (by rw [show C ^ 2 * (C ^ 2 * dot Px Py) = C ^ 2 * C ^ 2 * dot Px Py by grind, q3]; grind))
  have E : dot Py Py = dot Px Px := cancel (by rw [X1, Y1])
  refine ⟨X1, Y1, Z1, ?_⟩
  -- W is C times S times the normal of the surface
  let W : Vec α := fun c => C * V c - (2 * B) * A c
  have WW : dot W W = C ^ 2 * S ^ 2 := by
    show dot (fun c => C * V c - (2 * B) * A c) (fun c => C * V c - (2 * B) * A c) = _
    rw [dl, dc A V, i1, i2, j0]; grind
  have Wx : dot W Px = 0 := cancel (by
    have := ds 1 (C ^ 2) W Px
    rw [ex, show (fun c => 1 * W c) = fun c => (1 * C) * V c - (2 * B) * A c by funext c; show 1 * (C * V c - 2 * B * A c) = _; grind, dl] at this
    have := perp this.symm i3 i2 j5 j0; grind)
  have Wy : dot W Py = 0 := cancel (by
    have := ds 1 (C ^ 2) W Py
    rw [ey, show (fun c => 1 * W c) = fun c => (1 * C) * V c - (2 * B) * A c by funext c; show 1 * (C * V c - 2 * B * A c) = _; grind, dl] at this
    have := perp this.symm i4 i2 j6 j0; grind)
  have WA : dot W A = -(C * (Q * B)) := by
    have : dot W A = C * dot V A - 2 * B * dot A A := by show dot (fun c => C * V c - (2 * B) * A c) A = _; simp only [dot]; grind
    rw [this, i2, j0]; grind
  have WL : dot W AL = -(Q * B * CL) + 4 * B * S ^ 2 := by
    have : dot W AL = C * dot V AL - 2 * B * dot A AL := by show dot (fun c => C * V c - (2 * B) * A c) AL = _; simp only [dot]; grind
    rw [this, i5, show C * (B * QL) - 2 * B * dot A AL = C * (B * QL) - B * (2 * dot A AL) by grind, j7]; grind
  have WP : C * dot W (fun c => Pxx c + Pyy c) = 4 * B * S ^ 2 := by
    have a : dot W AL = CL * dot W P + 2 * (Cx * dot W Px + Cy * dot W Py) + C * dot W (fun c => Pxx c + Pyy c) := by
      rw [show AL = fun c => CL * P c + 2 * (Cx * Px c + Cy * Py c) + C * (Pxx c + Pyy c) from funext fun c => (pL c).symm]; simp only [dot]; grind
    have b : C * dot W P = dot W A := by rw [show A = fun c => C * P c from funext fun c => (p0 c).symm]; simp only [dot]; grind
    have : dot W P = -(Q * B) := by have : C * (dot W P + Q * B) = 0 := by grind
                                    grind
    rw [WL, this, Wx, Wy] at a; grind
  have G := gram Px Py (fun c => Pxx c + Pyy c) W (dot Px Px) rfl E Z1 Wx Wy
  rw [WW] at G
  exact last c2 s2 G WP X1
theorem bend_of {rt : α → α} (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1) {C S B : α} {Px Py Pxx Pxy Pyy : Vec α} (hS : 0 < S)
    (X : C ^ 2 * dot Px Px = S ^ 2) (Y : C ^ 2 * dot Py Py = S ^ 2) (Z : dot Px Py = 0)
    (N : C ^ 2 * dot (fun c => Pxx c + Pyy c) (cross Px Py) ^ 2 = 16 * dot Px Px ^ 3 * B ^ 2) :
    0 < area2 Px Py ∧ C ^ 2 * bend rt Px Py Pxx Pxy Pyy = 4 * B ^ 2 := by
  have c2 : C ^ 2 ≠ 0 := by grind
  have E : dot Py Py = dot Px Px := by have : C ^ 2 * (dot Py Py - dot Px Px) = 0 := by grind
                                       grind
  have l0 : 0 < dot Px Px := by
    have a : 0 < S * S := OrderedRing.mul_pos hS hS
    have b := Cert.sqs C
    by_cases k : 0 < dot Px Px
    · exact k
    · have := Cert.mul_nn b (show 0 ≤ - dot Px Px by grind); grind
  have ad : dot Pyy (cross Px Py) + dot Pxx (cross Px Py) = dot (fun c => Pxx c + Pyy c) (cross Px Py) := by simp only [dot]; grind
  have A : area2 Px Py = dot Px Px * dot Px Px := by unfold area2; rw [E, Z]; grind
  have g0 : 0 < dot Px Px * dot Px Px := OrderedRing.mul_pos l0 l0
  refine ⟨by rw [A]; exact g0, ?_⟩
  unfold bend; rw [A, E, Z]
  obtain ⟨r0, r1⟩ := hrt _ g0
  generalize rt (dot Px Px * dot Px Px) = q at *
  have eqn : (dot Px Px * dot Pyy (cross Px Py) - 2 * 0 * dot Pxy (cross Px Py) + dot Px Px * dot Pxx (cross Px Py)) = dot Px Px * dot (fun c => Pxx c + Pyy c) (cross Px Py) := by
    rw [← ad]; grind
  rw [eqn]
  generalize dot (fun c => Pxx c + Pyy c) (cross Px Py) = n at *
  generalize dot Px Px = l at *
  have l5 : 0 < l * l * (l * l) * l := OrderedRing.mul_pos (OrderedRing.mul_pos g0 g0) l0
  have u : 0 < q * (l * l * (l * l) * l) := OrderedRing.mul_pos r0 l5
  have v : (q * (l * l * (l * l) * l) - 1) * (q * (l * l * (l * l) * l) + 1) = 0 := by grind
  have o := OrderedRing.zero_lt_one (R := α)
  have v' : q * (l * l * (l * l) * l) = 1 := by
    have : q * (l * l * (l * l) * l) + 1 ≠ 0 := by grind
    grind
  have : C ^ 2 * ((l * n) ^ 2 * q / 4) = (C ^ 2 * n ^ 2) * l ^ 2 * q / 4 := by grind
  rw [this, N]
  have : 16 * l ^ 3 * B ^ 2 * l ^ 2 * q / 4 = 4 * B ^ 2 * (q * (l * l * (l * l) * l)) := by grind
  rw [this, v']; grind

/-- The halfway surface over the z-plane is an immersion, and H² dA = Δ log C dx dy, where Δ log C = (C ΔC - |∇C|²)/C². -/
theorem density (r : α) (h : r ^ 2 = 3) (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (d : PlanePartials (fun x y => Psi r (zz x y) one)) (x y : α) :
    0 < area2 (d.x x y) (d.y x y) ∧
    bend rt (d.x x y) (d.y x y) (d.xx x y) (d.xy x y) (d.yy x y) = (C0 r x y * CL r x y - Cx r x y ^ 2 - Cy r x y ^ 2) / C0 r x y ^ 2 := by
  have hC := fun x y => Cpos r x y h
  obtain ⟨cxx, cyy, jc, ec⟩ := jC r
  have p0 : ∀ x y c, C0 r x y * Psi r (zz x y) one c = A0 r x y c := by
    intro x y c; unfold Psi; rw [dA, dC]; have := hC x y; grind
  have px : ∀ x y c, Cx r x y * Psi r (zz x y) one c + C0 r x y * d.x x y c = Ax r x y c := by
    intro x y c; obtain ⟨_, _, ja, _⟩ := jA r c
    exact uniq (((jc.x x y).mul (d.hx x y c)).congr (fun t => (p0 t y c).symm) rfl) (ja.x x y)
  have py : ∀ x y c, Cy r x y * Psi r (zz x y) one c + C0 r x y * d.y x y c = Ay r x y c := by
    intro x y c; obtain ⟨_, _, ja, _⟩ := jA r c
    exact uniq (((jc.y x y).mul (d.hy x y c)).congr (fun t => (p0 x t c).symm) rfl) (ja.y x y)
  have pL : ∀ c, CL r x y * Psi r (zz x y) one c + 2 * (Cx r x y * d.x x y c + Cy r x y * d.y x y c) + C0 r x y * (d.xx x y c + d.yy x y c) = AL r x y c := by
    intro c; obtain ⟨_, _, ja, ea⟩ := jA r c
    have a := uniq ((((jc.xx x y).mul (d.hx x y c)).add ((jc.x x y).mul (d.hxx x y c))).congr (fun t => (px t y c).symm) rfl) (ja.xx x y)
    have b := uniq ((((jc.yy x y).mul (d.hy x y c)).add ((jc.y x y).mul (d.hyy x y c))).congr (fun t => (py x t c).symm) rfl) (ja.yy x y)
    have := ec x y; have := ea x y; grind
  obtain ⟨X, Y, Z, N⟩ := density_alg (hC x y) (Spos r x y h) (p0 x y) (px x y) (py x y) pL (i1 r x y h) (i2 r x y h) (i3 r x y h) (i4 r x y h) (i5 r x y h)
    (j0 r x y h) (j1 r x y h) (j2 r x y h) (j3 r x y h) (j5 r x y h) (j6 r x y h) (j7 r x y h)
  obtain ⟨g, b⟩ := bend_of (Pxy := d.xy x y) hrt (Spos r x y h) X Y Z N
  refine ⟨g, ?_⟩
  have := hC x y; have := j4 r x y h
  generalize bend rt (d.x x y) (d.y x y) (d.xx x y) (d.xy x y) (d.yy x y) = q at *
  have : C0 r x y ^ 2 ≠ 0 := by grind
  grind

/-! ## The integral -/
/-- polynomials in x, y of degree less than n -/
inductive Low (n : Nat) : (α → α → α) → Prop
  | zero : Low n fun _ _ => 0
  | term (c : α) (i j : Nat) (g : α → α → α) : i + j < n → Low n g → Low n fun x y => g x y + c * x ^ i * y ^ j
/-- Textbook fact about the integral `Pl` over the whole plane: if f > 0 is a polynomial whose part of highest degree is k (x² + y²)^m, k > 0, then the
    integral of Δ log f = (f Δf - |∇f|²)/f² is 4πm. (By the divergence theorem the integral over a disc of radius R is the flux of ∇ log f through
    its edge, about 2πR · 2m/R.) -/
def LogFlux (Pl : (α → α → α) → α) (pi : α) : Prop :=
  ∀ (m : Nat) (k : α) (f fx fy fxx fyy : α → α → α), 0 < k → Low (2 * m) (fun x y => f x y - k * (x ^ 2 + y ^ 2) ^ m) → (∀ x y, 0 < f x y) → J2 f fx fy fxx fyy →
    Pl (fun x y => (f x y * (fxx x y + fyy x y) - fx x y ^ 2 - fy x y ^ 2) / f x y ^ 2) = 4 * pi * (m : α)
/-- C is a polynomial of degree 8 with top part (3/16)² |z|⁸ -/
theorem C_top (r : α) : Low (2 * 4) (fun x y => C0 r x y - hh ^ 2 * (x ^ 2 + y ^ 2) ^ 4) := by
  refine (show (fun x y => C0 r x y - hh ^ 2 * (x ^ 2 + y ^ 2) ^ 4) = _ from ?_) ▸ (.term ((-192/256)*r^1) 5 1 _ (by decide) (.term ((-384/256)*r^1) 3 3 _ (by decide) (.term ((-192/256)*r^1) 1 5 _ (by decide) (.term ((192/256)*r^1) 1 1 _ (by decide) (.term ((256/256) + (36/256)*r^1) 6 0 _ (by decide) (.term ((768/256) + (36/256)*r^1) 4 2 _ (by decide) (.term ((110/256) + (164/256)*r^2) 4 0 _ (by decide) (.term ((384/256)) 3 1 _ (by decide) (.term ((768/256) + (-36/256)*r^1) 2 4 _ (by decide) (.term ((-660/256) + (328/256)*r^2) 2 2 _ (by decide) (.term ((256/256) + (-36/256)*r^1) 2 0 _ (by decide) (.term ((-384/256)) 1 3 _ (by decide) (.term ((256/256) + (-36/256)*r^1) 0 6 _ (by decide) (.term ((110/256) + (164/256)*r^2) 0 4 _ (by decide) (.term ((256/256) + (36/256)*r^1) 0 2 _ (by decide) (.term ((9/256)) 0 0 _ (by decide) (.zero)))))))))))))))))
  funext x y; simp only [C0, Q, D0, S0, N0, R, Co.reConj, hh, e2]; grind (ringSteps := 10000000)
/-- The halfway surface costs 16π. E is the energy; `plane`: E(Ψ) is the integral of H² dA over the z-plane (the sphere without z = ∞), if Ψ is an immersion there. -/
theorem halfway_16pi (r3 pi : α) (hr3 : r3 ^ 2 = 3) (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (Pl : (α → α → α) → α) (flux : LogFlux Pl pi) (E : (Co α → Co α → Vec α) → α) (d : PlanePartials (fun x y => Psi r3 ⟨x, y⟩ ⟨1, 0⟩))
    (plane : (∀ x y, 0 < area2 (d.x x y) (d.y x y)) → E (fun a b => Psi r3 a b) = Pl fun x y => bend rt (d.x x y) (d.y x y) (d.xx x y) (d.xy x y) (d.yy x y)) :
    E (fun a b => Psi r3 a b) = 16 * pi := by
  have D := density r3 hr3 rt hrt d
  rw [plane fun x y => (D x y).1, show (fun x y => bend rt (d.x x y) (d.y x y) (d.xx x y) (d.xy x y) (d.yy x y)) = _ from funext fun x => funext fun y => (D x y).2]
  obtain ⟨cxx, cyy, jc, ec⟩ := jC r3
  have := flux 4 (hh ^ 2) (C0 r3) _ _ cxx cyy (by have := OrderedRing.zero_lt_one (R := α); unfold hh; grind) (C_top r3) (fun x y => Cpos r3 x y hr3) jc
  simp only [ec] at this
  rw [this]; grind
end Half

attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- `price_is_16pi` with the hypothesis `half` (the halfway surface costs 16π) replaced by two others: `flux`, a textbook fact about polynomials in the plane
    (see `LogFlux`), and `plane`: the energy of the halfway surface is the integral of H² dA over the z-plane, which is the sphere without one point. -/
theorem price_is_16pi_from_flux
    (r3 t u pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (ht : t ^ 2 = 2 - r3) (hu : u ^ 2 = 2 + r3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : PartialsOf r3 (O r3 0)) (e : PartialsOf r3 (O r3 1)) (E : Surf α → α) (W1 W2 : α → α)
    (mvt : NegDeriv α)
    (energy : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s ∧ Immersed e s) →
      Energy d rt J K (fun s => E (Path r3 1 s)) ∧ Energy e rt J K (fun s => E (Path r3 s 1)) ∧ Nonempty (Analysis d rt J K (fun s => E (Path r3 1 s)) W1 W2))
    (turn : ∀ f, E (fun a b => Cert.quart (f a b)) = E f)
    (relabel : ∀ f, E (fun a b => f (Cert.imul (Cert.conj b)) (Cert.conj a)) = E f)
    (Pl : (α → α → α) → α) (flux : Half.LogFlux Pl pi) (q : Half.PlanePartials (fun x y => Psi r3 ⟨x, y⟩ ⟨1, 0⟩))
    (plane : (∀ x y, 0 < Half.area2 (q.x x y) (q.y x y)) →
      E (fun a b => Psi r3 a b) = Pl fun x y => Half.bend rt (q.x x y) (q.y x y) (q.xx x y) (q.xy x y) (q.yy x y))
    (Regular : (α → Surf α) → Prop)
    (reg : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s ∧ Immersed e s) → Regular (flipAt r3))
    (hughes : ∀ p, Regular p → OppositeEnds p → ∃ s, -1 ≤ s ∧ s ≤ 1 ∧ FourSheets (p s))
    (liYau : ∀ p s, Regular p → -1 ≤ s → s ≤ 1 → FourSheets (p s) → 16 * pi ≤ E (p s)) :
    (Regular (flipAt r3) ∧ OppositeEnds (flipAt r3)) ∧
    (∀ s, -1 ≤ s → s ≤ 1 → E (flipAt r3 s) ≤ 16 * pi ∧ (E (flipAt r3 s) = 16 * pi ↔ s = 0)) ∧
    FourSheets (flipAt r3 0) ∧
    (∀ p, Regular p → OppositeEnds p → ∀ b, (∀ s, -1 ≤ s → s ≤ 1 → E (p s) ≤ b) → 16 * pi ≤ b) :=
  price_is_16pi r3 t u pi hr3 ht hu hpi rt hrt K J hJ d e E W1 W2 mvt energy turn relabel (Half.halfway_16pi r3 pi hr3.2 rt hrt Pl flux E q plane) Regular reg hughes liYau
#print axioms Half.halfway_16pi
#print axioms price_is_16pi_from_flux
~~~~

# FILE Geometry.lean

~~~~text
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
~~~~

