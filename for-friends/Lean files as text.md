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
| After the halfway moment the energy is at most 15.999π, or its second derivative is negative | yes, the whole computation included (`chainA`, `chainB`, `chainC`) | what the energy is (`energy`) |
| The derivatives used are the derivatives of the surfaces, of the density and of the energy in time (differentiation under the integral, `energy_D`), and W' = 0 at s = 0 | yes | for W' = 0 also `turn` and `relabel` |
| Rules for integrals, π ≥ 3.14159265 | yes (`Integral.lean`, `Bounds.lean`, `Pi.lean`). The integral of f from a to b is defined in `Spec.lean` as F(b) - F(a) with F' = f, over the square as an integral of integrals, over the plane as a limit over squares | - |
| What is added up is H² dA | yes (`integrand_is_H2dA`), with the textbook formulas for the area element and the principal curvatures as definitions | - |
| Mirror half, both ends, four sheets meeting halfway | yes (`path_mirror`, `path_ends`, `flip_four_sheets`) | that the energy ignores a turn and a relabelling (`turn`, `relabel`) |
| The halfway surface costs 16π | yes, on the z-plane: C > 0, no crease, H² dA = Δ log C dx dy, and the integral of that is 16π (`Half.halfway_16pi`) | that the plane carries the whole energy (`plane`) |
| Four sheets through a point cost 16π | no | Li and Yau 1982 (`liYau`) |
| Every eversion has such a moment | no | Max and Banchoff, Hughes, Nowik, and a limit argument (`hughes`) |

**Axioms.** `propext`, `Classical.choice`, `Quot.sound`, Lean's three standard ones. `check.sh` prints them. No `sorry`, no compiled code.
**Software trusted.** Lean's kernel, and the GMP library to which it hands multiplications of large whole numbers. nanoda, a checker written separately from Lean's kernel, accepted the finished proof with the same three axioms (19 minutes on four cores).

## The hypotheses of `price_is_16pi` (`Result.lean`)
| Name | Content | Where it is justified |
|---|---|---|
| `H : Complete` | nonempty sets with an upper bound have a least one | this is what makes the ordered field the real numbers |
| `energy` | when the surface at (1, s) or (s, 1) has no crease, its energy is 2 times the sum over the four rectangles of the integral of the density H² dA (the change of variables is part of this) | paper, Lemma 4.3 |
| `plane` | if the halfway surface has no crease over the z-plane, its energy is the integral of H² dA over that plane (the limit over the squares [-R,R]²). This is about that one surface, not a textbook fact | the plane is the sphere without one point |
| `turn`, `relabel` | the energy ignores a quarter turn of space and a relabelling of the sphere | the energy is defined by the shape alone |
| `reg` | the immersion statement makes the path a regular homotopy (`Regular`, and the energy `E` of a general surface, are not defined in Lean) | paper, Lemma 4.3 |
| `hughes` | every regular homotopy from a round sphere (of any size, turned or mirrored) to the same with every point at the opposite place has four sheets through a point at some time | paper, Section 5: Lemma 5.5, from the published theorem 5.1 |
| `liYau` | that costs at least 16π | Li and Yau 1982, Theorem 6 |

`r3 = sqrt 3` only gives √3 a name. No longer assumed, but proved: the other square roots, that the partial derivatives exist, the mean value theorem, the derivatives of the density in time, W' = 0 at the halfway moment, the rules for integrals, differentiation under the integral, the integral of Δ log C over the plane, and the bound for π.

`Calculus.lean` defines a small tactic, `krfl`: it proposes that two sides compute to the same thing, and the kernel decides. It adds nothing to trust.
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
/-- the integral of f from a to b: F(b) - F(a) for a function F whose derivative on [a,b] is f. (0 if there is no such F; `prim` in Integral.lean proves that
    there is one whenever |f(y) - f(x)| ≤ L|y - x|, which is so for all functions integrated here.) -/
noncomputable def integral (a b : α) (f : α → α) : α :=
  open Classical in if h : ∃ F : α → α, ∀ x, a ≤ x → x ≤ b → HasD F (f x) x then h.choose b - h.choose a else 0
/-- the integral over the square [-1,1]² -/
noncomputable def integral2 (f : α → α → α) : α := integral (-1) 1 fun u => integral (-1) 1 (f u)
/-- π = 4 arctan 1 -/
noncomputable def pi : α := integral (-1) 1 fun x => 2 / (1 + x ^ 2)
/-- I is the integral of f over the whole plane: the limit of the integrals over the squares [-R,R]² -/
def PlaneInt (f : α → α → α) (I : α) : Prop :=
  ∀ ε, 0 < ε → ∃ R0, ∀ R, R0 ≤ R → I - ε ≤ integral (-R) R (fun x => integral (-R) R (f x)) ∧ integral (-R) R (fun x => integral (-R) R (f x)) ≤ I + ε
/-- f on rectangle k, pulled back to [-1,1]² -/
def pull (k : Fin 4) (f : α → α → α) : α → α → α := fun u v => f (cx k + hx k * u) (hy k * v)
/-- 2 · Σ over the four rectangles of ∫ f_k dx dy  (2 because of the symmetry z → -z) -/
noncomputable def total (f : Fin 4 → α → α → α) : α :=
  2 * (hx 0 * hy 0 * integral2 (pull 0 (f 0)) + hx 1 * hy 1 * integral2 (pull 1 (f 1)) + hx 2 * hy 2 * integral2 (pull 2 (f 2)) + hx 3 * hy 3 * integral2 (pull 3 (f 3)))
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
import Flux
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
/-- the corner path at -s, at 0 and at 1 -/
theorem corner_neg {s : α} (h : 0 ≤ s) : corner (-s) = ((corner s).1, -(corner s).2) := by
  have := OrderedRing.zero_lt_one (R := α); unfold corner; grind
theorem corner_0 : corner (0 : α) = (1, 0) := by
  have := OrderedRing.zero_lt_one (R := α); unfold corner; grind
theorem corner_1 : corner (1 : α) = (0, 1) := by
  have := OrderedRing.zero_lt_one (R := α); unfold corner; grind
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
/-- the flip ends in the round sphere and in the same sphere with opposite places -/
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
  have O : ∀ p q : α, p ^ 2 = 2 - r3 ∧ q = 0 ∨ p = 0 ∧ q ^ 2 = 2 + r3 → flipAt r3 0 ⟨p, q⟩ (Co.real 1) = fun _ => 0 := fun p q h => psi_origin r3 _ _ (by
    apply Cert.ce <;> simp only [D, Cert.mre, Cert.mim, Cert.are, Cert.aim, Cert.sre, Cert.sim, Co.real] <;> grind)
  have a := O t 0 (by grind)
  refine ⟨(⟨t, 0⟩, Co.real 1), (⟨-t, 0⟩, Co.real 1), (⟨0, u⟩, Co.real 1), (⟨0, -u⟩, Co.real 1), ?_, ?_, ?_, ?_, ?_, ?_,
    a.trans (O _ _ (by grind)).symm, a.trans (O _ _ (by grind)).symm, a.trans (O _ _ (by grind)).symm⟩
  all_goals
    intro e
    have e1 := congrArg Co.re e
    have e2 := congrArg Co.im e
    simp only [Cert.mre, Cert.mim, Co.real] at e1 e2
    grind
/-- THE CLAIM. α is the field of real numbers: `H` says that bounded sets have least upper bounds. E f is the energy of the surface f, and `Regular p` says
    that p is a regular homotopy (a C¹-continuous path of smooth immersions of the sphere). Neither is defined here; what is used about them is in the hypotheses.
    `Cert.parts r3 j` are the partial derivatives of the two halves of the path, (1, s) and (s, 1); that they are the derivatives is part of their type.
    About the energy: `energy` (while the surface has no crease, its energy is the integral of H² dA over the sphere), `plane` (at s = 0 the sphere
    without one point serves as well), `turn`, `relabel` (it ignores a quarter turn of space and the relabelling z ↦ i/conj z of the sphere).
    From topology and geometry: `reg` (Lean's immersion statement gives a regular homotopy), `hughes` (every eversion has four sheets meeting at some time;
    paper, Section 5), `liYau` (that costs 16π; Li and Yau 1982).
    Conclusions: the flip is an eversion; it costs at most 16π, and 16π only at s = 0, where four sheets meet; no eversion has a lower peak. -/
theorem price_is_16pi (H : Complete α) (r3 : α) (hr3 : r3 = sqrt 3) (E : Surf α → α)
    (energy : ∀ s, (Immersed (Cert.parts r3 0) s → E (Path r3 1 s) = total fun k x y => h (Cert.parts r3 0 k s) x y pow52) ∧
      (Immersed (Cert.parts r3 1) s → E (Path r3 s 1) = total fun k x y => h (Cert.parts r3 1 k s) x y pow52))
    (plane : (∀ x y, C r3 ⟨x, y⟩ ⟨1, 0⟩ ≠ 0 ∧ 0 < g (Cert.parts r3 0 0 0) x y) →
      ∀ I, PlaneInt (fun x y => h (Cert.parts r3 0 0 0) x y pow52) I → E (Path r3 1 0) = I)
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
  have r2 : 0 < 2 - r3 := Classical.byContradiction fun c => by
    have := Cert.mul_nn (show 0 ≤ r3 - 2 by grind) (show 0 ≤ r3 + 2 by grind); grind
  have rt := Cert.pow52_ok H
  have h0 : E (Path r3 1 0) = 16 * pi := Half.halfway_16pi H r3 r1 pow52 rt _ plane
  have mirror : ∀ u v, E (Path r3 u (-v)) = E (Path r3 u v) := fun u v => by
    rw [← relabel (Path r3 u (-v)), ← turn (Path r3 u v)]
    congr 1; funext a b c; exact path_mirror r3 u v a b c
  obtain ⟨imm, low, last⟩ := Cert.path_core Cert.chainA Cert.chainB Cert.chainC (by decide) (by decide) (by decide)
    H r3 pi ⟨Cert.lle r0, r1⟩ (Cert.pi_low H) pow52 rt (fun s => E (Path r3 1 s)) (fun s => E (Path r3 s 1))
    (fun s => mirror 1 s) (fun s => (energy s).1) (fun s => (energy s).2)
  have hpi := Cert.pi_low H
  generalize (pi : α) = pi at *
  have key : ∀ s, 0 ≤ s → s ≤ 1 → E (flipAt r3 s) ≤ 16 * pi ∧ (E (flipAt r3 s) = 16 * pi ↔ s = 0) := fun s s0 s1 => by
    by_cases z : s = 0
    · subst z; unfold flipAt; rw [corner_0]; exact ⟨by grind, by grind⟩
    · unfold flipAt corner; rw [ite_eq_right (by grind)]
      by_cases c : 2 * s ≤ 1
      · rw [ite_eq_left c]; have := low (2 * s) (by grind) c; constructor <;> grind
      · rw [ite_eq_right c]; have := last (2 - 2 * s) (by grind) (by grind); constructor <;> grind
  refine ⟨⟨reg imm, flip_opposite_ends r3⟩, fun s a b => ?_,
    flip_four_sheets r3 (sqrt (2 - r3)) (sqrt (2 + r3)) r1 (Cert.sqrt_ok H r2).2 (Cert.sqrt_ok H (by grind)).2, fun p rp ep b hb => ?_⟩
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
   and H² dA = Δ log C dx dy. Flux.lean integrates Δ log C over the plane. -/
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
/-- a sum of two squares is 0 only for a = b = 0 -/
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
/-! rules of the inner product -/
theorem dc (u v : Vec α) : dot u v = dot v u := by simp only [Spec.dot]; grind
theorem da (u v w : Vec α) : dot (fun k => u k + v k) w = dot u w + dot v w := by simp only [Spec.dot]; grind
theorem ds (u v w : Vec α) : dot (fun k => u k - v k) w = dot u w - dot v w := by simp only [Spec.dot]; grind
theorem dm (u w : Vec α) (s : α) : dot (fun k => u k * s) w = dot u w * s := by simp only [Spec.dot]; grind
theorem da' (u v w : Vec α) : dot w (fun k => u k + v k) = dot w u + dot w v := by simp only [Spec.dot]; grind
theorem ds' (u v w : Vec α) : dot w (fun k => u k - v k) = dot w u - dot w v := by simp only [Spec.dot]; grind
theorem dm' (u w : Vec α) (s : α) : dot w (fun k => u k * s) = dot w u * s := by simp only [Spec.dot]; grind
/-- the inner product of two derivatives of A/C -/
theorem quad {C i Q Cx Cy Qx Qy K : α} {A Ax Ay : Vec α} (hi : C * i = 1) (j0 : dot A A = Q * C) (j3 : 2 * dot Ax Ay = Cx * Qy + Cy * Qx + 2 * K)
    (j5 : 2 * dot A Ax = Qx * C + Q * Cx) (j6 : 2 * dot A Ay = Qy * C + Q * Cy) :
    dot (fun k => (Ax k - A k * i * Cx) * i) (fun k => (Ay k - A k * i * Cy) * i) = K * i^2 := by
  simp only [ds, ds', dm, dm', dc Ax A]; grind
/-- the normal is orthogonal to a derivative of A/C -/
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
/-- C of Spec.lean -/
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
/-- S is positive -/
theorem Spos (r x y : α) (h : r^2 = 3) : 0 < S r x y := by
  have := sqs (p r x y).re; have := sqs (p r x y).im; have := sqs (q r x y).re; have := sqs (q r x y).im
  by_cases c : 0 < S r x y
  · exact c
  unfold S at c
  obtain ⟨p1, p2⟩ := sq2 (a := (p r x y).re) (b := (p r x y).im) (by grind)
  obtain ⟨q1, q2⟩ := sq2 (a := (q r x y).re) (b := (q r x y).im) (by grind)
  simp only [p, q] at p1 p2 q1 q2; grind
/-- |E| ≤ s, from the squares -/
theorem sq_le {E s : α} (s0 : 0 ≤ s) (h : E ^ 2 ≤ s ^ 2) : 0 ≤ s + E := by
  by_cases c : 0 ≤ s + E
  · exact c
  · have := OrderedRing.mul_pos (show 0 < -(s + E) by grind) (show 0 < s - E by grind); grind
/-- C is positive -/
theorem Cpos (r x y : α) (h : r^2 = 3) : 0 < (Cn r x y).v := by
  -- with z² = a + ib and s = |z|²
  obtain ⟨a, b, s, e1, s0, e⟩ : ∃ a b s, a^2 + b^2 = s^2 ∧ 0 ≤ s ∧
      (Cn r x y).v = 9/256 * (1 + s^4) + s * (1 + s^2) + (s^2 - 1) * (r * (9/64*a - 3/8*b)) + 301/128*a^2 + 3/4*a*b + 191/128*b^2 :=
    ⟨x^2-y^2, 2*x*y, x^2+y^2, by grind, by have := sqs x; have := sqs y; grind, by un⟩
  have ha := sqs (a + b); have ha' := sqs a; have hb' := sqs b; have hs := sqs (s * s); have o := OrderedRing.zero_lt_one (R := α)
  have k : (r * (9/64*a - 3/8*b))^2 ≤ s^2 := by rw [show (r * (9/64*a - 3/8*b))^2 = 3 * (9/64*a - 3/8*b)^2 by grind]; grind
  rw [e]; clear e h
  generalize r * (9/64*a - 3/8*b) = E at *
  have := mul_nn (sqs s) (sq_le s0 k); have := sq_le (E := -E) s0 (by grind); grind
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
end Half
~~~~

# FILE Flux.lean

~~~~text
/- The divergence theorem for Δ log C on the squares [-R,R]²: the integral of Δ log C over the plane is 16π, so the halfway surface costs 16π. -/
import Halfway
import Pi
import Density
open Lean Lean.Grind Std Spec
open Cert hiding dot
universe w
namespace Half
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
/-! ## The divergence theorem on the square [-1,1]² -/
section
variable (H : Complete α)
include H
/-- substitution of q x, whether the integrals exist or not -/
theorem int_scale {q c d : α} (q0 : 0 < q) (c0 : 0 < c) (hd : c * d = q) (f : α → α) : integral (-q) q f = d * integral (-1) 1 fun x => c * f (q * x) := by
  have i := inv1 q0; have j := inv1 c0
  by_cases h : Prm (-q) q f
  · obtain ⟨F, hF⟩ := h
    have B : ∀ {x : α}, -1 ≤ x → x ≤ 1 → -q ≤ q * x ∧ q * x ≤ q := fun a b => by
      have := OrderedRing.mul_le_mul_of_nonneg_left a (lle q0); have := OrderedRing.mul_le_mul_of_nonneg_left b (lle q0); constructor <;> grind
    rw [integral_eq H (by grind) hF, integral_eq H (by grind) fun x a b => ((((hF (0 + q * x) (by grind) (by grind)).aff 0 q q0).smul (c * q⁻¹)).congr (fun _ => rfl) (by
      rw [show 0 + q * x = q * x by grind]; grind) : HasD _ (c * f (q * x)) x), show 0 + q * 1 = q by grind, show 0 + q * -1 = -q by grind]; grind
  · have k : ¬Prm (-1) 1 fun x => c * f (q * x) := fun ⟨F, hF⟩ => h ⟨fun x => (q * c⁻¹) * F (0 + q⁻¹ * x), fun x a b => by
      have := OrderedRing.mul_le_mul_of_nonneg_left a (lle (inv_pos q0)); have := OrderedRing.mul_le_mul_of_nonneg_left b (lle (inv_pos q0))
      exact (((hF (0 + q⁻¹ * x) (by grind) (by grind)).aff 0 _ (inv_pos q0)).smul (q * c⁻¹)).congr (fun _ => rfl)
        (by dsimp only; rw [show q * (0 + q⁻¹ * x) = x by grind]; grind)⟩
    unfold Prm at h k; unfold integral; rw [dif_neg h, dif_neg k]; grind
/-- the integral of ∂F/∂x + ∂G/∂y over the square is the integral of F and G over the edges -/
theorem green {F F1 G G1 : α → α → α} (hF : ∀ s, Near s fun p => F p.1 p.2.2) (hF1 : ∀ s, Near s fun p => F1 p.1 p.2.2) (hG : ∀ s, Near s fun p => G p.2.2 p.1)
    (DF : ∀ x y, HasD (fun t => F t y) (F1 x y) x) (DG : ∀ x y, HasD (fun t => G x t) (G1 x y) y) :
    integral2 (fun x y => F1 x y + G1 x y) = integral (-1) 1 (fun y => F 1 y - F (-1) y) + integral (-1) 1 fun x => G x 1 - G x (-1) := by
  have ab : (-1 : α) ≤ 1 := by grind
  obtain ⟨Φ, hΦ⟩ := ((hG 1).prm H).lin ((hG (-1)).prm H) 1 (-1)
  unfold integral2
  rw [integral_eq H ab (F := fun x => integral (-1) 1 (F x) + Φ x) fun x h k => ?_,
    int_lin H ab (k := fun y => F 1 y - F (-1) y) ((hF 1).prm H) ((hF (-1)).prm H) 1 (-1) fun _ _ _ => by grind,
    integral_eq H ab fun x h k => (hΦ x h k).congr (b := G x 1 - G x (-1)) (fun _ => rfl) (by grind)]
  · grind
  obtain ⟨P, hP⟩ := (hF1 x).prm H
  rw [integral_eq H ab fun y h k => (hP y h k).add (DG x y), show ∀ a b c d : α, a + b - (c + d) = a - c + (1 * b + -1 * d) by intros; grind, ← integral_eq H ab hP]
  refine HasD.add ?_ (hΦ x h k)
  exact (hF x).both (P := fun _ => _) (hF1 x) fun δ K K' d0 a b => On.int_D H (a.le (show K ≤ K + K' by have := b.1; grind)) (b.le (by have := a.1; grind)) d0
    (fun s _ v _ _ _ => DF s v) (u := 0) (Bd.zero.mono (by grind)) (.z (by grind))
end
/-! ## The case of C: the square |x|, |y| ≤ R is the square [-1,1]² in homogeneous coordinates with t = 1/R -/
/-- C and its derivatives in homogeneous coordinates: z = (x + iy)/t -/
def chA {A} [Ar A] (r t x y : A) : J A := (psiND r (⟨⟨x, Ar.cst 1 0, zr, zr, zr, zr⟩, ⟨y, zr, Ar.cst 1 0, zr, zr, zr⟩⟩, ⟨J.cst t, J.cst zr⟩)).2
abbrev Ch (r t x y : α) : J α := @chA α arA r t x y
/-- C_x/C and its derivative in x -/
abbrev Fx (r t x y : α) : α := (Ch r t x y).x * (Ch r t x y).v⁻¹
abbrev Fxx (r t x y : α) : α := (Ch r t x y).xx * (Ch r t x y).v⁻¹ + (Ch r t x y).x * -((Ch r t x y).x * ((Ch r t x y).v⁻¹ * (Ch r t x y).v⁻¹))
/-- writes them out as polynomials -/
macro "poly" : tactic => `(tactic| (simp only [Ch, chA, Cn, nd, ch, bx, by']; jets))
/-- t = 1 is the plane -/
theorem Ch_one (r x y : α) : Cn r x y = Ch r 1 x y := by poly
/-- C is homogeneous of degree 8 -/
theorem Ch_hom (r q t x y : α) : (Ch r (q*t) (q*x) (q*y)).v = q^8 * (Ch r t x y).v ∧ (Ch r (q*t) (q*x) (q*y)).x = q^7 * (Ch r t x y).x ∧
    (Ch r (q*t) (q*x) (q*y)).y = q^7 * (Ch r t x y).y ∧ (Ch r (q*t) (q*x) (q*y)).xx + (Ch r (q*t) (q*x) (q*y)).yy = q^6 * ((Ch r t x y).xx + (Ch r t x y).yy) := by
  poly; and_intros <;> grind (ringSteps := 10000000)
/-- turning the plane by a right angle changes the sign of √3 -/
theorem Ch_turn (r t x y : α) : (Ch r t x y).v = (Ch (-r) t (-y) x).v ∧ (Ch r t x y).y = -(Ch (-r) t (-y) x).x := by poly; constructor <;> grind (ringSteps := 10000000)
/-- the terms of degree 8 -/
theorem Ch_zero (r x y : α) : (Ch r 0 x y).v = 9/256 * (x^2+y^2)^4 ∧ (Ch r 0 x y).x = 9/32 * x * (x^2+y^2)^3 := by poly; constructor <;> grind
/-- C and its derivatives are bounded with the Lipschitz condition, as polynomials -/
theorem Ch_near (r : α) {s : α} {T X Y : X3 α → α} (hT : Near s T) (hX : Near s X) (hY : Near s Y) : Near s (fun p => (Ch r (T p) (X p) (Y p)).v) ∧
    Near s (fun p => (Ch r (T p) (X p) (Y p)).x) ∧ Near s fun p => (Ch r (T p) (X p) (Y p)).xx := by
  let c := letI := arN s; chA (⟨_, .cst r⟩ : Fn s) ⟨T, hT⟩ ⟨X, hX⟩ ⟨Y, hY⟩
  exact ⟨cast (congrArg _ (by krfl)) c.v.2, cast (congrArg _ (by krfl)) c.x.2, cast (congrArg _ (by krfl)) c.xx.2⟩
/-- C > 0 where t > 0 -/
theorem Ch_pos {r t x y : α} (h : r ^ 2 = 3) (ht : 0 < t) : 0 < (Ch r t x y).v := by
  have i := inv1 ht; have := Cpos r (t⁻¹ * x) (t⁻¹ * y) h
  rw [Ch_one, show (1:α) = t⁻¹ * t by grind, (Ch_hom ..).1] at this
  exact Classical.byContradiction fun k => by have := mul_nn (lle (pow_ps (inv_pos ht) 8)) (show 0 ≤ -(Ch r t x y).v by grind); grind
/-- one half of the flux: the integral of C_x/C over the edges x = ±1 is continuous at t = 0, where C_x/C = 8x/(x²+y²) -/
theorem flux (H : Complete α) (r : α) {ε : α} (he : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ t, 0 < t → t ≤ δ → Bd (integral (-1) 1 (fun y => Fx r t 1 y - Fx r t (-1) y) - 8 * pi) ε := by
  have z : ∀ x y : α, x ^ 2 = 1 → 0 < x ^ 2 + y ^ 2 := fun x y e => by have := OrderedRing.sq_nonneg (a := y); have := OrderedRing.zero_lt_one (R := α); grind
  have N : ∀ x : α, x ^ 2 = 1 → Near 0 fun p => Fx r p.1 x p.2.2 := fun x e => by
    obtain ⟨a, b, _⟩ := Ch_near (s := 0) r .s (.cst x) .v
    exact b.mul (a.inv H fun u v _ _ => by dsimp only; rw [(Ch_zero ..).1]; have := pow_ps (z x v e) 4; grind)
  have n := (N 1 (by grind)).sub (N (-1) (by grind))
  have E : integral (-1) 1 (fun y => Fx r 0 1 y - Fx r 0 (-1) y) = 8 * pi := by
    rw [pi, int_lin H (by grind) (pi_prm H) (pi_prm H) 8 0 fun y _ _ => ?_]
    · grind
    have s0 := z 1 y (by grind); have i := inv1 s0; have j := inv1 (OrderedRing.mul_pos (show 0 < (9/256 : α) by grind) (pow_ps s0 4))
    rw [Fx, Fx, (Ch_zero ..).1, (Ch_zero ..).2, (Ch_zero ..).1, (Ch_zero ..).2, show (-1 : α) ^ 2 = 1 ^ 2 by grind,
      Field.div_eq_mul_inv, show 1 + y ^ 2 = 1 ^ 2 + y ^ 2 by grind]
    generalize 1 ^ 2 + y ^ 2 = s at *; generalize (9/256 * s ^ 4)⁻¹ = I at *; generalize s⁻¹ = J at *; grind
  obtain ⟨δ, K, d0, h⟩ := n
  have h := h.int H; obtain ⟨d, a, b⟩ := small h.1 he; obtain ⟨d, a', b1, b2⟩ := min2 a d0
  refine ⟨d, a', fun t t0 t1 => ?_⟩
  have o : Bd (0 : α) 1 := Bd.zero.mono (by grind)
  have := (h.2 (0, 0, 0) (t, 0, 0) t ⟨.z (lle d0), o, o, ⟨by grind, by grind⟩, o, o, ⟨by grind, by grind⟩, .z (lle t0), .z (lle t0)⟩).2.2
  dsimp only at this; rw [E] at this
  exact this.mono (by have := OrderedRing.mul_le_mul_of_nonneg_left (show t ≤ d by grind) h.1; have := OrderedRing.mul_le_mul_of_nonneg_left b1 h.1; grind)
/-- the integral of Δ log C over the plane is 16π -/
theorem C_flux (H : Complete α) (r : α) (h : r ^ 2 = 3) : PlaneInt (fun x y =>
    ((Cn r x y).v * ((Cn r x y).xx + (Cn r x y).yy) - (Cn r x y).x ^ 2 - (Cn r x y).y ^ 2) / (Cn r x y).v ^ 2) (16 * pi) := fun ε he => by
  obtain ⟨A, A0, hA⟩ := flux H r (half_pos' he); obtain ⟨B, B0, hB⟩ := flux H (-r) (half_pos' he)
  obtain ⟨t0, p0, p1, p2⟩ := min2 A0 B0
  refine ⟨t0⁻¹, fun R hR => ?_⟩
  have R0 : 0 < R := by have := inv_pos p0; grind
  have i := inv1 R0; have t0 := inv_pos R0
  have tl := (inv_le (inv_pos p0) hR).2; rw [Field.inv_inv] at tl
  have hA := hA _ t0 (by grind); have hB := hB _ t0 (by grind)
  have hr : (-r) ^ 2 = 3 := by grind
  have c := fun {r x y : α} (h : r ^ 2 = 3) => (show (Ch r R⁻¹ x y).v ≠ 0 by have := Ch_pos (x := x) (y := y) h t0; grind)
  have j : ∀ x y, JD (Ch r R⁻¹) x y := fun x y =>
    (psiD r (ab := fun x y => letI := arA (α := α); (⟨bx x, by' y⟩, ⟨J.cst R⁻¹, J.cst zr⟩)) ⟨bxD x y, byD x y⟩ ⟨JD.cst _, JD.cst _⟩).2
  have N : ∀ {r s : α} {X Y : X3 α → α}, r ^ 2 = 3 → Near s X → Near s Y →
      Near s (fun p => Fx r R⁻¹ (X p) (Y p)) ∧ Near s fun p => Fxx r R⁻¹ (X p) (Y p) := fun {r s X Y} h a b => by
    obtain ⟨a, b, d⟩ := Ch_near r (.cst R⁻¹) a b
    have i := a.inv H fun u v _ _ => Ch_pos h t0
    constructor <;> near
  have G := green H (F := Fx r R⁻¹) (G := fun x y => -Fx (-r) R⁻¹ (-y) x) (fun s => (N h .s .v).1) (fun s => (N h .s .v).2) (fun s => (N hr (.neg .s) .v).1.neg)
    (fun x y => (j x y).dxx.mul ((j x y).dx.inv (c h)))
    fun x y => ((j x y).dyy.mul ((j x y).dy.inv (c h))).congr (fun y => by rw [(Ch_turn r _ x y).1, (Ch_turn r _ x y).2]; grind) rfl
  rw [show (fun x => -Fx (-r) R⁻¹ (-1) x - -Fx (-r) R⁻¹ (- -1) x) = fun x => Fx (-r) R⁻¹ 1 x - Fx (-r) R⁻¹ (-1) x by funext x; rw [show - -(1:α) = 1 by grind]; grind] at G
  have S : ∀ f : α → α → α, integral (-R) R (fun x => integral (-R) R (f x)) = integral2 fun x y => R * R * f (R * x) (R * y) := fun f => by
    rw [int_scale H R0 R0 (d := 1) (by grind)]; unfold integral2; rw [Semiring.one_mul]; congr; funext x
    rw [int_scale H R0 (OrderedRing.mul_pos R0 R0) (d := R⁻¹) (by grind)]; grind
  rw [S, show (fun x y => R * R * _) = _ from ?_, G]
  · constructor <;> grind [Bd]
  funext x y
  obtain ⟨h1, h2, h3, h4⟩ := Ch_hom r R R⁻¹ x y
  rw [i, ← Ch_one] at h1 h2 h3 h4; rw [h1, h2, h3, h4]
  have v := Field.mul_inv_cancel (c (x := x) (y := y) h)
  have e : ((R ^ 8 * (Ch r R⁻¹ x y).v) ^ 2)⁻¹ = (R⁻¹ ^ 8 * (Ch r R⁻¹ x y).v⁻¹) ^ 2 := by
    refine inv_eq ?_; generalize (Ch r R⁻¹ x y).v⁻¹ = I at *; generalize R⁻¹ = t at *
    rw [show (R ^ 8 * (Ch r t x y).v) ^ 2 * (t ^ 8 * I) ^ 2 = (R * t) ^ 16 * ((Ch r t x y).v * I) ^ 2 by clear v i; grind, i, v]; grind
  rw [Field.div_eq_mul_inv, e]; clear e G hA hB j N c S h1 h2 h3 h4
  dsimp only [Fx, Fxx]
  generalize (Ch r R⁻¹ x y).v⁻¹ = I at *
  grind
/-- The halfway surface costs 16π. W is the energy; `plane`: rectangle 0 with all (x, y) allowed is the z-plane, the sphere without the point z = ∞.
    If the halfway surface is an immersion there, its energy is the integral of H² dA over that plane. -/
theorem halfway_16pi (H : Complete α) (r3 : α) (hr3 : r3 ^ 2 = 3) (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1) (W : α)
    (plane : (∀ x y, C r3 ⟨x, y⟩ ⟨1, 0⟩ ≠ 0 ∧ 0 < g (Cert.parts r3 0 0 0) x y) →
      ∀ I, PlaneInt (fun x y => Spec.h (Cert.parts r3 0 0 0) x y rt) I → W = I) : W = 16 * pi := by
  have D := fun x y => density r3 x y hr3 rt hrt
  refine plane (fun x y => ⟨by rw [C_eq]; have := Cpos r3 x y hr3; grind, (D x y).1⟩) _ ?_
  simp only [D]; exact C_flux H r3 hr3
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
~~~~
