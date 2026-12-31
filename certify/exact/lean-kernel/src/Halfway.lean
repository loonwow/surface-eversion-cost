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
