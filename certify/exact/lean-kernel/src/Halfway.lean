/- The halfway surface costs 16π. Over the z-plane, z = x + iy, it is Ψ = A/C with polynomials A, C. Lean checks: C > 0, Ψ is an immersion,
   and H² dA = Δ log C dx dy. Half16.lean integrates Δ log C over the sphere. -/
import Geometry
open Lean Lean.Grind Std Spec
open Cert hiding dot
universe w
namespace Half
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
/-! ## Ψ = A/C as jets, straight from Spec.lean -/
section
attribute [local instance] arA
variable {j k : α → C2 α} {p q s : α}
theorem _root_.Cert.CD.add (h : CD j p q s) (h' : CD k p q s) : CD (fun t => j t + k t) p q s := ⟨h.re.add h'.re, h.im.add h'.im⟩
theorem _root_.Cert.CD.sub (h : CD j p q s) (h' : CD k p q s) : CD (fun t => j t - k t) p q s := ⟨h.re.sub h'.re, h.im.sub h'.im⟩
theorem _root_.Cert.CD.mul (h : CD j p q s) (h' : CD k p q s) : CD (fun t => j t * k t) p q s :=
  ⟨(h.re.mul h'.re).sub (h.im.mul h'.im), (h.re.mul h'.im).add (h.im.mul h'.re)⟩
theorem _root_.Cert.CD.mi (h : CD j p q s) : CD (fun t => (j t).mi) p q s := ⟨h.im.neg, h.re⟩
theorem _root_.Cert.CD.half (h : CD j p q s) : CD (fun t => (j t).half) p q s := ⟨h.re.sc 1 1, h.im.sc 1 1⟩
/-- finds the rule for each operation -/
macro "jC" : tactic => `(tactic| with_reducible repeat' (first
  | assumption | exact JD.cst _ | apply CD.dot | apply JD.add | apply JD.sub | apply JD.mul | apply JD.neg | apply JD.sc
  | apply CD.add | apply CD.sub | apply CD.mul | apply CD.mi | apply CD.half | apply CD.re | apply CD.im | apply CD.mk))
theorem psiD (r : α) {ab : α → C2 α × C2 α} (h1 : CD (fun t => (ab t).1) p q s) (h2 : CD (fun t => (ab t).2) p q s) :
    (∀ c, JD (fun t => pc c (psiND r (ab t)).1) p q s) ∧ JD (fun t => (psiND r (ab t)).2) p q s := by
  refine ⟨fun c => match c with | 0 | 1 | 2 => ?_, ?_⟩ <;> dsimp only [psiND, pc] <;> jC
theorem psi_v (r : α) (ab : C2 α × C2 α) : (∀ c, (pc c (psiND r ab).1).v = A r (vC ab.1) (vC ab.2) c) ∧ (psiND r ab).2.v = C r (vC ab.1) (vC ab.2) := by
  refine ⟨fun c => ?_, ?_⟩
  · match c with | 0 | 1 | 2 => simp only [pc, A, D, N, vC, Co.real, Co.i, Co.reConj, mre, mim, are, aim, sre, sim]; jets; grind (ringSteps := 1000000)
  · simp only [C, D, Dst, N, vC, Co.real, Co.i, Co.reConj, mre, mim, are, aim, sre, sim]; jets; grind (ringSteps := 1000000)
end
/-- jets of the numerators A and of the denominator C at z = x + iy -/
abbrev nz (r x y : α) := letI := arA (α := α); psiND r (ch 0 x y)
abbrev An (r x y : α) (c : Fin 3) : J α := pc c (nz r x y).1
abbrev Cn (r x y : α) : J α := (nz r x y).2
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
macro "un" : tactic => `(tactic| (simp only [An, Cn, nz, pc, ch, bx, by', Q, QL, Qy, Qx, D0, D1, S, V, B, p, q, dot]; jets; grind (ringSteps := 10000000)))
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
theorem C_eq (r x y : α) : C r ⟨x, y⟩ ⟨1, 0⟩ = (Cn r x y).v := by
  have := ch_v 0 x y; rw [show C r ⟨x, y⟩ ⟨1, 0⟩ = C r (za 0 x y) (zb 0 x y) from rfl, ← this.1, ← this.2]; exact (psi_v ..).2.symm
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
/-- a function has only one derivative -/
theorem HasD_unique {f : α → α} {a b x : α} (h : HasD f a x) (k : HasD f b x) : a = b := by
  have h := h.sub k; obtain ⟨r, hr, c⟩ := abs_ex (a - b); by_cases z : a - b = 0
  · grind
  obtain ⟨δ, d0, h⟩ := h (r / 2) (by have := hr.nonneg; grind)
  have := h (δ / 2) (δ / 2) (by grind) (by grind) (by grind) (by grind)
  have := OrderedRing.mul_pos d0 (show 0 < r by have := hr.nonneg; grind)
  clear h hr k; rcases c with rfl | rfl <;> grind
/-- jets along every curve are determined by their values -/
theorem jet_eq {P Q : α → α → J α} (v : ∀ x y, (P x y).v = (Q x y).v)
    (hP : ∀ {X Y : α → α} {p q s : α}, HasD X p s → HasD Y q s → JD (fun t => P (X t) (Y t)) p q s)
    (hQ : ∀ {X Y : α → α} {p q s : α}, HasD X p s → HasD Y q s → JD (fun t => Q (X t) (Y t)) p q s) (x y : α) : P x y = Q x y := by
  have u := fun x y => hP (HasD.id x) (HasD.cst y x); have u' := fun x y => hQ (HasD.id x) (HasD.cst y x)
  have w := fun x y => hP (HasD.cst x y) (HasD.id y); have w' := fun x y => hQ (HasD.cst x y) (HasD.id y)
  have a : ∀ x y, (P x y).x = (Q x y).x := fun x y => by have := HasD_unique (u x y).v ((u' x y).v.congr (fun _ => v ..) rfl); grind
  have b : ∀ x y, (P x y).y = (Q x y).y := fun x y => by have := HasD_unique (w x y).v ((w' x y).v.congr (fun _ => v ..) rfl); grind
  have c := HasD_unique (u x y).x ((u' x y).x.congr (fun _ => a ..) rfl)
  have d := HasD_unique (w x y).x ((w' x y).x.congr (fun _ => a ..) rfl)
  have e := HasD_unique (w x y).y ((w' x y).y.congr (fun _ => b ..) rfl)
  have v := v x y; have a := a x y; have b := b x y
  generalize P x y = P at *; generalize Q x y = Q at *; cases P; cases Q; simp only at *; congr <;> grind
/-- the surface of the program is A/C -/
theorem quot_eq {r : α} (h : r ^ 2 = 3) (x y : α) (c : Fin 3) : pc c (quot (nd r 0 x y)) = pc c (quot (nz r x y)) := by
  have n : ∀ x y, C r (za 0 x y) (zb 0 x y) ≠ 0 := fun x y => by have := Cpos r x y h; rw [← C_eq] at this; exact fun e => by rw [show C r ⟨x, y⟩ ⟨1, 0⟩ = _ from e] at this; grind
  refine jet_eq (P := fun x y => pc c (quot (nd r 0 x y))) (Q := fun x y => pc c (quot (nz r x y))) (fun x y => ?_) (@fun X Y p q s hX hY => ?_) (@fun X Y p q s hX hY => ?_) x y
  · have := ch_v 0 x y
    refine (Cert.psi_v h 0 x y c (n x y)).trans ?_; rw [quot_v, (psi_v ..).1, (psi_v ..).2]; erw [this.1, this.2]; rfl
  · obtain ⟨h1, h2⟩ := chD 0 hX hY
    exact quot_D (halfD r (quot_D (sphD h1 h2) (sph_den 0 _ _))) ((nd_den h 0 ..).2 (n _ _)) c
  · obtain ⟨h1, h2⟩ := chD 0 hX hY
    have c0 : (Cn r (X s) (Y s)).v ≠ 0 := by have := Cpos r (X s) (Y s) h; grind
    exact quot_D (psiD r h1 h2) c0 c
/-- The halfway surface over the z-plane is an immersion, and H² dA = Δ log C dx dy, where Δ log C = (C ΔC - |∇C|²)/C². -/
theorem density (r x y : α) (h : r ^ 2 = 3) (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1) :
    0 < g (SP r 1 0 0 x y) ∧ Spec.h (SP r 1 0 0 x y) rt =
      ((Cn r x y).v * ((Cn r x y).xx + (Cn r x y).yy) - (Cn r x y).x ^ 2 - (Cn r x y).y ^ 2) / (Cn r x y).v ^ 2 := by
  have c := Cpos r x y h; have s := Spos r x y h
  have hi : (Cn r x y).v * (Cn r x y).v⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have ip := inv_pos c
  have l0 : 0 < S r x y ^ 2 * (Cn r x y).v⁻¹ ^ 2 := by have := OrderedRing.mul_pos s ip; have := OrderedRing.mul_pos this this; grind
  have q0 : ∀ a b c d : α, cub3 1 0 a b c d = a := by intros; unfold cub3; grind
  obtain ⟨X, Y, Z, N⟩ := alg (V := V r x y) (Px := (SP r 1 0 0 x y).x) (Py := (SP r 1 0 0 x y).y)
    (PL := fun k => (SP r 1 0 0 x y).xx k + (SP r 1 0 0 x y).yy k) hi (by grind)
    (funext fun k => (q0 ..).trans ((congrArg J.x (quot_eq h x y k)).trans (by match k with | 0 | 1 | 2 => rfl)))
    (funext fun k => (q0 ..).trans ((congrArg J.y (quot_eq h x y k)).trans (by match k with | 0 | 1 | 2 => rfl)))
    (funext fun k => by
      show cub3 1 0 _ _ _ _ + cub3 1 0 _ _ _ _ = (_ - (cub3 1 0 _ _ _ _ * _ + cub3 1 0 _ _ _ _ * _) * 2 - _) * _
      simp only [q0]; rw [show pc k (quot (nd r (0 : Fin 4).val x y)) = _ from quot_eq h x y k]
      match k with | 0 | 1 | 2 => exact lap _ _ _)
    (i1 r x y h) (i2 r x y h) (i3 r x y h) (i4 r x y h) (i5 r x y h)
    (j0 r x y h) (j1 r x y h) (j2 r x y h) (j3 r x y h) (j5 r x y h) (j6 r x y h) (j7 r x y h)
  have j := j4 r x y h
  have R := Geo.rt_sq hrt l0
  rw [da] at N
  simp only [Spec.h, M, g, E1, F1, G1, normal]
  generalize SP r 1 0 0 x y = d at *
  rw [X, Y, Z]
  generalize dot d.xx (cross d.x d.y) = a at *; generalize dot d.yy (cross d.x d.y) = b at *
  generalize hl : S r x y ^ 2 * (Cn r x y).v⁻¹ ^ 2 = l at *
  rw [show l * l - 0 ^ 2 = l ^ 2 by grind]
  refine ⟨by have := OrderedRing.mul_pos l0 l0; grind, ?_⟩
  exact cost hi s hl N R j
end Half
