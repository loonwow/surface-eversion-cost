/- The surfaces of Stages 2 and 3: p and q have four simple poles and nothing else. X is written down with logarithms. -/
import Ends
open Lean Lean.Grind Std Spec Cert
universe w
namespace Hand
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
open Co
/-- Σ cⱼ/(z - aⱼ) -/
def pf (a c : Fin 4 → Co α) (z : Co α) : Co α := c 0 * (z - a 0)⁻¹ + c 1 * (z - a 1)⁻¹ + c 2 * (z - a 2)⁻¹ + c 3 * (z - a 3)⁻¹
/-- the constant term of `pf a c` at the pole aⱼ -/
def reg (a c : Fin 4 → Co α) : Fin 4 → Co α
  | 0 => c 1 * (a 0 - a 1)⁻¹ + c 2 * (a 0 - a 2)⁻¹ + c 3 * (a 0 - a 3)⁻¹
  | 1 => c 0 * (a 1 - a 0)⁻¹ + c 2 * (a 1 - a 2)⁻¹ + c 3 * (a 1 - a 3)⁻¹
  | 2 => c 0 * (a 2 - a 0)⁻¹ + c 1 * (a 2 - a 1)⁻¹ + c 3 * (a 2 - a 3)⁻¹
  | 3 => c 0 * (a 3 - a 0)⁻¹ + c 1 * (a 3 - a 1)⁻¹ + c 2 * (a 3 - a 2)⁻¹
theorem pf_pole {a : Fin 4 → Co α} (c : Fin 4 → Co α) (n : ∀ i j, i ≠ j → a i - a j ≠ 0) (j : Fin 4) : Pole (pf a c) (c j) (reg a c j) (a j) := by
  have R : ∀ k, j ≠ k → Pole (fun z => c k * (z - a k)⁻¹) (c k * 0) (c k * (a j - a k)⁻¹) (a j) := fun k h => (Pole.reg (n j k h)).smul (c k)
  have S := (Pole.simple (a j)).smul (c j)
  have fix : ∀ {f : Co α → Co α} {u v u' v' b}, Pole f u v b → u' = u → v' = v → Pole f u' v' b := fun h e f => by rw [e, f]; exact h
  match j with
  | 0 => exact fix (((S.add (R 1 (by decide))).add (R 2 (by decide))).add (R 3 (by decide))) (by grind) (by unfold reg; grind)
  | 1 => exact fix ((((R 0 (by decide)).add S).add (R 2 (by decide))).add (R 3 (by decide))) (by grind) (by unfold reg; grind)
  | 2 => exact fix ((((R 0 (by decide)).add (R 1 (by decide))).add S).add (R 3 (by decide))) (by grind) (by unfold reg; grind)
  | 3 => exact fix ((((R 0 (by decide)).add (R 1 (by decide))).add (R 2 (by decide))).add S) (by grind) (by unfold reg; grind)
/-- the product of two such sums as a sum of double and simple poles -/
theorem pf_mul {a : Fin 4 → Co α} (u w : Fin 4 → Co α) (n : ∀ i j, i ≠ j → a i - a j ≠ 0) {z : Co α} (hz : ∀ j, 0 < nsq (z - a j)) :
    let T := fun j => u j * w j * ((z - a j)⁻¹ * (z - a j)⁻¹) + (u j * reg a w j + reg a u j * w j) * (z - a j)⁻¹
    pf a u z * pf a w z = T 0 + T 1 + T 2 + T 3 := by
  -- 1/((z-a)(z-b)) = (1/(z-a) - 1/(z-b))/(a-b)
  have P : ∀ j k, j ≠ k → (z - a j)⁻¹ * (z - a k)⁻¹ = (a j - a k)⁻¹ * ((z - a j)⁻¹ - (z - a k)⁻¹) ∧ (a k - a j)⁻¹ = -(a j - a k)⁻¹ := fun j k h => by
    have := Field.mul_inv_cancel (ne_of (hz j)); have := Field.mul_inv_cancel (ne_of (hz k))
    have := Field.mul_inv_cancel (n j k h); have := Field.mul_inv_cancel (n k j h.symm); constructor <;> grind
  obtain ⟨p1, q1⟩ := P 0 1 (by decide); obtain ⟨p2, q2⟩ := P 0 2 (by decide); obtain ⟨p3, q3⟩ := P 0 3 (by decide)
  obtain ⟨p4, q4⟩ := P 1 2 (by decide); obtain ⟨p5, q5⟩ := P 1 3 (by decide); obtain ⟨p6, q6⟩ := P 2 3 (by decide)
  clear P hz n
  simp only [reg, pf, q1, q2, q3, q4, q5, q6]; clear q1 q2 q3 q4 q5 q6
  generalize (z - a 0)⁻¹ = s0 at *; generalize (z - a 1)⁻¹ = s1 at *; generalize (z - a 2)⁻¹ = s2 at *; generalize (z - a 3)⁻¹ = s3 at *
  generalize (a 0 - a 1)⁻¹ = d1 at *; generalize (a 0 - a 2)⁻¹ = d2 at *; generalize (a 0 - a 3)⁻¹ = d3 at *
  generalize (a 1 - a 2)⁻¹ = d4 at *; generalize (a 1 - a 3)⁻¹ = d5 at *; generalize (a 2 - a 3)⁻¹ = d6 at *
  grind
/-- one end: Re(-A/(z - a)) + Re(r) log|z - a| -/
noncomputable def term (a A r z : Co α) : α := (-A * (z - a)⁻¹).re + r.re * lg (nsq (z - a)) / 2
/-- X = Re ∫ Φ for p = Σ uⱼ/(z - aⱼ), q = Σ wⱼ/(z - aⱼ) with real residues -/
noncomputable def Sur (a u w : Fin 4 → Co α) (z : Co α) : Vec α := fun c =>
  let T := fun j => term (a j) (Phi (u j) (w j) c) (Res (u j) (w j) (reg a u j) (reg a w j) c) z
  T 0 + T 1 + T 2 + T 3
theorem term_D (H : Complete α) {a A r z : Co α} (hr : r.im = 0) (n : 0 < nsq (z - a)) {Z : α → Co α} {v : Co α} {s : α} (e : Z s = z) (V : Vel Z v s) :
    HasD (fun t => term a A r (Z t)) ((A * ((z - a)⁻¹ * (z - a)⁻¹) + r * (z - a)⁻¹) * v).re s := by
  have D := (((CD.id z).sub (.cst a z)).inv (ne_of n)).smul (-A) Z v s e V
  subst e
  have x := V.1.sub (.cst a.re s); have y := V.2.sub (.cst a.im s)
  have L := ((lg_D H n).comp (φ := fun t => nsq (Z t - a)) ((x.mul x).add (y.mul y))).smul (r.re / 2)
  refine (D.1.add L).congr (fun t => by unfold term; grind) ?_
  rw [show -A * -((1 - 0) * ((Z s - a)⁻¹ * (Z s - a)⁻¹)) = A * ((Z s - a)⁻¹ * (Z s - a)⁻¹) by grind,
    show (A * ((Z s - a)⁻¹ * (Z s - a)⁻¹) + r * (Z s - a)⁻¹) * v = A * ((Z s - a)⁻¹ * (Z s - a)⁻¹) * v + r * ((Z s - a)⁻¹ * v) by grind, add_re, mul_re r, hr]
  simp only [mul_re, inv_re, inv_im, sub_re, sub_im]; generalize (nsq (Z s - a))⁻¹ = I; generalize A.re * _ - _ = J; grind
/-- X has the data p, q away from the poles -/
theorem sur_data (H : Complete α) {a u w : Fin 4 → Co α} (n : ∀ i j, i ≠ j → a i - a j ≠ 0) (r : ∀ j c, (Res (u j) (w j) (reg a u j) (reg a w j) c).im = 0) {z : Co α}
    (hz : ∀ j, 0 < nsq (z - a j)) : Wei (Sur a u w) (pf a u) (pf a w) z := fun Z v s e V c => by
  have T := fun j => term_D H (A := Phi (u j) (w j) c) (r j c) (hz j) e V
  refine ((((T 0).add (T 1)).add (T 2)).add (T 3)).congr (fun _ => rfl) ?_
  rw [← add_re, ← add_re, ← add_re]; congr 1
  have A := pf_mul u u n hz; have B := pf_mul w w n hz; have C := pf_mul u w n hz; dsimp only at A B C
  match c with
  | 0 | 1 | 2 => simp only [Phi, Res, A, B, C]; clear A B C; grind
/-- near a pole there is no other pole -/
theorem near_pole {a : Fin 4 → Co α} (n : ∀ i j, i ≠ j → a i - a j ≠ 0) (j : Fin 4) : ∃ d, 0 < d ∧ ∀ z, 0 < nsq (z - a j) → nsq (z - a j) < d → ∀ i, 0 < nsq (z - a i) := by
  have P : ∀ i, ∃ d, 0 < d ∧ ∀ z, 0 < nsq (z - a j) → nsq (z - a j) < d → 0 < nsq (z - a i) := fun i => by
    by_cases c : i = j
    · subst c; exact ⟨1, OrderedRing.zero_lt_one, fun z h _ => h⟩
    · refine ⟨_, nsq_pos (n i j c), fun z h k => nsq_pos fun e => ?_⟩
      rw [show z - a j = a i - a j by grind] at k; grind
  obtain ⟨d0, h0, p0⟩ := P 0; obtain ⟨d1, h1, p1⟩ := P 1; obtain ⟨d2, h2, p2⟩ := P 2; obtain ⟨d3, h3, p3⟩ := P 3
  obtain ⟨x, x0, x1, x2⟩ := min2 h0 h1; obtain ⟨y, y0, y1, y2⟩ := min2 h2 h3; obtain ⟨d, d0, d1, d2⟩ := min2 x0 y0
  exact ⟨d, d0, fun z a b i => match i with | 0 => p0 z a (by grind) | 1 => p1 z a (by grind) | 2 => p2 z a (by grind) | 3 => p3 z a (by grind)⟩
end Hand
