/- THE CLAIM IN ONE THEOREM, stated for the actual formula `Spec.Flip`.
   `exact_cost` in Main.lean is pure logic about arbitrary objects. Here the objects are the real ones:
   a surface is a map from points z = a/b of the sphere to space, the path is `Spec.Flip`, "four sheets meet" is a definition,
   the two ends are a definition, and the four-sheet point of the flip at s = 0 is proved.
   What Lean does not have (the energy as an integral over a surface, smoothness, Hughes, Li-Yau, the value 16π) stays a named hypothesis. -/
import Main
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-- a map of the sphere to space, written in homogeneous coordinates z = a/b -/
abbrev Surf (α : Type w) := Co α → Co α → Vec α
/-- F_s as a surface -/
def flipAt (r3 s : α) : Surf α := fun a b => Flip r3 a b s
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
  refine ⟨6, (fun | 0 => 0 | 1 => 6 | 2 => 0), (fun | 0 => 6 | 1 => 0 | 2 => 0), (fun | 0 => 0 | 1 => 0 | 2 => -6), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := OrderedRing.zero_lt_one (R := α); grind
  all_goals try (simp only [dot]; grind)
  · intro a b; obtain ⟨_, ⟨h0, h1, h2⟩, _⟩ := flip_ends r3 a b
    funext c; match c with | 0 | 1 | 2 => simp only [flipAt, lin, h0, h1, h2]; grind
  · intro a b c; obtain ⟨_, ⟨h0, h1, h2⟩, h⟩ := flip_ends r3 a b
    simp only [flipAt, h c]; match c with | 0 | 1 | 2 => simp only [lin, h0, h1, h2]; grind

/-- where D = 0 the halfway surface passes through the origin -/
theorem psi_origin (r3 : α) (a b : Co α) (h : D r3 a b = ⟨0, 0⟩) : flipAt r3 0 a b = fun _ => 0 := by
  funext c
  simp only [flipAt]; rw [(flip_ends r3 a b).1 c]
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

/-- THE CLAIM. E f is the energy of the surface f; `Regular p`: p is a regular homotopy (a C¹-continuous path of C² immersions of the sphere).
    Hypotheses about the energy: `turn`, `relabel` (it ignores a quarter turn of space and the relabelling z ↦ i/conj z of the sphere),
    `half` (the halfway surface costs 16π; paper, Section 3), `paper` (calculus, as in `flip_path`).
    Hypotheses from topology and geometry: `reg` (Lean's immersion statement gives a regular homotopy), `hughes` (every eversion has four sheets
    meeting at some time; paper, Section 6), `liYau` (that costs 16π; Li and Yau 1982).
    Conclusions: the flip is an eversion; it costs at most 16π, and 16π only at s = 0, where four sheets meet; no eversion has a lower peak. -/
theorem price_is_16pi
    (check : Cert.checkOne 30 = true)
    (r3 t u pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (ht : t ^ 2 = 2 - r3) (hu : u ^ 2 = 2 + r3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : PartialsOf r3 (O r3)) (E : Surf α → α) (W1 W2 : α → α)
    (mvt : NegDeriv α)
    (paper : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s) → Analysis d rt J K (fun s => E (flipAt r3 s)) W1 W2)
    (turn : ∀ f, E (fun a b => Cert.quart (f a b)) = E f)
    (relabel : ∀ f, E (fun a b => f (Cert.imul (Cert.conj b)) (Cert.conj a)) = E f)
    (half : E (fun a b => Psi r3 a b) = 16 * pi)
    (Regular : (α → Surf α) → Prop)
    (reg : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s) → Regular (flipAt r3))
    (hughes : ∀ p, Regular p → OppositeEnds p → ∃ s, -1 ≤ s ∧ s ≤ 1 ∧ FourSheets (p s))
    (liYau : ∀ p s, Regular p → -1 ≤ s → s ≤ 1 → FourSheets (p s) → 16 * pi ≤ E (p s)) :
    (Regular (flipAt r3) ∧ OppositeEnds (flipAt r3)) ∧
    (∀ s, -1 ≤ s → s ≤ 1 → E (flipAt r3 s) ≤ 16 * pi ∧ (E (flipAt r3 s) = 16 * pi ↔ s = 0)) ∧
    FourSheets (flipAt r3 0) ∧
    (∀ p, Regular p → OppositeEnds p → ∀ b, (∀ s, -1 ≤ s → s ≤ 1 → E (p s) ≤ b) → 16 * pi ≤ b) := by
  have mirror : ∀ s, E (flipAt r3 (-s)) = E (flipAt r3 s) := fun s => by
    rw [← relabel (flipAt r3 (-s)), ← turn (flipAt r3 s)]
    congr 1; funext a b c; exact flip_mirror r3 a b s c
  have h0 : E (flipAt r3 0) = 16 * pi := by
    rw [← half]; congr 1; funext a b c; exact (flip_ends r3 a b).1 c
  have imm := (flip_path check r3 pi hr3 hpi rt hrt K J hJ d _ W1 W2 mvt paper).1
  have cost := whole_flip check r3 pi hr3 hpi rt hrt K J hJ d _ W1 W2 mvt paper mirror h0
  refine ⟨⟨reg imm, flip_opposite_ends r3⟩, fun s a b => ⟨(cost s a b).1, (cost s a b).2, fun e => by rw [e]; exact h0⟩,
    flip_four_sheets r3 t u hr3 ht hu, fun p rp ep b hb => ?_⟩
  obtain ⟨s, a, c, q⟩ := hughes p rp ep
  exact Std.le_trans (liYau p s rp a c q) (hb s a c)
