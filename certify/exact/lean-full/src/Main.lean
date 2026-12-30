/- HOW THE PIECES JOIN, for the one formula. This replaces `Assembly.lean` (which belongs to the first version of the route):
   no Willmore flow, no theorem on diffeomorphisms of the sphere, no separate last stretch.
   Facts of geometry that Lean does not have are hypotheses; each is named. -/
import Statement2
import Bridge
import Cross
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-- The whole flip, -1 ≤ s ≤ 1. V s is the energy of F_s.
    `mirror`: V(-s) = V(s), because by `flip_mirror` F_(-s) is F_s relabelled and turned, and the energy ignores both.
    `half`: the halfway surface costs 16π (paper, Section 3; not checked by Lean).
    Conclusion: the energy never exceeds 16π, and equals it only at s = 0.
    About negative s Lean knows only `mirror` here. That F_s is an immersion there too follows from `flip_mirror` on paper. -/
theorem whole_flip
    (check : Cert.checkOne 30 = true)
    (r3 pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : PartialsOf r3 (O r3)) (V W1 W2 : α → α)
    (mvt : NegDeriv α)
    (paper : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s) → Analysis d rt J K V W1 W2)
    (mirror : ∀ s, V (-s) = V s) (half : V 0 = 16 * pi) :
    ∀ s, -1 ≤ s → s ≤ 1 → V s ≤ 16 * pi ∧ (V s = 16 * pi → s = 0) := by
  obtain ⟨_, _, dec, last⟩ := flip_path check r3 pi hr3 hpi rt hrt K J hJ d V W1 W2 mvt paper
  have key : ∀ s, 0 ≤ s → s ≤ 1 → V s ≤ 16 * pi ∧ (V s = 16 * pi → s = 0) := fun s h0 h1 => by
    by_cases e : s = 0
    · rw [e]; exact ⟨by grind, fun _ => rfl⟩
    · by_cases q : s ≤ 98/100
      · have := dec 0 s (by grind) (by grind) q
        exact ⟨by grind, by grind⟩
      · have := last s (by grind) h1
        exact ⟨by grind, by grind⟩
  intro s h0 h1
  by_cases p : 0 ≤ s
  · exact key s p h1
  · have := key (-s) (by grind) (by grind)
    rw [mirror] at this; exact ⟨this.1, fun h => by have := this.2 h; grind⟩

/-- 16π is the exact price. `Path` is the type of eversions, E p t the energy of p at time t, `four p t`: four sheets of p meet at time t.
    `fourSheets`: every eversion has such a time (paper, Section 6: the theorem of Max and Banchoff as Hughes and Nowik state it, and Lemma 6.6).
    `liYau`: four sheets through a point cost 16π (Li and Yau 1982, Theorem 6).
    This is pure logic: `Path`, `E`, `four` and `F` are arbitrary here. That `F` is the flip, that it is an eversion, and that `cost` is the conclusion of
    `whole_flip` is the intended reading and is not stated in Lean. -/
theorem exact_cost (pi : α) {Path : Type} (E : Path → α → α) (four : Path → α → Prop)
    (fourSheets : ∀ p, ∃ t, -1 ≤ t ∧ t ≤ 1 ∧ four p t)
    (liYau : ∀ p t, four p t → 16 * pi ≤ E p t)
    (F : Path) (cost : ∀ s, -1 ≤ s → s ≤ 1 → E F s ≤ 16 * pi) :
    (∀ p b, (∀ t, -1 ≤ t → t ≤ 1 → E p t ≤ b) → 16 * pi ≤ b) ∧ (∀ s, -1 ≤ s → s ≤ 1 → E F s ≤ 16 * pi) :=
  ⟨fun p b h => by obtain ⟨t, a, c, q⟩ := fourSheets p; exact Std.le_trans (liYau p t q) (h t a c), cost⟩
