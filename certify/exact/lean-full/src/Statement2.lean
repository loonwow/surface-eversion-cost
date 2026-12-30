/- TWO MORE FINAL THEOREMS, in the form of `Statement.lean`.
   flip_path: the single formula F_s = (1 - s²) P_(3s/2) + 6 s⁵ (Y, X, -Z) of `Spec.Flip`.
   line_path: the straight line from P_1 to a round sphere (`Spec.L`), an earlier ending.
   Proofs in OF.lean and LP.lean and the files they import. -/
import Spec
import One
import Line
import OF
import LP
open Lean Lean.Grind Std Spec
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

theorem flip_path
    (check : Cert.checkOne 30 = true)
    (r3 pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : PartialsOf r3 (O r3)) (W W1 W2 : α → α)
    (mvt : NegDeriv α)
    (paper : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s) → Analysis d rt J K W W1 W2) :
    (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s) ∧                     -- every F_s, 0 ≤ s ≤ 1, is an immersion
    (∀ s, 0 < s → s ≤ 98/100 → W1 s < 0) ∧                     -- the energy falls up to s = 0.98
    (∀ a b, 0 ≤ a → a < b → b ≤ 98/100 → W b < W a) ∧        -- W is strictly decreasing on [0, 0.98]
    (∀ s, 98/100 ≤ s → s ≤ 1 → W s ≤ 771 / 100 * pi) :=        -- and from there to the round sphere it stays far below 16 π
  Cert.flip_path' check r3 pi hr3 hpi rt hrt K J hJ d W W1 W2 mvt paper

/-- F starts at the halfway surface, ends at 6 (Y, X, -Z), and at s = -1 at the same sphere with every point sent to its opposite -/
theorem flip_ends (r3 : α) (a b : Co α) :
    (∀ c, Flip r3 a b 0 c = Psi r3 a b c) ∧
    (Flip r3 a b 1 0 = 6 * sph a b 1 ∧ Flip r3 a b 1 1 = 6 * sph a b 0 ∧ Flip r3 a b 1 2 = -(6 * sph a b 2)) ∧
    (∀ c, Flip r3 a b (-1) c = - Flip r3 a b 1 c) :=
  ⟨fun c => Cert.flip_zero r3 a b c, Cert.flip_one r3 a b, fun c => Cert.flip_ends r3 a b c⟩

/-- negative times: F_(-s) at the point i/conj(z) is F_s at z, turned by 90 degrees about the axis: quart (x,y,z) = (-y,x,z); conj and imul are conjugation and multiplication by i -/
theorem flip_mirror (r3 : α) (a b : Co α) (s : α) (c : Fin 3) :
    Flip r3 (Cert.imul (Cert.conj b)) (Cert.conj a) (-s) c = Cert.quart (Flip r3 a b s) c := Cert.flip_sym r3 a b s c

theorem line_path
    (check : Cert.checkLine 30 = true)
    (r3 pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : PartialsOf r3 (L r3)) (V : α → α)
    (paper : (∀ t, 0 ≤ t → t ≤ 1 → Immersed d t) → ∀ t, 0 ≤ t → t ≤ 1 →
      (∀ k, K (pull k fun x y => h d k t x y rt)) ∧ V t = Spec.total J fun k x y => h d k t x y rt) :
    (∀ t, 0 ≤ t → t ≤ 1 → Immersed d t) ∧ (∀ t, 0 ≤ t → t ≤ 1 → V t ≤ 771 / 100 * pi) :=
  Cert.line_path' check r3 pi hr3 hpi rt hrt K J hJ d V paper
