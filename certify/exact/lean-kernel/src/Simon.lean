/- A lower bound for the energy (L. Simon's monotonicity identity, regularised): with ρ the distance from any point c and any ε > 0,
   ∫ H² dA ≥ 4 ∫ ε/(ρ² + ε)² dA for every smooth immersed surface. -/
import Stokes
open Lean Lean.Grind Std Spec Energy
open Cert hiding dot
universe w
namespace Plane
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- each surface of a regular homotopy is one of these -/
theorem of_regular {p : α → Surf α} (h : Regular p) {s : α} (a : -1 ≤ s) (b : s ≤ 1) : OnSphere (p s) ∧ Immersed (p s) :=
  ⟨⟨fun c x y => h.point s c x y a b, fun i c => h.smooth s i c a b⟩, h.immersed s a b⟩
/-- 1/(|x - c|² + ε) -/
def ker (c : Vec α) (ε : α) (x : Vec α) : α := (dot (fun i => x i - c i) (fun i => x i - c i) + ε)⁻¹
/-- V = (f - c)/(|f - c|² + ε) -/
def radial (f : Surf α) (c : Vec α) (ε : α) : Surf α := fun a b i => (f a b i - c i) * ker c ε (f a b)
theorem dot_nn (x : Vec α) : 0 ≤ dot x x := by have := sqs (x 0); have := sqs (x 1); have := sqs (x 2); unfold Spec.dot; grind
theorem ker_ok (c : Vec α) {ε : α} (e0 : 0 < ε) (x : Vec α) : dot (fun i => x i - c i) (fun i => x i - c i) + ε ≠ 0 := by
  have := dot_nn fun i => x i - c i; grind
/-- the inequality at one point: H² w + 2 div V - 4ε k² w = w (H + 2 k (x·ν))² ≥ 0; here x = f - c, k = 1/(|x|² + ε), r = pow52 g = 1/w⁵ -/
theorem simon_pt (d e : Parts α) (x V : Vec α) {ε k r : α} (hk : k * (dot x x + ε) = 1) (hV : ∀ i, V i = x i * k)
    (hx : ∀ i, e.x i = d.x i * k - x i * (2 * dot x d.x * (k * k))) (hy : ∀ i, e.y i = d.y i * k - x i * (2 * dot x d.y * (k * k))) (r0 : 0 ≤ r) :
    4 * (ε * k ^ 2 * (g d ^ 3 * r)) ≤ M d ^ 2 * r / 4 + 2 * ((G1 d * dot e.x d.x - F1 d * (dot e.x d.y + dot e.y d.x) + E1 d * dot e.y d.y) * (g d ^ 2 * r)
        + M d * dot V (normal d) * (g d * r)) := by
  have a : ∀ u, dot V u = dot x u * k := fun u => by simp only [Spec.dot, hV]; grind
  have b : ∀ u, dot e.x u = dot d.x u * k - dot x u * (2 * dot x d.x * (k * k)) := fun u => by simp only [Spec.dot, hx]; grind
  have b' : ∀ u, dot e.y u = dot d.y u * k - dot x u * (2 * dot x d.y * (k * k)) := fun u => by simp only [Spec.dot, hy]; grind
  have G := gram d.x d.y x x
  have g0 : g d = gg d.x d.y := rfl
  have g1 : g d = dot d.x d.x * dot d.y d.y - dot d.x d.y ^ 2 := rfl
  rw [← g0] at G; rw [a, b, b, b', b', dcomm d.y d.x]; clear a b b' hx hy hV g0; unfold E1 F1 G1 normal; generalize M d = m at *; generalize g d = t at *
  generalize dot x (cross d.x d.y) = n at *; generalize dot x x = X at *; generalize dot x d.x = p at *; generalize dot x d.y = q at *
  generalize dot d.x d.x = x1 at *; generalize dot d.x d.y = x2 at *; generalize dot d.y d.y = x3 at *
  have := mul_nn r0 (OrderedRing.sq_nonneg (a := m / 2 + 2 * k * n * t))
  refine (show ∀ a b : α, 0 ≤ b - a → a ≤ b by intros; grind) _ _ (cast (congrArg (0 ≤ ·) ?_) this); clear this r0
  have e : (x3 * (x1 * k - p * (2 * p * (k * k))) - x2 * (x2 * k - q * (2 * p * (k * k)) + (x2 * k - p * (2 * q * (k * k)))) + x1 * (x3 * k - q * (2 * q * (k * k))))
      = 2 * ε * k ^ 2 * t + 2 * k ^ 2 * n ^ 2 := by grind
  rw [e]; clear e hk G g1; grind
/-- only the values on the square matter -/
theorem _root_.Cert.Sq.congr {f f' : α → α → α} (h : Sq f) (e : ∀ u v, Bd u 1 → Bd v 1 → f' u v = f u v) : Sq f' := by
  obtain ⟨δ, K, d0, k0, h⟩ := h
  exact ⟨δ, K, d0, k0, fun p q r t => by have := h p q r t; dsimp only at *; rwa [e _ _ t.p2 t.p3, e _ _ t.q2 t.q3]⟩
variable (H : Complete α) {f : Surf α} (hf : OnSphere f) (c : Vec α) {ε : α} (e0 : 0 < ε)
include H hf e0
/-- V is smooth -/
theorem radial_ok : OnSphere (radial f c ε) where
  point k a b n := by unfold radial; rw [hf.point k a b n]
  smooth i j := by
    have x : ∀ j, Smooth fun u v => f (face i u v).1 (face i u v).2 j - c j := fun j => (hf.smooth i j).sub H (.cst H _)
    exact (x j).mul H (((((x 0).mul H (x 0)).add H ((x 1).mul H (x 1))).add H ((x 2).mul H (x 2))).add H (.cst H ε) |>.inv H fun u v => ker_ok c e0 _)
/-- PART A: for every smooth immersed surface f, every point c of space and every ε > 0, ∫ H² dA ≥ 4 ∫ ε/(|f - c|² + ε)² dA -/
theorem simon (im : Immersed f) : let k := fun i u v => ε * ker c ε (f (face i u v).1 (face i u v).2) ^ 2 * sqrt (g (on f i u v))
    (∀ i, Sq (k i)) ∧ 4 * (integral2 (k 0) + integral2 (k 1) + integral2 (k 2) + integral2 (k 3) + integral2 (k 4) + integral2 (k 5)) ≤ energy f := by
  have hV := radial_ok H hf c e0
  obtain ⟨S, Z⟩ := stokes H hf hV im
  have R := rules H
  have pos : ∀ i u v, Bd u 1 → Bd v 1 → 0 < g (on f i u v) := fun i u v a b => im i u v a.1 a.2 b.1 b.2
  have F : ∀ i, Sm (fc f i) := hf.smooth
  have x : Near 0 fun p : X3 α => p.2.1 := .u
  have y : Near 0 fun p : X3 α => p.2.2 := .v
  have N : ∀ i, Near 0 (fun p => g (on f i p.2.1 p.2.2)) ∧ Sq fun u v => h (on f i u v) pow52 := fun i => by
    have a : NV 0 fun p => (on f i p.2.1 p.2.2).x := (F i).d.1.near H x y
    have b : NV 0 fun p => (on f i p.2.1 p.2.2).y := (F i).d.2.near H x y
    have xx : NV 0 fun p => (on f i p.2.1 p.2.2).xx := (F i).d.1.d.1.near H x y
    have xy : NV 0 fun p => (on f i p.2.1 p.2.2).xy := (F i).d.1.d.2.near H x y
    have yy : NV 0 fun p => (on f i p.2.1 p.2.2).yy := (F i).d.2.d.2.near H x y
    have n := a.cross b
    have := a.dot a; have := a.dot b; have := b.dot b; have := xx.dot n; have := xy.dot n; have := yy.dot n
    have G : Near 0 fun p => g (on f i p.2.1 p.2.2) := by unfold g E1 F1 G1; near
    have r := G.rt H (pow52_ok H) fun u v => pos i u v
    exact ⟨G, by unfold Sq h M E1 F1 G1 normal; simp only [Field.div_eq_mul_inv]; near⟩
  have K : ∀ i, Sq fun u v => ε * ker c ε (f (face i u v).1 (face i u v).2) ^ 2 * sqrt (g (on f i u v)) := fun i => by
    have k : Smooth fun u v => ker c ε (fc f i u v) := by
      have x : ∀ j, Smooth fun u v => fc f i u v j - c j := fun j => (F i j).sub H (.cst H _)
      exact (((((x 0).mul H (x 0)).add H ((x 1).mul H (x 1))).add H ((x 2).mul H (x 2))).add H (.cst H ε)).inv H fun u v => ker_ok c e0 _
    have r := (N i).1.rt H (pow52_ok H) fun u v => pos i u v
    exact Sq.congr (f := fun u v => ε * ker c ε (fc f i u v) ^ 2 * (g (on f i u v) ^ 3 * pow52 (g (on f i u v))))
        (((R.smul ε _ (Smooth.sq H (k.pow H 2))).1).mul (((N i).1.pow 3).mul r)) fun u v a b => by rw [sqrt_52 H (pos i u v a b)]; rfl
  refine ⟨K, ?_⟩
  have I : ∀ i, 4 * integral2 (fun u v => ε * ker c ε (f (face i u v).1 (face i u v).2) ^ 2 * sqrt (g (on f i u v))) ≤
      part f i + 2 * integral2 fun u v => div (on f i u v) (on (radial f c ε) i u v) (radial f c ε (face i u v).1 (face i u v).2) := fun i => by
    have A := R.smul 2 _ (S i); have B := R.add _ _ (N i).2 A.1; have C := R.smul 4 _ (K i)
    unfold part; rw [← C.2, ← A.2, ← B.2]
    refine R.mono _ _ C.1 B.1 fun u v a b a' b' => ?_
    have g0 := pos i u v ⟨a, b⟩ ⟨a', b'⟩
    have D : ∀ {Y : α → Vec α} {Y' : Vec α} {s : α}, VD Y Y' s → VD (fun t i => (Y t i - c i) * ker c ε (Y t))
        (fun i => Y' i * ker c ε (Y s) - (Y s i - c i) * (2 * dot (fun i => Y s i - c i) Y' * (ker c ε (Y s) * ker c ε (Y s)))) s := fun {Y Y' s} h => by
      have x : VD (fun t i => Y t i - c i) Y' s := fun i => ((h i).sub (.cst (c i) s)).congr (fun _ => rfl) (by grind)
      have k := ((x.dot x).add (.cst ε s)).inv (ker_ok c e0 (Y s))
      exact fun i => ((x i).mul k).congr (fun _ => rfl) (by simp only [dcomm Y']; unfold ker; grind)
    have dx := D (Y := fun t => fc f i t v) (s := u) fun j => ((F i j).d.2.2 u v).1
    have dy := D (Y := fun t => fc f i u t) (s := v) fun j => ((F i j).d.2.2 u v).2
    rw [sqrt_52 H g0]
    exact simon_pt (on f i u v) (on (radial f c ε) i u v) (fun j => fc f i u v j - c j) _ (Field.inv_mul_cancel (ker_ok c e0 _)) (fun _ => rfl)
      (fun j => deriv_eq (dx j)) (fun j => deriv_eq (dy j)) (lle (pow52_ok H _ g0).1)
  have := I 0; have := I 1; have := I 2; have := I 3; have := I 4; have := I 5
  unfold energy; clear I K N F pos R S hV; dsimp only at *; grind
end Plane
