/- The density H² dA of the path and its two derivatives in s are bounded near every s0 where the surface has no crease, so one may differentiate under the integral. -/
import Patch
open Lean Lean.Grind Std Spec
universe w
namespace Cert
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- the derivative at x depends on the function near x only -/
theorem _root_.Spec.HasD.near {f g : α → α} {a x : α} (h : HasD f a x) (e : Nr fun t => g (x + t) = f (x + t)) : HasD g a x := fun ε he => by
  obtain ⟨δ, d0, e⟩ := e; obtain ⟨δ', d0', h⟩ := h ε he; obtain ⟨d, k, k1, k2⟩ := min2 d0 d0'
  have e0 : g (x + 0) = f (x + 0) := e 0 (by grind) d0; rw [show x + 0 = x by grind] at e0
  exact ⟨d, k, fun t r a b c l => by rw [show g (x + t) = _ from e t (by grind) (by grind), e0]; exact h t r (by grind) (by grind) c l⟩
/-- the functions of (s, u, v) that are bounded near s0 in the sense of `Near`; the formulas of the program can be evaluated for them -/
abbrev Fn (s0 : α) := {f : X3 α → α // Near s0 f}
/-- `Wi` of functions bounded near s0 is bounded near s0 -/
theorem Wi_near {s0 : α} {M M1 M2 g1 g2 y I : X3 α → α} (n : Nat) (_ : Near s0 M) (_ : Near s0 M1) (_ : Near s0 M2) (_ : Near s0 g1) (_ : Near s0 g2) (_ : Near s0 y)
    (_ : Near s0 I) : Near s0 fun p => Wi n (M p) (M1 p) (M2 p) (g1 p) (g2 p) (y p) (I p) := by
  match n with | 0 | 1 | n + 2 => simp only [Wi]; near
/-- the operations of the program on these functions -/
@[reducible] def arN (s0 : α) : Ar (Fn s0) where
  add := fun a b => ⟨fun p => a.1 p + b.1 p, by near⟩
  sub := fun a b => ⟨fun p => a.1 p - b.1 p, by near⟩
  mul := fun a b => ⟨fun p => a.1 p * b.1 p, by near⟩
  neg := fun a => ⟨fun p => -a.1 p, by near⟩
  sc := fun a k j => ⟨fun p => a.1 p * (k : α) * P j, by near⟩
  cst := fun n j => ⟨fun _ => (n : α) * P j, by near⟩
  th := ⟨fun _ => 1 / 3, .cst _⟩
  d2 := fun a b c d => ⟨fun p => a.1 p * b.1 p + c.1 p * d.1 p, by near⟩
  d3 := fun a b c d e f => ⟨fun p => a.1 p * b.1 p + c.1 p * d.1 p + e.1 p * f.1 p, by near⟩
  d4 := fun a b c d e f g h => ⟨fun p => a.1 p * b.1 p + c.1 p * d.1 p + e.1 p * f.1 p + g.1 p * h.1 p, by near⟩
  d6 := fun a b c d e f g h i j k l => ⟨fun p => a.1 p * b.1 p + c.1 p * d.1 p + e.1 p * f.1 p + g.1 p * h.1 p + i.1 p * j.1 p + k.1 p * l.1 p, by near⟩
  s1 := fun a b c => ⟨fun p => a.1 p - b.1 p * c.1 p, by near⟩
  s2 := fun a b c d e => ⟨fun p => a.1 p - b.1 p * c.1 p - d.1 p * e.1 p, by near⟩
  s3 := fun a b c d e f g => ⟨fun p => a.1 p - b.1 p * c.1 p - d.1 p * e.1 p - f.1 p * g.1 p, by near⟩
section
attribute [local instance] arN arA
/-- For x, y, s and the reciprocals i, i' of the two denominators that are bounded near s0, so are the density formulas: evaluated at p, the formulas for
    functions are the formulas for the values at p. -/
theorem fn_at {s0 : α} (r x y : Fn s0) (j : Nat) (k : Fin 4) : ∃ D' : Fn s0, (∀ p, D'.1 p = (me k.val (x.1 p) (y.1 p)).2.v) ∧
    ∀ i' : Fn s0, (∀ p, i'.1 p = (me k.val (x.1 p) (y.1 p)).2.v⁻¹) → ∃ D : Fn s0, (∀ p, D.1 p = (nd (r.1 p) k.val (x.1 p) (y.1 p)).2.v) ∧
    ∀ i : Fn s0, (∀ p, i.1 p = (nd (r.1 p) k.val (x.1 p) (y.1 p)).2.v⁻¹) → ∀ s : Fn s0, ∃ g g' M M' g2 M2 : Fn s0, ∀ p,
      let G := gm (s.1 p) (cubO (r.1 p) j k.val (x.1 p) (y.1 p)); let Z := gms (s.1 p) (cubO (r.1 p) j k.val (x.1 p) (y.1 p))
      (g.1 p, g'.1 p, M.1 p, M'.1 p, g2.1 p, M2.1 p) = (G.g, G.g', G.M, G.M', Z.1, Z.2) := by
  refine ⟨(sphND (chI k.val x y)).2.v, fun p => ?_, fun i' h' => ⟨(halfN r (sphI k.val x y i')).2.v, fun p => ?_, fun i h s => ?_⟩⟩
  · match k with | 0 | 1 | 2 | 3 => krfl
  · refine .trans (b := (halfN (r.1 p) (sphI k.val (x.1 p) (y.1 p) (i'.1 p))).2.v) ?_ ?_
    · match k with | 0 | 1 | 2 | 3 => krfl
    · rw [h']; match k with | 0 | 1 | 2 | 3 => krfl
  let G := gm s (cubI r j k.val x y i i'); let Z := gms s (cubI r j k.val x y i i')
  refine ⟨G.g, G.g', G.M, G.M', Z.1, Z.2, fun p => ?_⟩
  have e : cubO (r.1 p) j k.val (x.1 p) (y.1 p) = cubI (r.1 p) j k.val (x.1 p) (y.1 p) (i.1 p) (i'.1 p) := by
    rw [h, h']; match k with | 0 | 1 | 2 | 3 => krfl
  rw [e]; unfold G Z cubI turnT
  match k with | 0 | 1 | 2 | 3 => cases Nat.beq j 1 <;> krfl
/-- the energy at s on the piece j of the path (n = 0) and its derivatives (n = 1, 2) -/
noncomputable def Eng (rt : α → α) (r : α) (j n : Nat) (s : α) : α := total fun k x y => Wx n rt r j k.val s x y / 4
/-- n = 0 is the integral of the density in the claim -/
theorem Eng_0 (rt : α → α) (r : α) (j : Nat) (s : α) : (total fun k x y => Spec.h (pj r j k s x y) rt) = Eng rt r j 0 s := by
  unfold Eng; congr; funext k x y; exact h_eq ..
variable (H : Complete α) {r s0 : α} (h3 : r ^ 2 = 3) {rt : α → α} (hrt : IsRt rt) {j : Nat}
include H h3
/-- if the surface at s0 has no crease at the points (X, Y) of rectangle or chart k, then g and the formulas for the density and its two derivatives are bounded near s0 -/
theorem Wx_near {X Y : X3 α → α} (hX : Near s0 X) (hY : Near s0 Y) (k : Fin 4) (imm : ∀ u v, Bd u 1 → Bd v 1 → let p := (s0, u, v);
    C r (za k (X p) (Y p)) (zb k (X p) (Y p)) ≠ 0 ∧ 0 < Spec.g (pj r j k s0 (X p) (Y p))) : Near s0 (fun p => Spec.g (pj r j k p.1 (X p) (Y p))) ∧
    (IsRt rt → ∀ i, Near s0 fun p => Wx i rt r j k.val p.1 (X p) (Y p)) := by
  obtain ⟨D', b, A⟩ := fn_at (⟨_, .cst r⟩ : Fn s0) ⟨X, hX⟩ ⟨Y, hY⟩ j k
  obtain ⟨D, a, A⟩ := A ⟨_, D'.2.inv' H fun u v _ _ => by rw [b]; exact sph_den k _ _⟩ fun p => by rw [← b]
  obtain ⟨G, G', M, M', G2, M2, A⟩ := A ⟨_, D.2.inv' H fun u v hu hv => by rw [a]; exact (nd_den h3 ..).2 (imm u v hu hv).1⟩ (fun p => by rw [← a]) ⟨_, .s⟩
  simp only [Prod.mk.injEq] at A
  have g : Near s0 fun p => Spec.g (pj r j k p.1 (X p) (Y p)) := cast (congrArg _ (funext fun p => (A p).1.trans (gm_eq ..).1)) G.2
  refine ⟨g, fun hrt n => ?_⟩
  have g0 := fun u v hu hv => (imm u v hu hv).2
  have y := g.rt H hrt g0; have I := g.inv H g0
  have E : (fun p : X3 α => Wx n rt r j k.val p.1 (X p) (Y p)) = fun p => Wi n (M.1 p) (M'.1 p) (M2.1 p) (G'.1 p) (G2.1 p)
      (rt (Spec.g (pj r j k p.1 (X p) (Y p)))) (Spec.g (pj r j k p.1 (X p) (Y p)))⁻¹ := funext fun p => by
    obtain ⟨_, a2, a3, a4, a5, a6⟩ := A p; rw [a2, a3, a4, a5, a6, ← (gm_eq ..).1]; rfl
  rw [E]
  exact Wi_near n M.2 M'.2 M2.2 G'.2 G2.2 y I
/-- the same on the rectangles -/
theorem Wx_rect (imm : Imm r j s0) (k : Fin 4) : Near s0 (fun p => Spec.g (pj r j k p.1 (cx k + hx k * p.2.1) (hy k * p.2.2))) ∧
    (IsRt rt → ∀ i, Near s0 fun p => Wx i rt r j k.val p.1 (cx k + hx k * p.2.1) (hy k * p.2.2)) :=
  Wx_near H h3 ((Near.cst _).add ((Near.cst _).mul .u)) ((Near.cst _).mul .v) k fun _ _ hu hv => imm k _ _ (in_rect k hu hv)
/-- a surface without a crease has none for all s near s0 -/
theorem imm_near (imm : Imm r j s0) : ∃ δ, 0 < δ ∧ ∀ s, Bd (s - s0) δ → Imm r j s := by
  have h : ∀ k, ∃ δ, 0 < δ ∧ ∀ s x y, Bd (s - s0) δ → InRect k x y → 0 < Spec.g (pj r j k s x y) := fun k => by
    obtain ⟨δ, _, m, d0, m0, _, h⟩ := (Wx_rect (rt := id) H h3 imm k).1.low H fun u v hu hv => (imm k _ _ (in_rect k hu hv)).2
    refine ⟨δ, d0, fun s x y hs hR => ?_⟩
    obtain ⟨u, v, hu, hv, rfl, rfl⟩ := root_surj k hR
    have := h (s, u, v) hs hu hv; simp only [root_eq]; dsimp only at this; grind
  obtain ⟨d, h⟩ := Classical.skolem.1 h
  obtain ⟨e, e0, e1, e2⟩ := min2 (h 0).1 (h 1).1; obtain ⟨f, f0, f1, f2⟩ := min2 (h 2).1 (h 3).1; obtain ⟨δ, d0, h1, h2⟩ := min2 e0 f0
  exact ⟨δ, d0, fun s hs k x y hR => ⟨(imm k x y hR).1, (h k).2 s x y (hs.mono (by match k with | 0 | 1 | 2 | 3 => grind)) hR⟩⟩
omit H h3 in
/-- `total` may be differentiated if the four integrals may -/
theorem total_D {F : α → Fin 4 → α → α → α} {F1 : Fin 4 → α → α → α} (h : ∀ k, HasD (fun s => integral2 (pull k (F s k))) (integral2 (pull k (F1 k))) s0) :
    HasD (fun s => total (F s)) (total F1) s0 :=
  ((((((h 0).smul (hx 0 * hy 0)).add ((h 1).smul (hx 1 * hy 1))).add ((h 2).smul (hx 2 * hy 2))).add ((h 3).smul (hx 3 * hy 3))).smul 2)
include hrt in
/-- where the surface has no crease, its energy has two derivatives in s, and they are the integrals of the derivatives of the density -/
theorem energy_D (imm : Imm r j s0) : HasD (Eng rt r j 0) (Eng rt r j 1 s0) s0 ∧ HasD (Eng rt r j 1) (Eng rt r j 2 s0) s0 := by
  obtain ⟨δ, d0, h⟩ := imm_near H h3 imm
  have W := fun k n => ((Wx_rect H h3 imm k).2 hrt n).mul (.cst (1 / 4))
  simp only [show ∀ x : α, x * (1 / 4) = x / 4 by intros; grind] at W
  have D := fun k s u v (hs : Bd (s - s0) δ) (hu : Bd u 1) (hv : Bd v 1) => h_D r hrt j k _ _ (h s hs k _ _ (in_rect k hu hv)).2
  have I0 := fun k => int2_D H (W k 0) (W k 1) ⟨δ, d0, fun s u v a b c => (D k s u v a b c).1⟩
  have I1 := fun k => int2_D H (W k 1) (W k 2) ⟨δ, d0, fun s u v a b c => (D k s u v a b c).2⟩
  unfold Eng; constructor <;> apply total_D
  · exact I0
  · exact I1
end
end Cert
