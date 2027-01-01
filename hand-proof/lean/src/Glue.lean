/- Lemma 2.3 of the proof by hand: the new height is made with a cut-off from the old one and the exact catenoid, and a touching sphere closes it. -/
import Tail
open Lean Lean.Grind Std Spec Cert
open Cert hiding dot
universe w
namespace Hand
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-! ## Jets are derivatives -/
/-- near (x, y) the entries of j are the derivatives of the height (j · ·).v, along every curve through (x, y) -/
def IsJet (j : α → α → Jt α) (x y : α) : Prop := ∀ (X Y : α → α) p q s, X s = x → Y s = y → HasD X p s → HasD Y q s →
  HasD (fun t => (j (X t) (Y t)).v) ((j x y).x * p + (j x y).y * q) s ∧ HasD (fun t => (j (X t) (Y t)).x) ((j x y).xx * p + (j x y).xy * q) s ∧
  HasD (fun t => (j (X t) (Y t)).y) ((j x y).xy * p + (j x y).yy * q) s
theorem IsJet.add {j k : α → α → Jt α} {x y : α} (h : IsJet j x y) (h' : IsJet k x y) : IsJet (fun x y => (j x y).add (k x y)) x y := fun X Y p q s e e' a b => by
  obtain ⟨h1, h2, h3⟩ := h X Y p q s e e' a b; obtain ⟨k1, k2, k3⟩ := h' X Y p q s e e' a b
  exact ⟨(h1.add k1).congr (fun _ => rfl) (by simp only [Jt.add]; grind), (h2.add k2).congr (fun _ => rfl) (by simp only [Jt.add]; grind), (h3.add k3).congr (fun _ => rfl) (by simp only [Jt.add]; grind)⟩
theorem IsJet.mul {j k : α → α → Jt α} {x y : α} (h : IsJet j x y) (h' : IsJet k x y) : IsJet (fun x y => (j x y).mul (k x y)) x y := fun X Y p q s e e' a b => by
  obtain ⟨h1, h2, h3⟩ := h X Y p q s e e' a b; obtain ⟨k1, k2, k3⟩ := h' X Y p q s e e' a b
  subst e e'
  exact ⟨(h1.mul k1).congr (fun _ => rfl) (by simp only [Jt.mul]; grind), ((h2.mul k1).add (h1.mul k2)).congr (fun _ => rfl) (by simp only [Jt.mul]; grind),
    ((h3.mul k1).add (h1.mul k3)).congr (fun _ => rfl) (by simp only [Jt.mul]; grind)⟩
/-- 1 - χ -/
def Jt.co (j : Jt α) : Jt α := ⟨1 - j.v, -j.x, -j.y, -j.xx, -j.xy, -j.yy⟩
theorem IsJet.co {j : α → α → Jt α} {x y : α} (h : IsJet j x y) : IsJet (fun x y => (j x y).co) x y := fun X Y p q s e e' a b => by
  obtain ⟨h1, h2, h3⟩ := h X Y p q s e e' a b
  exact ⟨((HasD.cst 1 s).sub h1).congr (fun _ => rfl) (by simp only [Jt.co]; grind), h2.neg.congr (fun _ => rfl) (by simp only [Jt.co]; grind), h3.neg.congr (fun _ => rfl) (by simp only [Jt.co]; grind)⟩
theorem jlog_jet (H : Complete α) (w d : α) {x y : α} (n : 0 < x ^ 2 + y ^ 2) : IsJet (jlog w d) x y := fun X Y p q s e e' a b => by
  subst e e'
  have N := (((a.mul a).add (b.mul b)).congr (g := fun t => X t ^ 2 + Y t ^ 2) (fun _ => by grind) rfl)
  have I := N.invP n; have i := inv1 n
  have L := (lg_D H n).comp (φ := fun t => X t ^ 2 + Y t ^ 2) N
  have i2 : ((X s ^ 2 + Y s ^ 2) ^ 2)⁻¹ = (X s ^ 2 + Y s ^ 2)⁻¹ * (X s ^ 2 + Y s ^ 2)⁻¹ := by rw [← Field.inv_mul]; congr 1; grind
  refine ⟨((L.smul (w / 2)).add (.cst d s)).congr (fun _ => by simp only [jlog]; grind) ?_, ((a.smul w).mul I).congr (fun _ => by simp only [jlog]; grind) ?_, ((b.smul w).mul I).congr (fun _ => by simp only [jlog]; grind) ?_⟩ <;>
    simp only [jlog, Field.div_eq_mul_inv, i2] <;> generalize (X s ^ 2 + Y s ^ 2)⁻¹ = J at * <;> clear L N I a b i2 n <;> grind
/-! ## The cut-off -/
/-- χ is even, and its derivatives of order i are at most Aρ^(-i) -/
def Cut (A a b : α) (χ : α → α → Jt α) : Prop := ∀ x y ρ, 0 < ρ → ρ ^ 2 = x ^ 2 + y ^ 2 → a ≤ ρ → ρ ≤ b → (χ x y).Le A (A * ρ⁻¹) (A * ρ⁻¹ ^ 2) ∧
  χ (-x) (-y) = ⟨(χ x y).v, -(χ x y).x, -(χ x y).y, (χ x y).xx, (χ x y).xy, (χ x y).yy⟩
/-- χU + (1 - χ)W -/
def mix (χ U W : α → α → Jt α) (x y : α) : Jt α := ((χ x y).mul (U x y)).add ((χ x y).co.mul (W x y))
theorem Jt.Le.mul {j k : Jt α} {A0 A1 A2 B0 B1 B2 : α} (h : j.Le A0 A1 A2) (h' : k.Le B0 B1 B2) :
    (j.mul k).Le (A0 * B0) (A1 * B0 + A0 * B1) (A2 * B0 + 2 * (A1 * B1) + A0 * B2) := by
  have t := Bd.self (show (0 : α) ≤ 2 by grind)
  exact ⟨h.v.mul h'.v, (h.x.mul h'.v).add (h.v.mul h'.x), (h.y.mul h'.v).add (h.v.mul h'.y), ((h.xx.mul h'.v).add (t.mul (h.x.mul h'.x))).add (h.v.mul h'.xx),
    (((h.xy.mul h'.v).add (h.x.mul h'.y)).add (h.y.mul h'.x)).add (h.v.mul h'.xy) |>.mono (by grind), ((h.yy.mul h'.v).add (t.mul (h.y.mul h'.y))).add (h.v.mul h'.yy)⟩
theorem Jt.Le.add {j k : Jt α} {A0 A1 A2 B0 B1 B2 : α} (h : j.Le A0 A1 A2) (h' : k.Le B0 B1 B2) : (j.add k).Le (A0 + B0) (A1 + B1) (A2 + B2) :=
  ⟨h.v.add h'.v, h.x.add h'.x, h.y.add h'.y, h.xx.add h'.xx, h.xy.add h'.xy, h.yy.add h'.yy⟩
theorem Jt.Le.mono {j : Jt α} {A0 A1 A2 B0 B1 B2 : α} (h : j.Le A0 A1 A2) (a : A0 ≤ B0) (b : A1 ≤ B1) (c : A2 ≤ B2) : j.Le B0 B1 B2 :=
  ⟨h.v.mono a, h.x.mono b, h.y.mono b, h.xx.mono c, h.xy.mono c, h.yy.mono c⟩
theorem Jt.Le.co {j : Jt α} {A0 A1 A2 : α} (h : j.Le A0 A1 A2) : j.co.Le (1 + A0) A1 A2 :=
  ⟨by have := h.v; unfold Jt.co; grind [Bd], h.x.neg, h.y.neg, h.xx.neg, h.xy.neg, h.yy.neg⟩
/-- the mixture of an end and a second one without odd part is an end again -/
theorem Tail.mix {A C w d a b : α} {χ U W : α → α → Jt α} (hχ : Cut A a b χ) (A0 : 0 ≤ A) (C0 : 0 ≤ C) (hU : Tail C w d a b U)
    (hW : ∃ r : α → α → Jt α, ∀ x y ρ, 0 < ρ → ρ ^ 2 = x ^ 2 + y ^ 2 → a ≤ ρ → ρ ≤ b → W x y = (jlog w d x y).add (r x y) ∧ (r x y).Le (C * ρ⁻¹ ^ 2) (C * ρ⁻¹ ^ 3) (C * ρ⁻¹ ^ 4)) :
    Tail ((1 + 8 * A) * C) w d a b (Hand.mix χ U W) := by
  obtain ⟨o, r, h⟩ := hU; obtain ⟨r', h'⟩ := hW
  refine ⟨fun x y => (χ x y).mul (o x y), fun x y => ((χ x y).mul (r x y)).add ((χ x y).co.mul (r' x y)), fun x y ρ p e h1 h2 => ?_⟩
  obtain ⟨E, ho, hr, ev⟩ := h x y ρ p e h1 h2; obtain ⟨E', hr'⟩ := h' x y ρ p e h1 h2; obtain ⟨hc, ec⟩ := hχ x y ρ p e h1 h2
  have q := lle (inv_pos p); have AC := mul_nn A0 C0
  have pw : ∀ n, 0 ≤ C * ρ⁻¹ ^ n ∧ 0 ≤ A * C * ρ⁻¹ ^ n := fun n => ⟨mul_nn C0 (lle (pow_ps (inv_pos p) n)), mul_nn AC (lle (pow_ps (inv_pos p) n))⟩
  clear h h' hχ
  refine ⟨?_, (hc.mul ho).mono ?_ ?_ ?_, ((hc.mul hr).add (hc.co.mul hr')).mono ?_ ?_ ?_, ?_⟩
  · simp only [Hand.mix, E, E', Jt.add, Jt.mul, Jt.co, Jt.mk.injEq]; clear hc ho hr hr' ec ev pw; and_intros <;> grind
  · have := pw 1; grind
  · have := pw 2; grind
  · have := pw 3; grind
  · have := pw 2; grind
  · have := pw 3; grind
  · have := pw 4; grind
  · dsimp only; rw [ev, ec]; simp only [Jt.mul, Jt.mk.injEq]; clear hc ho hr hr' ec ev pw; and_intros <;> grind
end Hand
