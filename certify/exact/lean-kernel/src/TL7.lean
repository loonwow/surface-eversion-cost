/- Trees of accepted patches and the result for one stretch of s. -/
import TL6
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v σ : α}
/-- accepted patches put together -/
inductive Acc (m h : Int) : Cell → Out → Prop
  | leaf {c o} : cell1 m h c = some o → Acc m h c o
  | cut {c} (d : Bool) {a b} : Acc m h (split c d).1 a → Acc m h (split c d).2 b → Acc m h c (a.add b)
/-- a property that holds on accepted patches holds on everything they cover -/
theorem Acc.pt {m h : Int} {k : Fin 4} {Q : α → α → Prop}
    (lf : ∀ c o, InR (α := α) k c → cell1 m h c = some o → ∀ u v, Bd u 1 → Bd v 1 → Q (cX c u) (cY c v)) {c : Cell} {o : Out} (H : Acc m h c o) :
    InR (α := α) k c → ∀ u v, Bd u 1 → Bd v 1 → Q (cX c u) (cY c v) := by
  induction H with
  | leaf e => intro hc; exact lf _ _ hc e
  | @cut c d a b _ _ A B =>
    intro hc u v hu hv
    obtain ⟨i1, i2⟩ := InR_split hc d
    have A := A i1; have B := B i2
    cases d with
    | true =>
      by_cases c0 : v ≤ 0
      · have := A u (2 * v + 1) hu (by obtain ⟨a, b⟩ := hv; constructor <;> grind)
        obtain ⟨a, _, b, _⟩ := split_t c u (2 * v + 1); rw [a, b, show (2 * v + 1 - 1) / 2 = v by grind] at this; exact this
      · have := B u (2 * v - 1) hu (by obtain ⟨a, b⟩ := hv; constructor <;> grind)
        obtain ⟨_, a, _, b⟩ := split_t c u (2 * v - 1); rw [a, b, show (2 * v - 1 + 1) / 2 = v by grind] at this; exact this
    | false =>
      by_cases c0 : u ≤ 0
      · have := A (2 * u + 1) v (by obtain ⟨a, b⟩ := hu; constructor <;> grind) hv
        obtain ⟨a, _, b, _⟩ := split_f c (2 * u + 1) v; rw [a, b, show (2 * u + 1 - 1) / 2 = u by grind] at this; exact this
      · have := B (2 * u - 1) v (by obtain ⟨a, b⟩ := hu; constructor <;> grind) hv
        obtain ⟨_, a, _, b⟩ := split_f c (2 * u - 1) v; rw [a, b, show (2 * u - 1 + 1) / 2 = u by grind] at this; exact this
section
variable {K : (α → α → α) → Prop} {J : (α → α → α) → α} (hJ : IsInt K J)
include hJ
theorem Acc.int {m h : Int} {k : Fin 4} {Φ : α → α → α}
    (lf : ∀ c o, InR (α := α) k c → cell1 m h c = some o → K (fun u v => Φ (cX c u) (cY c v)) → OutOK σ o (cInt J Φ c)) {c : Cell} {o : Out} (H : Acc m h c o) :
    InR (α := α) k c → K (fun u v => Φ (cX c u) (cY c v)) → OutOK σ o (cInt J Φ c) := by
  induction H with
  | leaf e => intro hc; exact lf _ _ hc e
  | @cut c d a b _ _ A B =>
    intro hc hK
    obtain ⟨i1, i2⟩ := InR_split hc d
    obtain ⟨k1, k2, e⟩ := split_int hJ Φ c d hK
    rw [e]; exact (A i1 k1).add (B i2 k2)
end
/-- the four rectangles of a stretch are covered by accepted patches with total o -/
def Stretch (m h : Int) (o : Out) : Prop := ∃ a b c d, Acc m h (roots.getD 0 default) a ∧ Acc m h (roots.getD 1 default) b ∧ Acc m h (roots.getD 2 default) c ∧
  Acc m h (roots.getD 3 default) d ∧ o = ((a.add b).add c).add d
theorem Stretch.get {m h : Int} {o : Out} (H : Stretch m h o) : ∃ f : Fin 4 → Out, (∀ k : Fin 4, Acc m h (roots.getD k.val default) (f k)) ∧ o = (((f 0).add (f 1)).add (f 2)).add (f 3) := by
  obtain ⟨a, b, c, d, h0, h1, h2, h3, e⟩ := H
  refine ⟨fun k => match k with | 0 => a | 1 => b | 2 => c | 3 => d, fun k => ?_, e⟩
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
/-- the total is negative for all |σ| ≤ 1 -/
def Out.neg (o : Out) : Bool := decide (o.a0 + (o.a1.natAbs + o.a2.natAbs + o.a3.natAbs + o.a4.natAbs : Nat) + o.er < 0)
theorem neg_ok (hs : Bd σ 1) {o : Out} {X : α} (h : o.neg = true) (H : OutOK σ o X) : X < 0 := by
  unfold Out.neg at h
  have h := cast_lt (α := α) (_root_.of_decide_eq_true h)
  rw [Ring.intCast_zero, Ring.intCast_add, Ring.intCast_add, Int.natCast_add, Int.natCast_add, Int.natCast_add, Ring.intCast_add, Ring.intCast_add, Ring.intCast_add] at h
  have T : ∀ (n : Nat) (a : Int), Bd (σ ^ n * (a : α)) ((a.natAbs : Int) : α) := fun n a => ((hs.pow1 n).mul (cast_abs a)).mono (by grind)
  have t1 := T 1 o.a1; have t2 := T 2 o.a2; have t3 := T 3 o.a3; have t4 := T 4 o.a4
  rw [show (σ : α) ^ 1 = σ by grind] at t1
  obtain ⟨_, u⟩ := H
  obtain ⟨_, t1⟩ := t1; obtain ⟨_, t2⟩ := t2; obtain ⟨_, t3⟩ := t3; obtain ⟨_, t4⟩ := t4
  by_cases c : X < 0
  · exact c
  · have o1 := OrderedRing.zero_lt_one (R := α)
    have p : (0:α) ≤ 315 * (QQ * 2 ^ 20) := mul_nn (by grind) (mul_nn (lle QQ_pos) (by grind))
    have := mul_nn p (show 0 ≤ X by grind)
    grind
section
variable {r : α} (hr : 0 ≤ r) (hr2 : r ^ 2 = 3) {m h : Int} {o : Out} (H : Stretch m h o) (hs : Bd σ 1)
include hr hr2 H hs
theorem st_pt (k : Fin 4) (x y : α) (hR : InRect k x y) : C r (za k x y) (zb k x y) ≠ 0 ∧ 0 < gSO (cubO r k.val x y) (sOf m h σ) := by
  obtain ⟨f, A, _⟩ := H.get
  obtain ⟨u, v, hu, hv, e1, e2⟩ := root_surj k hR
  have := (A k).pt (α := α) (k := k) (Q := fun x y => C r (za k x y) (zb k x y) ≠ 0 ∧ 0 < gSO (cubO r k.val x y) (sOf m h σ)) (fun c o hc e u v hu hv => by
    have a := cell1_pt hr hr2 hs e u v hu hv
    rw [hc.1, nd_den] at a; exact a) (root_in k) u v hu hv
  rw [e1, e2] at this; exact this
/-- THE RESULT FOR ONE STRETCH. At every s = (m + σ h)/2^20 with |σ| ≤ 1 the surface F_s is an immersion, and if h1 is the derivative in s of the
    energy density, then the total of h1 over the surface is negative. -/
theorem stretch_ok (hn : o.neg = true) (d : PartialsOf r (O r)) {rt : α → α} (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1) {K : (α → α → α) → Prop} {J : (α → α → α) → α} (hJ : IsInt K J) :
    Immersed d (sOf m h σ) ∧ ∀ h1 : Fin 4 → α → α → α, (∀ k x y, InRect k x y → HasD (fun t => Spec.h d k t x y rt) (h1 k x y) (sOf m h σ)) →
      (∀ k, K (pull k (h1 k))) → total J h1 < 0 := by
  have pt := st_pt hr hr2 H hs
  have hC := fun k x y hR => (pt k x y hR).1
  have o1 := OrderedRing.zero_lt_one (R := α)
  refine ⟨fun k x y hR => ⟨hC k x y hR, by rw [(dvec_eqO d k (hC k) _ hR).1]; exact (pt k x y hR).2⟩, fun h1 D hK => ?_⟩
  obtain ⟨f, A, e⟩ := H.get
  have R : ∀ k : Fin 4, OutOK σ (f k) (4 * (hx k * hy k * J (pull k (h1 k)))) := fun k => by
    have ek : (fun u v => 4 * h1 k (cX (roots.getD k.val default) u) (cY (roots.getD k.val default) v)) = fun u v => 4 * pull k (h1 k) u v := by
      funext u v; obtain ⟨a, b, _⟩ := root_eq k u v; rw [a, b]; rfl
    have k1 := hJ.smul 4 _ (hK k)
    have := (A k).int hJ (σ := σ) (k := k) (Φ := fun x y => 4 * h1 k x y) (fun c o hc e hKc => by
      refine cell1_int hJ hr hr2 hs hrt e (Φ := fun x y => 4 * h1 k x y) hKc (fun u v hu hv => ?_)
      have hR := hc.2 u v hu hv
      rw [hc.1]
      generalize cX c u = x at *; generalize cY c v = y at *
      have S6 := cubO_six r k.val x y
      have g0 := (pt k x y hR).2
      have A := (D k x y hR).smul 4
      have B := W_d1 hrt (gm_M' (sOf m h σ) S6) (gm_g' (sOf m h σ) S6) g0
      have E := HasD_inj (lo := sOf m h σ) (hi := sOf m h σ + 1) (by grind) (by grind) (by grind)
        (fun t _ _ => by obtain ⟨e1, e2⟩ := dvec_eqO d k (hC k) t hR; show 4 * (M d k t x y ^ 2 * rt (g d k t x y) / 4) = _; rw [e1, e2]; grind) A B
      unfold W4; simp only
      rw [E, gm_g _ S6, gm_Mv _ S6]) (root_in k) (by rw [ek]; exact k1.1)
    unfold cInt at this; rw [ek, k1.2, (root_eq (α := α) k 0 0).2.2.1] at this
    rw [show 4 * (hx k * hy k * J (pull k (h1 k))) = hx k * hy k * (4 * J (pull k (h1 k))) by grind]; exact this
  have R4 := (((R 0).add (R 1)).add (R 2)).add (R 3)
  rw [← e] at R4
  have := neg_ok hs hn R4
  unfold total; grind
end
end Cert
