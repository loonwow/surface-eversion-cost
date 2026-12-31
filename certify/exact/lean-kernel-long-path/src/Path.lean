/- From patches to stretches of s, and from stretches to the whole path. -/
import Patch
section
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v σ : α}
/-- four times the i-th derivative in s of the energy density at the point (x, y) of rectangle k, from the exact formulas -/
def Wx (i : Nat) (rt : α → α) (r : α) (k : Nat) (s x y : α) : α :=
  let t := @gm α arA s (cubO r k x y); let z := @gms α arA s (cubO r k x y)
  Wi i t.M t.M' z.2 t.g' z.1 (rt t.g) t.g⁻¹
theorem Wx1 (rt : α → α) (r : α) (k : Nat) (s x y : α) : Wx 1 rt r k s x y = W4 rt r k s x y := by
  unfold Wx W4; simp only; rw [Wi1, Wi1]
theorem Wi0 (M M1 M2 g1 g2 y I : α) : Wi 0 M M1 M2 g1 g2 y I = M * M * y := by unfold Wi; rw [ite_eq_left rfl]
theorem c0Q_eq (m h : Int) (c : Cell) (q : T3 F) : c0Q m h c q = c0C c.kx c.ky (gm0 (A := G) (sMod m h) q) := rfl
theorem c0C_eq (kx ky : Nat) (t : G × G) : c0C kx ky t = c0A kx ky (guessP t.1) (F.sup (dfc (A := G) t.1 (guessP t.1))) (part0 (A := G) t.2 (guessP t.1)) := rfl
theorem c2Q_eq (m h : Int) (c : Cell) (q : T3 F) : c2Q m h c q = c2C c.kx c.ky (gm (A := G) (sMod m h) q) (gms (A := G) (sMod m h) q) := rfl
theorem c2C_eq (kx ky : Nat) (t : GM G) (z : G × G) : c2C kx ky t z = c2A kx ky (guessP t.g) (F.sup (dfc (A := G) t.g (guessP t.g))) (pt3 (A := G) t z (guessP t.g)) := rfl
theorem c0A_some {kx ky : Nat} {p : F} {d : Nat} {r : F} {o : Out} (h : c0A kx ky p d r = some o) : okP kx ky p d r.m = true ∧ outE kx ky r (upI (F.sup r) (kapp d 2)) = o := bif_some h
theorem c2A_some {kx ky : Nat} {p : F} {d : Nat} {r : F × F × F} {o : Out} (h : c2A kx ky p d r = some o) : okP kx ky p d (r.1.m + r.2.1.m + r.2.2.m) = true ∧
    outE kx ky (F.add (F.add r.1 r.2.1) r.2.2) (upI (F.sup r.1) (kapp d 2) + upI (F.sup r.2.1) (kapp d 3) + upI (F.sup r.2.2) (kapp d 4)) = o := bif_some h
theorem gm0_g (s : α) (q : T3 α) : (@gm0 α arA s q).1 = (@gm α arA s q).g := rfl
theorem gm0_M (s : α) (q : T3 α) : (@gm0 α arA s q).2 = (@gm α arA s q).M := rfl
section
variable {r : α} (hr : 0 ≤ r) (hr2 : r ^ 2 = 3) (hs : Bd σ 1)
include hr hr2 hs
theorem cellI_pt {i : Nat} {m h : Int} {c : Cell} {o : Out} (e : cellI i m h c = some o) (u v : α) (hu : Bd u 1) (hv : Bd v 1) :
    (nd r c.ch (cX c u) (cY c v)).2.v ≠ 0 ∧ 0 < gSO (cubO r c.ch (cX c u) (cY c v)) (sOf m h σ) := by
  match i with
  | 1 => exact cell1_pt hr hr2 hs e u v hu hv
  | 0 =>
    obtain ⟨q, a, b⟩ := bindO_some (show cellZ m h c = some o from e)
    obtain ⟨n0, T⟩ := cellCubO_sound hu hv hr hr2 a
    refine ⟨n0, ?_⟩
    have R := gm0R hu hv hs (sMod_ok m h hs u v) T
    rw [← gm_g _ (cubO_six ..)]
    rw [← gm0_g]
    rw [c0Q_eq] at b
    generalize gm0 (A := G) (sMod m h) q = t at *
    obtain ⟨p, hp⟩ := guess_ex hu hv hs R.1
    rw [c0C_eq] at b
    obtain ⟨b1, _⟩ := c0A_some b
    obtain ⟨c1, c2, c3, c4, _⟩ := okP_some b1
    exact (cellZ_pt hu hv hs R.1 R.2 hp rfl c1 c2 c3 c4).1
  | j + 2 =>
    obtain ⟨q, a, b⟩ := bindO_some (show cellS m h c = some o from e)
    obtain ⟨n0, T⟩ := cellCubO_sound hu hv hr hr2 a
    refine ⟨n0, ?_⟩
    have R := gmR hu hv hs (sMod_ok m h hs u v) T
    have R2 := gmsR hu hv hs (sMod_ok m h hs u v) T
    rw [← gm_g _ (cubO_six ..)]
    rw [c2Q_eq] at b
    generalize gm (A := G) (sMod m h) q = t at *
    generalize gms (A := G) (sMod m h) q = z at *
    obtain ⟨p, hp⟩ := guess_ex hu hv hs R.h1
    rw [c2C_eq] at b
    obtain ⟨b1, _⟩ := c2A_some b
    obtain ⟨c1, c2, c3, c4, _⟩ := okP_some b1
    exact (cellS_pt hu hv hs R R2.1 R2.2 hp rfl c1 c2 c3 c4).1
section
variable {K : (α → α → α) → Prop} {J : (α → α → α) → α} (hJ : IsInt K J) {rt : α → α} (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
include hJ hrt
theorem cellZ_int {m h : Int} {c : Cell} {o : Out} (e : cellZ m h c = some o) {Φ : α → α → α} (hK : K (fun u v => Φ (cX c u) (cY c v)))
    (hF : ∀ u v, Bd u 1 → Bd v 1 → Φ (cX c u) (cY c v) = Wx 0 rt r c.ch (sOf m h σ) (cX c u) (cY c v)) : OutOK σ o (cInt J Φ c) := by
  obtain ⟨q, a, b⟩ := bindO_some e
  have R := fun u v hu hv => gm0R (σ := σ) hu hv hs (sMod_ok m h hs u v) (cellCubO_sound (r := r) (u := u) (v := v) hu hv hr hr2 a).2
  rw [c0Q_eq] at b
  generalize gm0 (A := G) (sMod m h) q = t at *
  rw [c0C_eq] at b
  obtain ⟨b1, b2⟩ := c0A_some b
  obtain ⟨c1, c2, c3, c4, c5⟩ := okP_some b1
  rw [← b2]
  refine core_int hJ hs c4 c5 hK (fun u v hu hv => ?_)
  obtain ⟨p, hp⟩ := guess_ex hu hv hs (R u v hu hv).1
  obtain ⟨g0, H⟩ := cellZ_pt hu hv hs (R u v hu hv).1 (R u v hu hv).2 hp rfl c1 c2 c3 c4
  obtain ⟨y0, y5⟩ := hrt _ g0
  refine ⟨_, part0R hu hv hs (R u v hu hv).2 hp, ?_⟩
  rw [hF u v hu hv]; unfold Wx; simp only; rw [Wi0, ← gm0_g, ← gm0_M]
  exact H _ y0 y5
theorem cellS_int {m h : Int} {c : Cell} {o : Out} (e : cellS m h c = some o) {Φ : α → α → α} (hK : K (fun u v => Φ (cX c u) (cY c v)))
    (hF : ∀ u v, Bd u 1 → Bd v 1 → Φ (cX c u) (cY c v) = Wx 2 rt r c.ch (sOf m h σ) (cX c u) (cY c v)) : OutOK σ o (cInt J Φ c) := by
  obtain ⟨q, a, b⟩ := bindO_some e
  have R := fun u v hu hv => gmR (σ := σ) hu hv hs (sMod_ok m h hs u v) (cellCubO_sound (r := r) (u := u) (v := v) hu hv hr hr2 a).2
  have R2 := fun u v hu hv => gmsR (σ := σ) hu hv hs (sMod_ok m h hs u v) (cellCubO_sound (r := r) (u := u) (v := v) hu hv hr hr2 a).2
  rw [c2Q_eq] at b
  generalize gm (A := G) (sMod m h) q = t at *
  generalize gms (A := G) (sMod m h) q = z at *
  rw [c2C_eq] at b
  obtain ⟨b1, b2⟩ := c2A_some b
  obtain ⟨c1, c2, c3, c4, c5⟩ := okP_some b1
  rw [← b2]
  have B : ∀ u v : α, Bd u 1 → Bd v 1 → ∃ Z : α, E3 u v σ (F.add (F.add (pt3 (A := G) t z (guessP t.g)).1 (pt3 (A := G) t z (guessP t.g)).2.1) (pt3 (A := G) t z (guessP t.g)).2.2) Z ∧
      Bd (Φ (cX c u) (cY c v) - Z) (P 40 * ((upI (F.sup (pt3 (A := G) t z (guessP t.g)).1) (kapp (F.sup (dfc (A := G) t.g (guessP t.g))) 2) +
        upI (F.sup (pt3 (A := G) t z (guessP t.g)).2.1) (kapp (F.sup (dfc (A := G) t.g (guessP t.g))) 3) +
        upI (F.sup (pt3 (A := G) t z (guessP t.g)).2.2) (kapp (F.sup (dfc (A := G) t.g (guessP t.g))) 4) : Int) : α)) := fun u v hu hv => by
    obtain ⟨p, hp⟩ := guess_ex hu hv hs (R u v hu hv).h1
    obtain ⟨g0, H⟩ := cellS_pt hu hv hs (R u v hu hv) (R2 u v hu hv).1 (R2 u v hu hv).2 hp rfl c1 c2 c3 c4
    obtain ⟨y0, y5⟩ := hrt _ g0
    have P3 := pt3R hu hv hs (R u v hu hv) (R2 u v hu hv).1 (R2 u v hu hv).2 hp
    have X := Tadd hu hv hs (Tadd hu hv hs P3.1 P3.2.1) P3.2.2
    have H := H _ y0 y5
    rw [hF u v hu hv]; exact ⟨_, X, H⟩
  clear b b1 b2 a c1 c2 c3
  generalize F.sup (dfc (A := G) t.g (guessP t.g)) = d at *
  generalize pt3 (A := G) t z (guessP t.g) = P3 at *
  have tm : (F.add (F.add P3.1 P3.2.1) P3.2.2).m < 2 ^ 114 := c4
  generalize F.add (F.add P3.1 P3.2.1) P3.2.2 = tot at *
  generalize upI (F.sup P3.1) (kapp d 2) + upI (F.sup P3.2.1) (kapp d 3) + upI (F.sup P3.2.2) (kapp d 4) = U at *
  exact core_int hJ hs tm c5 hK B
theorem cellI_int {i : Nat} (hi : i ≤ 2) {m h : Int} {c : Cell} {o : Out} (e : cellI i m h c = some o) {Φ : α → α → α} (hK : K (fun u v => Φ (cX c u) (cY c v)))
    (hF : ∀ u v, Bd u 1 → Bd v 1 → Φ (cX c u) (cY c v) = Wx i rt r c.ch (sOf m h σ) (cX c u) (cY c v)) : OutOK σ o (cInt J Φ c) := by
  by_cases h0 : i = 0
  · subst h0; exact cellZ_int hr hr2 hs hJ hrt e hK hF
  · by_cases h1 : i = 1
    · subst h1; exact cell1_int hJ hr hr2 hs hrt e hK (fun u v hu hv => (hF u v hu hv).trans (Wx1 ..))
    · have h2 : i = 2 := by omega
      subst h2; exact cellS_int hr hr2 hs hJ hrt e hK hF
end
end
/-- accepted patches put together -/
inductive AccI (i : Nat) (m h : Int) : Cell → Out → Prop
  | leaf {c o} : cellI i m h c = some o → AccI i m h c o
  | cut {c} (d : Bool) {a b} : AccI i m h (split c d).1 a → AccI i m h (split c d).2 b → AccI i m h c (a.add b)
theorem AccI.pt {i : Nat} {m h : Int} {k : Fin 4} {Q : α → α → Prop}
    (lf : ∀ c o, InR (α := α) k c → cellI i m h c = some o → ∀ u v, Bd u 1 → Bd v 1 → Q (cX c u) (cY c v)) {c : Cell} {o : Out} (H : AccI i m h c o) :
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
theorem AccI.int {K : (α → α → α) → Prop} {J : (α → α → α) → α} (hJ : IsInt K J) {i : Nat} {m h : Int} {k : Fin 4} {Φ : α → α → α}
    (lf : ∀ c o, InR (α := α) k c → cellI i m h c = some o → K (fun u v => Φ (cX c u) (cY c v)) → OutOK σ o (cInt J Φ c)) {c : Cell} {o : Out} (H : AccI i m h c o) :
    InR (α := α) k c → K (fun u v => Φ (cX c u) (cY c v)) → OutOK σ o (cInt J Φ c) := by
  induction H with
  | leaf e => intro hc; exact lf _ _ hc e
  | @cut c d a b _ _ A B =>
    intro hc hK
    obtain ⟨i1, i2⟩ := InR_split hc d
    obtain ⟨k1, k2, e⟩ := split_int hJ Φ c d hK
    rw [e]; exact (A i1 k1).add (B i2 k2)
/-! ## trees, evaluated by the core checker -/
/-! ## one stretch of s -/
def StretchI (i : Nat) (m h : Int) (o : Out) : Prop := ∃ a b c d, AccI i m h (roots.getD 0 default) a ∧ AccI i m h (roots.getD 1 default) b ∧ AccI i m h (roots.getD 2 default) c ∧
  AccI i m h (roots.getD 3 default) d ∧ o = ((a.add b).add c).add d
theorem StretchI.get {i : Nat} {m h : Int} {o : Out} (H : StretchI i m h o) :
    ∃ f : Fin 4 → Out, (∀ k : Fin 4, AccI i m h (roots.getD k.val default) (f k)) ∧ o = (((f 0).add (f 1)).add (f 2)).add (f 3) := by
  obtain ⟨a, b, c, d, h0, h1, h2, h3, e⟩ := H
  refine ⟨fun k => match k with | 0 => a | 1 => b | 2 => c | 3 => d, fun k => ?_, e⟩
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
section
variable {r : α} (hr : 0 ≤ r) (hr2 : r ^ 2 = 3) {i : Nat} {m h : Int} {o : Out} (H : StretchI i m h o) (hs : Bd σ 1)
include hr hr2 H hs
theorem stI_pt (k : Fin 4) (x y : α) (hR : InRect k x y) : C r (za k x y) (zb k x y) ≠ 0 ∧ 0 < gSO (cubO r k.val x y) (sOf m h σ) := by
  obtain ⟨f, A, _⟩ := H.get
  obtain ⟨u, v, hu, hv, e1, e2⟩ := root_surj k hR
  have := (A k).pt (α := α) (k := k) (Q := fun x y => C r (za k x y) (zb k x y) ≠ 0 ∧ 0 < gSO (cubO r k.val x y) (sOf m h σ)) (fun c o hc e u v hu hv => by
    have a := cellI_pt hr hr2 hs e u v hu hv
    rw [hc.1, nd_den] at a; exact a) (root_in k) u v hu hv
  rw [e1, e2] at this; exact this
/-- o encloses twice the total of f, where 4 f is the i-th derivative formula -/
theorem stI_int (hi : i ≤ 2) {rt : α → α} (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1) {K : (α → α → α) → Prop} {J : (α → α → α) → α} (hJ : IsInt K J)
    {f : Fin 4 → α → α → α} (hK : ∀ k, K (pull k (f k))) (hF : ∀ k x y, InRect k x y → 4 * f k x y = Wx i rt r k.val (sOf m h σ) x y) : OutOK σ o (2 * total J f) := by
  obtain ⟨g, A, e⟩ := H.get
  have R : ∀ k : Fin 4, OutOK σ (g k) (4 * (hx k * hy k * J (pull k (f k)))) := fun k => by
    have ek : (fun u v => 4 * f k (cX (roots.getD k.val default) u) (cY (roots.getD k.val default) v)) = fun u v => 4 * pull k (f k) u v := by
      funext u v; obtain ⟨a, b, _⟩ := root_eq k u v; rw [a, b]; rfl
    have k1 := hJ.smul 4 _ (hK k)
    have := (A k).int hJ (σ := σ) (k := k) (Φ := fun x y => 4 * f k x y) (fun c o hc e hKc => by
      refine cellI_int hr hr2 hs hJ hrt hi e (Φ := fun x y => 4 * f k x y) hKc (fun u v hu hv => ?_)
      rw [hc.1]; exact hF k _ _ (hc.2 u v hu hv)) (root_in k) (by rw [ek]; exact k1.1)
    unfold cInt at this; rw [ek, k1.2, (root_eq (α := α) k 0 0).2.2.1] at this
    rw [show 4 * (hx k * hy k * J (pull k (f k))) = hx k * hy k * (4 * J (pull k (f k))) by grind]; exact this
  have R4 := (((R 0).add (R 1)).add (R 2)).add (R 3)
  rw [← e] at R4
  unfold total
  rw [show ∀ a b c d : α, 2 * (2 * (a + b + c + d)) = 4 * a + 4 * b + 4 * c + 4 * d by intros; grind]; exact R4
end
/-! ## the density and its derivatives are these formulas -/
section
variable {r : α} (d : PartialsOf r (O r)) {rt : α → α} (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1) (k : Fin 4) (hC : ∀ x y, InRect k x y → C r (za k x y) (zb k x y) ≠ 0)
  {s x y : α} (hR : InRect k x y)
include hC hR
theorem Wx_0 : 4 * Spec.h d k s x y rt = Wx 0 rt r k.val s x y := by
  obtain ⟨e1, e2⟩ := dvec_eqO d k hC s hR
  have S6 := cubO_six r k.val x y
  unfold Wx Spec.h; simp only
  rw [Wi0, gm_g _ S6, gm_Mv _ S6, e1, e2]; grind
include hrt
theorem Wx_1 (g0 : 0 < gSO (cubO r k.val x y) s) {a : α} (D : HasD (fun t => Spec.h d k t x y rt) a s) : 4 * a = Wx 1 rt r k.val s x y := by
  have S6 := cubO_six r k.val x y
  have o1 := OrderedRing.zero_lt_one (R := α)
  have B := W_d1 hrt (gm_M' s S6) (gm_g' s S6) g0
  have E := HasD_inj (lo := s) (hi := s + 1) (by grind) (by grind) (by grind)
    (fun t _ _ => by obtain ⟨e1, e2⟩ := dvec_eqO d k hC t hR; show 4 * (M d k t x y ^ 2 * rt (g d k t x y) / 4) = _; rw [e1, e2]; grind) (D.smul 4) B
  rw [Wx1]; unfold W4; simp only
  rw [E, gm_g _ S6, gm_Mv _ S6]
/-- lo ≤ s ≤ hi: an interval on which the surface is immersed and h1 is the first derivative -/
theorem Wx_2 {lo hi : α} (hl : lo < hi) (s1 : lo ≤ s) (s2 : s ≤ hi) (g0 : ∀ t, lo ≤ t → t ≤ hi → 0 < gSO (cubO r k.val x y) t) {h1 : α → α}
    (D : ∀ t, lo ≤ t → t ≤ hi → HasD (fun t => Spec.h d k t x y rt) (h1 t) t) {b : α} (D2 : HasD h1 b s) : 4 * b = Wx 2 rt r k.val s x y := by
  have S6 := cubO_six r k.val x y
  obtain ⟨G1, M1⟩ := gms_D s S6
  have B := W_d2 hrt (M := MSO (cubO r k.val x y)) (g := gSO (cubO r k.val x y)) (M1 := fun t => (@gm α arA t (cubO r k.val x y)).M') (g1 := fun t => (@gm α arA t (cubO r k.val x y)).g')
    (gm_M' s S6) (gm_g' s S6) M1 G1 (g0 s s1 s2)
  have E := HasD_inj hl s1 s2 (fun t t1 t2 => by
    show 4 * h1 t = _
    rw [Wx_1 d hrt k hC hR (g0 t t1 t2) (D t t1 t2), Wx1]; unfold W4; simp only; rw [gm_g _ S6, gm_Mv _ S6]) (D2.smul 4) B
  rw [E]; unfold Wx; simp only; rw [gm_g _ S6, gm_Mv _ S6]
end
end Cert
end
section
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {σ : α}
theorem in_job {m h : Int} (hh : 0 < h) {s : α} (h1 : ((m - h : Int) : α) * P 20 ≤ s) (h2 : s ≤ ((m + h : Int) : α) * P 20) :
    ∃ σ : α, Bd σ 1 ∧ s = sOf m h σ := by
  have p := hw_pos (α := α) hh
  have i : hw h * (hw h : α)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have ip := inv_pos p
  rw [Ring.intCast_sub] at h1; rw [Ring.intCast_add] at h2
  refine ⟨(s - (m : α) * P 20) * (hw h)⁻¹, ?_, ?_⟩
  · have a1 := OrderedRing.mul_le_mul_of_nonneg_right (show -(hw h) ≤ s - (m : α) * P 20 by unfold hw; grind) (lle ip)
    have a2 := OrderedRing.mul_le_mul_of_nonneg_right (show s - (m : α) * P 20 ≤ hw h by unfold hw; grind) (lle ip)
    exact ⟨by grind, by grind⟩
  · have : sOf m h ((s - (m : α) * P 20) * (hw h)⁻¹) = (m : α) * P 20 + (s - (m : α) * P 20) * (hw h * (hw h)⁻¹) := by unfold sOf hw; grind
    rw [this, i]; grind
theorem upper_ok (hs : Bd σ 1) {o : Out} {X : α} (H : OutOK σ o X) :
    315 * (QQ * 2 ^ 20) * X ≤ ((o.a0 + (o.a1.natAbs + o.a2.natAbs + o.a3.natAbs + o.a4.natAbs : Nat) + o.er : Int) : α) := by
  rw [Ring.intCast_add, Ring.intCast_add, Int.natCast_add, Int.natCast_add, Int.natCast_add, Ring.intCast_add, Ring.intCast_add, Ring.intCast_add]
  have T : ∀ (n : Nat) (a : Int), Bd (σ ^ n * (a : α)) ((a.natAbs : Int) : α) := fun n a => ((hs.pow1 n).mul (cast_abs a)).mono (by grind)
  have t1 := T 1 o.a1; have t2 := T 2 o.a2; have t3 := T 3 o.a3; have t4 := T 4 o.a4
  rw [show (σ : α) ^ 1 = σ by grind] at t1
  obtain ⟨_, u⟩ := H
  obtain ⟨_, t1⟩ := t1; obtain ⟨_, t2⟩ := t2; obtain ⟨_, t3⟩ := t3; obtain ⟨_, t4⟩ := t4
  grind
theorem low_ok (hs : Bd σ 1) {o : Out} {W pi : α} (h : o.low = true) (hpi : 314159265 / 100000000 ≤ pi) (H : OutOK σ o (2 * W)) : W ≤ 771 / 100 * pi := by
  have A := upper_ok hs H
  unfold Out.low at h
  have E := cast_le (α := α) (_root_.of_decide_eq_true h)
  generalize o.a0 + (o.a1.natAbs + o.a2.natAbs + o.a3.natAbs + o.a4.natAbs : Nat) + o.er = U at *
  have q : (QQ : α) * 2 ^ 20 = ((2 ^ 60 : Int) : α) := by
    rw [cast_two_pow]; unfold QQ; rw [nc_pow, ← Semiring.pow_add]
  rw [q] at A
  rw [Ring.intCast_mul, Ring.intCast_mul, Ring.intCast_mul, show ((10 ^ 10 : Int) : α) = 10 ^ 10 by rw [Ring.intCast_pow, show ((10:Int):α) = 10 from Ring.intCast_ofNat 10],
    show ((315:Int):α) = 315 from Ring.intCast_ofNat 315, show ((2 * 771 * 314159265 : Int) : α) = 2 * 771 * 314159265 by
      rw [Ring.intCast_mul, Ring.intCast_mul, show ((2:Int):α) = 2 from Ring.intCast_ofNat 2, show ((771:Int):α) = 771 from Ring.intCast_ofNat 771, show ((314159265:Int):α) = 314159265 from Ring.intCast_ofNat 314159265]] at E
  have n0 : (0:α) < ((2 ^ 60 : Int) : α) := OrderedRing.pos_intCast_of_pos _ (by decide)
  generalize ((2 ^ 60 : Int) : α) = N at *
  have B : N * (W * 10 ^ 10) ≤ N * (771 * 314159265) := by grind
  have C : W * 10 ^ 10 ≤ 771 * 314159265 := by
    by_cases c : W * 10 ^ 10 ≤ 771 * 314159265
    · exact c
    · have := OrderedRing.mul_lt_mul_of_pos_left (show 771 * 314159265 < W * 10 ^ 10 by grind) n0; grind
  grind
/-- stretches for the i-th derivative that follow each other without a gap from a/2^20 to b/2^20; p holds for each total -/
inductive Chain (i : Nat) (p : Out → Bool) : Int → Int → Prop
  | one {m h o} : StretchI i m h o → p o = true → 0 < h → Chain i p (m - h) (m + h)
  | cons {m h o b} : StretchI i m h o → p o = true → 0 < h → Chain i p (m + h) b → Chain i p (m - h) b
theorem Chain.lt {i : Nat} {p : Out → Bool} {a b : Int} (H : Chain i p a b) : a < b := by
  induction H with
  | one _ _ h => omega
  | cons _ _ h _ ih => omega
theorem Chain.cov {i : Nat} {p : Out → Bool} {a b : Int} (H : Chain i p a b) : ∀ s : α, (a : α) * P 20 ≤ s → s ≤ (b : α) * P 20 →
    ∃ m h o, StretchI i m h o ∧ p o = true ∧ 0 < h ∧ a ≤ m - h ∧ m + h ≤ b ∧ ∃ σ : α, Bd σ 1 ∧ s = sOf m h σ := by
  induction H with
  | @one m h o S q hh => intro s h1 h2; exact ⟨m, h, o, S, q, hh, Int.le_refl _, Int.le_refl _, in_job hh h1 h2⟩
  | @cons m h o b S q hh R ih =>
    intro s h1 h2
    have l := R.lt
    by_cases c : s ≤ ((m + h : Int) : α) * P 20
    · exact ⟨m, h, o, S, q, hh, Int.le_refl _, by omega, in_job hh h1 c⟩
    · obtain ⟨m', h', o', a1, a2, a3, a4, a5, a6⟩ := ih s (by grind) h2
      exact ⟨m', h', o', a1, a2, a3, by omega, a5, a6⟩
end Cert
end
section
namespace Cert
theorem bindO_of {β γ : Type} {a : Option β} {q : β} (f : β → Option γ) (e : a = some q) : bindO a f = f q := by subst e; rfl
theorem cQ_eq : ∀ {i : Nat} {m h : Int} {c : Cell} {q : T3 F}, cellCubO c = some q → cellI i m h c = cQ i m h c q
  | 0, m, h, c, q, e => by unfold cellI cQ cellZ; exact bindO_of _ e
  | 1, m, h, c, q, e => by unfold cellI cQ cell1; exact bindO_of _ e
  | n + 2, m, h, c, q, e => by unfold cellI cQ cellS; exact bindO_of _ e
/-- every entry of the result is a proved enclosure for its stretch -/
def AccR (J : List Jb) (c : Cell) (R : Res) : Prop := ∀ j o, (j, o) ∈ R → ∃ b, J[j]? = some b ∧ AccI b.i b.m b.h c o
theorem AccR.nil {J : List Jb} {c : Cell} : AccR J c [] := fun _ _ h => by cases h
theorem leafs_ok {J : List Jb} {c : Cell} {q : T3 F} (e : cellCubO c = some q) : ∀ L, AccR J c (leafs J c q L)
  | [] => .nil
  | j :: L => by
    unfold leafs
    split
    · exact .nil
    · rename_i b hb
      split
      · exact .nil
      · rename_i o ho
        intro k p hk
        rcases List.mem_cons.1 hk with h | h
        · cases h; exact ⟨b, hb, .leaf (by rw [cQ_eq e]; exact ho)⟩
        · exact leafs_ok e L k p h
theorem ins_mem {p x : Nat × Out} : ∀ {B : Res}, x ∈ ins p B → x = p ∨ x ∈ B
  | [], h => by simpa [ins] using h
  | q :: B, h => by
    unfold ins at h
    cases hb : Nat.blt p.1 q.1 with
    | true => rw [hb] at h; simpa using h
    | false =>
      rw [hb] at h
      rcases List.mem_cons.1 h with h | h
      · exact .inr (h ▸ List.mem_cons_self)
      · rcases ins_mem h with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
theorem mrg_ok {J : List Jb} {c : Cell} {B : Res} (hB : AccR J c B) : ∀ {A : Res}, AccR J c A → AccR J c (mrg A B)
  | [], _ => hB
  | p :: A, hA => fun j o h => by
    rcases ins_mem h with h | h
    · exact hA j o (h ▸ List.mem_cons_self)
    · exact mrg_ok hB (fun j o h => hA j o (List.mem_cons_of_mem _ h)) j o h
theorem zipA_ok {J : List Jb} {c : Cell} (d : Bool) : ∀ {A B : Res}, AccR J (split c d).1 A → AccR J (split c d).2 B → AccR J c (zipA A B)
  | [], _, _, _ => by unfold zipA; exact .nil
  | _ :: _, [], _, _ => by unfold zipA; exact .nil
  | (p, a) :: A, (q, b) :: B, hA, hB => by
    unfold zipA
    cases hb : Nat.beq p q with
    | false => exact .nil
    | true =>
      have hb : p = q := Nat.eq_of_beq_eq_true hb
      subst hb
      intro j o h
      rcases List.mem_cons.1 h with h | h
      · cases h
        obtain ⟨u, e1, a1⟩ := hA _ _ List.mem_cons_self
        obtain ⟨v, e2, a2⟩ := hB _ _ List.mem_cons_self
        rw [e1] at e2; cases e2
        exact ⟨u, e1, .cut d a1 a2⟩
      · exact zipA_ok d (fun j o h => hA j o (List.mem_cons_of_mem _ h)) (fun j o h => hB j o (List.mem_cons_of_mem _ h)) j o h
theorem runU_ok (J : List Jb) : ∀ (u : U) (c : Cell), AccR J c (runU J u c)
  | .e, _ => .nil
  | .l L r, c => by
    unfold runU
    refine mrg_ok (runU_ok J r c) ?_
    split
    · exact .nil
    · exact leafs_ok (by assumption) L
  | .x a b r, c => mrg_ok (runU_ok J r c) (zipA_ok false (runU_ok J a _) (runU_ok J b _))
  | .y a b r, c => mrg_ok (runU_ok J r c) (zipA_ok true (runU_ok J a _) (runU_ok J b _))
theorem Out.beq_eq {p o : Out} (e : p.beq o = true) : p = o := by
  unfold Out.beq at e
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := e
  cases p; cases o; simp only at h0 h1 h2 h3 h4 h5; subst h0 h1 h2 h3 h4 h5; rfl
theorem Res.beq_eq : ∀ {A B : Res}, Res.beq A B = true → A = B
  | [], [], _ => rfl
  | [], _ :: _, e => by cases e
  | _ :: _, [], e => by cases e
  | (p, a) :: A, (q, b) :: B, e => by
    unfold Res.beq at e
    simp only [Bool.and_eq_true] at e
    obtain ⟨⟨h1, h2⟩, h3⟩ := e
    rw [Nat.eq_of_beq_eq_true h1, Out.beq_eq h2, Res.beq_eq h3]
/-! ## joining groups of patches -/
theorem AccR.run {J : List Jb} {u : U} {c : Cell} {R : Res} (e : Res.beq (runU J u c) R = true) : AccR J c R := Res.beq_eq e ▸ runU_ok J u c
theorem AccR.cut {J : List Jb} {c : Cell} {A B R : Res} (d : Bool) (hA : AccR J (split c d).1 A) (hB : AccR J (split c d).2 B) (e : Res.beq (zipA A B) R = true) : AccR J c R :=
  Res.beq_eq e ▸ zipA_ok d hA hB
theorem AccR.mrg {J : List Jb} {c : Cell} {A B R : Res} (hA : AccR J c A) (hB : AccR J c B) (e : Res.beq (Cert.mrg A B) R = true) : AccR J c R :=
  Res.beq_eq e ▸ mrg_ok hB hA
theorem zipA_mem {j : Nat} {o : Out} : ∀ {A B : Res}, (j, o) ∈ zipA A B → ∃ a b, (j, a) ∈ A ∧ (j, b) ∈ B ∧ o = a.add b
  | [], _, h => by unfold zipA at h; cases h
  | _ :: _, [], h => by unfold zipA at h; cases h
  | (p, a) :: A, (q, b) :: B, h => by
    unfold zipA at h
    cases hb : Nat.beq p q with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h
      have hb : p = q := Nat.eq_of_beq_eq_true hb
      subst hb
      rcases List.mem_cons.1 h with h | h
      · cases h; exact ⟨a, b, List.mem_cons_self, List.mem_cons_self, rfl⟩
      · obtain ⟨a, b, h1, h2, h3⟩ := zipA_mem h; exact ⟨a, b, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, h3⟩
theorem linked_ok {i : Nat} {p : Out → Bool} : ∀ {L : List (Jb × Out)} {a z : Int}, (∀ b o, (b, o) ∈ L → StretchI i b.m b.h o) → linked p L a z = true → Chain i p a z
  | [], _, _, _, e => by unfold linked at e; cases e
  | [(b, o)], a, z, H, e => by
    unfold linked at e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := e
    subst h1 h2; exact .one (H b o List.mem_cons_self) h3 h4
  | (b, o) :: x :: L, a, z, H, e => by
    unfold linked at e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨⟨h1, h3⟩, h4⟩, h5⟩ := e
    subst h1; exact .cons (H b o List.mem_cons_self) h3 h4 (linked_ok (fun b o h => H b o (List.mem_cons_of_mem _ h)) h5)
theorem four_ok {J : List Jb} {R0 R1 R2 R3 : Res} (h0 : AccR J (roots.getD 0 default) R0) (h1 : AccR J (roots.getD 1 default) R1) (h2 : AccR J (roots.getD 2 default) R2)
    (h3 : AccR J (roots.getD 3 default) R3) {j : Nat} {o : Out} (h : (j, o) ∈ four R0 R1 R2 R3) : ∃ b, J[j]? = some b ∧ StretchI b.i b.m b.h o := by
  obtain ⟨x, d, hx, hd, e3⟩ := zipA_mem h
  obtain ⟨y, c, hy, hc, e2⟩ := zipA_mem hx
  obtain ⟨a, b, ha, hb, e1⟩ := zipA_mem hy
  obtain ⟨t, k, a0⟩ := h0 _ _ ha
  obtain ⟨t1, k1, a1⟩ := h1 _ _ hb
  obtain ⟨t2, k2, a2⟩ := h2 _ _ hc
  obtain ⟨t3, k3, a3⟩ := h3 _ _ hd
  rw [k] at k1 k2 k3; cases k1; cases k2; cases k3
  subst e1 e2 e3
  exact ⟨t, k, _, _, _, _, a0, a1, a2, a3, rfl⟩
theorem pick_ok {J : List Jb} {i : Nat} : ∀ {R : Res}, (∀ j o, (j, o) ∈ R → ∃ b, J[j]? = some b ∧ StretchI b.i b.m b.h o) → ∀ b o, (b, o) ∈ pick J i R → StretchI i b.m b.h o
  | [], _, b, o, h => by unfold pick at h; cases h
  | (j, o') :: R, H, b, o, h => by
    have T := pick_ok (i := i) (R := R) fun j o h => H j o (List.mem_cons_of_mem _ h)
    obtain ⟨t, k, S⟩ := H j o' List.mem_cons_self
    unfold pick at h
    rw [k] at h
    replace h : (b, o) ∈ (bif Nat.beq t.i i then (t, o') :: pick J i R else pick J i R) := h
    cases hb : Nat.beq t.i i with
    | false => rw [hb] at h; exact T b o h
    | true =>
      rw [hb] at h
      have hb : t.i = i := Nat.eq_of_beq_eq_true hb
      rcases List.mem_cons.1 h with h | h
      · cases h; exact hb ▸ S
      · exact T b o h
/-- the four pieces give a chain of stretches for the i-th derivative from a to z -/
theorem chain_ok {J : List Jb} {R0 R1 R2 R3 : Res} (h0 : AccR J (roots.getD 0 default) R0) (h1 : AccR J (roots.getD 1 default) R1) (h2 : AccR J (roots.getD 2 default) R2)
    (h3 : AccR J (roots.getD 3 default) R3) {i : Nat} {p : Out → Bool} {a z : Int} (e : linked p (pick J i (four R0 R1 R2 R3)) a z = true) : Chain i p a z :=
  linked_ok (pick_ok fun _ _ h => four_ok h0 h1 h2 h3 h) e
end Cert
end
section
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {σ : α}
theorem dec_left (mvt : NegDeriv α) {f f' : α → α} {b : α} (hb : 0 < b) (H : ∀ s, 0 ≤ s → s ≤ b → HasD f (f' s) s) (N : ∀ s, 0 < s → s ≤ b → f' s < 0) : f b < f 0 := by
  have D : ∀ x y, 0 < x → x < y → y ≤ b → f y < f x := fun x y h0 h1 h2 => mvt f f' x y h1 fun s s1 s2 => ⟨H s (by grind) (by grind), N s (by grind) (by grind)⟩
  have h2 : (0:α) < 2 := two_pos
  have e2 : (2:α) * (2:α)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have half : ∀ x : α, 0 < x → 0 < x * (2:α)⁻¹ ∧ x * (2:α)⁻¹ < x := fun x hx => by
    have := OrderedRing.mul_pos hx (inv_pos h2); constructor <;> grind
  obtain ⟨c0, cb⟩ := half b hb
  have q := D _ _ c0 cb (by grind)
  by_cases c : f (b * (2:α)⁻¹) ≤ f 0
  · grind
  · obtain ⟨δ, d0, B⟩ := (H 0 (by grind) (lle hb)).cont (f (b * (2:α)⁻¹) - f 0) (by grind)
    have : ∃ t, 0 < t ∧ t < δ ∧ t < b * (2:α)⁻¹ := by
      by_cases k : δ ≤ b * (2:α)⁻¹
      · obtain ⟨a1, a2⟩ := half δ d0; exact ⟨_, a1, a2, by grind⟩
      · obtain ⟨a1, a2⟩ := half _ c0; exact ⟨_, a1, by grind, a2⟩
    obtain ⟨t, t0, t1, t2⟩ := this
    have k1 := D t _ t0 t2 (by grind)
    obtain ⟨_, k2⟩ := B t (by grind) t1
    have k2 : f (0 + t) - f 0 ≤ f (b * (2:α)⁻¹) - f 0 := k2
    rw [show (0:α) + t = t by grind] at k2
    grind
theorem flip_path_core {x y c0 : Int} (ca : Chain 2 Out.neg 0 x) (cb : Chain 1 Out.neg x y) (cc : Chain 0 Out.low c0 (2 ^ 20))
    (f0 : 0 ≤ c0) (f97 : 100 * c0 ≤ 98 * 2 ^ 20) (f98 : 98 * 2 ^ 20 ≤ 100 * y) (f1 : y ≤ 2 ^ 20)
    (r3 pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : PartialsOf r3 (O r3)) (W W1 W2 : α → α)
    (mvt : NegDeriv α)
    (paper : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s) → Analysis d rt J K W W1 W2) :
    (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s) ∧ (∀ s, 0 < s → s ≤ 98/100 → W1 s < 0) ∧
    (∀ a b, 0 ≤ a → a < b → b ≤ 98/100 → W b < W a) ∧ (∀ s, 98/100 ≤ s → s ≤ 1 → W s ≤ 771 / 100 * pi) := by
  have ox := ca.lt; have oy := cb.lt; have oz := cc.lt
  have z : ((0 : Int) : α) * P 20 = 0 := by rw [Ring.intCast_zero]; grind
  have o01 : (0:α) < 1 := OrderedRing.zero_lt_one
  let G : Nat → (Out → Bool) → α → Prop := fun i p s => ∃ m h o, StretchI i m h o ∧ p o = true ∧ 0 < h ∧ 0 ≤ m - h ∧ m + h ≤ 2 ^ 20 ∧ ∃ σ : α, Bd σ 1 ∧ s = sOf m h σ
  have ga : ∀ s : α, 0 ≤ s → s ≤ (x:α) * P 20 → G 2 Out.neg s := fun s h0 h1 => by
    obtain ⟨m, h, o, a1, a2, a3, a4, a5, a6⟩ := ca.cov s (by rw [z]; exact h0) h1
    exact ⟨m, h, o, a1, a2, a3, by omega, by omega, a6⟩
  have gb : ∀ s : α, (x:α) * P 20 ≤ s → s ≤ (y:α) * P 20 → G 1 Out.neg s := fun s h0 h1 => by
    obtain ⟨m, h, o, a1, a2, a3, a4, a5, a6⟩ := cb.cov s h0 h1
    exact ⟨m, h, o, a1, a2, a3, by omega, by omega, a6⟩
  have gc : ∀ s : α, (c0:α) * P 20 ≤ s → s ≤ 1 → G 0 Out.low s := fun s h0 h1 => by
    obtain ⟨m, h, o, a1, a2, a3, a4, a5, a6⟩ := cc.cov s h0 (by rw [one20]; exact h1)
    exact ⟨m, h, o, a1, a2, a3, by omega, by omega, a6⟩
  have e98 : ((98:Int):α) = 98 := by rw [Ring.intCast_ofNat]
  have e100 : ((100:Int):α) = 100 := by rw [Ring.intCast_ofNat]
  have e20 : (((2 ^ 20 : Int)) : α) * P 20 = 1 := one20
  have y98 : (98/100 : α) ≤ (y:α) * P 20 := by
    have c := OrderedRing.mul_le_mul_of_nonneg_right (cast_le (α := α) f98) (Pn 20)
    rw [Ring.intCast_mul, Ring.intCast_mul, e98, e100] at c; grind
  have c98 : (c0:α) * P 20 ≤ 98/100 := by
    have c := OrderedRing.mul_le_mul_of_nonneg_right (cast_le (α := α) f97) (Pn 20)
    rw [Ring.intCast_mul, Ring.intCast_mul, e98, e100] at c; grind
  have pt0 : ∀ {i : Nat} {p : Out → Bool} {s : α}, G i p s → ∀ k x y, InRect k x y → C r3 (za k x y) (zb k x y) ≠ 0 ∧ 0 < gSO (cubO r3 k.val x y) s := by
    intro i p s ⟨m, h, o, a1, _, _, _, _, σ, b1, b2⟩ k x y hR
    rw [b2]; exact stI_pt hr3.1 hr3.2 a1 b1 k x y hR
  have pt : ∀ s : α, 0 ≤ s → s ≤ 1 → ∀ k x y, InRect k x y → C r3 (za k x y) (zb k x y) ≠ 0 ∧ 0 < gSO (cubO r3 k.val x y) s := by
    intro s h0 h1
    by_cases c1 : s ≤ (x:α) * P 20
    · exact pt0 (ga s h0 c1)
    · by_cases c2 : s ≤ (y:α) * P 20
      · exact pt0 (gb s (by grind) c2)
      · exact pt0 (gc s (by grind) h1)
  have hC : ∀ k x y, InRect k x y → C r3 (za k x y) (zb k x y) ≠ 0 := fun k x y h => (pt 0 (by grind) (lle o01) k x y h).1
  have g0 : ∀ s : α, 0 ≤ s → s ≤ 1 → ∀ k x y, InRect k x y → 0 < gSO (cubO r3 k.val x y) s := fun s h0 h1 k x y h => (pt s h0 h1 k x y h).2
  have imm : ∀ s, 0 ≤ s → s ≤ 1 → Immersed d s := fun s h0 h1 k x y h => by
    refine ⟨hC k x y h, ?_⟩
    rw [(dvec_eqO d k (hC k) s h).1]; exact g0 s h0 h1 k x y h
  have A := paper imm
  have rngs : ∀ {m h : Int}, 0 ≤ m - h → m + h ≤ 2 ^ 20 → 0 < h → ∀ τ : α, Bd τ 1 → 0 ≤ sOf m h τ ∧ sOf m h τ ≤ 1 := fun {m h} r1 r2 hh τ ht => by
    have u1 := sOf_le (m := m) hh ht
    have u2 := OrderedRing.mul_le_mul_of_nonneg_right (cast_le (α := α) r2) (Pn 20)
    have u3 := OrderedRing.mul_le_mul_of_nonneg_right (cast_le (α := α) r1) (Pn 20)
    have u4 := OrderedRing.mul_le_mul_of_nonneg_right ht.1 (lle (hw_pos (α := α) hh))
    rw [one20] at u2; rw [z, Ring.intCast_sub] at u3
    refine ⟨?_, by grind⟩
    unfold sOf; unfold hw at u4; grind
  have two : ∀ {x : α}, 2 * x < 0 → x < 0 := fun h => by grind
  have H1 : ∀ s : α, G 1 Out.neg s → W1 s < 0 := by
    intro s ⟨m, h, o, a1, a2, a3, r1, r2, σ, j4, j5⟩
    obtain ⟨s0, s1⟩ := rngs r1 r2 a3 σ j4
    rw [j5, A.W1_eq _ s0 s1]
    exact two (neg_ok j4 a2 (stI_int hr3.1 hr3.2 a1 j4 (by decide) hrt hJ (fun k => A.k1 k _ s0 s1) fun k x y h =>
      Wx_1 d hrt k (hC k) h (g0 _ s0 s1 k x y h) (A.d1 k _ x y s0 s1 h)))
  have HA : ∀ s : α, G 2 Out.neg s → W2 s < 0 := by
    intro s ⟨m, h, o, a1, a2, a3, r1, r2, σ, j4, j5⟩
    obtain ⟨s0, s1⟩ := rngs r1 r2 a3 σ j4
    rw [j5, A.W2_eq _ s0 s1]
    exact two (neg_ok j4 a2 (stI_int hr3.1 hr3.2 a1 j4 (by decide) hrt hJ (fun k => A.k2 k _ s0 s1) fun k x y h =>
      Wx_2 d hrt k (hC k) h o01 s0 s1 (fun t t0 t1 => g0 t t0 t1 k x y h) (h1 := fun t => A.h1 k t x y) (fun t t0 t1 => A.d1 k t x y t0 t1 h) (A.d2 k _ x y s0 s1 h)))
  have HC : ∀ s : α, G 0 Out.low s → W s ≤ 771 / 100 * pi := by
    intro s ⟨m, h, o, a1, a2, a3, r1, r2, σ, j4, j5⟩
    obtain ⟨s0, s1⟩ := rngs r1 r2 a3 σ j4
    rw [j5, A.W_eq _ s0 s1]
    exact low_ok j4 a2 hpi (stI_int hr3.1 hr3.2 a1 j4 (by decide) hrt hJ (fun k => A.k0 k _ s0 s1) fun k x y h => Wx_0 d k (hC k) h)
  have M : ∀ s, 0 < s → s ≤ 98/100 → W1 s < 0 := fun s h0 h1 => by
    by_cases c1 : s ≤ (x:α) * P 20
    · have := mvt W1 W2 0 s h0 fun t t0 t1 => ⟨A.dW1 t t0 (by grind), HA t (ga t t0 (by grind))⟩
      rw [A.crit] at this; exact this
    · exact H1 s (gb s (by grind) (by grind))
  have DL : ∀ b, 0 < b → b ≤ 98/100 → W b < W 0 := fun b h0 h1 =>
    dec_left mvt h0 (fun s s0 s1 => A.dW s s0 (by grind)) (fun s s0 s1 => M s s0 (by grind))
  refine ⟨imm, M, fun a b a0 ab b1 => ?_, fun s h0 h1 => HC s (gc s (by grind) h1)⟩
  by_cases ha : a = 0
  · rw [ha] at ab ⊢; exact DL b ab b1
  · exact mvt W W1 a b ab fun s s0 s1 => ⟨A.dW s (by grind) (by grind), M s (by grind) (by grind)⟩
end Cert
end
