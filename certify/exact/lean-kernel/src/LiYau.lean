/- Li and Yau 1982: a surface that passes n times through one point costs at least 4πn. -/
import Turn
import Local
open Lean Lean.Grind Std Spec Energy
open Cert hiding dot
universe w
namespace Plane
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- a/b is a point of the sphere: a and b are not both 0 -/
def IsPoint (z : Co α × Co α) : Prop := (z.1.re ≠ 0 ∨ z.1.im ≠ 0) ∨ z.2.re ≠ 0 ∨ z.2.im ≠ 0
/-- a list of numbers is bounded -/
theorem list_bdd (l : List (α × α)) : ∃ r, 1 ≤ r ∧ ∀ p ∈ l, Bd p.1 r ∧ Bd p.2 r := by
  induction l with
  | nil => exact ⟨1, Std.le_refl _, by simp⟩
  | cons p l ih =>
    obtain ⟨r, r1, h⟩ := ih; obtain ⟨a, ha, _⟩ := abs_ex p.1; obtain ⟨b, hb, _⟩ := abs_ex p.2; have := ha.nonneg; have := hb.nonneg
    refine ⟨r + a + b, by grind, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨ha.mono (by grind), hb.mono (by grind)⟩
    · exact ⟨(h q hq).1.mono (by grind), (h q hq).2.mono (by grind)⟩
/-- the points of a list with the same image c, in the coordinate z, and at most one more, ∞, in the coordinate 1/z -/
theorem collect {f : Surf α} (hf : OnSphere f) {c : Vec α} (L : List (Co α × Co α)) (d : L.Pairwise fun z w => z.1 * w.2 ≠ w.1 * z.2) (h : ∀ z ∈ L, IsPoint z ∧
    f z.1 z.2 = c) :
    ∃ l0 l1 : List (α × α), l0.Nodup ∧ l1.Nodup ∧ l0.length + l1.length = L.length ∧ (∀ p ∈ l0, ch0 f p.1 p.2 = c ∧ ∃ z ∈ L, z.1 = ⟨p.1, p.2⟩ * z.2) ∧
      ∀ p ∈ l1, p = (0, 0) ∧ ch1 f p.1 p.2 = c ∧ ∃ z ∈ L, z.2 = ⟨0, 0⟩ := by
  have o : (1 : α) ≠ 0 := by have := OrderedRing.zero_lt_one (R := α); grind
  induction L with
  | nil => exact ⟨[], [], by simp⟩
  | cons z L ih =>
    obtain ⟨d0, d⟩ := List.pairwise_cons.1 d; obtain ⟨hz, hc⟩ := h z List.mem_cons_self
    obtain ⟨l0, l1, n0, n1, e, h0, h1⟩ := ih d fun w hw => h w (List.mem_cons_of_mem _ hw)
    have m0 : ∀ p ∈ l0, ch0 f p.1 p.2 = c ∧ ∃ w ∈ z :: L, w.1 = ⟨p.1, p.2⟩ * w.2 := fun p hp => by
      obtain ⟨a, w, hw, b⟩ := h0 p hp; exact ⟨a, w, List.mem_cons_of_mem _ hw, b⟩
    have m1 : ∀ p ∈ l1, p = (0, 0) ∧ ch1 f p.1 p.2 = c ∧ ∃ w ∈ z :: L, w.2 = ⟨0, 0⟩ := fun p hp => by
      obtain ⟨a, b, w, hw, k⟩ := h1 p hp; exact ⟨a, b, w, List.mem_cons_of_mem _ hw, k⟩
    by_cases b : z.2.re ≠ 0 ∨ z.2.im ≠ 0
    · obtain ⟨⟨x, y⟩, hw⟩ := Geo.div_ex z.1 z.2 b
      replace hw : z.1 = ⟨x, y⟩ * z.2 := hw
      refine ⟨(x, y) :: l0, l1, List.nodup_cons.2 ⟨fun k => ?_, n0⟩, n1, by simp only [List.length_cons]; omega, fun p hp => ?_, m1⟩
      · obtain ⟨_, w, hw', k⟩ := h0 _ k
        exact d0 w hw' (by rw [hw, k]; apply ce <;> simp only [mre, mim] <;> grind)
      · rcases List.mem_cons.1 hp with rfl | hp
        · refine ⟨?_, z, List.mem_cons_self, hw⟩
          rw [← hc, hw]; exact (hf.point z.2 _ _ b).symm.trans (congr (congrArg f (by apply ce <;> simp only [mre, mim] <;> grind)) (by apply ce <;> simp only [mre,
              mim] <;> grind))
        · exact m0 p hp
    · have b' : z.2 = ⟨0, 0⟩ := ce (by grind) (by grind)
      have a : z.1.re ≠ 0 ∨ z.1.im ≠ 0 := hz.resolve_right b
      refine ⟨l0, (0, 0) :: l1, n0, List.nodup_cons.2 ⟨fun k => ?_, n1⟩, by simp only [List.length_cons]; omega, m0, fun p hp => ?_⟩
      · obtain ⟨_, _, w, hw, k⟩ := h1 _ k
        exact d0 w hw (by rw [b', k]; apply ce <;> simp only [mre, mim] <;> grind)
      · rcases List.mem_cons.1 hp with rfl | hp
        · refine ⟨rfl, ?_, z, List.mem_cons_self, b'⟩
          rw [← hc, b']; exact (hf.point z.1 _ _ a).symm.trans (congr (congrArg f (by apply ce <;> simp only [mre, mim] <;> grind)) (by apply ce <;> simp only [mre,
              mim] <;> grind))
        · exact m1 p hp
variable (H : Complete α)
include H
/-- the square |x|, |y| ≤ r in one of the two coordinates -/
theorem piece {P : α → α → Vec α} (hP : Sm P) (p : Imm P) {r : α} (r0 : 0 < r) : Local.Piece (fun u v => P (r * u) (r * v)) (fun u v i => r * du P (r * u) (r * v) i)
    (fun u v i => r * dv P (r * u) (r * v) i) fun u v => r ^ 2 * sqrt (gg (du P (r * u) (r * v)) (dv P (r * u) (r * v))) := by
  have x := (Smooth.cst H r).mul H (.u H); have y := (Smooth.cst H r).mul H (.v H)
  have X : ∀ (r x : α), HasD (fun t => r * t) r x := fun r x => ((HasD.id x).smul r).congr (fun _ => rfl) (by grind)
  refine ⟨fun i => ((hP i).comp H x y).sq H, fun i => ((Smooth.cst H r).mul H ((hP.d.1 i).comp H x y)).sq H, fun i => ((Smooth.cst H r).mul H ((hP.d.2 i).comp H x y)).sq H,
    ((Smooth.cst H (r ^ 2)).mul H ((area_sm H hP p).comp H x y)).sq H, fun i u v _ _ => ((hP i).chain H (X r u) (.cst (r * v) u)).congr (fun _ =>
        rfl) (by unfold du; grind),
    fun i u v _ _ => ((hP i).chain H (.cst (r * u) v) (X r v)).congr (fun _ => rfl) (by unfold dv; grind), fun u v _ _ => ?_⟩
  obtain ⟨a, b⟩ := sqrt_ok H (p (r * u) (r * v))
  refine ⟨OrderedRing.mul_pos (pow_ps r0 2) a, ?_⟩
  have s : ∀ a b : Vec α, dot (fun i => r * a i) (fun i => r * b i) = r ^ 2 * dot a b := fun a b => by simp only [Spec.dot]; grind
  rw [s, s, s, show ∀ q : α, (r ^ 2 * q) ^ 2 = r ^ 4 * q ^ 2 by intros; grind, b]; unfold gg; grind
/-- different points with |x|, |y| < r and the same image c, in one of the two coordinates -/
theorem box_low {P : α → α → Vec α} (hP : Sm P) (p : Imm P) {c : Vec α} {r : α} (r0 : 0 < r) (l : List (α × α)) (nd : l.Nodup)
    (hl : ∀ q ∈ l, (-r < q.1 ∧ q.1 < r ∧ -r < q.2 ∧ q.2 < r) ∧ P q.1 q.2 = c) {η : α} (hη : 0 < η) :
    ∃ ε0, 0 < ε0 ∧ ∀ ε, 0 < ε → ε ≤ ε0 → (l.length : α) * pi - η ≤ box (dens P c ε) r := by
  have i := inv1 r0; have ip := inv_pos r0
  obtain ⟨ε0, e0, h⟩ := (piece H hP p r0).sheets H (c := c) (l.map fun q => (r⁻¹ * q.1, r⁻¹ * q.2)) (List.pairwise_map.2 (nd.imp fun {a b} n e => n (by
      have := congrArg Prod.fst e; have := congrArg Prod.snd e; dsimp only at *; exact Prod.ext (by grind) (by grind)))) (fun q hq => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq; obtain ⟨⟨h1, h2, h3, h4⟩, h⟩ := hl a ha
      have m := fun {x : α} (h : 0 < x) => OrderedRing.mul_pos ip h
      have := m (show 0 < r - a.1 by grind); have := m (show 0 < r + a.1 by grind); have := m (show 0 < r - a.2 by grind); have := m (show 0 < r + a.2 by grind)
      refine ⟨by clear m; and_intros <;> dsimp only <;> grind, ?_⟩
      dsimp only; rw [show r * (r⁻¹ * a.1) = a.1 by grind, show r * (r⁻¹ * a.2) = a.2 by grind]; exact h) hη
  refine ⟨ε0, e0, fun ε he hl => ?_⟩
  have := (h ε he hl).2; rw [List.length_map] at this
  refine Std.le_trans this (Std.le_of_eq (congrArg integral2 (funext fun u => funext fun v => ?_)))
  unfold Local.conc dens ker; show ε * (Local.dist2 _ c u v + ε)⁻¹ ^ 2 * _ = r ^ 2 * (ε * (Local.dist2 (fun u v => P (r * u) (r * v)) c u v + ε)⁻¹ ^ 2 * _); grind
/-- LI AND YAU: if a smooth immersed surface sends n different points a/b of the sphere to one point c, then ∫ H² dA ≥ 4πn. -/
theorem li_yau {f : Surf α} (hf : OnSphere f) (im : Immersed f) (c : Vec α) (L : List (Co α × Co α)) (d : L.Pairwise fun z w => z.1 * w.2 ≠ w.1 * z.2)
    (h : ∀ z ∈ L, IsPoint z ∧ f z.1 z.2 = c) : 4 * pi * (L.length : α) ≤ energy f := by
  obtain ⟨l0, l1, n0, n1, e, h0, h1⟩ := collect hf L d h
  obtain ⟨p0, p1⟩ := ch_imm H hf im; obtain ⟨s0, s1⟩ := hf.ch H
  have o := OrderedRing.zero_lt_one (R := α)
  obtain ⟨r, r1, hr⟩ := list_bdd l0
  have rp : 0 < 1 / (2 * (4 * r)) := by rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_pos o (inv_pos (by grind))
  refine Classical.byContradiction fun n => ?_
  have hη : 0 < (4 * pi * (L.length : α) - energy f) / 16 := by grind
  obtain ⟨a, a0, A⟩ := box_low H s0 p0 (c := c) (show 0 < 1/2 * (4 * r) by grind) l0 n0 (fun q hq => ⟨by have := hr q hq; grind [Bd], (h0 q hq).1⟩) hη
  obtain ⟨b, b0, B⟩ := box_low H s1 p1 (c := c) rp l1 n1 (fun q hq => ⟨by rw [(h1 q hq).1]; dsimp only; grind, (h1 q hq).2.1⟩) hη
  obtain ⟨ε, ε0, l, l'⟩ := min2 a0 b0
  have A := A ε ε0 l; have B := B ε ε0 l'; have S := simon_turn H hf im c ε0 (show 1 ≤ 4 * r by grind)
  rw [← e, Semiring.natCast_add] at *; grind
/-- four sheets that meet cost at least 16π -/
theorem four_sheets (p : α → Surf α) (s : α) (rp : Regular p) (a : -1 ≤ s) (b : s ≤ 1) (h : FourSheets (p s)) : 16 * pi ≤ energy (p s) := by
  obtain ⟨hf, im⟩ := of_regular rp a b
  obtain ⟨z1, z2, z3, z4, n12, n13, n14, n23, n24, n34, e2, e3, e4⟩ := h
  unfold Differ at *
  -- 0/0 is not different from any point
  have k : ∀ {z w : Co α × Co α}, z.1 * w.2 ≠ w.1 * z.2 → IsPoint z ∧ IsPoint w := fun {z w} n => by
    constructor <;> refine Classical.byContradiction fun q => n ?_ <;> unfold IsPoint at q <;> apply ce <;> simp only [mre, mim] <;> grind
  have := li_yau H hf im (p s z1.1 z1.2) [z1, z2, z3, z4] (by simp [*]) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro z (rfl | rfl | rfl | rfl)
    · exact ⟨(k n12).1, rfl⟩
    · exact ⟨(k n12).2, e2.symm⟩
    · exact ⟨(k n13).2, e3.symm⟩
    · exact ⟨(k n14).2, e4.symm⟩)
  rw [show (([z1, z2, z3, z4].length : Nat) : α) = 4 by simp only [List.length]; grind] at this; grind
end Plane
