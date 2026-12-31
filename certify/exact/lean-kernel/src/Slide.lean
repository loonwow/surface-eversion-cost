import Counts
/- T3 ≡ MM mod 2 (5.4-5.6 of FOUR-SHEETS.md), given the facts 5.7 and 5.8. (AI-written, not read by a person.)
   push_small, two_unit, near_1, far_1   Lemma 5.5 at one point;  supp, supp_cs   in a cube
   T3_eq     5.4: the parameter b' = 10 is added
   hom       5.5: the homotopy, l = 11;  hl_m: the functions at its end
   perm_m, to_DR, elim, final   5.6: the new order, the mask at the far corners, three eliminations
   t3_mm     the result -/
open Lean Lean.Grind Std Spec Energy
open Cert hiding dot lin
open Plane
universe w
namespace Sheets
open Coch hiding d
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-! ## Lemma 5.5 at one point -/
/-- steps (2), (3): the pushes b, b' and ζ are small. ζ' is the ζ of (z, w), c the tent. -/
theorem push_small {ε θ l b b' ζ ζ' c : α} (e0 : 0 < ε) (e1 : ε ≤ 1) (h0 : 0 ≤ θ) (h1 : 4 * θ ≤ ε) (l0 : 0 ≤ l) (l1 : l ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 1)
    (hc : ∀ r, Bd b r → ε * (1 - c) ≤ r) (p : Bd (2 * b + (1 - l) * c * (ζ' + ζ)) θ) (q : Bd (2 * ((1 - l) * b + l * b') - (1 - l) * c * (ζ' + ζ)) θ)
    (hz : Bd (ζ' - ζ) θ) (z4 : Bd ζ (ε / 4)) (hd : Bd ((1 - l) * (b' - b) + l * ζ) θ) :
    Bd (b + (1 - l) * c * ζ) θ ∧ Bd ((1 - l) * b + l * b' - (1 - l) * c * ζ) θ ∧ Bd ζ (4 * θ) ∧ Bd b (5 * θ) ∧ Bd b' (9 * θ) := by
  have k0 : 0 ≤ 1 - l := by grind
  have s0 := mul_nn k0 c0
  have s1 : (1 - l) * c ≤ 1 := by have := mul_nn k0 (show 0 ≤ 1 - c by grind); grind
  have sb : ∀ {x r : α}, Bd x r → Bd ((1 - l) * c * x) r := fun {x r} h => by
    have := h.nonneg; have := (Bd.self s0).mul h; have := mul_nn (show 0 ≤ 1 - (1 - l) * c by grind) (show 0 ≤ r by assumption); exact bdt (by assumption) rfl (by grind)
  have a1 : Bd (b + (1 - l) * c * ζ) θ := by have := sb hz; constructor <;> grind [Bd]
  have a2 : Bd ((1 - l) * b + l * b' - (1 - l) * c * ζ) θ := by have := sb hz; constructor <;> grind [Bd]
  have c2 : 1 / 2 ≤ c := by
    have r := hc (θ + ε / 4) (by have := sb z4; constructor <;> grind [Bd])
    refine Classical.byContradiction fun n => ?_
    have := OrderedRing.mul_pos e0 (show 0 < 1 / 2 - c by grind); grind
  -- Δ = l² + 2 c (1-l)² ≥ 1/2
  have D : 1 / 2 ≤ l * l + 2 * c * ((1 - l) * (1 - l)) := by
    have := mul_nn (show 0 ≤ c - 1 / 2 by grind) (mul_nn k0 k0); have := OrderedRing.sq_nonneg (a := l - 1 / 2); grind
  have a3 : Bd (l * (b' - b) - 2 * ((1 - l) * c) * ζ) (2 * θ) := bdt (a2.add a1.neg) (by grind) (by grind)
  have div : ∀ {x : α}, Bd ((l * l + 2 * c * ((1 - l) * (1 - l))) * x) (2 * θ) → Bd x (4 * θ) := fun {x} h => by
    generalize l * l + 2 * c * ((1 - l) * (1 - l)) = Δ at *
    constructor <;> refine Classical.byContradiction fun n => ?_
    · have := mul_nn (show 0 ≤ Δ - 1 / 2 by grind) (show 0 ≤ -x by grind); grind [Bd]
    · have := mul_nn (show 0 ≤ Δ - 1 / 2 by grind) (show 0 ≤ x by grind); grind [Bd]
  have z : Bd ζ (4 * θ) := div (bdt (((Bd.self l0).mul hd).add ((Bd.self k0).mul a3).neg) (by grind) (by have := mul_nn l0 h0; grind))
  have d : Bd (b' - b) (4 * θ) := div (bdt (((Bd.self l0).mul a3).add (((Bd.self k0).mul (Bd.self c0)).mul hd |>.scale (c := 2) (by grind))) (by grind)
    (by have := mul_nn (show 0 ≤ 1 - (1 - l) * c by grind) h0; have := mul_nn (mul_nn k0 (show 0 ≤ 1 - c by grind)) h0; grind))
  have b5 : Bd b (5 * θ) := by have := sb z; constructor <;> grind [Bd]
  exact ⟨a1, a2, z, b5, by constructor <;> grind [Bd]⟩
/-- step (4): two unit vectors with nearly the same first two coordinates are near, or the one is near the reflection of the other -/
theorem two_unit {x y : Vec α} {ρ κ κ' : α} (r0 : 0 < ρ) (hx : dot x x = 1) (hy : dot y y = 1) (h0 : Bd (x 0 - y 0) κ) (h1 : Bd (x 1 - y 1) κ) (hk : 16 * κ ≤ ρ * κ') :
    Bd (x 2 - y 2) (ρ / 4) ∨ Bd (y 2 + x 2) κ' := by
  have k0 := h0.nonneg
  have e : (x 2 - y 2) * (y 2 + x 2) = -((x 0 - y 0) * (x 0 + y 0)) - (x 1 - y 1) * (x 1 + y 1) := by unfold dot at hx hy; grind
  have b : ∀ i, Bd (x i + y i) 2 := fun i => bdt ((unit_bd hx i).add (unit_bd hy i)) rfl (by grind)
  have E : Bd ((x 2 - y 2) * (y 2 + x 2)) (4 * κ) := bdt ((h0.mul (b 0)).neg.add (h1.mul (b 1)).neg) (by rw [e]; grind) (by grind)
  generalize x 2 - y 2 = p at *; generalize y 2 + x 2 = q at *
  have key : ∀ p q : α, Bd (p * q) (4 * κ) → ρ / 4 < p → κ' < q → False := fun p q h a b => by
    have := OrderedRing.mul_pos (show 0 < p - ρ / 4 by grind) (show 0 < q by have := Classical.byContradiction fun n : ¬ 0 ≤ κ' => (by have := OrderedRing.mul_pos r0 (show 0 < -κ' by grind); grind : False); grind)
    have := OrderedRing.mul_pos r0 (show 0 < q - κ' by grind); grind [Bd]
  have m : ∀ a b : α, a * b = p * q → Bd (a * b) (4 * κ) := fun a b h => h ▸ E
  by_cases h : Bd p (ρ / 4)
  · exact .inl h
  refine .inr (Classical.byContradiction fun n => ?_)
  rcases (show ρ / 4 < p ∨ ρ / 4 < -p by grind [Bd]) with a | a <;> rcases (show κ' < q ∨ κ' < -q by grind [Bd]) with b | b
  · exact key _ _ (m p q rfl) a b
  · exact key _ _ (bdt E.neg (by grind) (Std.le_refl _)) a b
  · exact key _ _ (bdt E.neg (by grind) (Std.le_refl _)) a b
  · exact key _ _ (m (-p) (-q) (by grind)) a b
namespace Grid
variable (G : Grid α)
/-- the constants of step (4), (5): κ = 192 C a / ε, κ' = 16 κ / ρ -/
theorem kap : ∃ κ κ' : α, G.ε * κ = 192 * (G.C * G.a) ∧ G.ρ * κ' = 16 * κ ∧ 2 * G.a ≤ κ ∧ κ ≤ κ' ∧ 200 * (G.C * (G.C * κ')) ≤ G.ρ ∧ 200 * κ' ≤ G.ρ ∧ 200000 * (G.C * (G.C * (G.C * G.a))) ≤ G.ρ := by
  have c1 := G.C1; have r0 := G.ρ0; have r1 := G.ρ1; have e0 := G.ε0; have e1 := G.ε1; have a0 := G.a0; have t := G.tiny
  have ie := Cert.inv1 e0; have ir := Cert.inv1 r0; have pe := inv_pos e0; have pr := inv_pos r0
  have cc : ∀ {x : α}, 0 ≤ x → x ≤ G.C * x := fun h => by have := mul_nn (show 0 ≤ G.C - 1 by grind) h; grind
  have ca := cc (lle a0)
  let κ := 192 * (G.C * G.a) * G.ε⁻¹; let κ' := 16 * κ * G.ρ⁻¹
  have E : G.ε * κ = 192 * (G.C * G.a) := by dsimp only [κ]; grind
  have R : G.ρ * κ' = 16 * κ := by dsimp only [κ']; grind
  have k0 : 0 ≤ κ := mul_nn (by grind) (lle pe)
  have k0' : 0 ≤ κ' := mul_nn (by grind) (lle pr)
  have c0 : 0 ≤ G.C := by grind
  have t2 : 200 * (G.C * (G.C * κ')) ≤ G.ρ := by
    refine Classical.byContradiction fun n => ?_
    have h := OrderedRing.mul_pos (OrderedRing.mul_pos e0 r0) (show 0 < 200 * (G.C * (G.C * κ')) - G.ρ by grind)
    have f : G.ε * G.ρ * (G.C * (G.C * κ')) = 3072 * (G.C ^ 3 * G.a) := by
      rw [show G.ε * G.ρ * (G.C * (G.C * κ')) = G.C * G.C * (G.ε * (G.ρ * κ')) by grind, R, show G.C * G.C * (G.ε * (16 * κ)) = 16 * (G.C * G.C * (G.ε * κ)) by grind, E]; grind
    have := mul_nn (show 0 ≤ G.C ^ 3 by have := pow_ps (show 0 < G.C by grind) 3; grind) (lle a0); grind
  have k1 := cc k0'; have k2 := cc (mul_nn c0 k0')
  refine ⟨κ, κ', E, R, ?_, ?_, t2, by grind, ?_⟩
  · refine Classical.byContradiction fun n => ?_
    have := OrderedRing.mul_pos e0 (show 0 < 2 * G.a - κ by grind); have := mul_nn (show 0 ≤ 1 - G.ε by grind) (lle a0); grind
  · refine Classical.byContradiction fun n => ?_
    have := OrderedRing.mul_pos r0 (show 0 < κ - κ' by grind); have := mul_nn (show 0 ≤ 1 - G.ρ by grind) k0; grind
  · have r2 := mul_nn (lle r0) (show 0 ≤ 1/10 - G.ρ by grind)
    have := mul_nn (show 0 ≤ 1/100 - G.ε by grind) (lle (pow_ps r0 2)); grind
/-- d(z, x) and d(w, y) are very small or > ρ, where u, v of 5.5 are small -/
structure Near (u : V) : Prop where
  zx : (G.d (Z u) (X u) ≤ 6 * (G.C * G.a) ∧ Bd (2 * G.bt (u 9) + G.ts u * (G.ze (Z u) (W u) + G.ze (X u) (Y u))) (6 * (G.C * G.a))) ∨ G.ρ < G.d (Z u) (X u)
  wy : (G.d (W u) (Y u) ≤ 6 * (G.C * G.a) ∧ Bd (2 * G.tE u - G.ts u * (G.ze (Z u) (W u) + G.ze (X u) (Y u))) (6 * (G.C * G.a))) ∨ G.ρ < G.d (W u) (Y u)
/-- step (1) -/
theorem near_1 {u : V} (hA : ∀ c, Bd (G.hal c u) (2 * G.a)) (hB : ∀ c, Bd (G.hbe c u) (2 * G.a)) (hK : ∀ c, Bd (G.hka c u) (2 * G.a)) : G.Near u := by
  have a0 := G.a0; have e0 := G.ε0; have l := G.ll_01 u; have s := G.sm
  have k0 : 0 ≤ 1 - G.ll u := by grind
  have k1 : Bd (1 - G.ll u) 1 := (G.ll_bd u).2
  have uv : ∀ c, Bd (G.Hz u c - G.Hx u c) (6 * G.a) ∧ Bd (G.Hw u c - G.Hy u c) (6 * G.a) := fun c => by
    have A := hA c; have B := hB c; have K := hK c
    unfold hbe at B; unfold hka at K
    generalize G.hal c u = al at *; generalize G.Hz u c - G.Hx u c = p at *; generalize G.Hw u c - G.Hy u c = q at *; generalize 1 - G.ll u = k at *
    have A' : Bd (p - k * q) (4 * G.a) := bdt (B.add (k1.mul A).neg) (by grind) (by grind)
    have div : ∀ {x : α}, Bd ((1 + k * k) * x) (6 * G.a) → Bd x (6 * G.a) := fun {x} h => by
      have kk := mul_nn k0 k0
      constructor <;> refine Classical.byContradiction fun n => ?_
      · have := mul_nn kk (show 0 ≤ -x by grind); grind [Bd]
      · have := mul_nn kk (show 0 ≤ x by grind); grind [Bd]
    exact ⟨div (bdt (A'.add (k1.mul K).neg) (by grind) (by grind)), div (bdt (K.neg.add (k1.mul A').neg) (by grind) (by grind))⟩
  have z := (G.Fp_bd (G.bt_bd (u 9)) (G.ts_bd u).neg (Z u) (W u)).mono (show 2 * G.ε ≤ 4 * G.ε by grind)
  have x := (G.Fp_bd (G.bt_bd (u 9)).neg (G.ts_bd u) (X u) (Y u)).mono (show 2 * G.ε ≤ 4 * G.ε by grind)
  have w := (G.Fp_bd (G.tE_bd u) (G.ts_bd u).neg (W u) (Z u)).mono (show 2 * G.ε ≤ 4 * G.ε by grind)
  have y := (G.Fp_bd (G.tE_bd u).neg (G.ts_bd u) (Y u) (X u)).mono (show 2 * G.ε ≤ 4 * G.ε by grind)
  exact ⟨(G.nf z x fun c => (uv c).1).imp (fun h => ⟨by grind, bdt h.2 (by grind) (by grind)⟩) id,
    (G.nf w y fun c => (uv c).2).imp (fun h => ⟨by grind, bdt h.2 (by rw [G.ze_neg (Z u) (W u), G.ze_neg (X u) (Y u)]; grind) (by grind)⟩) id⟩
/-- the second case of Lemma 5.5: x and y are far, and the point is on no face of t, b, b' -/
structure Far (u : V) : Prop where
  d : 3 / 4 * G.ρ ≤ G.d (X u) (Y u)
  three : ¬Bd (G.gf 10 u) (G.ρ / 2)
  t : u 8 ≠ 0 ∧ u 8 ≠ G.T
  b : u 9 ≠ 0 ∧ u 9 ≠ G.B
  b' : u 10 ≠ 0 ∧ u 10 ≠ G.B
/-- Lemma 5.5 at one point -/
theorem far_1 {u : V} (hA : ∀ c, Bd (G.hal c u) (2 * G.a)) (hN : G.Near u) (h9 : Bd (G.gf 9 u) (2 * G.a)) (hD : Bd (G.hde u) (2 * G.a))
    (nz : G.d (Z u) (X u) ≤ G.ρ) (nw : G.d (W u) (Y u) ≤ G.ρ) : G.d (X u) (Y u) ≤ G.ρ / 4 ∨ G.Far u := by
  have a0 := G.a0; have e0 := G.ε0; have e1 := G.ε1; have r0 := G.ρ0; have r1 := G.ρ1; have l := G.ll_01 u; have s := G.sm; have c1 := G.C1
  obtain ⟨κ, κ', E, R, k2, kk, t2, t1, t3⟩ := G.kap
  obtain ⟨zx, p⟩ := hN.zx.resolve_right (by grind); obtain ⟨wy, q⟩ := hN.wy.resolve_right (by grind)
  have dz := ds_le.1 zx 1; have dw := ds_le.1 wy 1
  have hz : Bd (G.ze (Z u) (W u) - G.ze (X u) (Y u)) (6 * (G.C * G.a)) := bdt ((dz.add dw.neg).scale (c := G.ε / 8) (by grind)) (by unfold ze; grind)
    (by have := mul_nn (show 0 ≤ 1 - G.ε by grind) (show 0 ≤ G.C * G.a by grind); grind)
  obtain ⟨p1, p2, z, b5, b9⟩ := push_small (ε := G.ε) (θ := 6 * (G.C * G.a)) e0 (by grind) (by grind) (by grind) l.1 l.2 (G.cc_01 (u 9)).1 (G.cc_01 (u 9)).2 (fun r => G.cc_eq (u 9)) p q hz
    (G.ze_bd _ _) (hD.mono (by grind))
  have h1 : Bd (G.U (X u) 1 - G.U (Y u) 1) κ := by
    have z' : Bd (G.ε / 8 * (G.U (X u) 1 - G.U (Y u) 1)) _ := z
    exact z'.div (c := G.ε / 8) rfl (by grind) (by grind)
  have h0 : Bd (G.U (X u) 0 - G.U (Y u) 0) κ := h9.mono k2
  have c0 : 0 ≤ G.C := by grind
  have k0 : 0 ≤ κ' := by grind
  have up : ∀ {x y : α}, x ≤ y → G.C * x ≤ G.C * y := fun h => OrderedRing.mul_le_mul_of_nonneg_left h c0
  have ge : ∀ {x : α}, 0 ≤ x → x ≤ G.C * x := fun h => by have := mul_nn (show 0 ≤ G.C - 1 by grind) h; grind
  have g1 := ge k0; have g2 := ge (mul_nn c0 k0)
  rcases two_unit (κ' := κ') r0 (G.unit (X u)) (G.unit (Y u)) h0 h1 (by grind) with h | h
  · exact .inl (ds_le.2 fun c => match c with | 0 => h0.mono (by grind) | 1 => h1.mono (by grind) | 2 => h)
  by_cases far : G.d (X u) (Y u) ≤ G.ρ / 4
  · exact .inl far
  -- y is near the reflection of x
  have yr : G.d (Y u) (G.rf (X u)) ≤ κ' := ds_le.2 fun c => by
    unfold rf; rw [G.ref]
    exact match c with | 0 => bdt h0.neg (by dsimp only [X]; grind) kk | 1 => bdt h1.neg (by dsimp only [X]; grind) kk | 2 => bdt h (by dsimp only [X]; grind) (Std.le_refl _)
  -- step (5)
  have bx : Bd (-G.bt (u 9) - G.ts u * G.ze (X u) (Y u)) (6 * (G.C * G.a)) := bdt p1.neg (by unfold ts; grind) (Std.le_refl _)
  have by' : Bd (-G.tE u - G.ts u * G.ze (Y u) (X u)) (6 * (G.C * G.a)) := bdt p2.neg (by rw [G.ze_neg (X u) (Y u)]; unfold ts tE; grind) (Std.le_refl _)
  have key : ∀ c, Bd (G.F (u 8) 0 (X u) c - G.F (u 8) 0 (G.rf (X u)) c) (2 * G.a + (G.C * (6 * (G.C * G.a)) + G.C * (κ' + 6 * (G.C * G.a)))) := fun c => by
    have o1 := ds_le.1 (G.up (u 8) _ 0 (X u) (X u) _ (bx.mono (by grind)) z01 (bdt bx (by grind) (Std.le_refl _))) c
    have o2 := ds_le.1 (G.up (u 8) _ 0 (Y u) (G.rf (X u)) _ (by'.mono (by grind)) z01 (bdt by' (by grind) (Std.le_refl _))) c
    rw [ds_self] at o1
    have o2 := o2.mono (up (show _ ≤ κ' + 6 * (G.C * G.a) from by unfold d at yr; grind))
    have H := hA c; unfold hal at H
    have D := (Bd.self (show 0 ≤ 1 - G.ll u by grind)).mul (o1.add o2.neg)
    have m := mul_nn l.1 D.nonneg; have := o1.nonneg; have := o2.nonneg
    have m := mul_nn l.1 (show 0 ≤ G.C * (0 + 6 * (G.C * G.a)) + G.C * (κ' + 6 * (G.C * G.a)) by grind)
    unfold Hx Hy Fp at H
    refine bdt (H.add D.neg) ?_ (by grind)
    clear H D m o1 o2 hA hN h9 hD p q p1 p2 z hz b5 b9 bx by' t1 t2 t3 E R s; generalize G.F (u 8) _ (X u) c = A1; generalize G.F (u 8) _ (Y u) c = A2; generalize G.F (u 8) 0 (X u) c = A3; generalize G.F (u 8) 0 (G.rf (X u)) c = A4; grind
  have S0 : 0 ≤ G.C * G.a := by grind
  have z4 : Bd (0:α) (4 * G.ε) := Bd.zero.mono (by grind)
  have g3 := ge S0; have g4 := ge (mul_nn c0 S0)
  have dr : G.ρ < G.d (X u) (G.rf (X u)) := (G.nf z4 z4 key).resolve_left fun h => by
    have := G.d_tri (X u) (G.rf (X u)) (Y u); rw [G.d_comm (G.rf (X u))] at this; grind
  have dy : 3 / 4 * G.ρ ≤ G.d (X u) (Y u) := by have := G.d_tri (X u) (Y u) (G.rf (X u)); grind
  refine .inr ⟨dy, fun h => ?_, ?_, ?_, ?_⟩
  · have : G.d (X u) (Y u) ≤ G.ρ / 2 := ds_le.2 fun c => match c with | 0 => h0.mono (by grind) | 1 => h1.mono (by grind) | 2 => h
    grind
  · have : ¬(u 8 = 0 ∨ u 8 = G.T) := fun h => by
      have : G.d (X u) (G.rf (X u)) ≤ G.ρ := ds_le.2 fun c => by
        have k := key c
        rcases h with e | e <;> rw [e] at k
        · rw [G.F0, G.F0] at k; exact bdt k.neg (by grind) (by grind)
        · rw [G.F1, G.F1] at k; exact bdt k (by grind) (by grind)
      grind
    exact not_or.1 this
  · constructor <;> intro e <;> rw [e] at b5
    · rw [G.bt_0 (Int.le_refl _)] at b5; grind [Bd]
    · rw [G.bt_B (Int.le_refl _)] at b5; grind [Bd]
  · constructor <;> intro e <;> rw [e] at b9
    · rw [G.bt_0 (Int.le_refl _)] at b9; grind [Bd]
    · rw [G.bt_B (Int.le_refl _)] at b9; grind [Bd]
/-! ## The eleven sign functions of the homotopy, and Lemma 5.5 in a cube -/
/-- 0-2 al, 3-5 be, 6-8 ka, 9 φ1, 10 δ -/
noncomputable def hr : Nat → V → α
  | 0 => G.hal 0 | 1 => G.hal 1 | 2 => G.hal 2 | 3 => G.hbe 0 | 4 => G.hbe 1 | 5 => G.hbe 2 | 6 => G.hka 0 | 7 => G.hka 1 | 8 => G.hka 2 | 9 => G.gf 9 | _ => G.hde
/-- the ties at l = 0 are the old ones, at l > 0 those that are wanted at l = m -/
noncomputable def ht (i : Nat) (u : V) : Int := if u 11 ≤ 0 then (if i < 10 then G.tie i u else 1) else match i with
  | 0 | 1 | 2 => G.Ot (u 8) (X u) (G.rf (X u)) | 3 | 4 | 5 => 0 | 6 | 7 | 8 => 1 | _ => G.O (X u) (Y u)
noncomputable def h (i : Nat) : V → Int := sign (G.hr i) (G.ht i)
theorem hr_sl (i) : Sl G.a (G.hr i) := match i with
  | 0 => (G.hg_sl 0).1 | 1 => (G.hg_sl 1).1 | 2 => (G.hg_sl 2).1 | 3 => (G.hg_sl 0).2.1 | 4 => (G.hg_sl 1).2.1 | 5 => (G.hg_sl 2).2.1
  | 6 => (G.hg_sl 0).2.2.1 | 7 => (G.hg_sl 1).2.2.1 | 8 => (G.hg_sl 2).2.2.1 | 9 => G.gf_sl 9 | _ + 10 => (G.hg_sl 0).2.2.2
theorem fam_h (i) : G.Fam PS (G.h i) := by
  have k := G.hg_c
  refine .sign G (fun u z p q => ?_) fun u z p q => ?_
  · match i with
    | 0 => exact (k u z p q 0).1 | 1 => exact (k u z p q 1).1 | 2 => exact (k u z p q 2).1 | 3 => exact (k u z p q 0).2.1 | 4 => exact (k u z p q 1).2.1 | 5 => exact (k u z p q 2).2.1
    | 6 => exact (k u z p q 0).2.2.1 | 7 => exact (k u z p q 1).2.2.1 | 8 => exact (k u z p q 2).2.2.1 | _ + 10 => exact (k u z p q 0).2.2.2
    | 9 => simp only [hr, gf]; rw [G.Uc (p X (by simp)), G.Uc (p Y (by simp))]
  · have x := p X (by simp); have y := p Y (by simp); have z' := p Z (by simp); have w := p W (by simp)
    unfold ht; rw [q 11 (by omega), q 8 (by omega), G.Ot_c x (G.rf_c x), G.O_c x y]; congr 1
    split
    · match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => simp only [tie, G.Ot_c x y, G.Ot_c z' w, G.O_c x y, G.O_c z' w, q 8 (by omega), q 9 (by omega)]
      | _ + 10 => omega
    · rfl
/-- the mask μ(x,y) ψ(x,y) -/
noncomputable def mp (u : V) : Int := G.mu (X u) (Y u) * G.f 10 u
/-- the mask c* -/
noncomputable def cs (u : V) : Int := G.mp u * (G.nr (Z u) (X u) * G.nr (W u) (Y u))
theorem fam_cs : G.Fam PS G.cs := .mul G (.mul G (.mu G (by simp) (by simp)) (G.fam_f 10)) (.mul G (.nr G (by simp) (by simp)) (.nr G (by simp) (by simp)))
section
variable {D : List Nat} {u x : V}
theorem nr_jump {P Q : V → Gp} (hP : Pf P) (hQ : Pf Q) (hx : Cube D u x) {p q : Prop} (h : (G.d (P x) (Q x) ≤ 6 * (G.C * G.a) ∧ p) ∨ G.ρ < G.d (P x) (Q x))
    (k : (G.d (P u) (Q u) ≤ 6 * (G.C * G.a) ∧ q) ∨ G.ρ < G.d (P u) (Q u)) : G.nr (P x) (Q x) = G.nr (P u) (Q u) := by
  have a := G.d_a hP hQ hx (.refl D u); have s := G.sm; have a0 := G.a0; have r0 := G.ρ0
  unfold nr; rw [show (G.d (P x) (Q x) < G.ρ / 8) = (G.d (P u) (Q u) < G.ρ / 8) from propext (by constructor <;> intro <;> grind [Bd])]
/-- the faces that are excluded -/
def Off (x : V) : Prop := (x 8 ≠ 0 ∧ x 8 ≠ G.T) ∧ (x 9 ≠ 0 ∧ x 9 ≠ G.B) ∧ (x 10 ≠ 0 ∧ x 10 ≠ G.B)
/-- Lemma 5.5 -/
theorem supp (H : ∀ i, i < 11 → Hit D u (dif (G.h i))) (hx : Cube D u x) :
    G.nr (Z x) (X x) = G.nr (Z u) (X u) ∧ G.nr (W x) (Y x) = G.nr (W u) (Y u) ∧
      (G.nr (Z u) (X u) ≠ 0 → G.nr (W u) (Y u) ≠ 0 → G.mp x = G.mp u ∧ (G.mp u ≠ 0 → G.Off x)) := by
  have s : ∀ i, i < 11 → ∀ x, Cube D u x → Bd (G.hr i x) (2 * G.a) := fun i hi x hx => support (sign_ok (lle G.a0) _ _) (G.hr_sl i D u) (H i hi) x hx
  have A : ∀ x, Cube D u x → ∀ c, Bd (G.hal c x) (2 * G.a) := fun x hx c => match c with | 0 => s 0 (by omega) x hx | 1 => s 1 (by omega) x hx | 2 => s 2 (by omega) x hx
  have B : ∀ x, Cube D u x → ∀ c, Bd (G.hbe c x) (2 * G.a) := fun x hx c => match c with | 0 => s 3 (by omega) x hx | 1 => s 4 (by omega) x hx | 2 => s 5 (by omega) x hx
  have K : ∀ x, Cube D u x → ∀ c, Bd (G.hka c x) (2 * G.a) := fun x hx c => match c with | 0 => s 6 (by omega) x hx | 1 => s 7 (by omega) x hx | 2 => s 8 (by omega) x hx
  have N := fun x hx => G.near_1 (A x hx) (B x hx) (K x hx)
  have ru := Cube.refl D u
  have z := G.nr_jump Z_pf X_pf hx (N x hx).zx (N u ru).zx; have w := G.nr_jump W_pf Y_pf hx (N x hx).wy (N u ru).wy
  refine ⟨z, w, fun nz nw => ?_⟩
  have r0 := G.ρ0; have sm := G.sm; have a0 := G.a0
  have F : ∀ x, Cube D u x → G.nr (Z x) (X x) ≠ 0 → G.nr (W x) (Y x) ≠ 0 → G.d (X x) (Y x) ≤ G.ρ / 4 ∨ G.Far x := fun x hx p q => by
    have := G.nr_1 p; have := G.nr_1 q
    exact G.far_1 (A x hx) (N x hx) (s 9 (by omega) x hx) (s 10 (by omega) x hx) (by grind) (by grind)
  have d := G.d_a X_pf Y_pf hx ru
  have m0 : ∀ {x}, G.d (X x) (Y x) ≤ G.ρ / 4 → G.mp x = 0 := fun h => by unfold mp mu; rw [ite_eq_right (by grind), Int.zero_mul]
  rcases F u ru nz nw with f | f <;> rcases F x hx (z ▸ nz) (w ▸ nw) with f' | f'
  · rw [m0 f, m0 f']; exact ⟨rfl, fun h => absurd rfl h⟩
  · have := f'.d; grind [Bd]
  · have := f.d; grind [Bd]
  · refine ⟨?_, fun _ => ⟨f'.t, f'.b, f'.b'⟩⟩
    have a := f.three; have b := f'.three; have c := (G.gf_sl 10).bd hx ru; have := f.d; have := f'.d
    unfold mp mu; rw [ite_eq_left (by grind), ite_eq_left (by grind)]; congr 1
    unfold Grid.f Coch.sign; split <;> split <;> grind [Bd]
theorem supp_cs (H : ∀ i, i < 11 → Hit D u (dif (G.h i))) (hx : Cube D u x) : G.cs x = G.cs u ∧ (G.cs u ≠ 0 → G.Off x) := by
  have ⟨a, b, c⟩ := G.supp H hx
  unfold cs; rw [a, b]
  by_cases p : G.nr (Z u) (X u) = 0
  · rw [p]; simp
  by_cases q : G.nr (W u) (Y u) = 0
  · rw [q]; simp
  have := c p q; rw [this.1]; exact ⟨rfl, fun h => this.2 fun e => h (by rw [e, Int.zero_mul])⟩
end
/-! ## 5.4, 5.5: the integrals -/
abbrev DT : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
abbrev DE : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
/-- the order of the functions in T3 -/
abbrev IL : List Nat := [8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 10]
/-- the functions at a fixed l -/
noncomputable def hl (x : Int) (i : Nat) : V → Int := sl 11 x (G.h i)
theorem hit_sl {D : List Nat} {u l x a} (hl : l ∉ D) (h : Hit D u (dif (sl l x a))) : Hit D (Coch.set l x u) (dif a) := by
  obtain ⟨i, z, ⟨p, q, r⟩, ne⟩ := h
  have il : l ≠ i := by rintro rfl; exact hl p
  refine ⟨i, Coch.set l x z, ⟨p, by simp only [Coch.set]; rw [ite_eq_right il.symm, ite_eq_right il.symm, q], fun k => ?_⟩, fun e => ne ?_⟩
  · have := r k; simp only [Coch.set]; by_cases e : k = l
    · simp [e]
    · simpa [e] using this
  · unfold dif sl at *; rw [set_up il]; exact e
theorem hits {D : List Nat} {u} {g : Nat → V → Int} (H : ∀ a ∈ IL.map g, Hit D u (dif a)) : ∀ i, i < 11 → Hit D u (dif (g i)) :=
  fun i hi => H _ (List.mem_map_of_mem (by revert i; decide))
theorem len_l {l i} (h : i ≠ 11) : G.len l i = G.len 0 i := by unfold len; split <;> first | rfl | exact absurd rfl h
/-- the homotopy -/
theorem hom : 2 ∣ box (G.len G.m) DE (fun u => G.cs u * wd (IL.map (G.hl G.m)) DE u) (zb 0) - box (G.len G.m) DE (fun u => G.cs u * wd (IL.map (G.hl 0)) DE u) (zb 0) := by
  have H := homotopy_free (n := G.len G.m) (D := DE) (l := 11) (v := zb 0) (c := G.cs) (L := IL.map G.h) (by decide) (fun i hi => ?_)
    fun u _ H i hi => (G.supp_cs (hits H) (Edge.up ⟨hi, rfl, .refl _ u⟩)).1
  · rw [List.map_map, List.map_map] at H; exact H
  · by_cases h8 : i < 8
    · exact G.face07 h8 (G.len_l (by omega)) (by revert i; decide) G.fam_cs fun a ha => by obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha; exact G.fam_h j
    refine .inr (.inr fun E u _ _ e H => Classical.byContradiction fun n => ?_)
    have o := (G.supp_cs (hits H) (.refl E u)).2 n; unfold Off at o
    have : i = 8 ∨ i = 9 ∨ i = 10 := by simp at hi; omega
    rcases this with rfl | rfl | rfl
    · exact absurd e (by rw [show G.len G.m 8 = G.T from rfl]; omega)
    · exact absurd e (by rw [show G.len G.m 9 = G.B from rfl]; omega)
    · exact absurd e (by rw [show G.len G.m 10 = G.B from rfl]; omega)
theorem box_len {D : List Nat} (h : 11 ∉ D) (l f v) : box (G.len l) D f v = box (G.len 0) D f v := by
  induction D generalizing v with
  | nil => rfl
  | cons i D ih =>
    simp only [List.mem_cons, _root_.not_or] at h; simp only [Coch.box]; rw [G.len_l (Ne.symm h.1)]
    congr 1; funext x; exact ih h.2 _
theorem hl_0 {i} (hi : i < 10) : G.hl 0 i = G.f i := by
  have t : ∀ u, G.ht i (Coch.set 11 0 u) = G.tie i u := fun u => by
    unfold ht; rw [ite_eq_left (by simp [Coch.set]), ite_eq_left hi]
    match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  have g : ∀ u, G.hr i (Coch.set 11 0 u) = G.gf i u := fun u => by
    have k := G.hg_0 (u := Coch.set 11 0 u) (by simp [Coch.set])
    match i with
    | 0 => exact (k 0).1 | 1 => exact (k 1).1 | 2 => exact (k 2).1 | 3 => exact (k 0).2.1 | 4 => exact (k 1).2.1 | 5 => exact (k 2).2.1
    | 6 => exact (k 0).2.2.1 | 7 => exact (k 1).2.2.1 | 8 => exact (k 2).2.2.1 | 9 => rfl
  funext u; unfold hl sl h Grid.f Coch.sign; rw [t, g]
/-- a function that does not see the coordinates in F -/
theorem free_of {F : List Nat} {a : V → Int} (h : ∀ u, a (fun k => if k ∈ F then 0 else u k) = a u) : Free F a := fun u z e => by
  rw [← h u, ← h z]; congr 1; funext k; split <;> simp_all
theorem free_f {i} (hi : i < 10) : Free [10] (G.f i) := free_of fun u => by
  match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
theorem hl_10 (u : V) (h : 0 < u 9) (k : u 9 ≤ G.B) : G.hl 0 10 (Coch.set 10 G.B u) = 1 ∧ G.hl 0 10 (Coch.set 10 0 u) = 0 := by
  have g : ∀ u, G.hr 10 (Coch.set 11 0 u) = G.bt (u 10) - G.bt (u 9) := fun u => (G.hg_0 (u := Coch.set 11 0 u) (by simp [Coch.set]) 0).2.2.2
  have a := G.bt_bd (u 9)
  have b : -G.ε < G.bt (u 9) := by
    have := OrderedRing.mul_pos G.ε0 (show (0:α) < fr G.B (u 9) by
      rw [fr_in G.B1 (by omega) k]; exact OrderedRing.mul_pos (OrderedRing.pos_intCast_of_pos _ h) (Ninv G.B1))
    unfold bt; grind
  have t : ∀ u, G.ht 10 (Coch.set 11 0 u) = 1 := fun u => by unfold ht; rw [ite_eq_left (by simp [Coch.set])]; rfl
  unfold hl sl Grid.h Coch.sign; rw [g, g, t, t]
  rw [show Coch.set 10 (G.B : Int) u 10 = G.B from rfl, show Coch.set 10 (G.B : Int) u 9 = u 9 from rfl, show Coch.set 10 0 u 10 = 0 from rfl, show Coch.set 10 0 u 9 = u 9 from rfl,
    G.bt_B (Int.le_refl _), G.bt_0 (Int.le_refl _)]
  constructor
  · by_cases q : 0 < G.ε - G.bt (u 9)
    · rw [ite_eq_left q]
    · rw [ite_eq_right q, ite_eq_right (by grind [Bd])]
  · rw [ite_eq_right (by grind), ite_eq_left (by grind)]
theorem wd_1 (a : V → Int) (i v) : wd [a] [i] v = a (Coch.up i v) - a v := by simp [wd, cups, cup, alt, one, dif]
theorem lt10 : ∀ i ∈ [8, 9, 0, 1, 2, 3, 4, 5, 6, 7], i < 10 := by decide
/-- 5.4 -/
theorem T3_eq : G.T3 = box (G.len 0) DE (fun u => G.cs u * wd (IL.map (G.hl 0)) DE u) (zb 0) := by
  have e : IL.map (G.hl 0) = [8, 9, 0, 1, 2, 3, 4, 5, 6, 7].map G.f ++ [G.hl 0 10] := by
    rw [show IL = [8, 9, 0, 1, 2, 3, 4, 5, 6, 7] ++ [10] from rfl, List.map_append]; congr 1
    exact List.map_congr_left fun i hi => G.hl_0 (lt10 i hi)
  rw [e, show DE = DT ++ [10] from rfl, box_elim (fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha; exact G.free_f (lt10 i hi)) rfl (by decide)]
  refine box_congr (by decide) fun u hu => ?_
  have b := (hu 9).1 (by decide)
  have inner : box (G.len 0) [10] (fun z => G.cs z * wd [G.hl 0 10] [10] (ups DT z)) u = G.cs u := by
    have p : ∀ x : Int, G.cs (Coch.set 10 x u) * wd [G.hl 0 10] [10] (ups DT (Coch.set 10 x u)) = G.cs u * (G.hl 0 10 (Coch.set 10 (x + 1) (ups DT u)) - G.hl 0 10 (Coch.set 10 x (ups DT u))) := fun x => by
      have q : ups DT (Coch.set 10 x u) = Coch.set 10 x (ups DT u) := by simp only [ups, List.foldr_cons, List.foldr_nil]; repeat rw [set_up (by decide)]
      rw [wd_1, q, up_set]; rfl
    simp only [Coch.box, p]; rw [sm_mul, sm_tel _ fun x => G.hl 0 10 (Coch.set 10 x (ups DT u))]
    have s : ups DT u 9 = u 9 + 1 := by simp [ups, Coch.up]
    have k := G.hl_10 (ups DT u) (by omega) (by rw [s]; have := b.2; rw [show G.len 0 9 = G.B from rfl] at this; omega)
    rw [show G.len 0 10 = G.B from rfl, k.1, k.2]; omega
  rw [inner, Int.mul_comm]
  by_cases w : wd ([8, 9, 0, 1, 2, 3, 4, 5, 6, 7].map G.f) DT u = 0
  · rw [w]; simp
  congr 1
  have H : ∀ i, i < 9 → Hit DT u (dif (G.f i)) := fun i hi => wd_ne (.top (by decide) u) w _ (List.mem_map_of_mem (by revert i; decide))
  -- z and w are far, because x and y are, and z near x, w near y
  unfold cs mp mm
  by_cases p : G.nr (Z u) (X u) = 0
  · rw [p]; simp
  by_cases q : G.nr (W u) (Y u) = 0
  · rw [q]; simp
  by_cases m : G.mu (X u) (Y u) = 0
  · rw [m]; simp
  have m' := G.mu_1 m; have p' := G.nr_1 p; have q' := G.nr_1 q; have f := (G.be_far (fun i _ h => H i (by omega)) (.refl _ u)).1; have s := G.sm; have r0 := G.ρ0
  have t1 := G.d_tri (X u) (Z u) (Y u); have t2 := G.d_tri (Z u) (W u) (Y u); rw [G.d_comm (X u) (Z u)] at t1
  have : G.mu (Z u) (W u) = 1 := by unfold mu; exact ite_eq_left (by grind)
  rw [this]; simp
/-! ## 5.6: three eliminations -/
abbrev IR : List Nat := [0, 1, 2, 9, 10, 3, 4, 5, 6, 7, 8]
abbrev M0 : List Nat := [0, 2, 8]
abbrev M1 : List Nat := [1, 3]
abbrev M2 : List Nat := [4, 6, 9]
abbrev M3 : List Nat := [5, 7, 10]
/-- the point with (w, y, b') in the place of (z, x, b), and the point with z, x, b only -/
def Jw (u : V) : V | 0 => u 1 | 2 => u 3 | 4 => u 5 | 6 => u 7 | 8 => u 8 | 9 => u 10 | _ => 0
def Jx (u : V) : V | 0 => u 0 | 2 => u 2 | 4 => u 4 | 6 => u 6 | 8 => u 8 | 9 => u 9 | _ => 0
/-- -v0 -/
noncomputable def sv (c : Fin 3) (u : V) : Int := 1 - G.su c (Jw u)
theorem sg_eq {g g' : V → α} {o o' : V → Int} {u u'} (p : 0 < g u ↔ 0 < g' u') (q : g u < 0 ↔ g' u' < 0) (h : o u = o' u') : sign g o u = sign g' o' u' := by
  unfold Coch.sign; rw [h, show (0 < g u) = _ from propext p, show (g u < 0) = _ from propext q]
theorem sg_neg {g g' : V → α} {o o' : V → Int} {u u'} (p : g u = -g' u') (h : o u = 1 - o' u') : sign g o u = 1 - sign g' o' u' := by
  unfold Coch.sign; rw [h, p]; generalize g' u' = x; split <;> split <;> (try split) <;> grind
theorem hl_m : IR.map (G.hl G.m) = [G.r 0, G.r 1, G.r 2] ++ ([G.f 9, G.f2] ++ ([G.su 0, G.su 1, G.su 2] ++ [G.sv 0, G.sv 1, G.sv 2])) := by
  have m1 := G.m1; have e0 := G.ε0
  have k := fun (u : V) c => G.hg_1 (u := Coch.set 11 G.m u) (by simp [Coch.set]) c
  have t : ∀ i u, G.ht i (Coch.set 11 G.m u) = match i with | 0 | 1 | 2 => G.Ot (u 8) (X u) (G.rf (X u)) | 3 | 4 | 5 => 0 | 6 | 7 | 8 => 1 | _ => G.O (X u) (Y u) := fun i u => by
    unfold ht; rw [ite_eq_right (by simp [Coch.set]; omega)]; rfl
  have E : ∀ {i g o}, (∀ u, G.hr i (Coch.set 11 G.m u) = g u) → (∀ u, G.ht i (Coch.set 11 G.m u) = o u) → G.hl G.m i = sign g o := fun p q => by
    funext u; exact sg_eq (by rw [p]) (by rw [p]) (q u)
  have T : ∀ {i c}, (∀ u, G.hr i (Coch.set 11 G.m u) = -G.gu c (Jw u)) → (∀ u, G.ht i (Coch.set 11 G.m u) = 1) → G.hl G.m i = G.sv c := fun p q => by
    funext u; exact sg_neg (p u) (by rw [q]; rfl)
  have e10 : G.hl G.m 10 = G.f2 := by
    funext u; have a : G.hr 10 (Coch.set 11 G.m u) = G.ε / 8 * (G.U (X u) 1 - G.U (Y u) 1) := (k u 0).2.2.2
    have p : ∀ {x : α}, 0 < x → 0 < G.ε / 8 * x := fun h => OrderedRing.mul_pos (by grind) h
    unfold hl sl Grid.h f2; refine sg_eq ?_ ?_ (t 10 u) <;> rw [a] <;> generalize G.U (X u) 1 - G.U (Y u) 1 = x <;>
      rcases (show 0 < x ∨ x = 0 ∨ 0 < -x by grind) with h | h | h <;> first | (have := p h; grind) | grind
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  rw [show G.hl G.m 0 = G.r 0 from E (fun u => (k u 0).1) (t 0), show G.hl G.m 1 = G.r 1 from E (fun u => (k u 1).1) (t 1), show G.hl G.m 2 = G.r 2 from E (fun u => (k u 2).1) (t 2),
    show G.hl G.m 3 = G.su 0 from E (fun u => (k u 0).2.1) (t 3), show G.hl G.m 4 = G.su 1 from E (fun u => (k u 1).2.1) (t 4), show G.hl G.m 5 = G.su 2 from E (fun u => (k u 2).2.1) (t 5),
    show G.hl G.m 6 = G.sv 0 from T (fun u => (k u 0).2.2.1) (t 6), show G.hl G.m 7 = G.sv 1 from T (fun u => (k u 1).2.2.1) (t 7), show G.hl G.m 8 = G.sv 2 from T (fun u => (k u 2).2.2.1) (t 8),
    show G.hl G.m 9 = G.f 9 from E (fun u => rfl) (t 9), e10]
/-- Lemma 5.5 at l = m -/
theorem supp_m {D : List Nat} {u x} (hD : 11 ∉ D) (H : ∀ i, i < 11 → Hit D u (dif (G.hl G.m i))) (hx : Cube D u x) :
    G.nr (Z x) (X x) = G.nr (Z u) (X u) ∧ G.nr (W x) (Y x) = G.nr (W u) (Y u) ∧
      (G.nr (Z u) (X u) ≠ 0 → G.nr (W u) (Y u) ≠ 0 → G.mp x = G.mp u ∧ (G.mp u ≠ 0 → G.Off x)) :=
  G.supp (D := D) (u := Coch.set 11 G.m u) (x := Coch.set 11 G.m x) (fun i hi => hit_sl hD (H i hi)) fun k => by
    have := hx k; simp only [Coch.set]; by_cases e : k = 11
    · simp [e]
    · simpa [e] using this
theorem supp_mc {D : List Nat} {u x} (hD : 11 ∉ D) (H : ∀ i, i < 11 → Hit D u (dif (G.hl G.m i))) (hx : Cube D u x) : G.cs x = G.cs u ∧ (G.cs u ≠ 0 → G.Off x) :=
  G.supp_cs (D := D) (u := Coch.set 11 G.m u) (x := Coch.set 11 G.m x) (fun i hi => hit_sl hD (H i hi)) fun k => by
    have := hx k; simp only [Coch.set]; by_cases e : k = 11
    · simp [e]
    · simpa [e] using this
/-- the functions in the new order -/
theorem perm_m : 2 ∣ box (G.len 0) DE (fun u => G.cs u * wd (IL.map (G.hl G.m)) DE u) (zb 0) - box (G.len 0) DE (fun u => G.cs u * wd (IR.map (G.hl G.m)) DE u) (zb 0) := by
  refine permute_free ((show IL.Perm IR by decide).map _) (by decide) (fun i hi => ?_) fun u _ H i hi => (G.supp_mc (by decide) (hits H) (Edge.up ⟨hi, rfl, .refl _ u⟩)).1
  by_cases h8 : i < 8
  · refine G.face07 h8 rfl (by revert i; decide) G.fam_cs fun a ha => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
    have ps : ∀ P ∈ PS, ∀ u, P (Coch.set 11 G.m u) = P u := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    exact fun u z p q => G.fam_h j _ _ (fun P hP => by rw [ps P hP, ps P hP]; exact p P hP) fun i hi => by simp only [Coch.set]; rw [q i hi]
  refine .inr (.inr fun E u P _ e H => Classical.byContradiction fun n => ?_)
  have h11 : 11 ∉ E := fun h => absurd (P.subset (.tail _ h)) (by decide)
  have o := (G.supp_mc h11 (hits H) (.refl E u)).2 n; unfold Off at o
  have : i = 8 ∨ i = 9 ∨ i = 10 := by simp at hi; omega
  rcases this with rfl | rfl | rfl
  · exact absurd e (by rw [show G.len 0 8 = G.T from rfl]; omega)
  · exact absurd e (by rw [show G.len 0 9 = G.B from rfl]; omega)
  · exact absurd e (by rw [show G.len 0 10 = G.B from rfl]; omega)
omit [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] in
theorem box_ups {n : Nat → Nat} {F M : List Nat} (h : ∀ i ∈ F, i ∉ M) (g : V → Int) (u) : box n F (fun z => g (ups M z)) u = box n F g (ups M u) := by
  have s : ∀ (M : List Nat) i, i ∉ M → ∀ x u, ups M (Coch.set i x u) = Coch.set i x (ups M u) := fun M i h x u => by
    induction M with
    | nil => rfl
    | cons j M ih => simp only [List.mem_cons, _root_.not_or] at h; simp only [ups, List.foldr_cons] at *; rw [ih h.2, set_up h.1]
  have := box_map (n := n) (m := n) (D := F) (f := g) (v := u) (J := ups M) (θ := id) fun i hi => ⟨rfl, fun x u => s M i (h i hi) x u⟩
  rw [this, List.map_id]
omit [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] in
/-- one elimination: the part p of the mask does not see the fibre, the other part is taken at the far corner -/
theorem elim {n : Nat → Nat} {A L : List (V → Int)} {M F : List Nat} {p q : V → Int} {v} (h : ∀ a ∈ A, Free F a) (hp : Free F p) (e : A.length = M.length) (nd : (M ++ F).Nodup) :
    box n (M ++ F) (fun u => (p u * q (ups M u)) * wd (A ++ L) (M ++ F) u) v = box n M (fun u => p u * wd A M u * box n F (fun z => q z * wd L F z) (ups M u)) v := by
  have ⟨a, b, c⟩ := List.nodup_append.1 nd
  rw [box_elim h e nd]; congr 1; funext u
  rw [← box_ups (fun i hi hm => c i hm i hi rfl), Int.mul_comm (p u), Int.mul_assoc, ← box_mul (p u)]; congr 1
  exact box_congr b fun z hz => by rw [hp z u fun k hk => (hz k).2 hk, Int.mul_assoc]
omit [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] in
/-- an odd factor may be left out, mod 2 -/
theorem box_odd {n : Nat → Nat} {D : List Nat} {f g h : V → Int} {v} (nd : D.Nodup) (H : ∀ u, In n D v u → 2 ∣ f u * g u - f u * h u) : 2 ∣ box n D (fun u => f u * g u) v - box n D (fun u => f u * h u) v := by
  rw [← box_sub]; exact box_dvd nd H
/-- the fibre over (z, b) -/
theorem dl_x (z : V) : box (G.len 0) M2 (fun u => G.nr (Z u) (X u) * wd [G.su 0, G.su 1, G.su 2] M2 u) z = G.Dl (Jx z) := by
  have := box_map (n := G.len 0) (m := G.len 0) (D := M2) (J := Jx) (θ := id) (v := z) (f := fun u => G.nr (Z u) (X u) * wd [G.su 0, G.su 1, G.su 2] M2 u) fun i hi => ⟨rfl, fun x u => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; funext k
    rcases hi with rfl | rfl | rfl <;> (match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl | k + 10 => simp [Jx, Coch.set])⟩
  rw [List.map_id] at this; unfold Dl; rw [← this]; rfl
/-- the fibre over (w, b'), by the change of names Jw -/
theorem dl_w (z : V) : box (G.len 0) M3 (fun u => G.nr (W u) (Y u) * wd [G.sv 0, G.sv 1, G.sv 2] M3 u) z = -G.Dl (Jw z) := by
  let θ : Nat → Nat := fun | 5 => 4 | 7 => 6 | 10 => 9 | i => i
  have up : ∀ i ∈ M3, ∀ u, Jw (Coch.up i u) = Coch.up (θ i) (Jw u) := fun i hi u => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; funext k
    rcases hi with rfl | rfl | rfl <;> (match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl | k + 10 => simp [Jw, Coch.up, θ])
  have := box_map (n := G.len 0) (m := G.len 0) (D := M3) (J := Jw) (θ := θ) (v := z) (f := fun u => G.nr (Z u) (X u) * wd [G.su 0, G.su 1, G.su 2] M2 u) fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    refine ⟨by rcases hi with rfl | rfl | rfl <;> rfl, fun x u => ?_⟩; funext k
    rcases hi with rfl | rfl | rfl <;> (match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl | k + 10 => simp [Jw, Coch.set, θ])
  rw [show M3.map θ = [4, 6, 9] from rfl] at this; unfold Dl; rw [← this, ← Int.neg_one_mul, ← box_mul]; congr 1; funext u
  have T := Tr.wd (D := M3) (v := u) [(0 : Fin 3), 1, 2] (f := G.sv) (g := G.su) (ε := fun _ => -1) up (fun c _ x _ => by unfold Rel sv; omega) M3 u (.top (by decide) u)
  have T' : wd [G.su 0, G.su 1, G.su 2] M2 (Jw u) = -1 * wd [G.sv 0, G.sv 1, G.sv 2] M3 u := T
  rw [T', show G.nr (Z (Jw u)) (X (Jw u)) = G.nr (W u) (Y u) from rfl]; grind
/-- where the functions r change, (mask of M) × [kx < K] is constant -/
theorem lo_const {D : List Nat} {u x} (H : ∀ c, Hit D u (dif (G.r c))) (hx : Cube D u x) :
    (∀ c, Bd (G.gr c x) (2 * G.a)) ∧ G.mu (X x) (G.rf (X x)) * G.lo x = G.mu (X u) (G.rf (X u)) * G.lo u := by
  have sl : ∀ c, Sl G.a (G.gr c) := fun c => by
    have A := fun {P : V → Gp} (h : Pf P) => G.F_sl h (.co 8) (.cst 0) (fun _ => z01) c
    have := G.sm; have := G.e0; have := G.a0; exact ((A X_pf).sub (A (G.rf_pf X_pf))).mono (by grind)
  have s : ∀ x, Cube D u x → ∀ c, Bd (G.gr c x) (2 * G.a) := fun x hx c => support (sign_ok (lle G.a0) _ _) (sl c D u) (H c) x hx
  have z2 : Bd (0:α) (2 * G.ε) := Bd.zero.mono (by have := G.ε0; grind)
  have n := fun x hx => (G.pair (t := x 8) (x := X x) (y := G.rf (X x)) z2 z2 (show ∀ c, Bd (G.F (x 8) 0 (X x) c - G.F (x 8) 0 (G.rf (X x)) c) (2 * G.a) from s x hx)).1
  have j := (G.jump X_pf (G.rf_pf X_pf) hx (n x hx) (n u (.refl D u))).1
  refine ⟨s x hx, ?_⟩; rw [j]
  -- on kx = K the two points agree
  have K : ∀ y, Cube D u y → y 0 = G.K → G.mu (X u) (G.rf (X u)) = 0 := fun y hy e => by
    rw [← (G.jump X_pf (G.rf_pf X_pf) hy (n y hy) (n u (.refl D u))).1]; unfold mu
    have : G.rf (X y) = X y := by unfold rf X; rw [e, show 2 * (G.K : Int) - G.K = G.K by omega]
    rw [this, G.d_0 rfl]; exact ite_eq_right (by have := G.ρ0; grind)
  by_cases p : G.lo x = G.lo u
  · rw [p]
  have : x 0 = G.K := by have := hx 0; unfold lo at p; split at p <;> split at p <;> omega
  rw [K x hx this]; simp
theorem ups_cube {D M : List Nat} (hM : M.Nodup) (h : ∀ i ∈ M, i ∈ D) (u) : Cube D u (ups M u) ∧ ∀ i, i ∉ M → ups M u i = u i := by
  induction M with
  | nil => exact ⟨.refl D u, fun _ _ => rfl⟩
  | cons j M ih =>
    have ⟨a, b⟩ := List.nodup_cons.1 hM; have ⟨p, q⟩ := ih b fun i hi => h i (by simp [hi])
    refine ⟨Edge.up ⟨h j (by simp), q j a, p⟩, fun i hi => ?_⟩
    simp only [List.mem_cons, _root_.not_or] at hi; show Coch.up j (ups M u) i = _; unfold Coch.up; rw [ite_eq_right hi.1, q i hi.2]
/-- the mask, each factor at the far corner of the bases before it -/
noncomputable def q3 (u : V) : Int := G.nr (W u) (Y u)
noncomputable def q2 (u : V) : Int := G.nr (Z u) (X u) * G.q3 (ups M2 u)
noncomputable def q1 (u : V) : Int := G.mp u * G.q2 (ups M1 u)
abbrev DR : List Nat := M0 ++ (M1 ++ (M2 ++ M3))
/-- the reordering of the directions, and the mask -/
theorem to_DR (u : V) : G.cs u * wd (IR.map (G.hl G.m)) DE u = 1 * G.q1 (ups M0 u) * wd (IR.map (G.hl G.m)) DR u := by
  have p := (skew_cups ((IR.map (G.hl G.m)).map dif)).perm (show DE.Perm DR by decide) (by decide) u
  rw [show sgn DE * sgn DR = 1 by decide, Int.one_mul] at p
  rw [show wd (IR.map (G.hl G.m)) DE u = wd (IR.map (G.hl G.m)) DR u from p, Int.one_mul]
  by_cases w : wd (IR.map (G.hl G.m)) DR u = 0
  · rw [w]; simp
  congr 1
  have H : ∀ i, i < 11 → Hit DR u (dif (G.hl G.m i)) := fun i hi => wd_ne (.top (by decide) u) w _ (List.mem_map_of_mem (by revert i; decide))
  have c0 := (ups_cube (D := DR) (M := M0) (by decide) (by decide) u).1
  have c1 : Cube DR u (ups M1 (ups M0 u)) := (ups_cube (D := DR) (M := M1 ++ M0) (by decide) (by decide) u).1
  have c2 : Cube DR u (ups M2 (ups M1 (ups M0 u))) := (ups_cube (D := DR) (M := M2 ++ (M1 ++ M0)) (by decide) (by decide) u).1
  have s0 := G.supp_m (by decide) H c0; have s1 := G.supp_m (by decide) H c1; have s2 := G.supp_m (by decide) H c2
  unfold cs q1 q2 q3; rw [s1.1, s2.2.1]
  by_cases a : G.nr (Z u) (X u) = 0
  · rw [a]; simp
  by_cases b : G.nr (W u) (Y u) = 0
  · rw [b]; simp
  rw [(s0.2.2 a b).1]
/-- 5.6 -/
theorem final (hD : ∀ v, G.DlOdd v) (hn : ∀ v, G.NxOk v) : 2 ∣ box (G.len 0) DE (fun u => G.cs u * wd (IR.map (G.hl G.m)) DE u) (zb 0) - G.MM := by
  have B := fun (u : V) (h : In (G.len 0) M0 (zb 0) u) => (show (0 ≤ u 0 ∧ u 0 < 2 * G.K) ∧ (0 ≤ u 2 ∧ u 2 < 4 * G.n) ∧ (0 ≤ u 8 ∧ u 8 < G.T) from by
    have a := (h 0).1 (by decide); have b := (h 2).1 (by decide); have c := (h 8).1 (by decide); simp only [len] at a b c; omega)
  let k3 : V → Int := fun z => box (G.len 0) M3 (fun u => G.q3 u * wd [G.sv 0, G.sv 1, G.sv 2] M3 u) z
  let k2 : V → Int := fun z => box (G.len 0) (M2 ++ M3) (fun u => G.q2 u * wd ([G.su 0, G.su 1, G.su 2] ++ [G.sv 0, G.sv 1, G.sv 2]) (M2 ++ M3) u) z
  let k1 : V → Int := fun z => box (G.len 0) (M1 ++ (M2 ++ M3)) (fun u => G.q1 u * wd ([G.f 9, G.f2] ++ ([G.su 0, G.su 1, G.su 2] ++ [G.sv 0, G.sv 1, G.sv 2])) (M1 ++ (M2 ++ M3)) u) z
  have fr3 : ∀ {F : List Nat} {a b c : V → Int}, Free F a → Free F b → Free F c → ∀ x ∈ [a, b, c], Free F x := fun p q r x h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> assumption
  have e1 : box (G.len 0) DE (fun u => G.cs u * wd (IR.map (G.hl G.m)) DE u) (zb 0) = box (G.len 0) M0 (fun u => 1 * wd [G.r 0, G.r 1, G.r 2] M0 u * k1 (ups M0 u)) (zb 0) := by
    rw [funext G.to_DR, box_perm (show DE.Perm DR by decide) _ (by decide), G.hl_m]
    exact elim (p := fun _ => 1) (q := G.q1) (fr3 (free_of fun _ => rfl) (free_of fun _ => rfl) (free_of fun _ => rfl)) (fun _ _ _ => rfl) rfl (by decide)
  have e2 : ∀ z, k1 z = box (G.len 0) M1 (fun u => G.mp u * wd [G.f 9, G.f2] M1 u * k2 (ups M1 u)) z := fun z =>
    elim (p := G.mp) (q := G.q2) (fun x h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact free_of fun _ => rfl) (free_of fun _ => rfl) rfl (by decide)
  have e3 : ∀ z, k2 z = box (G.len 0) M2 (fun u => G.nr (Z u) (X u) * wd [G.su 0, G.su 1, G.su 2] M2 u * k3 (ups M2 u)) z := fun z =>
    elim (p := fun u => G.nr (Z u) (X u)) (q := G.q3) (fr3 (free_of fun _ => rfl) (free_of fun _ => rfl) (free_of fun _ => rfl)) (free_of fun _ => rfl) rfl (by decide)
  have odd : ∀ a b : Int, 2 ∣ b - 1 → 2 ∣ a * b - a * 1 := fun a b h => by rw [← Int.mul_sub]; exact Int.dvd_mul_of_dvd_right h
  -- the range of the far corners
  have R3 : ∀ z : V, (0 ≤ z 1 ∧ z 1 ≤ 2 * G.K) → (0 ≤ z 3 ∧ z 3 ≤ 4 * G.n) → (0 ≤ z 8 ∧ z 8 ≤ G.T) → z 5 = 0 → z 7 = 0 → z 10 = 0 → 2 ∣ k3 z - 1 := fun z a b c d e f => by
    have h : 2 ∣ G.Dl (Jw z) - 1 := hD (Jw z) ⟨a, b, c⟩ rfl rfl d e f
    rw [show k3 z = _ from G.dl_w z]; omega
  have R2 : ∀ z : V, (0 ≤ z 0 ∧ z 0 ≤ 2 * G.K) → (0 ≤ z 2 ∧ z 2 ≤ 4 * G.n) → (0 ≤ z 1 ∧ z 1 ≤ 2 * G.K) → (0 ≤ z 3 ∧ z 3 ≤ 4 * G.n) → (0 ≤ z 8 ∧ z 8 ≤ G.T) →
      (∀ i ∈ [4, 6, 9, 5, 7, 10], z i = 0) → 2 ∣ k2 z - 1 := fun z a a' b b' c d => by
    have h : 2 ∣ G.Dl (Jx z) - 1 := hD (Jx z) ⟨a, a', c⟩ rfl rfl (d 4 (by simp)) (d 6 (by simp)) (d 9 (by simp))
    have q := box_odd (n := G.len 0) (D := M2) (v := z) (f := fun u => G.nr (Z u) (X u) * wd [G.su 0, G.su 1, G.su 2] M2 u) (g := fun u => k3 (ups M2 u)) (h := fun _ => 1) (by decide)
      fun u hu => odd _ _ (by
        have k := fun i (hi : i ∉ M2) => (ups_cube (D := M2) (M := M2) (by decide) (fun _ h => h) u).2 i hi |>.trans ((hu i).2 hi)
        exact R3 _ (by rw [k 1 (by decide)]; exact b) (by rw [k 3 (by decide)]; exact b') (by rw [k 8 (by decide)]; exact c)
          (by rw [k 5 (by decide)]; exact d 5 (by simp)) (by rw [k 7 (by decide)]; exact d 7 (by simp)) (by rw [k 10 (by decide)]; exact d 10 (by simp)))
    simp only [Int.mul_one] at q; rw [← e3, G.dl_x] at q; omega
  have R1 : ∀ z, G.Rng z → (∀ i ∈ [1, 3, 4, 6, 9, 5, 7, 10], z i = 0) → 2 ∣ k1 z - G.nx z := fun z r d => by
    have q := box_odd (n := G.len 0) (D := M1) (v := z) (f := fun u => G.mp u * wd [G.f 9, G.f2] M1 u) (g := fun u => k2 (ups M1 u)) (h := fun _ => 1) (by decide)
      fun u hu => odd _ _ (by
        have k := fun i (hi : i ∉ M1) => (ups_cube (D := M1) (M := M1) (by decide) (fun _ h => h) u).2 i hi |>.trans ((hu i).2 hi)
        have a := (hu 1).1 (by decide); have b := (hu 3).1 (by decide); simp only [len] at a b
        exact R2 _ (by rw [k 0 (by decide)]; exact r.1) (by rw [k 2 (by decide)]; exact r.2.1) (by rw [show ups M1 u 1 = u 1 + 1 from rfl]; omega) (by rw [show ups M1 u 3 = u 3 + 1 from rfl]; omega)
          (by rw [k 8 (by decide)]; exact r.2.2) fun i hi => by rw [k i (by revert i; decide)]; exact d i (by revert i; decide))
    simp only [Int.mul_one] at q; rw [← e2] at q; exact q
  rw [e1]; unfold MM; rw [← box_sub]; refine box_dvd (by decide) fun u hu => ?_
  by_cases w : wd [G.r 0, G.r 1, G.r 2] M0 u = 0
  · rw [w]; simp
  have H := wd_ne (.top (by decide) u) w
  have ⟨c, k⟩ := ups_cube (D := M0) (M := M0) (by decide) (fun _ h => h) u
  have l := G.lo_const (fun c => H _ (by match c with | 0 | 1 | 2 => simp)) c
  have b := B u hu
  have z : ∀ i ∈ [1, 3, 4, 6, 9, 5, 7, 10], ups M0 u i = 0 := fun i hi => by
    have hi' : i ∉ M0 := by revert i; decide
    rw [k i hi', (hu i).2 hi']; simp [zb, Coch.set]
  have r : G.Rng (ups M0 u) := by
    unfold Rng; rw [show ups M0 u 0 = u 0 + 1 from rfl, show ups M0 u 2 = u 2 + 1 from rfl, show ups M0 u 8 = u 8 + 1 from rfl]; omega
  have x := R1 _ r z; have y := hn _ r (z 1 (by simp)) (z 3 (by simp)) l.1; rw [l.2] at y
  rw [Int.one_mul, Int.mul_comm (_ * _), ← Int.mul_sub]; exact Int.dvd_mul_of_dvd_right (by omega)
/-- PART B -/
theorem t3_mm (hD : ∀ v, G.DlOdd v) (hn : ∀ v, G.NxOk v) : 2 ∣ G.T3 - G.MM := by
  have a := G.hom; have b := G.perm_m; have c := G.final hD hn
  rw [G.box_len (D := DE) (by decide) G.m, G.box_len (D := DE) (by decide) G.m, ← G.T3_eq] at a; omega
end Grid
end Sheets
