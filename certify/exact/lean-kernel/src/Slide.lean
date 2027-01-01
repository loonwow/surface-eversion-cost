import Counts
/- T3 ≡ MM mod 2 (5.4-5.6 of FOUR-SHEETS.md), given the facts 5.7 and 5.8. (AI-written, not read by a person.)
   push_small, near_1, far_1   Lemma 5.5 at one point;  supp, supp_cs, h_face   in a cube
   T3_eq     5.4: the parameter b' = 10 is added
   hom       5.5: the homotopy l = 11 and the new order of the functions. The ends are integrals at base points with l = 0 and l = m; h_m: the functions at l = m
   final     5.6: the new order of the directions, the mask at the far corners (to_DR), three eliminations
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
theorem push_small {ε θ l b b' ζ ζ' c : α} (e0 : 0 < ε) (h1 : 4 * θ ≤ ε) (l0 : 0 ≤ l) (l1 : l ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 1)
    (hc : ∀ r, Bd b r → ε * (1 - c) ≤ r) (p : Bd (2 * b + (1 - l) * c * (ζ' + ζ)) θ) (q : Bd (2 * ((1 - l) * b + l * b') - (1 - l) * c * (ζ' + ζ)) θ)
    (hz : Bd (ζ' - ζ) θ) (z4 : Bd ζ (ε / 4)) (hd : Bd ((1 - l) * (b' - b) + l * ζ) θ) :
    Bd (b + (1 - l) * c * ζ) θ ∧ Bd ((1 - l) * b + l * b' - (1 - l) * c * ζ) θ ∧ Bd ζ (4 * θ) ∧ Bd b (5 * θ) ∧ Bd b' (9 * θ) := by
  have h0 := hd.nonneg; have k0 : 0 ≤ 1 - l := by grind
  have s0 := mul_nn k0 c0; have s1 := mul_nn k0 (show 0 ≤ 1 - c by grind)
  have sb : ∀ {x r : α}, Bd x r → Bd ((1 - l) * c * x) r := fun {x r} h => by
    have := mul_nn (show 0 ≤ 1 - (1 - l) * c by grind) h.nonneg; exact bdt ((Bd.self s0).mul h) rfl (by grind)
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
  have z : Bd ζ (4 * θ) := cut (by grind) D (bdt (((Bd.self l0).mul hd).add ((Bd.self k0).mul a3).neg) (by grind) (by have := mul_nn l0 h0; grind))
  have d : Bd (b' - b) (4 * θ) := cut (by grind) D (bdt (((Bd.self l0).mul a3).add (((Bd.self k0).mul (Bd.self c0)).mul hd |>.scale (c := 2) (by grind))) (by grind)
    (by have := mul_nn (show 0 ≤ 1 - (1 - l) * c by grind) h0; have := mul_nn s1 h0; grind))
  have b5 : Bd b (5 * θ) := by have := sb z; constructor <;> grind [Bd]
  exact ⟨a1, a2, z, b5, by constructor <;> grind [Bd]⟩
namespace Grid
variable (G : Grid α)
/-- the constants of steps (4), (5): φ1, φ2 are ≤ q, and then y is within κ of the reflection of x; r = C κ -/
theorem kap : ∃ q κ r : α, 192 * (G.C * G.a) ≤ G.ε * q ∧ 4 * q ≤ G.ρ / 4 * κ ∧ 1000 * (G.C * G.a) ≤ q ∧ q ≤ κ ∧ κ ≤ r ∧
    G.C * κ ≤ r ∧ G.C * (G.C * G.a) ≤ r ∧ 1000 * (G.C * r) ≤ G.ρ ∧ 1000 * r ≤ G.ρ := by
  have s := G.sm; have t := G.tiny; have k0 := lle G.κ0; have k1 := G.κ1; have rk := mul_nn (lle G.ρ0) k0
  have := mul_nn (mul_nn (lle G.ε0) (show 0 ≤ 1 - G.ρ by grind)) rk; have h := mul_nn (show 0 ≤ 1 - G.ε by grind) rk
  have := mul_nn (show 0 ≤ 1 - G.ρ by grind) k0; have := mul_nn (show 0 ≤ G.C - 1 by grind) k0; have := mul_nn (show 0 ≤ G.C - 1 by grind) (mul_nn (show 0 ≤ G.C by grind) k0)
  exact ⟨G.ρ * G.κ / 16, G.κ, G.C * G.κ, by grind, by grind, by grind, by grind, by grind, Std.le_refl _, OrderedRing.mul_le_mul_of_nonneg_left (by grind) (by grind), by grind, by grind⟩
/-- step (1): d(z, x) and d(w, y) are very small or > ρ -/
theorem near_1 {u : V} (hA : ∀ c, Bd (G.hal c u) (2 * G.a)) (hB : ∀ c, Bd (G.hbe c u) (2 * G.a)) (hK : ∀ c, Bd (G.hka c u) (2 * G.a)) :
    ((G.d (Z u) (X u) ≤ 6 * (G.C * G.a) ∧ Bd (2 * G.bt (u 9) + G.ts u * (G.ze (Z u) (W u) + G.ze (X u) (Y u))) (6 * (G.C * G.a))) ∨ G.ρ < G.d (Z u) (X u)) ∧
    ((G.d (W u) (Y u) ≤ 6 * (G.C * G.a) ∧ Bd (2 * G.tE u - G.ts u * (G.ze (Z u) (W u) + G.ze (X u) (Y u))) (6 * (G.C * G.a))) ∨ G.ρ < G.d (W u) (Y u)) := by
  have l := G.ll_01 u; have s := G.sm
  have k0 : 0 ≤ 1 - G.ll u := by grind
  have k1 : Bd (1 - G.ll u) 1 := (G.ll_bd u).2
  have uv : ∀ c, Bd (G.Hz u c - G.Hx u c) (6 * G.a) ∧ Bd (G.Hw u c - G.Hy u c) (6 * G.a) := fun c => by
    have A := hA c; have B := hB c; have K := hK c
    unfold hbe at B; unfold hka at K
    generalize G.hal c u = al at *; generalize G.Hz u c - G.Hx u c = p at *; generalize G.Hw u c - G.Hy u c = q at *; generalize 1 - G.ll u = k at *
    have A' : Bd (p - k * q) (4 * G.a) := bdt (B.add (k1.mul A).neg) (by grind) (by grind)
    have kk : 1 ≤ 1 + k * k := by have := mul_nn k0 k0; grind
    exact ⟨cut (by grind) kk (bdt (A'.add (k1.mul K).neg) (by grind) (by grind)), cut (by grind) kk (bdt (K.neg.add (k1.mul A').neg) (by grind) (by grind))⟩
  have b : ∀ {β : α} {p q}, Bd β G.ε → ∀ {s}, Bd s 1 → Bd (β - s * G.ze p q) (4 * G.ε) := fun h _ k => (G.Fp_bd h k _ _).mono (by grind)
  have bb := G.bt_bd (u 9); have E := G.tE_bd u; have t := G.ts_bd u
  exact ⟨(G.nf (b bb t.neg) (b bb.neg t) (fun c => (uv c).1) (by grind)).imp (fun h => ⟨h.1, bdt h.2 (by grind) (by grind)⟩) id,
    (G.nf (b E t.neg) (b E.neg t) (fun c => (uv c).2) (by grind)).imp (fun h => ⟨h.1, bdt h.2 (by rw [G.ze_neg (Z u) (W u), G.ze_neg (X u) (Y u)]; grind) (by grind)⟩) id⟩
/-- the faces of t, b, b' that are excluded -/
def Off (x : V) : Prop := (x 8 ≠ 0 ∧ x 8 ≠ G.T) ∧ (x 9 ≠ 0 ∧ x 9 ≠ G.B) ∧ (x 10 ≠ 0 ∧ x 10 ≠ G.B)
/-- Lemma 5.5 at one point, for z near x and w near y: x and y are near, or far and the point is on no face of t, b, b' -/
theorem far_1 {u : V} (hA : ∀ c, Bd (G.hal c u) (2 * G.a)) (hB : ∀ c, Bd (G.hbe c u) (2 * G.a)) (hK : ∀ c, Bd (G.hka c u) (2 * G.a)) (h9 : Bd (G.gf 9 u) (2 * G.a)) (hD : Bd (G.hde u) (2 * G.a))
    (nz : G.nr (Z u) (X u) ≠ 0) (nw : G.nr (W u) (Y u) ≠ 0) : G.d (X u) (Y u) ≤ G.ρ / 4 ∨ (3 / 4 * G.ρ ≤ G.d (X u) (Y u) ∧ ¬Bd (G.gf 10 u) (G.ρ / 2) ∧ G.Off u) := by
  have l := G.ll_01 u; have s := G.sm; have N := G.near_1 hA hB hK; obtain ⟨q0, κ, r, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := G.kap
  obtain ⟨zx, p⟩ := N.1.resolve_right (by have := G.nr_1 nz; grind); obtain ⟨wy, q⟩ := N.2.resolve_right (by have := G.nr_1 nw; grind)
  have dz := ds_le.1 zx 1; have dw := ds_le.1 wy 1
  have hz : Bd (G.ze (Z u) (W u) - G.ze (X u) (Y u)) (6 * (G.C * G.a)) := bdt ((dz.add dw.neg).scale (c := G.ε / 8) (by grind)) (by unfold ze; grind)
    (by have := mul_nn (show 0 ≤ 1 - G.ε by grind) (show 0 ≤ G.C * G.a by grind); grind)
  obtain ⟨p1, p2, z, b5, b9⟩ := push_small G.ε0 (by grind) l.1 l.2 (G.cc_01 (u 9)).1 (G.cc_01 (u 9)).2 (fun r => G.cc_eq (u 9)) p q hz (G.ze_bd _ _) (hD.mono (by grind))
  have h1 : Bd (G.U (X u) 1 - G.U (Y u) 1) q0 := Bd.div (c := G.ε / 8) (show Bd (G.ε / 8 * (G.U (X u) 1 - G.U (Y u) 1)) _ from z) rfl (by grind) (by grind)
  have h0 : Bd (G.U (X u) 0 - G.U (Y u) 0) q0 := h9.mono (by grind)
  by_cases far : G.d (X u) (Y u) ≤ G.ρ / 4
  · exact .inl far
  have h := (G.two_unit (r := G.ρ / 4) (s := κ) h0 h1 (by grind) (by grind)).resolve_left fun h => far (ds_le.2 fun c => match c with | 0 => h0.mono (by grind) | 1 => h1.mono (by grind) | 2 => h)
  -- y is near the reflection of x
  have yr : G.d (Y u) (G.rf (X u)) ≤ κ := ds_le.2 fun c => by
    unfold rf; rw [G.ref]
    exact match c with | 0 => bdt h0.neg (by dsimp only [X]; grind) (by grind) | 1 => bdt h1.neg (by dsimp only [X]; grind) (by grind) | 2 => bdt h (by dsimp only [X]; grind) (Std.le_refl _)
  -- step (5)
  have bx : Bd (-G.bt (u 9) - G.ts u * G.ze (X u) (Y u)) (6 * (G.C * G.a)) := bdt p1.neg (by unfold ts; grind) (Std.le_refl _)
  have by' : Bd (-G.tE u - G.ts u * G.ze (Y u) (X u)) (6 * (G.C * G.a)) := bdt p2.neg (by rw [G.ze_neg (X u) (Y u)]; unfold ts tE; grind) (Std.le_refl _)
  have key : ∀ c, Bd (G.F (u 8) 0 (X u) c - G.F (u 8) 0 (G.rf (X u)) c) (20 * r) := fun c => by
    have o1 := ds_le.1 (G.up (u 8) _ 0 (X u) (X u) _ (bx.mono (by grind)) z01 (bdt bx (by grind) (Std.le_refl _))) c
    have o2 := ds_le.1 (G.up (u 8) _ 0 (Y u) (G.rf (X u)) _ (by'.mono (by grind)) z01 (bdt by' (by grind) (Std.le_refl _))) c
    have H := hA c; unfold hal Hx Hy Fp at H
    have D := (G.ll_bd u).2.mul (o1.add o2.neg)
    have m := OrderedRing.mul_le_mul_of_nonneg_left yr (show 0 ≤ G.C by grind); unfold d at m; rw [ds_self] at D
    refine bdt (H.add D.neg) ?_ (by grind)
    clear H D m o1 o2 hA hB hK h9 hD p q p1 p2 z hz b5 b9 bx by' s k1 k2 k3 k4 k5 k6 k7 k8 k9 N; grind
  have z4 : Bd (0:α) (4 * G.ε) := Bd.zero.mono (by grind)
  have dr : G.ρ < G.d (X u) (G.rf (X u)) := (G.nf z4 z4 key (s := G.ρ / 20) (by grind)).resolve_left fun h => by
    have := G.d_tri (X u) (G.rf (X u)) (Y u); rw [G.d_comm (G.rf (X u))] at this; grind
  have dy : 3 / 4 * G.ρ ≤ G.d (X u) (Y u) := by have := G.d_tri (X u) (Y u) (G.rf (X u)); grind
  refine .inr ⟨dy, fun h => ?_, not_or.1 fun h => ?_, G.bt_off b5 (by grind), G.bt_off b9 (by grind)⟩
  · have : G.d (X u) (Y u) ≤ G.ρ / 2 := ds_le.2 fun c => match c with | 0 => h0.mono (by grind) | 1 => h1.mono (by grind) | 2 => h
    grind
  · have : G.d (X u) (G.rf (X u)) ≤ G.ρ := ds_le.2 fun c => by
      have k := key c
      rcases h with e | e <;> rw [e] at k
      · rw [G.F0, G.F0] at k; exact bdt k.neg (by grind) (by grind)
      · rw [G.F1, G.F1] at k; exact bdt k (by grind) (by grind)
    grind
/-! ## Lemma 5.5 in a cube -/
/-- the mask μ(x,y) ψ(x,y), and the mask c* -/
noncomputable def mp (u : V) : Int := G.mu (X u) (Y u) * G.f 10 u
noncomputable def cs (u : V) : Int := G.mp u * (G.nr (Z u) (X u) * G.nr (W u) (Y u))
/-- the functions of the homotopy, in the order of T3, and in the order that is wanted for 5.6 -/
abbrev IL : List Nat := [8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 13]
abbrev IR : List Nat := [0, 1, 2, 9, 13, 3, 4, 5, 6, 7, 8]
section
variable {D : List Nat} {u x : V}
theorem supp (H : ∀ i ∈ IL, Hit D u (dif (G.h i))) (hx : Cube D u x) :
    G.nr (Z x) (X x) = G.nr (Z u) (X u) ∧ G.nr (W x) (Y x) = G.nr (W u) (Y u) ∧
      (G.nr (Z u) (X u) ≠ 0 → G.nr (W u) (Y u) ≠ 0 → G.mp x = G.mp u ∧ (G.mp u ≠ 0 → G.Off x)) := by
  have s : ∀ i ∈ IL, ∀ x, Cube D u x → Bd (G.hr i x) (2 * G.a) := fun i hi x hx => G.small (G.hr_sl i) (H i hi) hx
  have S : ∀ x, Cube D u x → ∀ c : Fin 3, Bd (G.hal c x) (2 * G.a) ∧ Bd (G.hbe c x) (2 * G.a) ∧ Bd (G.hka c x) (2 * G.a) := fun x hx c => by
    rw [← (G.hr_c c).1, ← (G.hr_c c).2.1, ← (G.hr_c c).2.2]; revert c; exact fun | 0 | 1 | 2 => ⟨s _ (by decide) x hx, s _ (by decide) x hx, s _ (by decide) x hx⟩
  have N := fun x hx => G.near_1 (fun c => (S x hx c).1) (fun c => (S x hx c).2.1) fun c => (S x hx c).2.2
  have ru := Cube.refl D u
  have z := (G.jump Z_pf X_pf hx ((N x hx).1.imp And.left id) ((N u ru).1.imp And.left id)).2; have w := (G.jump W_pf Y_pf hx ((N x hx).2.imp And.left id) ((N u ru).2.imp And.left id)).2
  refine ⟨z, w, fun nz nw => ?_⟩
  have F := fun x hx => G.far_1 (fun c => (S x hx c).1) (fun c => (S x hx c).2.1) (fun c => (S x hx c).2.2) (s 9 (by decide) x hx) (s 13 (by decide) x hx)
  have d := G.d_a X_pf Y_pf hx ru; have c := (G.gf_sl 10).bd hx ru; have sm := G.sm
  have m0 : ∀ {x}, G.d (X x) (Y x) ≤ G.ρ / 4 → G.mp x = 0 := fun h => by unfold mp mu; rw [ite_eq_right (by grind), Int.zero_mul]
  rcases F u ru nz nw with f | ⟨f, a, _⟩ <;> rcases F x hx (z ▸ nz) (w ▸ nw) with f' | ⟨f', b, o⟩
  · rw [m0 f, m0 f']; exact ⟨rfl, fun h => absurd rfl h⟩
  · grind [Bd]
  · grind [Bd]
  · refine ⟨?_, fun _ => o⟩
    unfold mp mu; rw [ite_eq_left (by grind), ite_eq_left (by grind)]; congr 1
    unfold Grid.f Coch.sign; split <;> split <;> grind [Bd]
theorem supp_cs (H : ∀ i ∈ IL, Hit D u (dif (G.h i))) (hx : Cube D u x) : G.cs x = G.cs u ∧ (G.cs u ≠ 0 → G.Off x) := by
  have ⟨a, b, c⟩ := G.supp H hx
  unfold cs; rw [a, b]
  by_cases p : G.nr (Z u) (X u) = 0
  · rw [p]; simp
  by_cases q : G.nr (W u) (Y u) = 0
  · rw [q]; simp
  have := c p q; rw [this.1]; exact ⟨rfl, fun h => this.2 fun e => h (by rw [e, Int.zero_mul])⟩
end
abbrev DT : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
abbrev DE : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
theorem h_const {N D v} : Const N D v G.cs (IL.map G.h) := fun u _ H i hi =>
  (G.supp_cs (fun j hj => H _ (List.mem_map_of_mem hj)) (Edge.up ⟨hi, rfl, .refl _ u⟩)).1
theorem h_face {l} {D : List Nat} {v} (hD : ∀ i ∈ [2, 3, 6, 7], i ∈ D) : ∀ i ∈ DE, Face (G.len l) D v G.cs (IL.map G.h) i := fun i hi => by
  by_cases h8 : i < 8
  · refine G.face07 h8 (by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl) (fun h => hD _ (by revert i; decide))
      (.mul G (.mul G (.mu G (by simp) (by simp)) (G.fam_f 10)) (.mul G (.nr G (by simp) (by simp)) (.nr G (by simp) (by simp)))) fun a ha => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha; exact G.fam_h j
  refine .inr (.inr fun E u _ _ e H => Classical.byContradiction fun n => ?_)
  have o := (G.supp_cs (fun j hj => H _ (List.mem_map_of_mem hj)) (.refl E u)).2 n; unfold Off at o
  obtain rfl | rfl | rfl : i = 8 ∨ i = 9 ∨ i = 10 := by simp at hi; omega
  · exact absurd e (by rw [show G.len l 8 = G.T from rfl]; omega)
  · exact absurd e (by rw [show G.len l 9 = G.B from rfl]; omega)
  · exact absurd e (by rw [show G.len l 10 = G.B from rfl]; omega)
/-! ## 5.4, 5.5: the integrals -/
theorem lt13 : ∀ i ∈ [8, 9, 0, 1, 2, 3, 4, 5, 6, 7], i ∈ IL ∧ i < 10 := by decide
/-- at l = 0 the functions are the old ones -/
theorem h_0 {u : V} (h : u 11 = 0) {i} (hi : i < 13) : G.h i u = G.f i u := by
  unfold Grid.h Grid.f Coch.sign; rw [G.hr_0 h hi, show G.ht i u = G.tie i u by unfold ht; rw [ite_eq_left (by omega), ite_eq_right (by omega)]]
/-- and the sign δ of b' - b is 1 at b' = B, 0 at b' = 0 -/
theorem h_13 {u : V} (h : u 11 = 0) (h0 : 0 < u 9) : G.h 13 (Coch.set 10 G.B u) = 1 ∧ G.h 13 (Coch.set 10 0 u) = 0 := by
  have a := G.bt_bd (u 9)
  have b : -G.ε < G.bt (u 9) := by have := OrderedRing.mul_pos G.ε0 (fr_pos (α := α) G.B1 h0); unfold bt; grind
  have g : ∀ x, G.hr 13 (Coch.set 10 x u) = G.bt x - G.bt (u 9) := fun x => (G.hg_0 (u := Coch.set 10 x u) h 0).2.2.2
  have t : ∀ x, G.ht 13 (Coch.set 10 x u) = 1 := fun x => ite_eq_left (Int.le_of_eq h)
  unfold Grid.h Coch.sign; rw [g, g, t, t, G.bt_B (Int.le_refl _), G.bt_0 (Int.le_refl _)]; constructor <;> grind [Bd]
/-- 5.4 -/
theorem T3_eq : 2 ∣ box (G.len 0) DE (fun u => G.cs u * wd (IL.map G.h) DE u) (zb 0) - G.T3 := by
  have E := elim (n := G.len 0) (A := [8, 9, 0, 1, 2, 3, 4, 5, 6, 7].map G.f) (L := [G.h 13]) (M := DT) (F := [10]) (v := zb 0) (p := G.cs) (q := fun _ => 1) (r := fun _ => 1)
    (fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha; have := (lt13 i hi).2
      exact free_of fun u => by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl) (free_of fun _ => rfl) rfl (by decide) fun u hu => by
    have b : 0 ≤ u 9 ∧ u 9 < G.B := (hu 9).1 (by decide)
    have s : ups DT u 9 = u 9 + 1 := by simp [ups, Coch.up]
    have k := G.h_13 (u := ups DT u) (show u 11 = 0 from (hu 11).2 (by decide)) (by omega)
    simp only [Int.one_mul]; rw [box_tel, show G.len 0 10 = G.B from rfl, k.1, k.2]; decide
  rw [show G.T3 = box (G.len 0) DT (fun u => G.cs u * 1 * wd ([8, 9, 0, 1, 2, 3, 4, 5, 6, 7].map G.f) DT u) (zb 0) from box_congr (by decide) fun u _ => ?_,
    show box (G.len 0) DE (fun u => G.cs u * wd (IL.map G.h) DE u) (zb 0) = box (G.len 0) (DT ++ [10]) (fun u => G.cs u * 1 * wd ([8, 9, 0, 1, 2, 3, 4, 5, 6, 7].map G.f ++ [G.h 13]) DE u) (zb 0) from
      box_congr (by decide) fun u hu => ?_]
  · exact E
  · rw [Int.mul_one]; congr 1
    exact wd_eq (I := IL) (g := fun i => if i = 13 then G.h 13 else G.f i) (by decide) fun i hi x hx => by
      by_cases e : i = 13
      · subst e; rfl
      · rw [ite_eq_right e]; exact G.h_0 (((hx 11).resolve_right (by simp)).trans ((hu 11).2 (by decide))) (by revert i; decide)
  by_cases w : wd ([8, 9, 0, 1, 2, 3, 4, 5, 6, 7].map G.f) DT u = 0
  · rw [w]; simp
  congr 1
  have H : ∀ i, 3 ≤ i → i < 6 → Hit DT u (dif (G.f i)) := fun i h h' => wd_ne (.top (by decide) u) w _ (List.mem_map_of_mem (by simp; omega))
  -- z and w are far, because x and y are, and z near x, w near y
  unfold cs mp mm
  by_cases p : G.nr (Z u) (X u) = 0
  · rw [p]; simp
  by_cases q : G.nr (W u) (Y u) = 0
  · rw [q]; simp
  by_cases m : G.mu (X u) (Y u) = 0
  · rw [m]; simp
  have m' := G.mu_1 m; have p' := G.nr_1 p; have q' := G.nr_1 q; have f := (G.be_far H (.refl _ u)).1; have s := G.sm
  have t1 := G.d_tri (X u) (Z u) (Y u); have t2 := G.d_tri (Z u) (W u) (Y u); rw [G.d_comm (X u) (Z u)] at t1
  have : G.mu (Z u) (W u) = 1 := by unfold mu; exact ite_eq_left (by unfold Nf at f; grind)
  rw [this]; simp
/-- 5.5, and the new order of the functions at l = m -/
theorem hom : 2 ∣ box (G.len 0) DE (fun u => G.cs u * wd (IR.map G.h) DE u) (Coch.set 11 G.m (zb 0)) - box (G.len 0) DE (fun u => G.cs u * wd (IL.map G.h) DE u) (zb 0) := by
  have H := homotopy_free (n := G.len G.m) (D := DE) (l := 11) (v := zb 0) (by decide) (G.h_face (by decide)) G.h_const
  have P := permute_free (n := G.len 0) (D := DE) (v := Coch.set 11 G.m (zb 0)) ((show IL.Perm IR by decide).map G.h) (by decide) (G.h_face (by decide)) G.h_const
  have e : ∀ i ∈ DE, G.len 0 i = G.len G.m i := fun i hi => by simp at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [sl_box (by decide) (by decide), sl_box (by decide) (by decide), box_len e, box_len e, show Coch.set 11 0 (zb 0) = zb 0 from set_self 11 (zb 0)] at H
  have : ((G.len G.m 11 : Nat) : Int) = G.m := rfl; rw [this] at H; omega
/-! ## 5.6: three eliminations -/
abbrev M0 : List Nat := [0, 2, 8]
abbrev M1 : List Nat := [1, 3]
abbrev M2 : List Nat := [4, 6, 9]
abbrev M3 : List Nat := [5, 7, 10]
abbrev DR : List Nat := M0 ++ (M1 ++ (M2 ++ M3))
/-- exchange of (x, z, b) and (y, w, b') -/
def ww : Nat → Nat | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6 | 9 => 10 | 10 => 9 | i => i
theorem ww_inv (i) : ww (ww i) = i := by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => rfl
/-- -v0 -/
noncomputable def sv (c : Fin 3) (u : V) : Int := 1 - G.su c (act ww u)
/-- at l = m the functions are r, e, f2, su, sv -/
theorem h_m {u : V} (h : u 11 = G.m) (c : Fin 3) : G.h c u = G.r c u ∧ G.h (3 + c) u = G.su c u ∧ G.h (6 + c) u = G.sv c u ∧ G.h 9 u = G.f 9 u ∧ G.h 13 u = G.f2 u := by
  have k := G.hg_1 h; have n : ¬u 11 ≤ 0 := by have := G.m1; omega
  have t : ∀ i, G.ht i u = match i with | 0 | 1 | 2 => G.Ot (u 8) (X u) (G.rf (X u)) | 3 | 4 | 5 => 0 | 6 | 7 | 8 => 1 | _ => G.O (X u) (Y u) := fun i => ite_eq_right n
  have s : ∀ {g g' : V → α} {o o' : V → Int}, g u = g' u → o u = o' u → sign g o u = sign g' o' u := fun p q => by unfold Coch.sign; rw [p, q]
  have s' : ∀ {g g' : V → α} {o o' : V → Int} {u'}, g u = -g' u' → o u = 1 - o' u' → sign g o u = 1 - sign g' o' u' := fun p q => by unfold Coch.sign; rw [p, q]; grind
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Grid.r al2; exact s ((congrFun (G.hr_c c).1 u).trans (k c).1) (match c with | 0 | 1 | 2 => t _)
  · exact s ((congrFun (G.hr_c c).2.1 u).trans (k c).2.1) (match c with | 0 | 1 | 2 => t _)
  · exact s' (g' := G.gu c) ((congrFun (G.hr_c c).2.2 u).trans (k c).2.2.1) (match c with | 0 | 1 | 2 => t _)
  · exact s rfl (t 9)
  · have q : ∀ (g : V → α) o, sign (fun u => G.ε / 8 * g u) o u = sign g o u := fun g o => by
      have q : 0 < G.ε / 8 := by have := G.sm; grind
      have p : ∀ x, 0 < G.ε / 8 * x ↔ 0 < x := fun x => ⟨fun a => Classical.byContradiction fun n => by have := mul_nn (lle q) (show 0 ≤ -x by grind); grind, OrderedRing.mul_pos q⟩
      unfold Coch.sign; rw [show (0 < G.ε / 8 * g u) = (0 < g u) from propext (p _), show (G.ε / 8 * g u < 0) = (g u < 0) from propext (by have := p (-g u); grind)]
    exact (s (g := G.hde) (k 0).2.2.2 (t 13)).trans (q (fun u => G.U (X u) 1 - G.U (Y u) 1) fun u => G.O (X u) (Y u))
/-- the fibre over (w, b'), by the exchange ww -/
theorem dl_w (z : V) : 2 ∣ box (G.len 0) M3 (fun u => G.nr (W u) (Y u) * wd (L3 G.sv) M3 u) z + G.Dl (act ww z) := by
  have := box_map (n := G.len 0) (m := G.len 0) (D := M3) (J := act ww) (θ := ww) (v := z) (f := fun u => G.nr (Z u) (X u) * wd (L3 G.su) M2 u) fun i hi =>
    ⟨by revert i; exact fun | 5, _ | 7, _ | 10, _ => rfl, fun x u => by funext k; simp only [act, Coch.set]; have := ww_inv k; have := ww_inv i; grind⟩
  rw [show M3.map ww = [4, 6, 9] from rfl] at this; unfold Dl; rw [← this, ← box_add]; refine box_dvd (by decide) fun u _ => ?_
  have T := Tr.wd (D := M3) (v := u) [(0 : Fin 3), 1, 2] (f := G.sv) (g := G.su) (ε := fun _ => -1) (fun i _ u => act_up ww_inv i u)
    (fun c _ x _ => by unfold Rel sv; omega) M3 u (.top (by decide) u)
  rw [show wd (L3 G.su) M2 (act ww u) = -1 * wd (L3 G.sv) M3 u from T, show G.nr (Z (act ww u)) (X (act ww u)) = G.nr (W u) (Y u) from rfl]; grind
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
/-- the product at l = m, with the new order of the directions and the new mask -/
theorem to_DR {u : V} (h : u 11 = G.m) : G.cs u * wd (IR.map G.h) DE u = 1 * G.q1 (ups M0 u) * wd (L3 G.r ++ ([G.f 9, G.f2] ++ (L3 G.su ++ L3 G.sv))) DR u := by
  have p := (skew_cups ((IR.map G.h).map dif)).perm (show DE.Perm DR by decide) (by decide) u
  rw [show sgn DE * sgn DR = 1 by decide, Int.one_mul] at p
  have q : wd (IR.map G.h) DR u = wd (L3 G.r ++ ([G.f 9, G.f2] ++ (L3 G.su ++ L3 G.sv))) DR u :=
    wd_eq (I := IR) (g := fun | 0 => G.r 0 | 1 => G.r 1 | 2 => G.r 2 | 3 => G.su 0 | 4 => G.su 1 | 5 => G.su 2 | 6 => G.sv 0 | 7 => G.sv 1 | 8 => G.sv 2 | 9 => G.f 9 | _ => G.f2) (by decide)
      fun i hi x hx => by
        have k := G.h_m (((hx 11).resolve_right (by simp)).trans h); revert i
        all_mem; exact ⟨(k 0).1, (k 1).1, (k 2).1, (k 0).2.2.2.1, (k 0).2.2.2.2, (k 0).2.1, (k 1).2.1, (k 2).2.1, (k 0).2.2.1, (k 1).2.2.1, (k 2).2.2.1⟩
  rw [show wd (IR.map G.h) DE u = wd (IR.map G.h) DR u from p, Int.one_mul, ← q]
  by_cases w : wd (IR.map G.h) DR u = 0
  · rw [w]; simp
  congr 1
  have H : ∀ i ∈ IL, Hit DR u (dif (G.h i)) := fun i hi => wd_ne (.top (by decide) u) w _ (List.mem_map_of_mem (by revert i; decide))
  have s0 := G.supp H (ups_cube (D := DR) (M := M0) (by decide) (by decide) u).1; have s1 := G.supp H (ups_cube (D := DR) (M := M1 ++ M0) (by decide) (by decide) u).1
  have s2 := G.supp H (ups_cube (D := DR) (M := M2 ++ (M1 ++ M0)) (by decide) (by decide) u).1
  unfold cs q1 q2 q3; rw [show G.nr (Z (ups M1 (ups M0 u))) (X (ups M1 (ups M0 u))) = _ from s1.1, show G.nr (W (ups M2 (ups M1 (ups M0 u)))) (Y (ups M2 (ups M1 (ups M0 u)))) = _ from s2.2.1]
  by_cases a : G.nr (Z u) (X u) = 0
  · rw [a]; simp
  by_cases b : G.nr (W u) (Y u) = 0
  · rw [b]; simp
  rw [(s0.2.2 a b).1]
/-- 5.6 -/
theorem final (hD : ∀ v, G.DlOdd v) (hn : ∀ v, G.NxOk v) : 2 ∣ box (G.len 0) DE (fun u => G.cs u * wd (IR.map G.h) DE u) (Coch.set 11 G.m (zb 0)) - G.MM := by
  have nn : ∀ {D v u} M, (∀ i, 0 ≤ v i) → In (G.len 0) D v u → ∀ i, 0 ≤ ups M u i := fun {D v u} M h k i => by
    induction M with
    | nil => have := k i; have := h i; show 0 ≤ u i; grind
    | cons j M ih => show 0 ≤ Coch.up j (ups M u) i; simp only [Coch.up]; split <;> first | exact ih | exact Int.le_add_one ih
  have R2 : ∀ z : V, (∀ i, 0 ≤ z i) → 2 ∣ box (G.len 0) (M2 ++ M3) (fun u => G.q2 u * wd (L3 G.su ++ L3 G.sv) (M2 ++ M3) u) z - 1 := fun z h => by
    have E := elim (n := G.len 0) (A := L3 G.su) (L := L3 G.sv) (M := M2) (F := M3) (v := z) (p := fun u => G.nr (Z u) (X u)) (q := G.q3) (r := fun _ => 1)
      (all_L3 fun c => free_of fun _ => rfl) (free_of fun _ => rfl) rfl (by decide) fun u hu => by
        have a := G.dl_w (ups M2 u); have b := hD (act ww (ups M2 u)) fun i => nn M2 h hu _; unfold q3; omega
    simp only [Int.mul_one] at E; exact (show ∀ a b : Int, 2 ∣ a - b → 2 ∣ b - 1 → 2 ∣ a - 1 by omega) _ _ E (hD z h)
  have R1 : ∀ z : V, (∀ i, 0 ≤ z i) → 2 ∣ box (G.len 0) (M1 ++ (M2 ++ M3)) (fun u => G.q1 u * wd ([G.f 9, G.f2] ++ (L3 G.su ++ L3 G.sv)) (M1 ++ (M2 ++ M3)) u) z - G.nx z := fun z h => by
    have E := elim (n := G.len 0) (A := [G.f 9, G.f2]) (L := L3 G.su ++ L3 G.sv) (M := M1) (F := M2 ++ M3) (v := z) (p := G.mp) (q := G.q2) (r := fun _ => 1)
      (by all_mem; exact ⟨free_of fun _ => rfl, free_of fun _ => rfl⟩) (free_of fun _ => rfl) rfl (by decide) fun u hu => R2 _ (nn M1 h hu)
    simp only [Int.mul_one] at E; exact E
  have E := elim (n := G.len 0) (A := L3 G.r) (M := M0) (F := M1 ++ (M2 ++ M3)) (v := Coch.set 11 G.m (zb 0)) (p := fun _ => 1) (q := G.q1) (r := G.nx)
    (all_L3 fun c => free_of fun _ => rfl) (free_of fun _ => rfl) rfl (by decide) fun u hu => R1 _ (nn M0 (fun i => by simp only [Coch.set, zb]; split <;> grind) hu)
  rw [box_perm (show DE.Perm DR by decide) _ (by decide), box_congr (by decide) fun u hu => G.to_DR (u := u) ((hu 11).2 (by decide))]
  refine (show ∀ a b c : Int, 2 ∣ a - b → 2 ∣ b - c → 2 ∣ a - c by omega) _ _ _ E ?_
  rw [show G.MM = box (G.len 0) M0 (fun u => G.mu (X u) (G.rf (X u)) * G.lo u * wd (L3 G.r) M0 u) (Coch.set 11 G.m (zb 0)) by
    rw [box_set (by decide)]; congr 1, ← box_sub]
  refine box_dvd (by decide) fun u hu => ?_
  by_cases w : wd (L3 G.r) M0 u = 0
  · rw [w]; simp
  have H := fun c => wd_ne (.top (by decide) u) w _ (mem_L3 G.r c)
  have c := (ups_cube (D := M0) (M := M0) (by decide) (fun _ h => h) u).1
  have S := fun x hx => G.al2_sep X_pf (G.rf_pf X_pf) (u := u) (x := x) H hx
  have y := hn _ (S _ c).1; rw [(G.sep X_pf (G.rf_pf X_pf) (fun x hx => (S x hx).2) c).1, show (if ups M0 u 0 ≤ G.K then (1 : Int) else 0) = G.lo u by
    unfold lo; rw [show ups M0 u 0 = u 0 + 1 from rfl]; split <;> split <;> omega] at y
  rw [Int.one_mul, ← Int.sub_mul]; exact Int.dvd_mul_of_dvd_left y
/-- PART B -/
theorem t3_mm (hD : ∀ v, G.DlOdd v) (hn : ∀ v, G.NxOk v) : 2 ∣ G.T3 - G.MM := by
  have a := G.hom; have b := G.T3_eq; have c := G.final hD hn; omega
end Grid
end Sheets
