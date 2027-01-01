import Counts
/- 5.7 (`dl_odd`), 5.8 (`nx_ok`) and 6 (`mm_odd`) of FOUR-SHEETS.md. (AI-written, not read by a person.)
   Everything else is private, so that the names do not clash with those of the other parts. -/
open Lean Lean.Grind Std Spec Energy
open Cert hiding dot lin
open Plane
universe w
namespace Sheets
open Coch hiding d
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
namespace Grid
variable (G : Grid α)
/-! ## 5.7 -/
/-- where the functions su change, z is near x and b is not an end, or z is far from x -/
private theorem su_far {D u} (h : ∀ c, Hit D u (dif (G.su c))) {x} (hx : Cube D u x) :
    (∀ c, Bd (G.gu c x) (2 * G.a)) ∧ ((G.d (Z x) (X x) ≤ 6 * (G.C * G.a) ∧ x 9 ≠ 0 ∧ x 9 ≠ G.B) ∨ G.ρ < G.d (Z x) (X x)) := by
  have s := G.sm; have b := G.bt_bd (x 9); have B := (G.bt_sl (.co 9)).mono (show 1/2 * G.e ≤ 2 * G.e by grind)
  have b1 := fun u : V => (G.bt_bd (u 9)).mono (show G.ε ≤ 1 by grind)
  have k := fun c => G.small (G.dF_sl Z_pf X_pf B B.neg b1 (fun u => (b1 u).neg) c) (h c) hx
  exact ⟨k, (G.nf (b.mono (by grind)) (b.neg.mono (by grind)) k (by grind)).imp (fun h => ⟨h.1, G.bt_off (r := 3 * (G.C * G.a)) (by constructor <;> grind [Bd]) (by grind)⟩) id⟩
section
variable {N : Nat → Nat} {D : List Nat} {v : V}
private theorem su_const : Const N D v (fun u => G.nr (Z u) (X u)) (L3 G.su) := fun u _ H i hi => by
  have k := fun x (hx : Cube D u x) => (G.su_far (fun c => H _ (mem_L3 _ c)) hx).2.imp And.left id
  have hx : Cube D u (Coch.up i u) := Edge.up ⟨hi, rfl, .refl D u⟩
  exact (G.jump Z_pf X_pf hx (k _ hx) (k _ (.refl D u))).2
private theorem su_face (hN : ∀ i ∈ [4, 6, 9], N i = G.len 0 i) (hD : 6 ∈ D) : ∀ i ∈ [4, 6, 9], Face N D v (fun u => G.nr (Z u) (X u)) (L3 G.su) i := by
  have F : ∀ a ∈ L3 G.su, G.Fam PS a := all_L3 fun c => .sign G fun u z p q => ⟨by unfold gu; rw [q 8 (by omega), q 9 (by omega), G.Fc (p Z (by simp)), G.Fc (p X (by simp))], rfl⟩
  have M : G.Fam PS fun u => G.nr (Z u) (X u) := .nr G (by simp) (by simp)
  all_mem; all_mem at hN
  refine ⟨G.face07 (by omega) hN.1 (fun _ => hD) M F, G.face07 (by omega) hN.2.1 (by simp) M F, .inr (.inr fun E u _ _ e H => Classical.byContradiction fun n => ?_)⟩
  have := G.nr_1 n; have := G.sm; rw [hN.2.2, show G.len 0 9 = G.B from rfl] at e
  rcases (G.su_far (fun c => H _ (mem_L3 _ c)) (.refl E u)).2 with h | h
  · omega
  · grind
end
/-- the point x and the time can be moved -/
private theorem dl_move (l) (hl : l ∉ [4, 6, 9]) {v : V} (h : 0 ≤ v l) {y : Int} (hy : 0 ≤ y) : 2 ∣ G.Dl v - G.Dl (Coch.set l y v) := by
  have K : ∀ v : V, 0 ≤ v l → 2 ∣ G.Dl v - G.Dl (Coch.set l 0 v) := fun v h => by
    let N : Nat → Nat := fun i => if i = l then (v l).toNat else G.len 0 i
    have e : ∀ i ∈ [4, 6, 9], N i = G.len 0 i := fun i hi => ite_eq_right (by rintro rfl; exact hl hi)
    have H := homotopy_free (n := N) (D := [4, 6, 9]) (l := l) (v := v) (by simp at hl ⊢; omega) (G.su_face e (by simp)) G.su_const
    rw [sl_box (by decide) hl, sl_box (by decide) hl, show ((N l : Nat) : Int) = v l by simp only [N, if_pos]; omega, set_self, ← box_len e, ← box_len e] at H
    exact H
  have a := K v h; have b := K (Coch.set l y v) (by simpa [Coch.set] using hy)
  rw [show Coch.set l 0 (Coch.set l y v) = Coch.set l 0 v by funext k; simp only [Coch.set]; split <;> rfl] at b; omega
/-- At the point (K, n) and the time T: the signs of U3(z), U1(z) do not see b. Their product and the change of the third sign from b = 0 to B is not 0 at one z only. -/
private theorem dl_base {v : V} (h0 : v 0 = G.K) (h2 : v 2 = G.n) (h8 : v 8 = G.T) : 2 ∣ G.Dl v - 1 := by
  have o := OrderedRing.zero_lt_one (R := α); have s := G.sm; have K1 := G.K1; have n1 := G.n1
  let g0 : V → Int := sign (fun u => G.U (Z u) 0) fun _ => 0
  let g1 : V → Int := sign (fun u => (1 + G.bt (u 9)) * G.U (Z u) 1 - (1 - G.bt (u 9))) fun _ => 0
  let g2 : V → Int := fun u => if G.K ≤ u 4 then 0 else 1
  let M := [4, 6, 9]
  have E : ∀ x, x 0 = v 0 → x 2 = v 2 → x 8 = v 8 → G.su 0 x = g0 x ∧ G.su 1 x = g1 x ∧ G.su 2 x = g2 x := fun x p q r => by
    have X0 : X x = ((G.K : Int), (G.n : Int)) := by unfold X; rw [p, q, h0, h2]
    have b := G.bt_bd (x 9)
    have pr := fun y : α => OrderedRing.mul_pos (a := 1 + G.bt (x 9)) (b := y) (by grind [Bd])
    have w : ∀ c, G.gu c x = (1 + G.bt (x 9)) * G.U (Z x) c - (1 - G.bt (x 9)) * G.U (G.K, G.n) c := fun c => by unfold gu; rw [r, h8, G.F1, G.F1, X0]; grind
    have w0 := w 0; have w1 := w 1; have w2 := w 2; rw [G.xn] at w0; rw [G.yn] at w1; rw [G.U_mid] at w2; have P := G.pos (x 4) (x 6)
    refine ⟨?_, ?_, ?_⟩
    · have := pr (G.U (Z x) 0); have := pr (-G.U (Z x) 0); simp only [su, sign, w0, g0]; split <;> split <;> grind
    · simp only [su, sign, w1, g1]; grind
    · have := pr (G.U (Z x) 2); have := mul_nn (a := 1 + G.bt (x 9)) (b := -G.U (Z x) 2) (by grind [Bd]); simp only [su, sign, w2, g2]; unfold Z at *; split <;> split <;> grind
  have p := permute_free (L' := [G.su 2, G.su 0, G.su 1]) (n := G.len 0) (D := M) (v := v) (c := fun u => G.nr (Z u) (X u)) (L := L3 G.su)
    (.trans (.cons _ (.swap ..)) (.swap ..)) (by decide) (G.su_face (fun _ _ => rfl) (by simp [M])) G.su_const
  -- near(z, x) is 1 where the functions change
  have q : box (G.len 0) M (fun u => G.nr (Z u) (X u) * wd [G.su 2, G.su 0, G.su 1] M u) v = box (G.len 0) M (wd [g2, g0, g1] M) v := box_congr (by decide) fun u hu => by
    have k := fun x (hx : Cube M u x) i (hi : i ∉ M) => ((hx i).resolve_right fun k => hi k.1).trans ((hu i).2 hi)
    have e : wd [G.su 2, G.su 0, G.su 1] M u = wd [g2, g0, g1] M u := wd_eq (I := [(2 : Fin 3), 0, 1]) (g := fun | 0 => g0 | 1 => g1 | 2 => g2) (by decide) fun c _ x hx => by
      have := E x (k x hx 0 (by decide)) (k x hx 2 (by decide)) (k x hx 8 (by decide)); exact match c with | 0 => this.1 | 1 => this.2.1 | 2 => this.2.2
    rw [e]; by_cases w : wd [G.su 2, G.su 0, G.su 1] M u = 0
    · rw [← e, w]; simp
    have H := G.su_far (fun c => wd_ne (.top (by decide) u) w (G.su c) (by match c with | 0 | 1 | 2 => simp)) (.refl M u)
    have b := (G.bt_bd (u 9)).mono (show G.ε ≤ 2 * G.ε by grind)
    have := (G.pair b b.neg H.1).2 (.inr ((k u (.refl M u) 8 (by decide)).trans h8))
    rw [show G.nr (Z u) (X u) = 1 from ite_eq_left (by rcases H.2 with h | h <;> grind), Int.one_mul]
  have W := wall (n := G.len 0) (i := 4) (D := [6, 9]) (v := v) (K := G.K) (wd [g0, g1]) K1 (by simp only [len]; omega) (fun u => rfl : ∀ u, g2 u = if (G.K : Int) ≤ u 4 then 0 else 1) (by decide)
  have j := elim (n := G.len 0) (A := [g0]) (L := [g1]) (M := [6]) (F := [9]) (v := Coch.set 4 G.K v) (p := fun _ => 1) (q := fun _ => 1) (r := fun u => g1 (Coch.set 9 G.B u) - g1 (Coch.set 9 0 u))
    (by all_mem; exact free_of fun _ => rfl) (free_of fun _ => rfl) rfl (by decide) fun u _ => by simp only [Int.one_mul]; rw [box_tel]; exact ⟨0, by rw [show G.len 0 9 = G.B from rfl]; omega⟩
  let y : Int → V := fun p => Coch.set 6 p (Coch.set 4 G.K v)
  have A : ∀ p : Int, 0 ≤ p → p ≤ 4 * G.n → g0 (y p) = if G.n ≤ p ∧ p ≤ 3 * G.n then 0 else 1 := fun p b c => by
    have P := G.xpos G.K p (by omega) (by omega); have Q := G.xneg G.K p (by omega) (by omega)
    have R : p = G.n → G.U (G.K, p) 0 = 0 := fun k => k ▸ G.xn G.K; have S : p = 3 * G.n → G.U (G.K, p) 0 = 0 := fun k => k ▸ G.x3n G.K
    rw [show g0 (y p) = sign (fun _ : V => G.U (G.K, p) 0) (fun _ => 0) v from rfl]; unfold sign; grind
  have B : ∀ p, g1 (Coch.set 9 0 (y p)) = 0 ∧ (G.U (G.K, p) 1 = 1 → g1 (Coch.set 9 G.B (y p)) = 1) ∧ (G.U (G.K, p) 1 ≤ 0 → g1 (Coch.set 9 G.B (y p)) = 0) := fun p => by
    have b := unit_bd (G.unit (G.K, p)) 1; have := mul_nn (show 0 ≤ 1 - G.ε by grind) (show 0 ≤ 1 - G.U (G.K, p) 1 by grind [Bd])
    have := fun h => mul_nn (show 0 ≤ 1 + G.ε by grind) (show 0 ≤ -G.U (G.K, p) 1 from h)
    have e : ∀ b, g1 (Coch.set 9 b (y p)) = sign (fun _ : V => (1 + G.bt b) * G.U (G.K, p) 1 - (1 - G.bt b)) (fun _ => 0) v := fun _ => rfl
    rw [e, e, G.bt_0 (Int.le_refl _), G.bt_B (Int.le_refl _)]; unfold sign; dsimp only
    refine ⟨by grind, fun h => by rw [ite_eq_left (by grind)], fun h => by have := this (by grind); grind⟩
  have val : box (G.len 0) [6] (fun u => 1 * (g1 (Coch.set 9 G.B (ups [6] u)) - g1 (Coch.set 9 0 (ups [6] u))) * wd [g0] [6] u) (Coch.set 4 G.K v) = -1 := by
    have t : ∀ p : Int, 0 ≤ p → p < 4 * G.n → 1 * (g1 (Coch.set 9 G.B (ups [6] (y p))) - g1 (Coch.set 9 0 (ups [6] (y p)))) * wd [g0] [6] (y p) = if p = G.n - 1 then -1 else 0 := fun p a b => by
      rw [wd_single, show ups [6] (y p) = Coch.up 6 (y p) from rfl, up_set, show Coch.set 6 (p + 1) _ = y (p + 1) from rfl, (B _).1, A p a (by omega), A (p + 1) (by omega) (by omega)]
      by_cases k : p = G.n - 1
      · subst k; rw [(B _).2.1 (by rw [show (G.n : Int) - 1 + 1 = G.n by omega]; exact G.yn)]; grind
      by_cases k' : p = 3 * G.n
      · have := ds_le.1 (G.Us (x := (G.K, 3 * G.n + 1)) (y := (G.K, 3 * G.n)) (by unfold nb; dsimp only; omega)) 1; rw [G.y3n] at this
        subst k'; rw [(B _).2.2 (by grind [Bd]), ite_eq_right k]; simp
      · grind
    exact (sm_one (n := 4 * G.n) (k := (G.n : Int) - 1) (by omega) (by omega) fun p a b h => (t p a (by omega)).trans (ite_eq_right h)).trans ((t _ (by omega) (by omega)).trans (ite_eq_left rfl))
  rw [val] at j; rw [q] at p; exact (show ∀ a b c : Int, 2 ∣ a - b → b = (0 - 1) * c → 2 ∣ c - -1 → 2 ∣ a - 1 by omega) _ _ _ p W (by simpa using j)
/-- 5.7 -/
theorem dl_odd (v : V) : G.DlOdd v := fun h => by
  have pos : ∀ i (y : Int) (v : V) l, 0 ≤ y → 0 ≤ v l → 0 ≤ Coch.set i y v l := fun i y v l a b => by simp only [Coch.set]; split <;> first | exact a | exact b
  have a := G.dl_move 0 (by decide) (h 0) (y := G.K) (by omega)
  have b := G.dl_move 2 (v := Coch.set 0 G.K v) (by decide) (pos _ _ _ _ (by omega) (h 2)) (y := G.n) (by omega)
  have c := G.dl_move 8 (v := Coch.set 2 G.n (Coch.set 0 G.K v)) (by decide) (pos _ _ _ _ (by omega) (pos _ _ _ _ (by omega) (h 8))) (y := G.T) (by omega)
  have := G.dl_base (v := Coch.set 8 G.T (Coch.set 2 G.n (Coch.set 0 G.K v))) rfl rfl rfl; omega
/-! ## 5.8 -/
/-- the distance to the reflected point -/
private theorem d_rf {x : Gp} {r : α} (h : 0 ≤ r) : G.d x (G.rf x) ≤ r ↔ Bd (2 * G.U x 2) r := by
  have e : ∀ c, _ := fun c => congrFun (G.ref x.1 x.2) c
  refine ds_le.trans ⟨fun k => bdt (k 2) (by show _ = G.U x 2 - G.U (2 * G.K - x.1, x.2) 2; rw [e]; grind) (Std.le_refl _), fun k c => ?_⟩
  show Bd (G.U x c - G.U (2 * G.K - x.1, x.2) c) r; rw [e]
  match c with | 0 | 1 => exact .z h | 2 => exact bdt k (by dsimp only; grind) (Std.le_refl _)
/-- [ky ≥ K]: 1 on the lower half -/
private def low1 (u : V) : Int := if G.K ≤ u 1 then 1 else 0
private theorem f2_small {D u} (h : Hit D u (dif G.f2)) : Bd (G.U (X u) 1 - G.U (Y u) 1) (2 * G.a) := G.small (G.dU_sl X_pf Y_pf 1) h (.refl D u)
/-- the masks, where e and f2 change: y is near x, or near the reflection of x -/
private theorem nx_mask {u : V} {D} (h : Hit D u (dif (G.f 9))) (k : Hit D u (dif G.f2)) : (G.d (X u) (G.rf (X u)) ≤ 6 * (G.C * G.a) → G.mu (X u) (Y u) = 0) ∧
    (G.ρ < G.d (X u) (G.rf (X u)) → G.mu (X u) (Y u) * G.f 10 u = G.lo u * G.low1 u) := by
  have p : Bd (G.U (X u) 0 - G.U (Y u) 0) (2 * G.a) := G.f_small h (.refl D u)
  have q := G.f2_small k; have s := G.sm
  have near : ∀ {r}, 2 * G.a ≤ r → Bd (G.U (X u) 2 - G.U (Y u) 2) r → G.d (X u) (Y u) ≤ r := fun l h => ds_le.2 fun c => match c with | 0 => p.mono l | 1 => q.mono l | 2 => h
  have far := ds_le.1 (Std.le_refl (G.d (X u) (Y u))) 2
  have D := G.d_rf (x := X u) (r := 6 * (G.C * G.a)) (by grind); have D' := G.d_rf (x := X u) (r := G.ρ) (by grind)
  have P : u 0 < G.K ↔ 0 < G.U (X u) 2 := (G.pos (u 0) (u 2)).symm; have Q : G.K ≤ u 1 ↔ ¬0 < G.U (Y u) 2 := by have := G.pos (u 1) (u 3); unfold Y; rw [this]; omega
  have T := G.two_unit (r := G.ρ / 4) (s := G.ρ / 10) p q (by grind) (by grind)
  have mu0 : ∀ {r}, r < G.ρ / 2 → G.d (X u) (Y u) ≤ r → G.mu (X u) (Y u) = 0 := fun a b => ite_eq_right (by grind)
  refine ⟨fun l => ?_, fun l => ?_⟩
  · have := D.1 l; rcases T with h | h
    · exact mu0 (by grind) (near (by grind) h)
    · exact mu0 (r := G.ρ / 4) (by grind) (near (by grind) (by constructor <;> grind [Bd]))
  have n := mt D'.2 (by grind); unfold lo low1
  rcases T with h | h
  · rw [mu0 (by grind) (near (by grind) h)]; split <;> split <;> grind [Bd]
  · rw [show G.mu (X u) (Y u) = 1 from ite_eq_left (by grind [Bd]), Int.one_mul]; unfold Grid.f Coch.sign
    rw [show G.gf 10 u = G.U (X u) 2 - G.U (Y u) 2 from rfl]; grind [Bd]
/-- Stokes: the sum over the lower half is a sum over the equator -/
private theorem nx_line (v : V) : box (G.len 0) [1, 3] (fun u => G.low1 u * wd [G.f 9, G.f2] [1, 3] u) v = -box (G.len 0) [3] (fun u => G.f 9 u * wd [G.f2] [3] u) (Coch.set 1 G.K v) := by
  have K1 := G.K1
  have F : G.Fam PS G.f2 := .sign G fun u z p _ => ⟨by rw [G.Uc (p X (by simp)), G.Uc (p Y (by simp))], G.O_c (p X (by simp)) (p Y (by simp))⟩
  have L : G.Fam PS G.low1 := fun u z p _ => by
    have k := p Y (by simp); have e : (G.K : Int) ≤ u 1 ↔ (G.K : Int) ≤ z 1 := by unfold cn can Y at k; grind
    unfold low1; simp only [e]
  have H := closed_box (n := G.len 0) (D := [1, 3]) (v := v) (c := fun u => G.low1 u * G.f 9 u) (C := [G.f2].map dif) (by decide) fun i hi =>
    (G.face07 (by revert i; decide) rfl (by revert i; decide) (.mul G L (G.fam_f 9)) (by simp [F])).wd
  have W := wall (n := G.len 0) (i := 1) (D := [3]) (v := v) (fun E u => G.f 9 u * wd [G.f2] E u) K1 (by simp only [len]; omega)
    (fun _ => rfl : ∀ u, G.low1 u = if (G.K : Int) ≤ u 1 then 1 else 0) (by decide)
  rw [show (fun E u => G.low1 u * G.f 9 u * cups ([G.f2].map dif) E u) = fun E u => G.low1 u * (G.f 9 u * wd [G.f2] E u) from funext fun _ => funext fun _ => Int.mul_assoc ..,
    funext (d_mul G.low1 _ _), box_add, W, show Coch.d (fun E u => G.f 9 u * wd [G.f2] E u) [1, 3] = wd [G.f 9, G.f2] [1, 3] from funext fun u => by rw [d_mul, d_wd]; simp [wd_cons (G.f 9)]] at H
  omega
private theorem sq_bd {x r : α} (r0 : 0 ≤ r) (h : x * x ≤ r * r) : Bd x r := by
  constructor <;> refine Classical.byContradiction fun n => ?_
  · have := OrderedRing.mul_pos (show 0 < -x - r by grind) (show 0 < r - x by grind); grind
  · have := OrderedRing.mul_pos (show 0 < x - r by grind) (show 0 < r + x by grind); grind
/-- the sum over the equator, for x in the upper half and not near the equator: where f2 changes, e is 1 on the half U1(y) < 0 and 0 on the other, so the sum telescopes -/
private theorem equator {v : V} (h : G.ρ < G.d (X v) (G.rf (X v))) (h1 : v 1 = G.K) : box (G.len 0) [3] (fun u => G.f 9 u * wd [G.f2] [3] u) v = 1 := by
  have K1 := G.K1; have n1 := G.n1; have s := G.sm
  let y : Int → V := fun p => Coch.set 3 p v
  have Yy : ∀ p, Y (y p) = ((G.K : Int), p) := fun p => by unfold Y; rw [← h1]; rfl
  have ux := G.unit (X v); unfold Spec.dot at ux
  have big : G.ρ * G.ρ < 4 * (G.U (X v) 2 * G.U (X v) 2) := by
    have := mt (G.d_rf (lle s.1.2.2.2.2.1)).2 (show ¬G.d (X v) (G.rf (X v)) ≤ G.ρ by grind)
    have := mt (sq_bd (lle s.1.2.2.2.2.1)) this; grind
  have sq0 := OrderedRing.sq_nonneg (a := G.U (X v) 0)
  let cl : Int → Int := fun p => if p < G.n then G.n else if 3 * G.n < p then 3 * G.n else p
  have term : ∀ p : Int, 0 ≤ p → p < 4 * G.n → G.f 9 (y p) * wd [G.f2] [3] (y p) = G.f2 (y (cl (p + 1))) - G.f2 (y (cl p)) := fun p p0 p4 => by
    rw [wd_single, show Coch.up 3 (y p) = y (p + 1) from up_set ..]
    have c : (G.n ≤ p ∧ p < 3 * G.n → cl (p + 1) = p + 1 ∧ cl p = p) ∧ (¬(G.n ≤ p ∧ p < 3 * G.n) → cl (p + 1) = cl p) := by dsimp only [cl]; constructor <;> intro <;> split <;> split <;> grind
    by_cases z : G.f2 (y (p + 1)) - G.f2 (y p) = 0
    · rw [z, Int.mul_zero]; by_cases k : G.n ≤ p ∧ p < 3 * G.n
      · rw [(c.1 k).1, (c.1 k).2, z]
      · rw [c.2 k, Int.sub_self]
    have q := G.f2_small (D := [3]) (u := y p) ⟨3, y p, ⟨by simp, rfl, .refl _ _⟩, by unfold dif; rw [show Coch.up 3 (y p) = y (p + 1) from up_set ..]; exact z⟩
    rw [show X (y p) = X v from rfl, Yy] at q
    have uy := G.unit (G.K, p); unfold Spec.dot at uy; rw [G.U_mid p] at uy
    have b := q.mul ((unit_bd (G.unit (X v)) 1).add (unit_bd (G.unit (G.K, p)) 1))
    have lt : G.U (X v) 0 * G.U (X v) 0 < G.U (G.K, p) 0 * G.U (G.K, p) 0 := by grind [Bd]
    have ev : G.f 9 (y p) = sign (fun _ : V => G.U (X v) 0 - G.U (G.K, p) 0) (fun _ => G.O (X v) (G.K, p)) v := by rw [← Yy]; rfl
    unfold Coch.sign at ev; rw [ev]
    by_cases k : G.n ≤ p ∧ p < 3 * G.n
    · have neg := G.xneg G.K p (by omega) (by omega)
      have ne : p ≠ G.n := by rintro rfl; rw [G.xn] at lt; grind
      have := sq_bd (x := G.U (X v) 0) (r := -G.U (G.K, p) 0) (by grind) (by grind)
      rw [ite_eq_left (by grind [Bd]), (c.1 k).1, (c.1 k).2, Int.one_mul]
    · have ps := G.xpos G.K p (by omega) (by omega)
      have ne : p ≠ 3 * G.n := by rintro rfl; rw [G.x3n] at lt; grind
      have := sq_bd (x := G.U (X v) 0) (r := G.U (G.K, p) 0) (by grind) (by grind)
      rw [ite_eq_right (by grind [Bd]), ite_eq_left (by grind [Bd]), c.2 k]; omega
  have f0 : G.f2 (y G.n) = 0 ∧ G.f2 (y (3 * G.n)) = 1 := by
    have b := unit_bd (G.unit (X v)) 1; have := G.yn; have := G.y3n
    have r : 0 < G.ρ * G.ρ := OrderedRing.mul_pos s.1.2.2.2.2.1 s.1.2.2.2.2.1
    have ne : G.U (X v) 1 ≠ 1 ∧ G.U (X v) 1 ≠ -1 := by constructor <;> intro e <;> rw [e] at ux <;> grind
    have e : ∀ p, G.f2 (y p) = sign (fun _ : V => G.U (X v) 1 - G.U (G.K, p) 1) (fun _ => G.O (X v) (G.K, p)) v := fun p => by rw [← Yy]; rfl
    rw [e, e]; unfold Coch.sign; dsimp only; constructor <;> grind [Bd]
  refine (sm_congr (n := 4 * G.n) fun p a b => term p a (by omega)).trans ((sm_tel _ fun p => G.f2 (y (cl p))).trans ?_)
  rw [show cl (4 * G.n : Nat) = 3 * G.n by dsimp only [cl]; split <;> grind, show cl 0 = G.n from ite_eq_left (by omega), f0.1, f0.2]; rfl
/-- 5.8 -/
theorem nx_ok (v : V) : G.NxOk v := fun H => by
  have s := G.sm
  have X0 : ∀ u, In (G.len 0) [1, 3] v u → X u = X v ∧ u 0 = v 0 := fun u hu => ⟨by unfold X; rw [(hu 0).2 (by decide), (hu 2).2 (by decide)], (hu 0).2 (by decide)⟩
  have hit := fun u => wd_ne (L := [G.f 9, G.f2]) (.top (D := [1, 3]) (by decide) u)
  have z4 : Bd (0 : α) (4 * G.ε) := Bd.zero.mono (by grind)
  rcases G.nf z4 z4 H (s := 6 * (G.C * G.a)) (by grind) with ⟨h, _⟩ | h
  · have m : G.mu (X v) (G.rf (X v)) = 0 := ite_eq_right (by grind)
    have : G.nx v = 0 := box_zero (by decide) fun u hu => by
      by_cases k : wd [G.f 9, G.f2] [1, 3] u = 0
      · rw [k, Int.mul_zero]
      rw [(G.nx_mask (hit u k _ (by simp)) (hit u k _ (by simp))).1 (by rw [(X0 u hu).1]; exact h)]; simp
    rw [this, m]; simp
  have ne : v 0 ≠ G.K := fun e => by
    have : G.rf (X v) = X v := by unfold rf X; rw [e, show 2 * (G.K : Int) - G.K = G.K by omega]
    rw [this, G.d_0 rfl] at h; grind
  have : G.nx v = G.lo v * box (G.len 0) [1, 3] (fun u => G.low1 u * wd [G.f 9, G.f2] [1, 3] u) v := by
    rw [← box_mul]; refine box_congr (by decide) fun u hu => ?_
    by_cases k : wd [G.f 9, G.f2] [1, 3] u = 0
    · rw [k]; simp
    rw [(G.nx_mask (hit u k _ (by simp)) (hit u k _ (by simp))).2 (by rw [(X0 u hu).1]; exact h), Int.mul_assoc]; congr 1; unfold lo; rw [(X0 u hu).2]
  rw [this, show G.mu (X v) (G.rf (X v)) = 1 from ite_eq_left (by grind), G.nx_line, G.equator (v := Coch.set 1 G.K v) h rfl]; unfold lo; split <;> split <;> omega
/-! ## 6 -/
/-- opposite points are far -/
private theorem mu_op (x : Gp) : G.mu x (G.op x) = 1 := ite_eq_left (Classical.byContradiction fun n => by
  have s := G.sm
  have b : ∀ c, Bd (G.U x c) (1/2) := fun c => by
    have h := ds_le.1 (Std.le_refl (G.d x (G.op x))) c; rw [show G.U (G.op x) c = _ from G.anti x.1 x.2 c] at h; constructor <;> grind [Bd]
  have p := (b 0).mul (b 0); have q := (b 1).mul (b 1); have r := (b 2).mul (b 2); have e := G.unit x; unfold Spec.dot at e; grind [Bd])
/-- exchange of the two points -/
private theorem al2_swap {P Q : V → Gp} {u u' : V} {c} (h8 : u' 8 = u 8) (h : G.cn (P u') = G.cn (Q u)) (k : G.cn (Q u') = G.cn (P u)) (ne : G.cn (P u) ≠ G.cn (Q u)) :
    G.al2 P Q c u' = 1 - G.al2 P Q c u :=
  sign_neg (by rw [h8, G.Fc h, G.Fc k]; grind) fun _ => by rw [h8, G.Ot_c h k, G.Ot_neg ne]
private theorem fam_al2 (P Q : V → Gp) (c) : G.Fam [P, Q] (G.al2 P Q c) := .sign G fun u z p q =>
  have p1 := p P (by simp); have p2 := p Q (by simp); by rw [q 8 (by omega), G.Fc p1, G.Fc p2]; exact ⟨rfl, G.Ot_c p1 p2⟩
/-- mask and functions see the points only on the cube -/
private theorem al2_wd {P Q P' Q' : V → Gp} {u : V} (h : ∀ x, Cube [0, 2, 8] u x → P x = P' x ∧ Q x = Q' x) :
    G.mu (P u) (Q u) * wd (L3 (G.al2 P Q)) [0, 2, 8] u = G.mu (P' u) (Q' u) * wd (L3 (G.al2 P' Q')) [0, 2, 8] u := by
  rw [(h u (.refl _ u)).1, (h u (.refl _ u)).2]; congr 1
  exact wd_eq (I := [0, 1, 2]) (f := G.al2 P Q) (g := G.al2 P' Q') (by decide) fun c _ x hx => by
    show G.al2 (fun _ => P x) (fun _ => Q x) c x = _; rw [(h x hx).1, (h x hx).2]; rfl
/-- the two points of 6.1: j = u 0, p = u 2, s = u 11 -/
private def P6 (u : V) : Gp := (if u 0 ≤ G.K then u 0 else 2 * G.K - u 0, u 2)
private def Q6 (u : V) : Gp := (2 * G.K - u 0, u 2 + u 11)
private noncomputable def I6 (u : V) : Int := G.mu (G.P6 u) (G.Q6 u) * wd (L3 (G.al2 G.P6 G.Q6)) [0, 2, 8] u
private theorem P6_pf : Pf G.P6 :=
  .mk (fun D v x y a b => by have := cube_1 a b 0; have := cube_1 b a 0; split <;> split <;> omega) fun D v x y a b => by have := cube_1 a b 2; omega
private theorem Q6_pf : Pf G.Q6 :=
  .mk (fun D v x y a b => by have := cube_1 b a 0; omega) fun D v x y a b => by have := cube_1 a b 2; have := cube_1 a b 11; omega
/-- 6.1 -/
private theorem join6 : 2 ∣ box (G.len 0) [0, 2, 8] G.I6 (Coch.set 11 (2 * G.n : Nat) (zb 0)) - box (G.len 0) [0, 2, 8] G.I6 (zb 0) := by
  have M : G.Fam [G.P6, G.Q6] fun u => G.mu (G.P6 u) (G.Q6 u) := .mu G (by simp) (by simp)
  have F : ∀ a ∈ L3 (G.al2 G.P6 G.Q6), G.Fam [G.P6, G.Q6] a := all_L3 (G.fam_al2 _ _)
  have S := fun {D u x} (H : ∀ a ∈ L3 (G.al2 G.P6 G.Q6), Hit D u (dif a)) (hx : Cube D u x) =>
    G.sep G.P6_pf G.Q6_pf (fun y hy => (G.al2_sep G.P6_pf G.Q6_pf (fun c => H _ (mem_L3 _ c)) hy).2) hx
  have per : ∀ R ∈ [G.P6, G.Q6], ∀ u, G.cn (R (Coch.set 2 (4 * G.n : Nat) u)) = G.cn (R (Coch.set 2 0 u)) := by
    all_mem; refine ⟨fun u => can_p _, fun u => ?_⟩
    show can _ _ (2 * (G.K : Int) - u 0, ((4 * G.n : Nat) : Int) + u 11) = can _ _ (2 * (G.K : Int) - u 0, 0 + u 11)
    rw [show ((4 * G.n : Nat) : Int) + u 11 = 0 + u 11 + 4 * G.n by omega]; exact can_add ..
  have H := homotopy_free (n := G.len (2 * G.n)) (D := [0, 2, 8]) (l := 11) (v := zb 0) (L := L3 (G.al2 G.P6 G.Q6)) (c := fun u => G.mu (G.P6 u) (G.Q6 u)) (by decide) (by
    all_mem; refine ⟨.inr (.inl ⟨2, by simp, by decide, fun a ha => (F a ha).pole G (by omega) ?_⟩), .inl ⟨M.per G (by omega) per, fun a ha => (F a ha).per G (by omega) per⟩,
      .inr (.inr fun E u _ _ e H => Classical.byContradiction fun n => have k := (S H (.refl E u)).2 n; e.elim k.1 k.2)⟩
    have K1 := G.K1; have l : ((G.len (2 * G.n) 0 : Nat) : Int) = 2 * G.K := by simp [len]
    all_mem; rw [l]; constructor <;> intro y hy x u <;> refine can_k (K := G.K) ?_ _ _ <;> rw [show Coch.set 2 x (Coch.set 0 y u) 0 = y from rfl] <;> omega)
    fun u _ H i hi => (S H (Edge.up ⟨hi, rfl, .refl _ u⟩)).1
  rw [sl_box (by decide) (by decide), sl_box (by decide) (by decide), show Coch.set 11 0 (zb 0) = zb 0 from set_self 11 (zb 0)] at H
  exact H
/-- s = 0 -/
private theorem start6 : box (G.len 0) [0, 2, 8] G.I6 (zb 0) = G.MM := box_congr (by decide) fun u hu => by
  have h11 : u 11 = 0 := (hu 11).2 (by decide)
  by_cases a : u 0 < G.K
  · rw [show G.lo u = 1 from ite_eq_left a, Int.mul_one]
    exact G.al2_wd (P' := X) (Q' := fun u => G.rf (X u)) fun x hx => by
      have := hx 0; have := (hx 11).resolve_right (by simp); unfold P6 Q6 rf X; rw [ite_eq_left (by omega)]; exact ⟨rfl, by congr 1; omega⟩
  · have : G.P6 u = G.Q6 u := by unfold P6 Q6; rw [h11]; congr 1 <;> grind
    unfold I6; rw [show G.lo u = 0 from ite_eq_right a, show G.mu (G.P6 u) (G.Q6 u) = 0 from ite_eq_right (by rw [this, G.d_0 rfl]; have := G.sm; grind)]; simp
/-- s = half a turn: the sum over j ≥ K is 0, x and y are exchanged by half a turn -/
private theorem rest6 : box (hf (G.len 0) 0 G.K) [0, 2, 8] (fun u => G.I6 (sh 0 G.K u)) (Coch.set 11 (2 * G.n : Nat) (zb 0)) = 0 := by
  rw [box_perm (E := [2, 0, 8]) (.swap ..) _ (by decide), box_half (M := 2 * G.n) (by simp [hf, len]; omega) (by decide), ← box_add]
  refine box_zero (by decide) fun u hu => ?_
  have h0 : 0 ≤ u 0 := ((hu 0).1 (by simp)).1; have h11 : u 11 = 2 * G.n := ((hu 11).2 (by decide)).trans (by simp [Coch.set])
  let J := sh 0 G.K; let J' : V → V := fun x => sh 0 G.K (sh 2 (2 * G.n : Nat) x)
  have e : ∀ x, Cube [0, 2, 8] u x → G.cn (G.P6 (J' x)) = G.cn (G.Q6 (J x)) ∧ G.cn (G.Q6 (J' x)) = G.cn (G.P6 (J x)) := fun x hx => by
    have := hx 0; have := (hx 11).resolve_right (by simp)
    have p : ∀ y : V, 0 ≤ y 0 → G.P6 (J y) = (G.K - y 0, y 2) ∧ G.Q6 (J y) = (G.K - y 0, y 2 + y 11) := fun y h => by
      unfold P6 Q6; rw [show J y 0 = y 0 + G.K from rfl, show J y 2 = y 2 from rfl, show J y 11 = y 11 from rfl]; constructor <;> congr 1 <;> grind
    rw [(p x (by omega)).1, (p x (by omega)).2, (p (sh 2 (2 * G.n : Nat) x) (show 0 ≤ x 0 by omega)).1, (p (sh 2 (2 * G.n : Nat) x) (show 0 ≤ x 0 by omega)).2]
    show can _ _ (G.K - x 0, x 2 + (2 * G.n : Nat)) = _ ∧ can _ _ (G.K - x 0, x 2 + (2 * G.n : Nat) + x 11) = _
    rw [show x 2 + ((2 * G.n : Nat) : Int) + x 11 = x 2 + 4 * G.n by omega, show x 11 = (2 * G.n : Nat) by omega]; exact ⟨rfl, can_add ..⟩
  show G.I6 (J u) + G.I6 (J' u) = 0
  have m : G.mu (G.P6 (J' u)) (G.Q6 (J' u)) = G.mu (G.P6 (J u)) (G.Q6 (J u)) := by
    have k := e u (.refl _ u); rw [G.mu_comm (G.P6 (J u))]; unfold mu d; rw [G.Uc k.1, G.Uc k.2]
  unfold I6; rw [m]; by_cases z : G.mu (G.P6 (J u)) (G.Q6 (J u)) = 0
  · rw [z]; simp
  have c : ∀ i ∈ [0, 2, 8], ∀ x, J (Coch.up i x) = Coch.up i (J x) ∧ J' (Coch.up i x) = Coch.up i (J' x) := fun i _ x => ⟨sh_up .., by simp only [J', sh_up]⟩
  have w := wd_flip (D := [0, 2, 8]) (u := u) (L := L3 (G.al2 G.P6 G.Q6)) (J := J') (J' := J) (by decide) (fun i h x => (c i h x).2) (fun i h x => (c i h x).1)
    (all_L3 fun _ x hx => G.al2_swap rfl (e x hx).1 (e x hx).2 (G.far_ne G.P6_pf G.Q6_pf z (u := J u) (x := J x) fun i => by
      by_cases k : i = 0
      · subst k; exact (hx 0).imp (fun h => congrArg (· + (G.K : Int)) h) fun h => ⟨h.1, show x 0 + (G.K : Int) = u 0 + G.K + 1 by omega⟩
      · simpa [J, sh, Coch.set, k] using hx i))
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at w
  rw [w]; grind
/-- opposite points: `odd_end` -/
private theorem odd6 (v : V) : box (hf (G.len 0) 0 G.K) [0, 2, 8] (wd (L3 (G.al2 X fun u => G.op (X u))) [0, 2, 8]) v % 2 = 1 := by
  have K1 := G.K1; have T1 := G.T1; have F := G.fam_al2 X fun u => G.op (X u)
  refine odd_end (M := 2 * G.n) (by decide) (by simp [hf, len]; omega) (all_L3 fun c => (F c).per G (by omega) ?_) (all_L3 fun c x u => F c _ _ ?_ fun j hj => ?_)
    (all_L3 fun c u => sign_neg ?_ fun _ => ?_) (all_L3 fun c u h => ?_)
  · rw [show hf (G.len 0) 0 G.K 2 = 4 * G.n from rfl]; all_mem; refine ⟨fun u => can_p _, fun u => ?_⟩
    show can _ _ (2 * (G.K : Int) - u 0, ((4 * G.n : Nat) : Int) + 2 * G.n) = can _ _ (2 * (G.K : Int) - u 0, 0 + 2 * G.n)
    rw [show ((4 * G.n : Nat) : Int) + 2 * G.n = 0 + 2 * G.n + 4 * G.n by omega]; exact can_add ..
  · all_mem; exact ⟨can_k (.inl rfl) _ _, can_k (K := G.K) (.inr (show 2 * (G.K : Int) - 0 = _ by omega)) _ _⟩
  · simp only [Coch.set]; rw [ite_eq_right (by omega)]
  · show G.F G.T 0 (X u) c - G.F G.T 0 (G.op (X u)) c = -(G.F 0 0 (X u) c - G.F 0 0 (G.op (X u)) c)
    rw [G.F1, G.F1, G.F0, G.F0]; grind
  · show G.Ot G.T (X u) (G.op (X u)) = 1 - G.Ot 0 (X u) (G.op (X u))
    unfold Ot; rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  · have e : X (sh 2 (2 * G.n : Nat) u) = G.op (X u) := by
      show (u 0, u 2 + ((2 * G.n : Nat) : Int)) = (2 * (G.K : Int) - u 0, u 2 + 2 * G.n)
      have : u 0 = G.K := h; congr 1 <;> omega
    exact G.al2_swap rfl (by rw [e]) (by rw [e]; exact G.op_op _) (G.far_ne (D := []) X_pf (Q := fun u => G.op (X u)) (fun _ _ _ _ a b => by
      have := X_pf _ _ _ _ a b; unfold nb op at *; dsimp only; omega) (by rw [G.mu_op]; decide) (.refl _ u))
/-- 6 -/
theorem mm_odd : 2 ∣ G.MM - 1 := by
  have H := G.join6; rw [G.start6, box_half (M := G.K) (by simp only [len]; omega) (by decide), G.rest6] at H
  have S := G.odd6 (Coch.set 11 (2 * G.n : Nat) (zb 0))
  rw [← box_congr (f := G.I6) (by decide) fun u hu => ?_] at S
  · omega
  have a : u 0 < G.K := ((hu 0).1 (by simp)).2
  have h11 : u 11 = 2 * G.n := ((hu 11).2 (by decide)).trans (by simp [Coch.set])
  refine (G.al2_wd (P' := X) (Q' := fun u => G.op (X u)) fun x hx => ?_).trans (by rw [G.mu_op, Int.one_mul])
  have := hx 0; have := (hx 11).resolve_right (by simp); unfold P6 Q6 op X; rw [ite_eq_left (by omega)]; exact ⟨rfl, by congr 1; omega⟩
end Grid
end Sheets
