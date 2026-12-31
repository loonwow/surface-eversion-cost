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
/-! ## General lemmas -/
/-- a product sees its functions only on the cube -/
private theorem wd_eq {ι} {I : List ι} {f g : ι → V → Int} {D u} (nd : D.Nodup) (h : ∀ i ∈ I, ∀ x, Cube D u x → f i x = g i x) : wd (I.map f) D u = wd (I.map g) D u := by
  have := Tr.wd (θ := id) (J := id) I (f := g) (g := f) (ε := fun _ => 1) (D := D) (v := u) (fun _ _ _ => rfl) (fun i hi x hx => by simp [Rel, h i hi x hx]) D u (.top nd u)
  have e : ∀ L : List ι, (L.map fun _ => (1 : Int)).prod = 1 := fun L => by induction L <;> simp_all
  rw [List.map_id, e, Int.one_mul] at this; exact this
private theorem wd_1 (b l u) : wd [b] [l] u = dif b l u := by simp [wd, cups, cup, alt, one]
private theorem wd_2 (a b i j u) : wd [a, b] [i, j] u = dif a i u * dif b j (Coch.up i u) - dif a j u * dif b i (Coch.up j u) := by
  rw [wd_cons]; simp only [cup, alt, wd_1]; omega
private theorem sm_one {n : Nat} {f : Int → Int} {k : Int} (h0 : 0 ≤ k) (h1 : k < n) (h : ∀ x : Int, 0 ≤ x → x < n → x ≠ k → f x = 0) : sm n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sm]; by_cases e : k = n
    · have := sm_mul n 0 fun _ => 0
      rw [sm_congr (g := fun _ => 0 * 0) fun x a b => by rw [h x a (by omega) (by omega)]; rfl, this, e]; omega
    · rw [ih (by omega) fun x a b => h x a (by omega), h n (by omega) (by omega) (by omega)]; omega
/-- lengths matter only in the directions of the sum -/
private theorem box_len {n m : Nat → Nat} {D : List Nat} {f : V → Int} {v} (h : ∀ i ∈ D, m i = n i) : box n D f v = box m D f v := by
  have := box_map (n := n) (m := m) (D := D) (θ := id) (J := id) (f := f) (v := v) fun k hk => ⟨h k hk, fun _ _ => rfl⟩
  simpa using this
open Classical in
/-- [y > 0] -/
private noncomputable def ps1 (y : α) : Int := if 0 < y then 1 else 0
namespace Grid
variable (G : Grid α)
/-- the difference of two moving points of the surface is slow -/
private theorem dF_sl {P Q : V → Gp} (hP : Pf P) (hQ : Pf Q) {β β' : V → α} (h : Sl (2 * G.e) β) (h' : Sl (2 * G.e) β') (hb : ∀ u, Bd (β u) 1) (hb' : ∀ u, Bd (β' u) 1) (c) :
    Sl G.a fun u => G.F (u 8) (β u) (P u) c - G.F (u 8) (β' u) (Q u) c :=
  ((G.F_sl hP (.co 8) h hb c).sub (G.F_sl hQ (.co 8) h' hb' c)).mono (by have := G.sm; have := G.e0; grind)
/-! ## 5.7 -/
private theorem bt1 (b) : Bd (G.bt b) 1 := (G.bt_bd b).mono (by have := G.ε1; have := G.ρ1; grind)
private theorem su_small {D u} {c} (h : Hit D u (dif (G.su c))) {x} (hx : Cube D u x) : Bd (G.gu c x) (2 * G.a) :=
  support (sign_ok (lle G.a0) _ _) (G.dF_sl Z_pf X_pf ((G.bt_sl (.co 9)).mono G.εe) ((G.bt_sl (.co 9)).mono G.εe).neg (fun u => G.bt1 _) (fun u => (G.bt1 _).neg) c D u) h x hx
private theorem su_far {D u} (h : ∀ c, Hit D u (dif (G.su c))) {x} (hx : Cube D u x) :
    (G.d (Z x) (X x) ≤ 4 * (G.C * G.a) ∧ x 9 ≠ 0 ∧ x 9 ≠ G.B) ∨ G.ρ < G.d (Z x) (X x) := by
  have s := G.sm; have a0 := G.a0; have e0 := G.ε0; have b := G.bt_bd (x 9)
  refine (G.nf (b.mono (by grind)) (b.neg.mono (by grind)) fun c => G.su_small (h c) hx).imp (fun ⟨p, q⟩ => ⟨by grind, ?_, ?_⟩) id <;> intro e <;> rw [e] at q
  · rw [G.bt_0 (Int.le_refl _)] at q; grind [Bd]
  · rw [G.bt_B (Int.le_refl _)] at q; grind [Bd]
private theorem fam_su (c) : G.Fam PS (G.su c) := .sign G (fun u z p q => by
  have t := q 8 (by omega); have b := q 9 (by omega); unfold gu; rw [t, b, G.Fc (p Z (by simp)), G.Fc (p X (by simp))]) (.cst G 0)
section
variable {N : Nat → Nat} {D : List Nat} {v : V} {L : List (V → Int)}
private theorem su_const (hL : ∀ c, G.su c ∈ L) : Const N D v (fun u => G.nr (Z u) (X u)) L := fun u _ H i hi => by
  have k := fun x (hx : Cube D u x) => (G.su_far (fun c => H _ (hL c)) hx).imp And.left id
  have hx : Cube D u (Coch.up i u) := Edge.up ⟨hi, rfl, .refl D u⟩
  exact (G.jump Z_pf X_pf hx (k _ hx) (k _ (.refl D u))).2
private theorem su_face (h4 : N 4 = G.len 0 4) (h6 : N 6 = G.len 0 6) (h9 : N 9 = G.B) (hD : 6 ∈ D) (hL : ∀ c, G.su c ∈ L) (hF : ∀ a ∈ L, G.Fam PS a) :
    ∀ i ∈ [4, 6, 9], Face N D v (fun u => G.nr (Z u) (X u)) L i := by
  have F := G.fam_su; have M : G.Fam PS fun u => G.nr (Z u) (X u) := .nr G (by simp) (by simp)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨G.face07 (by omega) h4 (fun _ => hD) M hF, G.face07 (by omega) h6 (by simp) M hF, .inr (.inr fun E u _ _ e H => Classical.byContradiction fun n => ?_)⟩
  have := G.nr_1 n; have := G.ρ0
  rcases G.su_far (fun c => H _ (hL c)) (.refl E u) with h | h
  · rw [h9] at e; omega
  · grind
end
private theorem su_mem {c} : G.su c ∈ [G.su 0, G.su 1, G.su 2] := by match c with | 0 | 1 | 2 => simp
private theorem su_fam : ∀ a ∈ [G.su 0, G.su 1, G.su 2], G.Fam PS a := by simp [G.fam_su]
/-- the point x and the time can be moved -/
private theorem dl_move {l} (hl : l ∉ [4, 6, 9]) {v : V} (h : 0 ≤ v l) : 2 ∣ G.Dl v - G.Dl (Coch.set l 0 v) := by
  let N : Nat → Nat := fun i => if i = l then (v l).toNat else G.len 0 i
  have e : ∀ i, i ∈ [4, 6, 9] → N i = G.len 0 i := fun i hi => ite_eq_right (by rintro rfl; exact hl hi)
  have H := homotopy_free (n := N) (D := [4, 6, 9]) (l := l) (v := v) (by simp at hl ⊢; omega)
    (G.su_face (e 4 (by simp)) (e 6 (by simp)) (e 9 (by simp)) (by simp) (fun c => G.su_mem) G.su_fam) (G.su_const fun c => G.su_mem)
  rw [sl_box (by decide) hl, sl_box (by decide) hl, show ((N l : Nat) : Int) = v l by simp only [N, if_pos]; omega, set_self, ← box_len e, ← box_len e] at H
  exact H
/-- at the point (K, n) and the time T -/
private theorem dl_base {v : V} (h0 : v 0 = G.K) (h2 : v 2 = G.n) (h8 : v 8 = G.T) : 2 ∣ G.Dl v - 1 := by
  have o := OrderedRing.zero_lt_one (R := α); have e0 := G.ε0; have e1 := G.ε1; have r0 := G.ρ0; have r1 := G.ρ1; have s := G.sm; have a0 := G.a0; have K1 := G.K1; have n1 := G.n1
  let g : Fin 3 → V → Int := fun | 0 => fun u => ps1 (G.U (Z u) 0) | 1 => sign (fun u => (1 + G.bt (u 9)) * G.U (Z u) 1 - (1 - G.bt (u 9))) fun _ => 0 | 2 => fun u => if u 4 < G.K then 1 else 0
  have E : ∀ c x, x 0 = v 0 → x 2 = v 2 → x 8 = v 8 → G.su c x = g c x := fun c x p q r => by
    have X0 : X x = ((G.K : Int), (G.n : Int)) := by unfold X; rw [p, q, h0, h2]
    have b := G.bt_bd (x 9)
    have pr := fun y : α => OrderedRing.mul_pos (a := 1 + G.bt (x 9)) (b := y) (by grind [Bd])
    have w : ∀ c, G.gu c x = (1 + G.bt (x 9)) * G.U (Z x) c - (1 - G.bt (x 9)) * G.U (G.K, G.n) c := fun c => by unfold gu; rw [r, h8, G.F1, G.F1, X0]; grind
    match c with
    | 0 => have := w 0; rw [G.xn] at this; simp only [su, sign, this, g, ps1]; have := pr (G.U (Z x) 0); have := mul_nn (a := 1 + G.bt (x 9)) (b := -G.U (Z x) 0) (by grind [Bd]); split <;> split <;> grind
    | 1 => have := w 1; rw [G.yn] at this; simp only [su, sign, this, g]; grind
    | 2 =>
      have := w 2; rw [G.U_mid] at this; have P := G.pos (x 4) (x 6)
      simp only [su, sign, this, g]; have := pr (G.U (Z x) 2); have := mul_nn (a := 1 + G.bt (x 9)) (b := -G.U (Z x) 2) (by grind [Bd]); unfold Z at *; split <;> split <;> grind
  have p := permute_free (L' := [2, 0, 1].map G.su) (n := G.len 0) (D := [4, 6, 9]) (v := v) (c := fun u => G.nr (Z u) (X u)) (L := [G.su 0, G.su 1, G.su 2])
    (.trans (.cons _ (.swap ..)) (.swap ..)) (by decide)
    (G.su_face rfl rfl rfl (by simp) (fun c => G.su_mem) G.su_fam) (G.su_const fun c => G.su_mem)
  have q : box (G.len 0) [4, 6, 9] (fun u => G.nr (Z u) (X u) * wd ([2, 0, 1].map G.su) [4, 6, 9] u) v = box (G.len 0) ([4, 6] ++ [9]) (fun u => G.nr (Z u) (X u) * wd ([g 2, g 0] ++ [g 1]) ([4, 6] ++ [9]) u) v :=
    box_congr (by decide) fun u hu => by
      congr 1; refine wd_eq (g := g) (by decide) fun c _ x hx => ?_
      have k := fun i (hi : i ∉ [4, 6, 9]) => ((hx i).resolve_right fun k => hi k.1).trans ((hu i).2 hi)
      exact E c x (k 0 (by decide)) (k 2 (by decide)) (k 8 (by decide))
  have fr : ∀ a ∈ [g 2, g 0], Free [9] a := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨fun u z h => ?_, fun u z h => ?_⟩ <;> have a := h 4 (by simp) <;> have b := h 6 (by simp) <;> simp only [g, Z, a, b]
  rw [box_elim fr rfl (by decide)] at q
  -- the fibre
  have fib : ∀ u, box (G.len 0) [9] (fun z => G.nr (Z z) (X z) * wd [g 1] [9] (ups [4, 6] z)) u = G.nr (Z u) (X u) * (g 1 (Coch.set 9 G.B (ups [4, 6] u)) - g 1 (Coch.set 9 0 (ups [4, 6] u))) := fun u => by
    have := box_mul (n := G.len 0) (D := [9]) (v := u) (f := fun z => wd [g 1] [9] (ups [4, 6] z)) (G.nr (Z u) (X u))
    refine .trans (box_congr (by simp) fun z hz => ?_) (this.trans ?_)
    · have k := fun i (hi : i ∉ [9]) => (hz i).2 hi
      unfold Z X; rw [k 0 (by decide), k 2 (by decide), k 4 (by decide), k 6 (by decide)]
    · congr 1; have T := sm_tel (G.B) fun x => g 1 (Coch.set 9 x (ups [4, 6] u)); rw [← T]
      simp only [Coch.box]; refine sm_congr fun x _ _ => ?_
      rw [wd_1]; unfold dif; congr 2 <;> funext i <;> simp only [ups, List.foldr, Coch.up, Coch.set] <;> grind
  simp only [fib] at q
  have val : box (G.len 0) [4, 6] (fun u => wd [g 2, g 0] [4, 6] u * (G.nr (Z u) (X u) * (g 1 (Coch.set 9 G.B (ups [4, 6] u)) - g 1 (Coch.set 9 0 (ups [4, 6] u))))) v = 1 := by
    have w : ∀ u : V, wd [g 2, g 0] [4, 6] u = if u 4 = G.K - 1 then g 0 u * 0 - (g 0 (Coch.up 6 (Coch.up 4 u)) - g 0 (Coch.up 4 u)) else 0 := fun u => by
      rw [wd_2]; have : ∀ x, dif (g 2) 6 x = 0 := fun x => by simp [dif, g, Coch.up]
      have k : dif (g 2) 4 u = if u 4 = G.K - 1 then -1 else 0 := by simp only [dif, g, Coch.up, if_pos]; grind
      rw [this, k]; unfold dif; split <;> omega
    simp only [w, Coch.box]
    have B1 := G.B1
    have at4 : ∀ x y : Int, (Coch.set 6 y (Coch.set 4 x v)) 4 = x ∧ (Coch.set 6 y (Coch.set 4 x v)) 6 = y := fun x y => by simp [Coch.set]
    have g0 : ∀ u : V, u 4 = G.K → 0 ≤ u 6 → u 6 ≤ 4 * G.n → g 0 u = if G.n ≤ u 6 ∧ u 6 ≤ 3 * G.n then 0 else 1 := fun u a b c => by
      have P := G.xpos G.K (u 6) (by omega) (by omega); have Q := G.xneg G.K (u 6) (by omega) (by omega)
      have R := G.xn G.K; have S := G.x3n G.K
      simp only [g]
      by_cases k : u 6 = G.n
      · rw [show Z u = ((G.K : Int), (G.n : Int)) by unfold Z; rw [a, k], R]; simp only [ps1]; grind
      by_cases k' : u 6 = 3 * G.n
      · rw [show Z u = ((G.K : Int), 3 * (G.n : Int)) by unfold Z; rw [a, k'], S]; simp only [ps1]; grind
      rw [show Z u = ((G.K : Int), u 6) by unfold Z; rw [a]]; unfold ps1; split <;> split <;> grind
    have p1 : ∀ x : Int, Coch.up 4 (Coch.set 6 x (Coch.set 4 ((G.K : Int) - 1) v)) 4 = G.K ∧ Coch.up 4 (Coch.set 6 x (Coch.set 4 ((G.K : Int) - 1) v)) 6 = x := fun x => by simp [Coch.up, at4]
    have p2 : ∀ x : Int, Coch.up 6 (Coch.up 4 (Coch.set 6 x (Coch.set 4 ((G.K : Int) - 1) v))) 4 = G.K ∧ Coch.up 6 (Coch.up 4 (Coch.set 6 x (Coch.set 4 ((G.K : Int) - 1) v))) 6 = x + 1 := fun x => by simp [Coch.up, at4]
    have near : ∀ p : Int, G.d (G.K - 1, p) (G.K, p + 1) ≤ G.e ∧ G.d (G.K - 1, p) (G.K, p) ≤ G.e := fun p => ⟨G.Us (by unfold nb; dsimp only; omega), G.Us (by unfold nb; dsimp only; omega)⟩
    have XX : ∀ x y : Int, X (Coch.set 6 y (Coch.set 4 x v)) = ((G.K : Int), (G.n : Int)) := fun x y => by simp [X, Coch.set, h0, h2]
    rw [sm_one (k := (G.K : Int) - 1) (by omega) (by simp only [len]; omega) fun x a b h => ?_, sm_one (k := (G.n : Int) - 1) (by omega) (by simp only [len]; omega) fun x a b h => ?_]
    · have t := at4 (G.K - 1) (G.n - 1)
      rw [ite_eq_left t.1, g0 _ (p2 _).1 (by rw [(p2 _).2]; omega) (by rw [(p2 _).2]; omega), g0 _ (p1 _).1 (by rw [(p1 _).2]; omega) (by rw [(p1 _).2]; omega), (p1 _).2, (p2 _).2, XX]
      have z : Z (Coch.set 6 ((G.n : Int) - 1) (Coch.set 4 ((G.K : Int) - 1) v)) = ((G.K : Int) - 1, (G.n : Int) - 1) := by simp only [Z, t]
      have y : ∀ b, G.U (Z (Coch.set 9 b (ups [4, 6] (Coch.set 6 ((G.n : Int) - 1) (Coch.set 4 ((G.K : Int) - 1) v))))) 1 = 1 := fun b => by
        rw [← G.yn]; congr 2; simp [Z, ups, Coch.up, Coch.set]
      have nn : G.nr ((G.K : Int) - 1, (G.n : Int) - 1) (G.K, G.n) = 1 := ite_eq_left (by have := (near (G.n - 1)).1; rw [show (G.n : Int) - 1 + 1 = G.n by omega] at this; grind)
      rw [z, nn]
      have b0 : g 1 (Coch.set 9 0 (ups [4, 6] (Coch.set 6 ((G.n : Int) - 1) (Coch.set 4 ((G.K : Int) - 1) v)))) = 0 := by
        simp only [g, sign]; rw [y, show ∀ (u : V) (b : Int), Coch.set 9 b u 9 = b from fun _ _ => rfl, G.bt_0 (Int.le_refl _)]; grind
      have b1 : g 1 (Coch.set 9 G.B (ups [4, 6] (Coch.set 6 ((G.n : Int) - 1) (Coch.set 4 ((G.K : Int) - 1) v)))) = 1 := by
        simp only [g, sign]; rw [y, show ∀ (u : V) (b : Int), Coch.set 9 b u 9 = b from fun _ _ => rfl, G.bt_B (Int.le_refl _)]; grind
      rw [b0, b1, ite_eq_left (by omega), ite_eq_right (by omega)]; simp
    · have t := at4 (G.K - 1) x
      have b' : x < 4 * G.n := by simp only [len] at b; omega
      rw [ite_eq_left t.1, g0 _ (p2 x).1 (by rw [(p2 x).2]; omega) (by rw [(p2 x).2]; omega), g0 _ (p1 x).1 (by rw [(p1 x).2]; omega) (by rw [(p1 x).2]; omega), (p1 x).2, (p2 x).2, XX]
      by_cases k : x = 3 * G.n
      · have : G.nr (Z (Coch.set 6 x (Coch.set 4 (G.K - 1) v))) (G.K, G.n) = 0 := ite_eq_right (by
          rw [show Z (Coch.set 6 x (Coch.set 4 (G.K - 1) v)) = ((G.K : Int) - 1, x) by simp only [Z, t], k]
          have f := ds_le.1 (Std.le_refl (G.d (G.K, 3 * G.n) (G.K, G.n))) 1; rw [G.yn, G.y3n] at f
          have := G.d_tri (G.K, 3 * G.n) (G.K - 1, 3 * G.n) (G.K, G.n); have := (near (3 * G.n)).2; rw [G.d_comm] at this; grind [Bd])
        rw [this]; simp
      · rw [show (if (G.n : Int) ≤ x + 1 ∧ x + 1 ≤ 3 * G.n then (0 : Int) else 1) = if (G.n : Int) ≤ x ∧ x ≤ 3 * G.n then 0 else 1 by grind]; simp
    · have := sm_mul (G.len 0 6) 0 fun _ => 0
      rw [sm_congr (g := fun _ => 0 * 0) fun y a b => by rw [ite_eq_right (by rw [(at4 x y).1]; exact h)]; simp, this]; simp
  rw [q, val] at p; exact p
/-- 5.7 -/
theorem dl_odd (v : V) : G.DlOdd v := fun ⟨h0, h2, h8⟩ _ _ _ _ _ => by
  let w : V := Coch.set 0 G.K (Coch.set 2 G.n (Coch.set 8 G.T v))
  have B := G.dl_base (v := w) rfl rfl rfl
  have a := G.dl_move (l := 0) (by decide) h0.1; have b := G.dl_move (l := 2) (v := Coch.set 0 0 v) (by decide) h2.1
  have c := G.dl_move (l := 8) (v := Coch.set 2 0 (Coch.set 0 0 v)) (by decide) h8.1
  have a' := G.dl_move (l := 0) (v := w) (by decide) (show (0 : Int) ≤ G.K by omega); have b' := G.dl_move (l := 2) (v := Coch.set 0 0 w) (by decide) (show (0 : Int) ≤ G.n by omega)
  have c' := G.dl_move (l := 8) (v := Coch.set 2 0 (Coch.set 0 0 w)) (by decide) (show (0 : Int) ≤ G.T by omega)
  have e : Coch.set 8 0 (Coch.set 2 0 (Coch.set 0 0 w)) = Coch.set 8 0 (Coch.set 2 0 (Coch.set 0 0 v)) := by funext i; simp only [w, Coch.set]; grind
  rw [e] at c'; omega
/-! ## 5.8 -/
/-- numbers: a is much smaller than ρ² -/
private theorem a_rr : 1000000 * G.a ≤ G.ρ * G.ρ ∧ 1000000 * (G.C * G.a) ≤ G.ρ := by
  have s := G.sm; have r0 := G.ρ0; have r1 := G.ρ1; have e0 := G.ε0; have e1 := G.ε1; have a0 := G.a0; have c1 := G.C1; have t := G.tiny
  have c3 := mul_nn (mul_nn (show 0 ≤ G.C - 1 by grind) (show 0 ≤ G.C * G.C + G.C + 1 by have := mul_nn (show 0 ≤ G.C by grind) (show 0 ≤ G.C by grind); grind)) (lle a0)
  have := mul_nn (show 0 ≤ 1 - G.ε by grind) (mul_nn (lle r0) (lle r0))
  exact ⟨by grind, by grind⟩
/-- the distance to the reflected point -/
private theorem d_rf (x : Gp) : G.d x (G.rf x) ≤ 2 * G.U x 2 ∨ G.d x (G.rf x) ≤ -(2 * G.U x 2) := by
  have e := G.ref x.1 x.2; have : ∀ r, 0 ≤ r → Bd (2 * G.U x 2) r → G.d x (G.rf x) ≤ r := fun r r0 h => ds_le.2 fun c => by
    show Bd (G.U x c - G.U (2 * G.K - x.1, x.2) c) r; rw [e]
    match c with | 0 | 1 => exact .z r0 | 2 => exact bdt h (by dsimp only; grind) (Std.le_refl _)
  by_cases h : 0 ≤ G.U x 2
  · exact .inl (this _ (by grind) (by constructor <;> grind))
  · exact .inr (this _ (by grind) (by constructor <;> grind))
private theorem d_rf' (x : Gp) : Bd (2 * G.U x 2) (G.d x (G.rf x)) := by
  have h := ds_le.1 (Std.le_refl (G.d x (G.rf x))) 2; have e := congrFun (G.ref x.1 x.2) 2
  exact bdt h (by show _ = G.U x 2 - G.U (2 * G.K - x.1, x.2) 2; rw [e]; dsimp only; grind) (Std.le_refl _)
/-- two points whose first two coordinates are nearly equal: their heights are equal up to sign -/
private theorem heights {x y : Gp} {r : α} (h0 : Bd (G.U x 0 - G.U y 0) r) (h1 : Bd (G.U x 1 - G.U y 1) r) : Bd ((G.U x 2 - G.U y 2) * (G.U x 2 + G.U y 2)) (4 * r) := by
  have a := h0.mul ((unit_bd (G.unit x) 0).add (unit_bd (G.unit y) 0)); have b := h1.mul ((unit_bd (G.unit x) 1).add (unit_bd (G.unit y) 1))
  have p := G.unit x; have q := G.unit y; unfold Spec.dot at p q
  exact bdt (a.add b).neg (by grind) (by grind)
private theorem prod_low {x y r s : α} (hr : 0 < r) (h : Bd (x * y) s) (hx : r ≤ x ∨ x ≤ -r) (hs : s < r * r) : y < r ∧ -r < y := by
  constructor <;> refine Classical.byContradiction fun n => ?_ <;> rcases hx with hx | hx
  · have := mul_nn (show 0 ≤ x - r by grind) (show 0 ≤ y - r by grind); have := mul_nn (lle hr) (show 0 ≤ x - r by grind); have := mul_nn (lle hr) (show 0 ≤ y - r by grind); grind [Bd]
  · have := mul_nn (show 0 ≤ -x - r by grind) (show 0 ≤ y - r by grind); have := mul_nn (lle hr) (show 0 ≤ -x - r by grind); have := mul_nn (lle hr) (show 0 ≤ y - r by grind); grind [Bd]
  · have := mul_nn (show 0 ≤ x - r by grind) (show 0 ≤ -y - r by grind); have := mul_nn (lle hr) (show 0 ≤ x - r by grind); have := mul_nn (lle hr) (show 0 ≤ -y - r by grind); grind [Bd]
  · have := mul_nn (show 0 ≤ -x - r by grind) (show 0 ≤ -y - r by grind); have := mul_nn (lle hr) (show 0 ≤ -x - r by grind); have := mul_nn (lle hr) (show 0 ≤ -y - r by grind); grind [Bd]
private theorem f2_small {D u} (h : Hit D u (dif G.f2)) : Bd (G.U (X u) 1 - G.U (Y u) 1) (2 * G.a) :=
  support (sign_ok (lle G.a0) _ _) (((G.U_sl X_pf 1).sub (G.U_sl Y_pf 1)).mono (by have := G.sm; have := G.e0; grind) D u) h u (.refl D u)
/-- the mask of 5.8: 1 on the lower half -/
private def low1 (u : V) : Int := if G.K ≤ u 1 then 1 else 0
private theorem fam_f2 : G.Fam PS G.f2 := .sign G (fun u z p _ => by rw [G.Uc (p X (by simp)), G.Uc (p Y (by simp))]) fun u z p _ => G.O_c (p X (by simp)) (p Y (by simp))
private theorem fam_low1 : G.Fam PS G.low1 := fun u z p _ => by
  have k := p Y (by simp); have := G.K1
  have e : (G.K : Int) ≤ u 1 ↔ (G.K : Int) ≤ z 1 := by unfold cn can Y at k; grind
  unfold low1; simp only [e]
/-- the masks, where e and f2 change -/
private theorem nx_mask {u : V} {D} (h : Hit D u (dif (G.f 9))) (k : Hit D u (dif G.f2)) : (G.d (X u) (G.rf (X u)) ≤ 4 * (G.C * G.a) → G.mu (X u) (Y u) = 0) ∧
    (G.ρ < G.d (X u) (G.rf (X u)) → G.mu (X u) (Y u) * G.f 10 u = G.lo u * G.low1 u) := by
  have p : Bd (G.U (X u) 0 - G.U (Y u) 0) (2 * G.a) := G.f_small h (.refl D u)
  have q := G.f2_small k; have H := G.heights p q; have r0 := G.ρ0; have a0 := G.a0; have rr := G.a_rr
  have far : G.mu (X u) (Y u) ≠ 0 → G.ρ / 4 ≤ G.U (X u) 2 - G.U (Y u) 2 ∨ G.U (X u) 2 - G.U (Y u) 2 ≤ -(G.ρ / 4) := fun m => Classical.byContradiction fun n => by
    have := G.mu_1 m
    by_cases c : 0 ≤ G.U (X u) 2 - G.U (Y u) 2
    · have : G.d (X u) (Y u) ≤ (G.U (X u) 2 - G.U (Y u) 2) + 2 * G.a := ds_le.2 fun c => by match c with | 0 => exact p.mono (by grind) | 1 => exact q.mono (by grind) | 2 => constructor <;> grind
      have := G.a_rr.2; have := G.sm; grind
    · have : G.d (X u) (Y u) ≤ -(G.U (X u) 2 - G.U (Y u) 2) + 2 * G.a := ds_le.2 fun c => by match c with | 0 => exact p.mono (by grind) | 1 => exact q.mono (by grind) | 2 => constructor <;> grind
      have := G.a_rr.2; have := G.sm; grind
  have sum : G.mu (X u) (Y u) ≠ 0 → Bd (G.U (X u) 2 + G.U (Y u) 2) (G.ρ / 10) := fun m => by
    have f := far m; have := prod_low (r := G.ρ / 10) (by grind) H (by grind) (by grind); constructor <;> grind
  have P := G.pos (u 0) (u 2); have Q := G.pos (u 1) (u 3)
  have PX : ¬(u 0 < G.K) → G.U (X u) 2 ≤ 0 := fun h => by have := mt P.1 h; unfold X; grind
  have PY : ¬(u 1 < G.K) → G.U (Y u) 2 ≤ 0 := fun h => by have := mt Q.1 h; unfold Y; grind
  have QX : u 0 < G.K → 0 < G.U (X u) 2 := P.2
  have QY : u 1 < G.K → 0 < G.U (Y u) 2 := Q.2
  constructor
  · intro s; refine Classical.byContradiction fun m => ?_
    have := far m; have := sum m; have := G.d_rf' (X u); grind [Bd]
  · intro s; have D := G.d_rf (X u)
    have psi : (0 < G.U (X u) 2 - G.U (Y u) 2 → G.f 10 u = 1) ∧ (G.U (X u) 2 - G.U (Y u) 2 < 0 → G.f 10 u = 0) := by
      constructor <;> intro h
      · exact ite_eq_left h
      · exact (ite_eq_right (show ¬(0 < G.gf 10 u) from fun k => by have : 0 < G.U (X u) 2 - G.U (Y u) 2 := k; grind)).trans (ite_eq_left h)
    unfold lo low1
    by_cases a : u 0 < G.K
    · have a' := QX a; by_cases b : u 1 < G.K
      · have b' := QY b
        have : G.mu (X u) (Y u) = 0 := Classical.byContradiction fun m => by have := sum m; grind [Bd]
        rw [this, ite_eq_right (show ¬(G.K : Int) ≤ u 1 by omega)]; simp
      · have b' := PY b
        have m : G.mu (X u) (Y u) = 1 := ite_eq_left (by have := ds_le.1 (Std.le_refl (G.d (X u) (Y u))) 2; grind [Bd])
        rw [m, psi.1 (by grind), ite_eq_left a, ite_eq_left (show (G.K : Int) ≤ u 1 by omega)]
    · have a' := PX a; rw [ite_eq_right a, Int.zero_mul]; by_cases m : G.mu (X u) (Y u) = 0
      · rw [m, Int.zero_mul]
      · have := sum m; rw [psi.2 (by grind [Bd]), Int.mul_zero]
/-- Stokes: the sum over the lower half is a sum over the equator -/
private theorem nx_line (v : V) : box (G.len 0) [1, 3] (fun u => G.low1 u * wd [G.f 9, G.f2] [1, 3] u) v =
    -Coch.sm (4 * G.n) fun p => G.f 9 (Coch.set 3 p (Coch.set 1 G.K v)) * (G.f2 (Coch.set 3 (p + 1) (Coch.set 1 G.K v)) - G.f2 (Coch.set 3 p (Coch.set 1 G.K v))) := by
  have K1 := G.K1
  have H := closed_box (n := G.len 0) (D := [1, 3]) (v := v) (c := fun u => G.low1 u * G.f 9 u) (C := [G.f2].map dif) (by decide) fun i hi =>
    (G.face07 (by revert i; decide) rfl (by revert i; decide) (.mul G G.fam_low1 (G.fam_f 9)) (by simp [G.fam_f2])).wd
  have e : ∀ u : V, Coch.d (fun E u => (G.low1 u * G.f 9 u) * cups ([G.f2].map dif) E u) [1, 3] u = G.low1 u * wd [G.f 9, G.f2] [1, 3] u +
      (if u 1 = G.K - 1 then G.f 9 (Coch.up 1 u) * dif G.f2 3 (Coch.up 1 u) else 0) := fun u => by
    rw [d_mul, show Coch.d (cups ([G.f2].map dif)) [1, 3] u = 0 from d_wd .., wd_2]
    rw [show cups ([G.f2].map dif) = wd [G.f2] from rfl]; simp only [cup, alt, wd_1]
    have a : dif (fun u => G.low1 u * G.f 9 u) 1 u = G.low1 u * dif (G.f 9) 1 u + if u 1 = G.K - 1 then G.f 9 (Coch.up 1 u) else 0 := by
      simp only [dif, low1, Coch.up, if_pos]; grind
    have b : dif (fun u => G.low1 u * G.f 9 u) 3 u = G.low1 u * dif (G.f 9) 3 u := by
      have : G.low1 (Coch.up 3 u) = G.low1 u := by simp [low1, Coch.up]
      simp only [dif, this]; grind
    rw [a, b]; split <;> grind
  rw [show Coch.d (fun E u => (G.low1 u * G.f 9 u) * cups ([G.f2].map dif) E u) [1, 3] = _ from funext e, box_add] at H
  have T : box (G.len 0) [1, 3] (fun u => if u 1 = G.K - 1 then G.f 9 (Coch.up 1 u) * dif G.f2 3 (Coch.up 1 u) else 0) v =
      Coch.sm (4 * G.n) fun p => G.f 9 (Coch.set 3 p (Coch.set 1 G.K v)) * (G.f2 (Coch.set 3 (p + 1) (Coch.set 1 G.K v)) - G.f2 (Coch.set 3 p (Coch.set 1 G.K v))) := by
    have at1 : ∀ x y : Int, Coch.set 3 y (Coch.set 1 x v) 1 = x := fun x y => by simp [Coch.set]
    simp only [Coch.box, at1]
    rw [sm_one (k := (G.K : Int) - 1) (by omega) (by simp only [len]; omega) fun x a b h => ?_]
    · refine sm_congr fun p _ _ => ?_
      rw [ite_eq_left rfl, show Coch.up 1 (Coch.set 3 p (Coch.set 1 ((G.K : Int) - 1) v)) = Coch.set 3 p (Coch.set 1 G.K v) by funext i; simp only [Coch.up, Coch.set]; grind]
      unfold dif; rw [up_set]
    · have := sm_mul (G.len 0 3) 0 fun _ => 0
      rw [sm_congr (g := fun _ => 0 * 0) fun y a b => by rw [ite_eq_right h]; rfl, this]; simp
  rw [T] at H; omega
/-- the sum over the equator, for x in the upper half and not near the equator -/
private theorem equator {v : V} (h : G.ρ < G.d (X v) (G.rf (X v))) (a : v 0 < G.K) :
    (Coch.sm (4 * G.n) fun p => G.f 9 (Coch.set 3 p (Coch.set 1 G.K v)) * (G.f2 (Coch.set 3 (p + 1) (Coch.set 1 G.K v)) - G.f2 (Coch.set 3 p (Coch.set 1 G.K v)))) = 1 := by
  have K1 := G.K1; have n1 := G.n1; have r0 := G.ρ0; have a0 := G.a0; have rr := G.a_rr
  let y : Int → V := fun p => Coch.set 3 p (Coch.set 1 G.K v)
  have Yy : ∀ p, Y (y p) = ((G.K : Int), p) := fun p => rfl
  have Xy : ∀ p, X (y p) = X v := fun p => rfl
  have D := G.d_rf (X v); have P : 0 < G.U (X v) 2 := (G.pos (v 0) (v 2)).2 a
  have big := mul_nn (show 0 ≤ G.U (X v) 2 - G.ρ / 2 by grind) (show 0 ≤ G.U (X v) 2 + G.ρ / 2 by grind)
  have r2 := OrderedRing.mul_pos r0 r0
  have ux := G.unit (X v)
  have s1 : 0 ≤ G.U (X v) 0 * G.U (X v) 0 := by have := OrderedRing.sq_nonneg (a := G.U (X v) 0); grind
  have term : ∀ p : Int, 0 ≤ p → p < 4 * G.n → G.f 9 (y p) * (G.f2 (y (p + 1)) - G.f2 (y p)) = if G.n ≤ p ∧ p < 3 * G.n then G.f2 (y (p + 1)) - G.f2 (y p) else 0 := fun p p0 p4 => by
    by_cases z : G.f2 (y (p + 1)) - G.f2 (y p) = 0
    · rw [z]; simp
    have q := G.f2_small (D := [3]) (u := y p) ⟨3, y p, ⟨by simp, rfl, .refl _ _⟩, by unfold dif; rw [up_set]; exact z⟩
    rw [Xy, Yy] at q
    have uy := G.unit (G.K, p); have m := G.U_mid p; unfold Spec.dot at ux uy
    have b := q.mul ((unit_bd (G.unit (X v)) 1).add (unit_bd (G.unit (G.K, p)) 1))
    have lt : G.U (X v) 0 * G.U (X v) 0 < G.U (G.K, p) 0 * G.U (G.K, p) 0 := by rw [m] at uy; grind [Bd]
    have ev : G.f 9 (y p) = open Classical in if 0 < G.U (X v) 0 - G.U (G.K, p) 0 then 1 else if G.U (X v) 0 - G.U (G.K, p) 0 < 0 then 0 else G.O (X v) (G.K, p) := rfl
    have ne : p ≠ G.n ∧ p ≠ 3 * G.n := ⟨by rintro rfl; have := G.xn G.K; rw [this] at lt; grind, by rintro rfl; have := G.x3n G.K; rw [this] at lt; grind⟩
    have lt' := OrderedRing.sq_nonneg (a := G.U (X v) 0)
    by_cases c : G.n ≤ p ∧ p < 3 * G.n
    · have neg := G.xneg G.K p (by omega) (by omega) (by omega) (by omega)
      have : 0 < G.U (X v) 0 - G.U (G.K, p) 0 := Classical.byContradiction fun n => by
        have := mul_nn (show 0 ≤ G.U (G.K, p) 0 - G.U (X v) 0 by grind) (show 0 ≤ -(G.U (G.K, p) 0 + G.U (X v) 0) by grind); grind
      rw [ev, ite_eq_left this, ite_eq_left c, Int.one_mul]
    · have ps := G.xpos G.K p (by omega) (by omega) (by omega)
      have : G.U (X v) 0 - G.U (G.K, p) 0 < 0 := Classical.byContradiction fun n => by
        have := mul_nn (show 0 ≤ G.U (X v) 0 - G.U (G.K, p) 0 by grind) (show 0 ≤ G.U (G.K, p) 0 + G.U (X v) 0 by grind); grind
      rw [ev, ite_eq_right (by grind), ite_eq_left this, ite_eq_right c, Int.zero_mul]
  have f0 : G.f2 (y G.n) = 0 ∧ G.f2 (y (3 * G.n)) = 1 := by
    have lt : G.U (X v) 1 < 1 ∧ -1 < G.U (X v) 1 := by
      unfold Spec.dot at ux
      constructor <;> refine Classical.byContradiction fun n => ?_
      · have := mul_nn (show 0 ≤ G.U (X v) 1 - 1 by grind) (show 0 ≤ G.U (X v) 1 + 1 by grind); grind
      · have := mul_nn (show 0 ≤ -G.U (X v) 1 - 1 by grind) (show 0 ≤ 1 - G.U (X v) 1 by grind); grind
    unfold f2 sign
    have p := fun q => congrArg (fun x => G.U x 1) (Yy q); have q := fun q => congrArg (fun x => G.U x 1) (Xy q)
    have a1 := p G.n; have a2 := p (3 * G.n); have b1 := q G.n; have b2 := q (3 * G.n); have := G.yn; have := G.y3n
    dsimp only; constructor <;> grind
  have Z0 : ∀ m : Nat, Coch.sm m (fun _ => (0 : Int)) = 0 := fun m => by have := sm_mul m 0 fun _ => 0; simpa using this
  show Coch.sm (4 * G.n) (fun p => G.f 9 (y p) * (G.f2 (y (p + 1)) - G.f2 (y p))) = 1
  rw [sm_congr fun p a b => term p a (by omega), show 4 * G.n = G.n + 2 * G.n + G.n by omega, sm_split, sm_split,
    sm_congr (g := fun _ => 0) (n := G.n) fun p a b => ite_eq_right (by omega), Z0,
    sm_congr (g := fun _ => 0) (n := G.n) fun p a b => ite_eq_right (by omega), Z0,
    sm_congr (g := fun p => G.f2 (y (p + 1 + G.n)) - G.f2 (y (p + G.n))) (n := 2 * G.n) fun p a b => by rw [ite_eq_left (by omega), show p + (G.n : Int) + 1 = p + 1 + G.n by omega],
    sm_tel (2 * G.n) fun p => G.f2 (y (p + G.n)), show (((2 * G.n : Nat) : Int) + G.n) = 3 * G.n by omega, show (0 : Int) + G.n = G.n by omega, f0.1, f0.2]; rfl
/-- 5.8 -/
theorem nx_ok (v : V) : G.NxOk v := fun _ _ _ H => by
  have r0 := G.ρ0; have rr := G.a_rr; have a0 := G.a0; have s := G.sm; have e0 := G.ε0
  have X0 : ∀ u, In (G.len 0) [1, 3] v u → X u = X v ∧ u 0 = v 0 := fun u hu => ⟨by unfold X; rw [(hu 0).2 (by decide), (hu 2).2 (by decide)], (hu 0).2 (by decide)⟩
  have hit := fun u => wd_ne (L := [G.f 9, G.f2]) (.top (D := [1, 3]) (by decide) u)
  have z4 : Bd (0 : α) (4 * G.ε) := Bd.zero.mono (by grind)
  rcases G.nf z4 z4 H with ⟨h, _⟩ | h
  · have m : G.mu (X v) (G.rf (X v)) = 0 := ite_eq_right (by grind)
    have : G.nx v = 0 := box_zero (by decide) fun u hu => by
      by_cases k : wd [G.f 9, G.f2] [1, 3] u = 0
      · rw [k, Int.mul_zero]
      rw [(G.nx_mask (hit u k _ (by simp)) (hit u k _ (by simp))).1 (by rw [(X0 u hu).1]; grind)]; simp
    rw [this, m]; simp
  · have m : G.mu (X v) (G.rf (X v)) = 1 := ite_eq_left (by grind)
    have : G.nx v = G.lo v * box (G.len 0) [1, 3] (fun u => G.low1 u * wd [G.f 9, G.f2] [1, 3] u) v := by
      rw [← box_mul]; refine box_congr (by decide) fun u hu => ?_
      by_cases k : wd [G.f 9, G.f2] [1, 3] u = 0
      · rw [k]; simp
      rw [(G.nx_mask (hit u k _ (by simp)) (hit u k _ (by simp))).2 (by rw [(X0 u hu).1]; exact h), Int.mul_assoc]; congr 1; unfold lo; rw [(X0 u hu).2]
    rw [this, m]; by_cases a : v 0 < G.K
    · rw [G.nx_line, G.equator h a, show G.lo v = 1 from ite_eq_left a]; decide
    · rw [show G.lo v = 0 from ite_eq_right a]; simp
/-! ## 6 -/
/-- the signs of the difference of the surface at two moving points -/
private noncomputable def al2 (P Q : V → Gp) (c : Fin 3) : V → Int := sign (fun u => G.F (u 8) 0 (P u) c - G.F (u 8) 0 (Q u) c) fun u => G.Ot (u 8) (P u) (Q u)
section
variable {P Q : V → Gp} (hP : Pf P) (hQ : Pf Q)
include hP hQ
/-- S1 for them -/
private theorem al2_far {D u} (h : ∀ c, Hit D u (dif (G.al2 P Q c))) {x} (hx : Cube D u x) :
    (G.d (P x) (Q x) ≤ 4 * (G.C * G.a) ∨ G.ρ < G.d (P x) (Q x)) ∧ (x 8 = 0 ∨ x 8 = G.T → G.d (P x) (Q x) < G.ρ / 2) := by
  have z : Sl (2 * G.e) fun _ : V => (0 : α) := (Sl.cst 0).mono (by have := G.e0; grind)
  have b : Bd (0 : α) (2 * G.ε) := Bd.zero.mono (by have := G.ε0; grind)
  exact G.pair b b fun c => support (sign_ok (lle G.a0) _ _) (G.dF_sl hP hQ z z (fun _ => z01) (fun _ => z01) c D u) (h c) x hx
private theorem al2_const {N D v L} (hL : ∀ c, G.al2 P Q c ∈ L) : Const N D v (fun u => G.mu (P u) (Q u)) L := fun u _ H i hi => by
  have k := fun x (hx : Cube D u x) => (G.al2_far hP hQ (fun c => H _ (hL c)) hx).1
  have hx : Cube D u (Coch.up i u) := Edge.up ⟨hi, rfl, .refl D u⟩
  exact (G.jump hP hQ hx (k _ hx) (k _ (.refl D u))).1
private theorem al2_face {N : Nat → Nat} {D v L} (hN : N 8 = G.T) (hL : ∀ c, G.al2 P Q c ∈ L) : Face N D v (fun u => G.mu (P u) (Q u)) L 8 :=
  .inr (.inr fun E u _ _ e H => Classical.byContradiction fun n => by
    have := (G.al2_far hP hQ (fun c => H _ (hL c)) (.refl E u)).2 (hN ▸ e); have := G.mu_1 n; grind)
end
private theorem fam_al2 {P Q : V → Gp} (c) : G.Fam [P, Q] (G.al2 P Q c) := .sign G (fun u z p q => by rw [q 8 (by omega), G.Fc (p P (by simp)), G.Fc (p Q (by simp))]) fun u z p q => by
  rw [q 8 (by omega), G.Ot_c (p P (by simp)) (p Q (by simp))]
/-- exchange of the two points -/
private theorem al2_swap {P Q : V → Gp} {u u' : V} {c} (h8 : u' 8 = u 8) (h : G.cn (P u') = G.cn (Q u)) (k : G.cn (Q u') = G.cn (P u)) (ne : G.cn (P u) ≠ G.cn (Q u)) :
    G.al2 P Q c u' = 1 - G.al2 P Q c u :=
  sign_neg (by rw [h8, G.Fc h, G.Fc k]; grind) fun _ => by rw [h8, G.Ot_c h k, G.Ot_neg ne]
private theorem al2_eq {P Q P' Q' : V → Gp} {u : V} {c} (h : P u = P' u) (k : Q u = Q' u) : G.al2 P Q c u = G.al2 P' Q' c u := by 
  have a : G.F (u 8) 0 (P u) c - G.F (u 8) 0 (Q u) c = G.F (u 8) 0 (P' u) c - G.F (u 8) 0 (Q' u) c := by rw [h, k]
  have b : G.Ot (u 8) (P u) (Q u) = G.Ot (u 8) (P' u) (Q' u) := by rw [h, k]
  unfold al2 sign; dsimp only; grind
/-- opposite points are far -/
private theorem mu_op (x : Gp) : G.mu x (G.op x) = 1 := ite_eq_left (Classical.byContradiction fun n => by
  have r0 := G.ρ0; have r1 := G.ρ1
  have b : ∀ c, Bd (G.U x c) (1/2) := fun c => by
    have h := ds_le.1 (Std.le_refl (G.d x (G.op x))) c; rw [show G.U (G.op x) c = _ from G.anti x.1 x.2 c] at h; constructor <;> grind [Bd]
  have p := (b 0).mul (b 0); have q := (b 1).mul (b 1); have r := (b 2).mul (b 2); have e := G.unit x; unfold Spec.dot at e; grind [Bd])
/-- the two points of 6.1: j = u 0, p = u 2, s = u 11 -/
private def P6 (u : V) : Gp := (if u 0 ≤ G.K then u 0 else 2 * G.K - u 0, u 2)
private def Q6 (u : V) : Gp := (2 * G.K - u 0, u 2 + u 11)
private theorem P6_pf : Pf G.P6 := .mk (fun D v x y a b => by have := cube_1 a b 0; have := cube_1 b a 0; split <;> split <;> omega) fun D v x y a b => by have := cube_1 a b 2; omega
private theorem Q6_pf : Pf G.Q6 := .mk (fun D v x y a b => by have := cube_1 b a 0; omega) fun D v x y a b => by have := cube_1 a b 2; have := cube_1 a b 11; omega
private theorem per6 : ∀ R ∈ [G.P6, G.Q6], ∀ u, G.cn (R (Coch.set 2 (4 * G.n : Nat) u)) = G.cn (R (Coch.set 2 0 u)) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨fun u => can_p _, fun u => ?_⟩
  show can _ _ (2 * (G.K : Int) - u 0, ((4 * G.n : Nat) : Int) + u 11) = can _ _ (2 * (G.K : Int) - u 0, 0 + u 11)
  rw [show ((4 * G.n : Nat) : Int) + u 11 = 0 + u 11 + 4 * G.n by omega]; exact can_add ..
private noncomputable abbrev L6 : List (V → Int) := [G.al2 G.P6 G.Q6 0, G.al2 G.P6 G.Q6 1, G.al2 G.P6 G.Q6 2]
private theorem L6_mem (c) : G.al2 G.P6 G.Q6 c ∈ G.L6 := by match c with | 0 | 1 | 2 => simp
/-- 6.1 -/
private theorem join6 : 2 ∣ box (G.len 0) [0, 2, 8] (fun u => G.mu (G.P6 u) (G.Q6 u) * wd G.L6 [0, 2, 8] u) (Coch.set 11 (2 * G.n : Nat) (zb 0)) -
    box (G.len 0) [0, 2, 8] (fun u => G.mu (G.P6 u) (G.Q6 u) * wd G.L6 [0, 2, 8] u) (zb 0) := by
  have M : G.Fam [G.P6, G.Q6] fun u => G.mu (G.P6 u) (G.Q6 u) := .mu G (by simp) (by simp)
  have F : ∀ a ∈ G.L6, G.Fam [G.P6, G.Q6] a := by simp [G.fam_al2]
  have H := homotopy_free (n := G.len (2 * G.n)) (D := [0, 2, 8]) (l := 11) (v := zb 0) (L := G.L6) (c := fun u => G.mu (G.P6 u) (G.Q6 u)) (by decide) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨.inr (.inl ⟨2, by simp, by decide, fun a ha => (F a ha).pole G (by omega) ?_⟩), .inl ⟨M.per G (by omega) G.per6, fun a ha => (F a ha).per G (by omega) G.per6⟩,
      G.al2_face G.P6_pf G.Q6_pf rfl G.L6_mem⟩
    have K1 := G.K1
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨fun y hy x u => ?_, fun y hy x u => ?_⟩
    · refine can_k (K := G.K) ?_ _ _; have e : Coch.set 2 x (Coch.set 0 y u) 0 = y := rfl; have : ((G.len (2 * G.n) 0 : Nat) : Int) = 2 * G.K := by simp [len]
      rw [e]; omega
    · refine can_k (K := G.K) ?_ _ _; have e : Coch.set 2 x (Coch.set 0 y u) 0 = y := rfl; have : ((G.len (2 * G.n) 0 : Nat) : Int) = 2 * G.K := by simp [len]
      rw [e]; omega) (G.al2_const G.P6_pf G.Q6_pf G.L6_mem)
  rw [sl_box (by decide) (by decide), sl_box (by decide) (by decide), show Coch.set 11 0 (zb 0) = zb 0 from set_self 11 (zb 0)] at H
  exact H
/-- s = 0 -/
private theorem start6 : box (G.len 0) [0, 2, 8] (fun u => G.mu (G.P6 u) (G.Q6 u) * wd G.L6 [0, 2, 8] u) (zb 0) = G.MM := box_congr (by decide) fun u hu => by
  have h11 : u 11 = 0 := (hu 11).2 (by decide)
  by_cases a : u 0 < G.K
  · have e : ∀ x, Cube [0, 2, 8] u x → G.P6 x = X x ∧ G.Q6 x = G.rf (X x) := fun x hx => by
      have := hx 0; have := (hx 11).resolve_right (by simp); unfold P6 Q6 rf X; rw [ite_eq_left (by omega)]; dsimp only; rw [show x 2 + x 11 = x 2 by omega]; exact ⟨rfl, rfl⟩
    rw [(e u (.refl _ u)).1, (e u (.refl _ u)).2, show G.lo u = 1 from ite_eq_left a, Int.mul_one]; congr 1
    exact wd_eq (I := [0, 1, 2]) (f := G.al2 G.P6 G.Q6) (g := G.r) (by decide) fun c _ x hx => G.al2_eq (P' := X) (Q' := fun u => G.rf (X u)) (e x hx).1 (e x hx).2
  · have : G.P6 u = G.Q6 u := by unfold P6 Q6; rw [h11]; congr 1 <;> grind
    rw [show G.lo u = 0 from ite_eq_right a, show G.mu (G.P6 u) (G.Q6 u) = 0 from ite_eq_right (by rw [this, G.d_0 rfl]; have := G.ρ0; grind)]; simp
/-- s = half a turn: the sum over j ≥ K is 0, x and y are exchanged by half a turn -/
private theorem rest6 : box (G.len 0) [0, 2, 8] (fun u => (1 - G.lo u) * (G.mu (G.P6 u) (G.Q6 u) * wd G.L6 [0, 2, 8] u)) (Coch.set 11 (2 * G.n : Nat) (zb 0)) = 0 := by
  rw [box_perm (E := [2, 0, 8]) (.swap ..) _ (by decide), box_half (M := 2 * G.n) (by simp only [len]; omega) (by decide), ← box_add]
  refine box_zero (by decide) fun u hu => ?_
  have h11 : u 11 = 2 * G.n := ((hu 11).2 (by decide)).trans (by simp [Coch.set])
  have lo' : G.lo (sh 2 (2 * G.n : Nat) u) = G.lo u := rfl
  by_cases a : u 0 < G.K
  · rw [lo', show G.lo u = 1 from ite_eq_left a]; simp
  have e : ∀ x, Cube [0, 2, 8] u x → G.cn (G.P6 (sh 2 (2 * G.n : Nat) x)) = G.cn (G.Q6 x) ∧ G.cn (G.Q6 (sh 2 (2 * G.n : Nat) x)) = G.cn (G.P6 x) := fun x hx => by
    have := hx 0; have h := (hx 11).resolve_right (by simp)
    have p : G.P6 x = (2 * G.K - x 0, x 2) ∧ G.P6 (sh 2 (2 * G.n : Nat) x) = (2 * G.K - x 0, x 2 + (2 * G.n : Nat)) := by
      unfold P6; rw [show sh 2 (2 * G.n : Nat) x 0 = x 0 from rfl, show (if x 0 ≤ G.K then x 0 else 2 * G.K - x 0) = 2 * G.K - x 0 by grind]; exact ⟨rfl, rfl⟩
    have q : G.Q6 x = (2 * G.K - x 0, x 2 + (2 * G.n : Nat)) ∧ G.Q6 (sh 2 (2 * G.n : Nat) x) = (2 * G.K - x 0, x 2 + 4 * G.n) := by
      unfold Q6; rw [show sh 2 (2 * G.n : Nat) x 0 = x 0 from rfl, show sh 2 (2 * G.n : Nat) x 2 = x 2 + (2 * G.n : Nat) from rfl, show sh 2 (2 * G.n : Nat) x 11 = x 11 from rfl]
      exact ⟨by congr 1; omega, by congr 1; omega⟩
    rw [p.1, p.2, q.1, q.2]; exact ⟨rfl, can_add ..⟩
  have m : G.mu (G.P6 (sh 2 (2 * G.n : Nat) u)) (G.Q6 (sh 2 (2 * G.n : Nat) u)) = G.mu (G.P6 u) (G.Q6 u) := by
    have k := e u (.refl _ u); rw [G.mu_comm (G.P6 u)]; unfold mu d; rw [G.Uc k.1, G.Uc k.2]
  by_cases z : G.mu (G.P6 u) (G.Q6 u) = 0
  · rw [m, z]; simp
  have w := wd_flip (D := [0, 2, 8]) (u := u) (L := G.L6) (J := sh 2 (2 * G.n : Nat)) (J' := id) (by decide) (fun _ _ _ => sh_up ..) (fun _ _ _ => rfl) fun f hf x hx => by
    have k := e x hx; have ne := G.far_ne G.P6_pf G.Q6_pf z hx
    have : ∀ c, G.al2 G.P6 G.Q6 c (sh 2 (2 * G.n : Nat) x) = 1 - G.al2 G.P6 G.Q6 c x := fun c => G.al2_swap rfl k.1 k.2 ne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl <;> exact this _
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, id] at w
  rw [m, lo', w]; grind
/-- opposite points: `odd_end` -/
private theorem odd6 (v : V) : box (hf (G.len 0) 0 G.K) [0, 2, 8] (wd [G.al2 X (fun u => G.op (X u)) 0, G.al2 X (fun u => G.op (X u)) 1, G.al2 X (fun u => G.op (X u)) 2] [0, 2, 8]) v % 2 = 1 := by
  have K1 := G.K1; have T1 := G.T1
  have all : ∀ {p : (V → Int) → Prop}, (∀ c, p (G.al2 X (fun u => G.op (X u)) c)) → ∀ f ∈ [G.al2 X (fun u => G.op (X u)) 0, G.al2 X (fun u => G.op (X u)) 1, G.al2 X (fun u => G.op (X u)) 2], p f := fun h => by simp [h]
  refine odd_end (M := 2 * G.n) (by decide) (by simp only [hf, len]; rw [if_neg (by decide)]; omega) (all fun c => (G.fam_al2 c).per G (by omega) ?_) (all fun c x u => G.fam_al2 c _ _ ?_ fun j hj => ?_) (all fun c u _ => ?_) (all fun c u _ h _ => ?_)
  · rw [show hf (G.len 0) 0 G.K 2 = 4 * G.n from rfl]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨fun u => can_p _, fun u => ?_⟩
    show can _ _ (2 * (G.K : Int) - u 0, ((4 * G.n : Nat) : Int) + 2 * G.n) = can _ _ (2 * (G.K : Int) - u 0, 0 + 2 * G.n)
    rw [show ((4 * G.n : Nat) : Int) + 2 * G.n = 0 + 2 * G.n + 4 * G.n by omega]; exact can_add ..
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨can_k (.inl rfl) _ _, can_k (K := G.K) (.inr (show 2 * (G.K : Int) - 0 = _ by omega)) _ _⟩
  · simp only [Coch.set]; rw [ite_eq_right (by omega)]
  · refine sign_neg ?_ fun _ => ?_
    · show G.F G.T 0 (X u) c - G.F G.T 0 (G.op (X u)) c = -(G.F 0 0 (X u) c - G.F 0 0 (G.op (X u)) c)
      rw [G.F1, G.F1, G.F0, G.F0]; grind
    · show G.Ot G.T (X u) (G.op (X u)) = 1 - G.Ot 0 (X u) (G.op (X u))
      unfold Ot; rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  · have e : X (Coch.set 2 (u 2 + (2 * G.n : Nat)) u) = G.op (X u) := by
      show (u 0, u 2 + ((2 * G.n : Nat) : Int)) = (2 * (G.K : Int) - u 0, u 2 + 2 * G.n)
      have : u 0 = G.K := h; congr 1 <;> omega
    refine G.al2_swap rfl (by rw [e]) (by rw [e]; exact G.op_op _) fun k => ?_
    have := G.mu_1 (x := X u) (y := G.op (X u)) (by rw [G.mu_op]; decide); have := G.d_0 k; have := G.ρ0; grind
/-- 6 -/
theorem mm_odd : 2 ∣ G.MM - 1 := by
  have H := G.join6; have R := G.rest6; rw [G.start6] at H
  have S : box (G.len 0) [0, 2, 8] (fun u => G.lo u * (G.mu (G.P6 u) (G.Q6 u) * wd G.L6 [0, 2, 8] u)) (Coch.set 11 (2 * G.n : Nat) (zb 0)) % 2 = 1 := by
    rw [box_half (M := G.K) (by simp only [len]; omega) (by decide), box_zero (f := fun u => G.lo (sh 0 G.K u) * _) (by decide) fun u hu => ?_, Int.add_zero, ← G.odd6 (Coch.set 11 (2 * G.n : Nat) (zb 0))]
    · congr 1; refine box_congr (by decide) fun u hu => ?_
      have a : u 0 < G.K := ((hu 0).1 (by simp)).2
      have h11 : u 11 = 2 * G.n := ((hu 11).2 (by decide)).trans (by simp [Coch.set])
      have e : ∀ x, Cube [0, 2, 8] u x → G.P6 x = X x ∧ G.Q6 x = G.op (X x) := fun x hx => by
        have := hx 0; have := (hx 11).resolve_right (by simp); unfold P6 Q6 op X; rw [ite_eq_left (by omega)]; dsimp only; rw [show x 11 = 2 * G.n by omega]; exact ⟨rfl, rfl⟩
      rw [(e u (.refl _ u)).1, (e u (.refl _ u)).2, G.mu_op, show G.lo u = 1 from ite_eq_left a, Int.one_mul, Int.one_mul]
      exact wd_eq (I := [0, 1, 2]) (f := G.al2 G.P6 G.Q6) (g := G.al2 X fun u => G.op (X u)) (by decide) fun c _ x hx => G.al2_eq (e x hx).1 (e x hx).2
    · have a : 0 ≤ u 0 := ((hu 0).1 (by simp)).1
      rw [show G.lo (sh 0 G.K u) = 0 from ite_eq_right (show ¬(u 0 + (G.K : Int) < G.K) by omega), Int.zero_mul]
  have A := box_add (n := G.len 0) (D := [0, 2, 8]) (v := Coch.set 11 (2 * G.n : Nat) (zb 0)) (f := fun u => G.lo u * (G.mu (G.P6 u) (G.Q6 u) * wd G.L6 [0, 2, 8] u))
    (g := fun u => (1 - G.lo u) * (G.mu (G.P6 u) (G.Q6 u) * wd G.L6 [0, 2, 8] u))
  rw [R, show (fun u => G.lo u * (G.mu (G.P6 u) (G.Q6 u) * wd G.L6 [0, 2, 8] u) + (1 - G.lo u) * (G.mu (G.P6 u) (G.Q6 u) * wd G.L6 [0, 2, 8] u)) =
    fun u => G.mu (G.P6 u) (G.Q6 u) * wd G.L6 [0, 2, 8] u from funext fun u => by grind] at A
  omega
end Grid
end Sheets
