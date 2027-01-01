import Counts
/- `2 ∣ G.T3` (FOUR-SHEETS.md sections 4 and 5.1-5.3). (AI-written, not read by a person.)
   It D q w b is the integral of mm·q·w over the directions D at the parameter b. Everything follows from four facts: the exchanges of x, y and of z, w
   (Ex.mv, Ex.half; Sg: the sign of a cochain), `even` (the sum with d(ψe') is even), `swp` (the order of the functions does not matter), `pull` (Stokes with one more function in front).
   XX b is X(b), YY b is Y(b) of section 4. xb_x0: X(B) ≡ X(0).   xb_p1: X(B) - X(0) ≡ P1 (5.1).   p1_t: P1 ≡ T0 + T3 (5.2).   t0: T0 ≡ 0 (5.3). -/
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
abbrev D9 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8]
abbrev D10 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
abbrev I8 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]
/-- the order of 9 :: I8 after the exchange tau, and 9 :: I8 without 6, for 4.4 -/
abbrev J9 : List Nat := [9, 3, 4, 5, 0, 1, 2, 6, 7]
abbrev K8 : List Nat := [9, 0, 1, 2, 3, 4, 5, 7]
noncomputable def It (D : List Nat) (q : V → Int) (w : Co) (b : Int) : Int := box (G.len 0) D (fun u => G.mm u * q u * w D u) (zb b)
/-- ψ e' -/
noncomputable def pe (u : V) : Int := G.f 10 u * G.f 11 u
theorem fam_pe : G.Fam PS G.pe := .mul G (G.fam_f 10) (G.fam_f 11)
/-- the product of the differences of the functions in M -/
noncomputable def Wd (M : List Nat) : Co := wd (M.map G.f)
variable {G} {D : List Nat} {σ : Nat → Nat} {ε : Nat → Int} {δ : Int} {b : Int} {q q' q1 q2 : V → Int} {w w1 w2 : Co} {u : V}
theorem cup_prod (a r : V → Int) (w : Co) (D u) : cup (dif fun u => a u * r u) w D u = r u * cup (dif a) w D u + cup (fun j u => a (Coch.up j u) * dif r j u) w D u :=
  cup_lin fun j => by simp only [dif]; grind
theorem It_add (h : ∀ u, q u * w D u = q1 u * w1 D u + q2 u * w2 D u) : G.It D q w b = G.It D q1 w1 b + G.It D q2 w2 b := by
  unfold It; rw [← box_add]; congr 1; funext u; rw [Int.mul_assoc, h]; grind
theorem It_eq (h : ∀ u, q u = q' u) : G.It D q w b = G.It D q' w b := by rw [show q = q' from funext h]
/-! ## The exchanges. ε i = -1 if f i becomes 1 - f i, and 1 if it is kept -/
variable (G) in
structure Ex (D : List Nat) (σ : Nat → Nat) (ε : Nat → Int) : Prop where
  inv : ∀ b, Inv (G.len 0) D (zb b) σ
  mm : ∀ u, G.mm (act σ u) = G.mm u
  rel : ∀ i {u x}, G.mm u ≠ 0 → Cube D u x → Rel (ε i) (G.f i x) (G.f i (act σ x))
  keep : ∀ {i}, ε i = 1 → ∀ u, G.f i (act σ u) = G.f i u
theorem ex1 (h : D = D9 ∨ D = D10 := by simp) : G.Ex D exy e1 where
  inv b := by rcases h with rfl | rfl <;> exact G.inv1 (by decide) (by decide) (by decide) (zb_1 b)
  mm := G.mm_s1
  rel _ _ _ m hx := G.rel1 (.inr (G.mm_ne m hx).1)
  keep h _ := G.f_same1 h
theorem ex2 (h : D = D9 ∨ D = D10 := by simp) : G.Ex D ezw e2 where
  inv b := by rcases h with rfl | rfl <;> exact G.inv2 (by decide) (by decide) (by decide) (zb_2 b)
  mm := G.mm_s2
  rel _ _ _ m hx := G.rel2 (.inr (G.mm_ne m hx).2)
  keep h _ := G.f_same2 h
variable (G) in
/-- the cochain w gets the sign δ -/
def Sg (D : List Nat) (σ : Nat → Nat) (δ : Int) (w : Co) : Prop := Skew w ∧ ∀ u, G.mm u ≠ 0 → Tr σ (act σ) D u δ w w
section
variable (h : G.Ex D σ ε)
include h
theorem Ex.up (j u) : act σ (Coch.up j u) = Coch.up (σ j) (act σ u) := act_up (h.inv 0).inv j u
theorem Ex.neg {i} (e : ε i = -1) (m : G.mm u ≠ 0) : G.f i (act σ u) = 1 - G.f i u := by
  have := h.rel i m (.refl D u); rw [e] at this; unfold Rel at this; omega
theorem Ex.df (i) (m : G.mm u ≠ 0) : ∀ j x, Edge D u j x → dif (G.f i) (σ j) (act σ x) = ε i * dif (G.f i) j x := Rel.dif (fun j _ => h.up j) fun _ => h.rel i m
theorem Ex.wd (M : List Nat) : G.Sg D σ (M.map ε).prod (G.Wd M) := ⟨skew_cups _, fun _ m => .wd M (fun j _ => h.up j) fun i _ _ => h.rel i m⟩
theorem Ex.cup {ζ} {z : Nat → V → Int} (i) (hz : ∀ {u}, G.mm u ≠ 0 → ∀ j x, Edge D u j x → z (σ j) (act σ x) = ζ * z j x) (t : G.Sg D σ δ w) :
    G.Sg D σ (ζ * ε i * δ) (cup (fun j u => z j u * dif (G.f i) j u) w) :=
  ⟨t.1.cup _, fun u m => .cup (fun j _ => h.up j) (fun j x s => by rw [hz m j x s, h.df i m j x s]; grind) (t.2 u m)⟩
theorem Ex.cup_up {p : V → Int} (i) (hp : ∀ u, p (act σ u) = p u) (t : G.Sg D σ δ w) : G.Sg D σ (1 * ε i * δ) (Coch.cup (fun j u => p (Coch.up j u) * dif (G.f i) j u) w) :=
  h.cup i (fun _ j x _ => by rw [← h.up, hp, Int.one_mul]) t
/-- the integral after the exchange -/
theorem Ex.mv (δ : Int) (t : G.Sg D σ δ w) (k : ∀ u, G.mm u ≠ 0 → w D u ≠ 0 → q (act σ u) = q' u) : G.It D q w b = δ * G.It D q' w b := by
  unfold It; rw [← (h.inv b).box, ← box_mul]; congr 1; funext u; rw [h.mm]; by_cases m : G.mm u = 0
  · simp [m]
  rw [(h.inv b).tr t.1 (t.2 u m)]; by_cases o : w D u = 0
  · simp [o]
  · rw [k u m o]; grind
/-- 1.10: an invariant integral is even -/
theorem Ex.half (p) (hp : ε p = -1) (t : G.Sg D σ 1 w) (k : ∀ u, q (act σ u) = q u) : G.It D q w b = 2 * G.It D (fun u => G.f p u * q u) w b := by
  have a := h.mv (b := b) (q := fun u => G.f p u * q u) (q' := fun u => (1 - G.f p u) * q u) 1 t fun u m _ => by rw [h.neg hp m, k]
  rw [It_add (w1 := w) (w2 := w) (q1 := fun u => G.f p u * q u) (q2 := fun u => (1 - G.f p u) * q u) fun u => by rw [Int.sub_mul, Int.sub_mul, Int.one_mul]; omega]; omega
end
/-- g is not changed by the exchanges -/
def Sy (g : V → Int) : Prop := (∀ u, g (act exy u) = g u) ∧ ∀ u, g (act ezw u) = g u
variable (G)
theorem sy {i} (h : e1 i = 1 ∧ e2 i = 1) : Sy (G.f i) := ⟨fun _ => G.f_same1 h.1, fun _ => G.f_same2 h.2⟩
variable {G}
/-- 2.5, the basic parity lemma: d(ψe') = e'(far end) dψ + ψ de'. The first exchange changes the sign of the first part, the second one keeps the second part. -/
theorem even {g : V → Int} (hD : D = D9 ∨ D = D10) (hg : Sy g) (hq : Sy q) (t1 : G.Sg D exy 1 w) (t2 : G.Sg D ezw (-1) w) :
    2 ∣ G.It D q (cup (fun j u => g (Coch.up j u) * dif G.pe j u) w) b := by
  have h1 := ex1 (G := G) hD; have h2 := ex2 (G := G) hD
  rw [It_add (q1 := fun u => G.f 10 u * q u) (w1 := cup (fun j u => g (Coch.up j u) * dif (G.f 11) j u) w) (q2 := q)
    (w2 := cup (fun j u => (fun u => g u * G.f 11 u) (Coch.up j u) * dif (G.f 10) j u) w) fun u => by
      rw [cup_lin (x := G.f 10 u) (c1 := fun j u => g (Coch.up j u) * dif (G.f 11) j u) (c2 := fun j u => (fun u => g u * G.f 11 u) (Coch.up j u) * dif (G.f 10) j u)
        fun j => by unfold dif pe; grind, Int.mul_add, ← Int.mul_assoc, Int.mul_comm (q u)]]
  have a := h1.mv (b := b) (q := q) (q' := q) (-1) (h1.cup_up (p := fun u => g u * G.f 11 u) 10 (fun u => by rw [hg.1, h1.keep (by decide)]) t1) fun u _ _ => hq.1 u
  have c := h2.half (b := b) (q := fun u => G.f 10 u * q u) 12 (by decide) (h2.cup_up 11 hg.2 t2) fun u => by rw [hq.2, h2.keep (by decide)]
  exact (show ∀ x y z : Int, x = 2 * z → y = -1 * y → 2 ∣ x + y by omega) _ _ _ c a
/-! ## Stokes -/
theorem ne_l {a b : Int} (h : a * b ≠ 0) : a ≠ 0 := fun e => h (by rw [e, Int.zero_mul])
theorem mem_f {I : List Nat} {m : Nat} (h : ∀ i < m, i ∈ I) : ∀ i, i < m → G.f i ∈ I.map G.f := fun i hi => List.mem_map_of_mem (h i hi)
theorem fc {M : List Nat} (hM : ∀ i < 6, i ∈ M) (hq : G.Fam PS q) (hD : D = D9 ∨ D = D10 := by simp) :
    ∀ i ∈ D9, Face (G.len 0) D (zb b) (fun u => G.mm u * q u) (M.map G.f) i := fun i hi =>
  G.faces (by revert i; decide) rfl (by rcases hD with rfl | rfl <;> revert i <;> decide) (.mul G G.fam_mm hq)
    (fun a h => by obtain ⟨i, _, rfl⟩ := List.mem_map.1 h; exact G.fam_f i) (fun u => ne_l) (mem_f hM)
theorem const_1 {M : List Nat} (h : ∀ i < 6, i ∈ M) : Const (G.len 0) D (zb b) (fun u => G.mm u * 1) (M.map G.f) := by simpa using G.const_mm (mem_f h)
theorem out {L C} {c : V → Int} (r : V → Int) (nd : D.Nodup) (h : Const (G.len 0) D (zb b) (fun u => G.mm u * q u) L) (e : ∀ u, c u = G.mm u * q u * r u)
    (hC : ∀ u, (∀ x ∈ C, Hit D u x) → ∀ a ∈ L, Hit D u (dif a) := by exact fun _ k a ha => k _ (List.mem_map_of_mem ha)) :
    box (G.len 0) D (cup (dif c) (cups C) D) (zb b) = G.It D q (cup (dif r) (cups C)) b := by rw [show c = _ from funext e]; exact h.out nd hC
/-- the functions in M contain al and be, and the exchanges change their product by 1 and -1 -/
abbrev Ok (M : List Nat) : Prop := (∀ i < 6, i ∈ M) ∧ (M.map e1).prod = 1 ∧ (M.map e2).prod = -1
variable (G)
theorem closed {M : List Nat} (hM : ∀ i < 6, i ∈ M) (hq : G.Fam PS q) : box (G.len 0) D9 (cup (dif fun u => G.mm u * q u) (G.Wd M) D9) (zb b) = 0 :=
  closed_wd (by decide) (fc hM hq)
/-- one more function g in front -/
theorem pull (b) (g : Nat) {M : List Nat} (hM : Ok M) (hg : e1 g = 1 ∧ e2 g = 1) (hD : D = D9 ∨ D = D10 := by simp) :
    2 ∣ box (G.len 0) D (cup (dif fun u => G.mm u * (G.f g u * G.pe u)) (G.Wd M) D) (zb b) - G.It D G.pe (G.Wd (g :: M)) b := by
  have E := even (G := G) (b := b) (w := G.Wd M) (q := fun _ => 1) hD (G.sy hg) ⟨fun _ => rfl, fun _ => rfl⟩ (hM.2.1 ▸ (ex1 hD).wd M) (hM.2.2 ▸ (ex2 hD).wd M)
  rw [show G.Wd M = cups ((M.map G.f).map dif) from rfl, out (q := fun _ => 1) (fun u => G.f g u * G.pe u) (by rcases hD with rfl | rfl <;> decide) (const_1 hM.1) fun u => by grind,
    It_add (q1 := G.pe) (w1 := G.Wd (g :: M)) (q2 := fun _ => 1) (w2 := cup (fun j u => G.f g (Coch.up j u) * dif G.pe j u) (G.Wd M)) fun u => by
      rw [cup_prod]; exact (Int.one_mul _).trans (congrArg _ (Int.one_mul _).symm)]
  omega
/-- 2.4 with the prefix mm·q·ψe' -/
theorem swp (b) {M M' : List Nat} (p : M.Perm M') (hM : Ok M) (hq : G.Fam PS q) (sq : Sy q) (hc : Const (G.len 0) D9 (zb b) (fun u => G.mm u * q u) (M.map G.f)) :
    2 ∣ G.It D9 (fun u => q u * G.pe u) (G.Wd M) b - G.It D9 (fun u => q u * G.pe u) (G.Wd M') b := by
  refine permute G.f p [] (by decide) (fc hM.1 (.mul G hq G.fam_pe)) fun X i j R k => ?_
  have t : ∀ {σ ε δ}, G.Ex D9 σ ε → (M.map ε).prod = δ → G.Sg D9 σ δ (cups ((mid X i j R).map fun l => df (l.map G.f))) := fun h e => ⟨skew_cups _, fun u m => by
    have := Tr.dfs (fun j _ => h.up j) (mid X i j R) fun a _ => h.df a m; rwa [mid_flat, prod_perm (M := M) k, e] at this⟩
  rw [out G.pe (by decide) hc (fun u => by grind) fun u h y hy => df_hit (K := (mid X i j R).map (List.map G.f)) (by rwa [List.map_map]) y (by
    rw [← List.map_flatten, mid_flat]; exact (k.map G.f).symm.subset hy)]
  simpa using even (b := b) (g := fun _ => 1) (.inl rfl) ⟨fun _ => rfl, fun _ => rfl⟩ sq (t ex1 hM.2.1) (t ex2 hM.2.2)
/-! ## Section 4 -/
noncomputable def XX (b : Int) : Int := G.It D9 (fun u => G.f 8 u * G.pe u) (G.Wd (9 :: I8)) b
noncomputable def YY (b : Int) : Int := G.It D9 (fun u => G.f 9 u * (G.f 12 u * G.f 8 u)) (G.Wd (11 :: I8)) b
/-- 4.1: twice the sum is the integral of d(mm·ka3·e·e'·w), up to multiples of 4 -/
theorem s41 {b : Int} (hb : b = 0 ∨ b = G.B) : 2 ∣ G.XX b + G.YY b := by
  have h1 := ex1 (G := G) (D := D9); have h2 := ex2 (G := G) (D := D9); have s8 := G.sy (i := 8) (by decide)
  have S := G.closed (b := b) (M := I8) (by decide) (.mul G (G.fam_f 8) (.mul G (G.fam_f 9) (G.fam_f 11)))
  rw [show G.Wd I8 = cups ((I8.map G.f).map dif) from rfl, out (fun u => G.f 9 u * G.f 11 u) (by decide) (G.const_ka (by decide) hb (mem_f (I := I8) (by decide))) fun u => by grind,
    It_add (q1 := fun u => G.f 11 u * G.f 8 u) (w1 := G.Wd (9 :: I8)) (q2 := G.f 8) (w2 := cup (fun j u => G.f 9 (Coch.up j u) * dif (G.f 11) j u) (G.Wd I8)) fun u => by
      rw [cup_prod, Int.mul_add, ← Int.mul_assoc, Int.mul_comm (G.f 8 u)]; rfl,
    h1.half 10 (by decide) (h1.wd (9 :: I8)) fun u => by rw [s8.1, h1.keep (by decide)], h2.half 12 (by decide) (h2.cup_up 11 (h2.keep (by decide)) (h2.wd I8)) s8.2,
    It_add (q := fun u => G.f 12 u * G.f 8 u) (q1 := fun u => G.f 9 u * (G.f 12 u * G.f 8 u)) (w1 := G.Wd (11 :: I8)) (q2 := fun u => G.f 12 u * G.f 8 u)
      (w2 := cup (fun j u => dif (G.f 9) j u * dif (G.f 11) j u) (G.Wd I8)) fun u => by
        rw [cup_lin (x := G.f 9 u) (c1 := dif (G.f 11)) (c2 := fun j u => dif (G.f 9) j u * dif (G.f 11) j u) fun j => by unfold dif; grind,
          Int.mul_add, ← Int.mul_assoc, Int.mul_comm _ (G.f 9 u)]; rfl,
    h1.half (q := fun u => G.f 12 u * G.f 8 u) 10 (by decide) (h1.cup (ζ := -1) 11 (h1.df 9) (h1.wd I8)) fun u => by rw [s8.1, h1.keep (by decide)]] at S
  have x : G.XX b = G.It D9 (fun u => G.f 10 u * (G.f 11 u * G.f 8 u)) (G.Wd (9 :: I8)) b := It_eq fun u => by unfold pe; grind
  unfold YY; omega
theorem zb_set (x y) : Coch.set 9 x (zb y) = zb x := by funext k; simp only [zb, Coch.set]; split <;> rfl
theorem It_sl (q : V → Int) (M : List Nat) (b : Int) : G.It D9 q (G.Wd M) b =
    box (G.len 0) D9 (fun u => sl 9 b (fun u => G.mm u * q u) u * wd ((M.map G.f).map (sl 9 b)) D9 u) (zb 0) := by rw [sl_box (by decide) (by decide), zb_set]; rfl
/-- 4.2, the exchange tau: Y at b = B is the integral at b = 0 with 1 - ka3 (two factors 1 - ka: the sign is +) -/
theorem s42 : G.YY G.B = G.It D9 (fun u => (1 - G.f 8 u) * G.pe u) (G.Wd J9) 0 := by
  have I := G.invt (l := 0) (D := D9) (by decide) (by decide) (by decide) (zb_t 0)
  unfold YY; rw [G.It_sl, G.It_sl, ← I.box]; congr 1; funext u
  have T := I.tr (u := u) (skew_cups _) (.wd (11 :: I8) (f := fun i => sl 9 0 (G.f (ti i))) (g := fun i => sl 9 G.B (G.f i)) (ε := et)
    (fun j _ => act_up I.inv j) fun i hi x _ => G.relt (by revert i; decide) x)
  have e : ∀ m m' p p' q q' r r' W : Int, m' = m → 2 * r' - 1 = -1 * (2 * r - 1) → 2 * q' - 1 = 1 * (2 * q - 1) → 2 * p' - 1 = 1 * (2 * p - 1) →
      m' * (p' * (q' * r')) * (1 * W) = m * ((1 - r) * (q * p)) * W := fun m m' p p' q q' r r' W h a b c => by
    rw [h, show p' = p by omega, show q' = q by omega, show r' = 1 - r by omega]; grind
  exact (congrArg _ T).trans (e _ _ _ _ _ _ _ _ _ (G.mm_tau _ 0 u) (G.relt (i := 8) (by decide) u) (G.relt (i := 12) (by decide) u) (G.relt (i := 9) (by decide) u))
/-- 4.2-4.5. In 4.4, without ka3 in the prefix, ka1 (6) goes to the front and Stokes gives 0. -/
theorem xb_x0 : 2 ∣ G.XX G.B - G.XX 0 := by
  have a := G.s41 (.inr rfl); have b := G.s42
  have e := G.pull (D := D9) 0 6 (M := K8) (by decide) (by decide); rw [G.closed (by decide) (.mul G (G.fam_f 6) G.fam_pe)] at e
  have c := G.swp 0 (M' := 9 :: I8) (show J9.Perm _ by decide) (by decide) (G.fam_f 8) (G.sy (by decide)) (G.const_ka (by decide) (.inl rfl) (mem_f (by decide)))
  have d := G.swp 0 (q := fun _ => 1) (show J9.Perm (6 :: K8) by decide) (by decide) (fun _ _ _ _ => rfl) ⟨fun _ => rfl, fun _ => rfl⟩ (const_1 (by decide))
  have f := It_add (G := G) (D := D9) (b := 0) (w := G.Wd J9) (w1 := G.Wd J9) (w2 := G.Wd J9) (q := fun u => 1 * G.pe u) (q1 := fun u => (1 - G.f 8 u) * G.pe u) (q2 := fun u => G.f 8 u * G.pe u)
    fun u => by rw [← Int.add_mul, ← Int.add_mul, Int.sub_add_cancel]
  rw [It_eq (D := D9) (w := G.Wd (6 :: K8)) fun u => Int.one_mul (G.pe u)] at d; unfold XX at a ⊢; omega
/-! ## 5.1 -/
abbrev J10 : List Nat := [8, 9, 0, 1, 2, 3, 4, 5, 6, 7]
noncomputable def P1 : Int := G.It D10 G.pe (G.Wd J10) 0
theorem xb_p1 : 2 ∣ G.XX G.B - G.XX 0 - G.P1 := by
  have H := homotopy (D := D9) (l := 9) (by decide) (fc (G := G) (D := D10) (b := 0) (M := 9 :: I8) (by decide) (.mul G (G.fam_f 8) G.fam_pe))
  have P := G.pull (D := D10) 0 8 (M := 9 :: I8) (by decide) (by decide)
  unfold XX; rw [It_sl, It_sl]; unfold P1; unfold Wd at P ⊢; exact (show ∀ x y z : Int, 2 ∣ x - y → 2 ∣ x - z → 2 ∣ y - z by omega) _ _ _ H P
/-! ## 5.2 -/
theorem om_hit {u} (h : G.Wd J10 D10 u ≠ 0) : ∀ i, i < 9 → Hit D10 u (dif (G.f i)) := fun i hi => wd_ne (.top (by decide) u) h _ (mem_f (by decide) i hi)
noncomputable def T0 : Int := G.It D10 (fun u => G.nr (Z u) (X u)) (G.Wd J10) 0
theorem p1_t : 2 ∣ G.P1 - (G.T0 + G.T3) := by
  have h1 := ex1 (G := G) (D := D10); have h2 := ex2 (G := G) (D := D10)
  let zx : V → Int := fun u => G.nr (Z u) (X u)
  let zy : V → Int := fun u => G.nr (Z u) (Y u)
  let wx : V → Int := fun u => G.nr (W u) (X u)
  let wy : V → Int := fun u => G.nr (W u) (Y u)
  let R : V → Int := fun u => G.f 10 u * (G.f 11 u - (zx u + zy u - zy u * wx u))
  let I : (V → Int) → Int := fun q => G.It D10 q (G.Wd J10) 0
  have add : ∀ q1 q2 : V → Int, I q1 + I q2 = I fun u => q1 u + q2 u := fun q1 q2 => (It_add fun u => Int.add_mul ..).symm
  have a : I (fun u => G.f 12 u * R u) = -1 * I fun u => (G.f 12 u - 1) * R u := h2.mv _ (h2.wd J10) fun u m o => by
    have ⟨p, q, r, s, t⟩ := (G.S2 (G.om_hit o) m (.refl D10 u)).one
    have k : wx u + wy u - wy u * zx u = 1 - (zx u + zy u - zy u * wx u) := by
      dsimp only [zx, zy, wx, wy]
      rcases G.nr_01 (Z u) (X u) with a | a <;> rcases G.nr_01 (Z u) (Y u) with b | b <;> rcases G.nr_01 (W u) (X u) with c | c <;> rcases G.nr_01 (W u) (Y u) with d | d <;>
        rw [a, b, c, d] <;> rw [a, b, c, d] at t <;> rw [a, b] at p <;> rw [c, d] at q <;> rw [a, c] at r <;> rw [b, d] at s <;> omega
    dsimp only [R]; rw [h2.neg (i := 12) (by decide) m, h2.keep (i := 10) (by decide), h2.neg (i := 11) (by decide) m,
      show zx (act ezw u) + zy (act ezw u) - zy (act ezw u) * wx (act ezw u) = _ from k]; grind
  have b : I (fun u => G.f 10 u * zy u) = 1 * I fun u => (1 - G.f 10 u) * zx u := h1.mv _ (h1.wd J10) fun u m _ => by rw [h1.neg (by decide) m]; rfl
  have c : I (fun u => G.f 10 u * (zy u * wx u)) = -1 * I fun u => G.f 10 u * (zx u * wy u) := h2.mv _ (h2.wd J10) fun u m _ => by
    rw [h2.keep (by decide), Int.mul_comm (zx u)]; rfl
  have t3 : I (fun u => G.f 10 u * (zx u * wy u)) = G.T3 := by unfold T3; show box _ _ _ _ = _; congr 1; funext u; rw [← Int.mul_assoc (G.mm u)]; rfl
  have k : I G.pe + I (fun u => G.f 10 u * (zy u * wx u)) + (I (fun u => (G.f 12 u - 1) * R u) + I fun u => (1 - G.f 10 u) * zx u) =
      I (fun u => G.f 12 u * R u) + I zx + I fun u => G.f 10 u * zy u := by
    simp only [add]; congr 1; funext u; dsimp only [R]; unfold pe; grind
  show 2 ∣ I G.pe - (I zx + _); omega
/-! ## 5.3 -/
/-- e goes to the front; the prefix is constant where the other functions change -/
theorem t0 : 2 ∣ G.T0 := by
  have nd : D10.Nodup := by decide
  have F : G.Fam PS fun u => G.nr (Z u) (X u) := .nr G (by simp) (by simp)
  have K : ∀ M : List Nat, (∀ i < 9, i ∈ M) → Const (G.len 0) D10 (zb 0) (fun u => G.mm u * G.nr (Z u) (X u)) (M.map G.f) := fun M hM u _ h i hi => by
    have E : Cube D10 u (Coch.up i u) := Edge.up ⟨hi, rfl, .refl _ u⟩
    dsimp only; rw [(G.S1m (fun i hi => h _ (mem_f hM i (by omega))) E).1]; by_cases m : G.mm u = 0
    · rw [m]; simp
    · rw [(G.S2 (fun i hi => h _ (mem_f hM i hi)) m E).nzx]
  have face : ∀ {M : List Nat} {q}, (∀ i < 9, i ∈ M) → G.Fam PS q → ∀ i ∈ D10, Face (G.len 0) D10 (zb 0) (fun u => G.mm u * q u) (M.map G.f) i := fun hM hq i hi => by
    by_cases h : i = 9
    · subst h; exact G.face_b rfl (fun u => ne_l) (mem_f hM)
    · exact fc (fun i hi => hM i (by omega)) hq (.inr rfl) i (by revert i; decide)
  have a := permute_free (L' := (9 :: 8 :: I8).map G.f) ((show J10.Perm (9 :: 8 :: I8) by decide).map _) nd (face (by decide) F) (K _ (by decide))
  have b := closed_wd nd (face (M := 8 :: I8) (by decide) (.mul G F (G.fam_f 9)))
  have c := (out (G.f 9) nd (K (8 :: I8) (by decide)) fun u => (Int.mul_assoc ..).symm).symm.trans b
  exact (show ∀ x y : Int, 2 ∣ x - y → y = 0 → 2 ∣ x by omega) _ _ a c
/-- PART A -/
theorem t3_even : 2 ∣ G.T3 := by
  have := G.xb_x0; have := G.xb_p1; have := G.p1_t; have := G.t0; omega
end Grid
end Sheets
