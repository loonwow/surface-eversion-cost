import Counts
/- `2 ∣ G.T3` (FOUR-SHEETS.md sections 4 and 5.1-5.3). (AI-written, not read by a person.)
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
/-! ## The exchange tau of 4.2, then 4.3 and 4.4 -/
abbrev D9 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8]
theorem fam9 {j} {I : List Nat} : ∀ a ∈ G.f j :: I.map G.f, G.Fam PS a := fun a h => by
  rcases List.mem_cons.1 h with rfl | h
  · exact G.fam_f j
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 h; exact G.fam_f i
theorem i1 {l x} : Inv (G.len l) D9 (zb x) exy := G.inv1 (by decide) (by decide) (by decide) (zb_1 x)
theorem i2 {l x} : Inv (G.len l) D9 (zb x) ezw := G.inv2 (by decide) (by decide) (by decide) (zb_2 x)
theorem i1' {l x} : Inv (G.len l) (D9 ++ [11]) (zb x) exy := G.inv1 (by decide) (by decide) (by decide) (zb_1 x)
theorem i2' {l x} : Inv (G.len l) (D9 ++ [11]) (zb x) ezw := G.inv2 (by decide) (by decide) (by decide) (zb_2 x)
theorem len_8 {l} : ∀ i < 9, G.len l i = G.len 0 i := fun i hi => by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl | _ + 9 => omega
theorem fam_c : G.Fam PS fun u => G.mm u * (G.f 10 u * G.f 11 u) := .mul G G.fam_mm (.mul G (G.fam_f 10) (G.fam_f 11))
/-- 4.3: al and be exchanged in the list, at b = 0 -/
theorem s43 : 2 ∣ box (G.len 0) D9 (fun u => (G.mm u * G.f 8 u) * (G.f 10 u * G.f 11 u) * wd (G.f 9 :: [0, 1, 2, 3, 4, 5, 6, 7].map G.f) D9 u) (zb 0) -
    box (G.len 0) D9 (fun u => (G.mm u * G.f 8 u) * (G.f 10 u * G.f 11 u) * wd (G.f 9 :: [3, 4, 5, 0, 1, 2, 6, 7].map G.f) D9 u) (zb 0) := by
  have m : ∀ u, G.mm u * G.f 8 u ≠ 0 → G.mm u ≠ 0 := fun u h e => h (by rw [e, Int.zero_mul])
  have L : ∀ i, i < 8 → G.f i ∈ G.f 9 :: [0, 1, 2, 3, 4, 5, 6, 7].map G.f := fun i hi => .tail _ (List.mem_map_of_mem (by revert i; decide))
  exact permute_two (I := [0, 1, 2, 3, 4, 5, 6, 7]) (by decide) (G.sym2 G.i1 G.i2 (by decide) (by decide) (fun _ _ => .inl rfl) (G.const_ka (by decide) (.inl rfl) L)
    (fun u => by rw [G.mm_s1, G.mm_s2, G.f_same1 (by decide), G.f_same2 (by decide)]; simp) m) fun i hi => G.faces (by revert i; decide) (G.len_8 i (by revert i; decide)) (by revert i; decide)
      (.mul G (.mul G G.fam_mm (G.fam_f 8)) (.mul G (G.fam_f 10) (G.fam_f 11))) G.fam9 (fun u h => m u fun k => h (by rw [k, Int.zero_mul])) fun i hi => L i (by omega)
/-- 4.4: without ka3 in the prefix. ka1 is replaced by 1 at l = 1; the length of l is 1. -/
noncomputable def g44 (i : Nat) (u : V) : Int := if i = 6 ∧ 1 ≤ u 11 then 1 else G.f i u
theorem s44 : 2 ∣ box (G.len 1) D9 (fun u => G.mm u * (G.f 10 u * G.f 11 u) * wd (G.f 9 :: [3, 4, 5, 0, 1, 2, 6, 7].map G.f) D9 u) (zb 0) := by
  have e : ∀ i, i ≠ 6 → G.g44 i = G.f i := fun i h => funext fun u => by unfold g44; simp [h]
  have L : ∀ i, i < 6 → G.f i ∈ G.f 9 :: [3, 4, 5, 0, 1, 2, 6, 7].map G.g44 := fun i hi => .tail _ (List.mem_map.2 ⟨i, by revert i; decide, e i (by omega)⟩)
  have Fa : ∀ a ∈ G.f 9 :: [3, 4, 5, 0, 1, 2, 6, 7].map G.g44, G.Fam PS a := fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact G.fam_f 9
    · obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha; intro u z p q; unfold g44; rw [G.fam_f j u z p q, q 11 (by omega)]
  have H := homotopy_two (D := D9) (l := 11) (n := G.len 1) (v := zb 0) (I := [3, 4, 5, 0, 1, 2, 6, 7]) (f := G.g44)
    (G.sym2 (c := G.mm) G.i1' G.i2' (by decide) (by decide) (fun i _ => by
      by_cases h : i = 6
      · subst h; exact .inr ⟨rfl, rfl, fun u => ⟨by unfold g44; rw [G.f_same1 (by decide)]; rfl, by unfold g44; rw [G.f_same2 (by decide)]; rfl⟩⟩
      · exact .inl (e i h)) (G.const_mm L) (fun u => ⟨G.mm_s1 u, G.mm_s2 u⟩) fun _ h => h) fun i hi =>
    G.faces (by revert i; decide) (G.len_8 i (by revert i; decide)) (by revert i; decide) G.fam_c Fa (fun u h k => h (by rw [k, Int.zero_mul])) L
  rw [sl_box (by decide) (by decide), sl_box (by decide) (by decide), box_dead (a := G.g44 6) (by decide) (.tail _ (List.mem_map_of_mem (by decide))) fun x y h => by
    have := h 11 (by decide); have q : Coch.set 11 (G.len 1 11) (zb 0) 11 = 1 := rfl
    unfold g44; rw [ite_eq_left (by omega), ite_eq_left (by omega)], show Coch.set 11 0 (zb 0) = zb 0 from set_self 11 (zb 0)] at H
  have z0 := box_congr (n := G.len 1) (D := D9) (v := zb 0) (by decide) (f := fun u => G.mm u * (G.f 10 u * G.f 11 u) * wd (G.f 9 :: [3, 4, 5, 0, 1, 2, 6, 7].map G.g44) D9 u)
    (g := fun u => G.mm u * (G.f 10 u * G.f 11 u) * wd (G.f 9 :: [3, 4, 5, 0, 1, 2, 6, 7].map G.f) D9 u) fun u hu => by
      have k : Coch.set 11 0 u = u := by have := (hu 11).2 (by decide); rw [show zb 0 11 = 0 from rfl] at this; rw [← this]; exact set_self ..
      have w := fun L => wd_set (L := L) (D := D9) (v := u) (i := 11) (by decide) (by decide) 0
      rw [k] at w; rw [w, w (G.f 9 :: _)]; simp [g44, Coch.set]
  rw [z0] at H; omega
/-- 4.2, the exchange tau: Y at b = B is the integral at b = 0 with 1 - ka3 (two factors 1 - ka: the sign is +) -/
theorem s42 : box (G.len 0) D9 (fun u => (sl 9 G.B G.mm u * sl 9 G.B (G.f 8) u * (sl 9 G.B (G.f 12) u * sl 9 G.B (G.f 9) u)) * wd ([11, 0, 1, 2, 3, 4, 5, 6, 7].map fun i => sl 9 G.B (G.f i)) D9 u) (zb 0) =
    1 * box (G.len 0) D9 (fun u => (sl 9 0 G.mm u * (1 - sl 9 0 (G.f 8) u) * (sl 9 0 (G.f 10) u * sl 9 0 (G.f 11) u)) * wd ([11, 0, 1, 2, 3, 4, 5, 6, 7].map fun i => sl 9 0 (G.f (ti i))) D9 u) (zb 0) := by
  have I := G.invt (l := 0) (D := D9) (by decide) (by decide) (by decide) (zb_t 0)
  refine I.int (skew_cups _) fun u _ => ⟨?_, fun _ => Tr.wd [11, 0, 1, 2, 3, 4, 5, 6, 7] (ε := et) (act_up' I) fun i hi x _ => G.relt (by revert i; decide) x⟩
  have a := G.relt (i := 8) (by decide) u; have b := G.relt (i := 12) (by decide) u; have c := G.relt (i := 9) (by decide) u
  simp only [et, ti, Rel] at a b c; rw [G.mm_tau _ 0]; congr 1
  congr 1; simp at a; omega
/-! ## The products under the exchanges -/
section
variable {n : Nat → Nat} {D : List Nat} {v u : V}
theorem tr1 (h : Inv n D v exy) (I : List Nat) (m : G.mm u ≠ 0) : Tr exy (act exy) D u (I.map e1).prod (wd (I.map G.f)) (wd (I.map G.f)) :=
  .wd I (act_up' h) fun _ _ _ hx => G.rel1 (.inr (G.mm_ne m hx).1)
theorem tr2 (h : Inv n D v ezw) (I : List Nat) (m : G.mm u ≠ 0) : Tr ezw (act ezw) D u (I.map e2).prod (wd (I.map G.f)) (wd (I.map G.f)) :=
  .wd I (act_up' h) fun _ _ _ hx => G.rel2 (.inr (G.mm_ne m hx).2)
theorem df1 (h : Inv n D v exy) (i) (m : G.mm u ≠ 0) : ∀ j x, Edge D u j x → dif (G.f i) (exy j) (act exy x) = e1 i * dif (G.f i) j x :=
  Rel.dif (act_up' h) fun _ hx => G.rel1 (.inr (G.mm_ne m hx).1)
theorem df2 (h : Inv n D v ezw) (i) (m : G.mm u ≠ 0) : ∀ j x, Edge D u j x → dif (G.f i) (ezw j) (act ezw x) = e2 i * dif (G.f i) j x :=
  Rel.dif (act_up' h) fun _ hx => G.rel2 (.inr (G.mm_ne m hx).2)
theorem ps1 (m : G.mm u ≠ 0) : G.f 10 (act exy u) = 1 - G.f 10 u := (G.flip (G.mm_ne m (.refl [] u)).1 (G.mm_ne m (.refl [] u)).2).ψ1
theorem ps2 (m : G.mm u ≠ 0) : G.f 12 (act ezw u) = 1 - G.f 12 u := (G.flip (G.mm_ne m (.refl [] u)).1 (G.mm_ne m (.refl [] u)).2).ψ'2
theorem es2 (m : G.mm u ≠ 0) : G.f 11 (act ezw u) = 1 - G.f 11 u := (G.flip (G.mm_ne m (.refl [] u)).1 (G.mm_ne m (.refl [] u)).2).e'2
end
theorem cup_prod (a b : V → Int) (w : Co) (D u) : cup (dif fun u => a u * b u) w D u = b u * cup (dif a) w D u + a u * cup (dif b) w D u + cup (sq a b) w D u := by
  simp only [cup, ← alt_mul, ← alt_add]; exact alt_congr fun _ _ _ _ => by simp only [sq, dif]; grind
theorem cup_prod' (a b : V → Int) (w : Co) (D u) : cup (dif fun u => a u * b u) w D u = b u * cup (dif a) w D u + cup (fun i u => a (Coch.up i u) * dif b i u) w D u := by
  simp only [cup, ← alt_mul, ← alt_add]; exact alt_congr fun _ _ _ _ => by simp only [dif]; grind
theorem ne_l {a b : Int} (h : a * b ≠ 0) : a ≠ 0 := fun e => h (by rw [e, Int.zero_mul])
abbrev I8 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]
theorem fams (I : List Nat) : ∀ a ∈ I.map G.f, G.Fam PS a := fun a h => by obtain ⟨i, _, rfl⟩ := List.mem_map.1 h; exact G.fam_f i
theorem mem_f {I : List Nat} {i} (h : i ∈ I) : G.f i ∈ I.map G.f := List.mem_map_of_mem h
/-! ## Section 4 -/
noncomputable def XX (b : Int) : Int := box (G.len 0) D9 (fun u => (G.mm u * G.f 8 u) * (G.f 10 u * G.f 11 u) * wd (G.f 9 :: I8.map G.f) D9 u) (zb b)
noncomputable def YY (b : Int) : Int := box (G.len 0) D9 (fun u => (G.mm u * G.f 8 u) * (G.f 12 u * G.f 9 u) * wd (G.f 11 :: I8.map G.f) D9 u) (zb b)
/-- 4.1 -/
theorem s41 {b : Int} (hb : b = 0 ∨ b = G.B) : 2 ∣ G.XX b + G.YY b := by
  let c : V → Int := fun u => G.mm u * G.f 8 u
  let W := wd (I8.map G.f)
  have nd : D9.Nodup := by decide
  have mc : ∀ u, c u ≠ 0 → G.mm u ≠ 0 := fun u h => ne_l h
  have c1 : ∀ u, c (act exy u) = c u := fun u => by dsimp only [c]; rw [G.mm_s1, G.f_same1 (by decide)]
  have c2 : ∀ u, c (act ezw u) = c u := fun u => by dsimp only [c]; rw [G.mm_s2, G.f_same2 (by decide)]
  have L : ∀ i, i < 8 → G.f i ∈ I8.map G.f := fun i hi => G.mem_f (by revert i; decide)
  have K : Const (G.len 0) D9 (zb b) c (I8.map G.f) := G.const_ka (by decide) hb L
  have S := closed_box (n := G.len 0) (v := zb b) (c := fun u => c u * (G.f 9 u * G.f 11 u)) (C := (I8.map G.f).map dif) nd fun i hi =>
    (G.faces (by revert i; decide) rfl (by revert i; decide) (.mul G (.mul G G.fam_mm (G.fam_f 8)) (.mul G (G.fam_f 9) (G.fam_f 11))) (G.fams I8)
      (fun u h => mc u (ne_l h)) fun i hi => L i (by omega)).wd
  let A : V → Int := fun u => c u * G.f 11 u * cup (dif (G.f 9)) W D9 u
  let B : V → Int := fun u => c u * G.f 9 u * cup (dif (G.f 11)) W D9 u
  let Z : V → Int := fun u => c u * cup (sq (G.f 9) (G.f 11)) W D9 u
  rw [box_congr nd (g := fun u => (A u + B u) + Z u) fun u hu => by
    rw [d_mul, show Coch.d (cups ((I8.map G.f).map dif)) D9 u = 0 from d_wd _ _ _, Int.mul_zero, Int.add_zero, cup_const nd fun h => K u hu fun a ha => h _ (List.mem_map_of_mem ha), cup_prod, Int.mul_add, Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc]; rfl, box_add, box_add] at S
  have hA := (G.i1 (l := 0) (x := b)).half (f := A) (q := G.f 10) fun u _ => by
    by_cases q : c u = 0
    · dsimp only [A]; rw [c1, q]; simp
    have T := (G.i1 (l := 0) (x := b)).tr (skew_cups _) (G.tr1 (G.i1 (l := 0) (x := b)) (9 :: I8) (mc u q))
    exact ⟨by dsimp only [A]; rw [c1, G.f_same1 (by decide), show cup (dif (G.f 9)) W D9 (act exy u) = 1 * cup (dif (G.f 9)) W D9 u from T, Int.one_mul], fun _ => G.ps1 (mc u q)⟩
  have hB := (G.i2 (l := 0) (x := b)).half (f := B) (q := G.f 12) fun u _ => by
    by_cases q : c u = 0
    · dsimp only [B]; rw [c2, q]; simp
    have T := (G.i2 (l := 0) (x := b)).tr (skew_cups _) (G.tr2 (G.i2 (l := 0) (x := b)) (11 :: I8) (mc u q))
    exact ⟨by dsimp only [B]; rw [c2, G.f_same2 (by decide), show cup (dif (G.f 11)) W D9 (act ezw u) = 1 * cup (dif (G.f 11)) W D9 u from T, Int.one_mul], fun _ => G.ps2 (mc u q)⟩
  have hZ := (G.i1 (l := 0) (x := b)).half (f := Z) (q := G.f 10) fun u _ => by
    by_cases q : c u = 0
    · dsimp only [Z]; rw [c1, q]; simp
    have I := G.i1 (l := 0) (x := b)
    have T := I.tr ((skew_cups _).cup _) (Tr.cup (c := sq (G.f 9) (G.f 11)) (c' := sq (G.f 9) (G.f 11)) (δ := -1) (act_up' I)
      (fun i x s => by unfold sq; rw [G.df1 I 9 (mc u q) i x s, G.df1 I 11 (mc u q) i x s, show e1 9 = -1 from rfl, show e1 11 = 1 from rfl]; grind) (G.tr1 I I8 (mc u q)))
    exact ⟨by dsimp only [Z]; rw [c1, show cup (sq (G.f 9) (G.f 11)) W D9 (act exy u) = 1 * cup (sq (G.f 9) (G.f 11)) W D9 u from T, Int.one_mul], fun _ => G.ps1 (mc u q)⟩
  have hZ' := (G.i2 (l := 0) (x := b)).half (f := fun u => G.f 10 u * Z u) (q := G.f 12) fun u _ => by
    by_cases q : c u = 0
    · dsimp only [Z]; rw [c2, q]; simp
    have I := G.i2 (l := 0) (x := b)
    have T := I.tr ((skew_cups _).cup _) (Tr.cup (c := sq (G.f 9) (G.f 11)) (c' := sq (G.f 9) (G.f 11)) (δ := -1) (act_up' I)
      (fun i x s => by unfold sq; rw [G.df2 I 9 (mc u q) i x s, G.df2 I 11 (mc u q) i x s, show e2 9 = 1 from rfl, show e2 11 = -1 from rfl]; grind) (G.tr2 I I8 (mc u q)))
    exact ⟨by dsimp only [Z]; rw [c2, G.f_same2 (by decide), show cup (sq (G.f 9) (G.f 11)) W D9 (act ezw u) = 1 * cup (sq (G.f 9) (G.f 11)) W D9 u from T, Int.one_mul], fun _ => G.ps2 (mc u q)⟩
  have eX : box (G.len 0) D9 (fun u => G.f 10 u * A u) (zb b) = G.XX b := by unfold XX; congr 1; funext u; dsimp only [A, c, W]; rw [wd_cons]; grind
  have eY : box (G.len 0) D9 (fun u => G.f 12 u * B u) (zb b) = G.YY b := by unfold YY; congr 1; funext u; dsimp only [B, c, W]; rw [wd_cons]; grind
  rw [eX] at hA; rw [eY] at hB; omega
theorem zb_set (x y) : Coch.set 9 x (zb y) = zb x := by funext k; simp only [zb, Coch.set]; split <;> rfl
/-- 4.2-4.5 -/
theorem xb_x0 : 2 ∣ G.XX G.B - G.XX 0 := by
  have a := G.s41 (.inr rfl); have b := G.s42; have c := G.s43; have e := G.s44
  have l := sl_box (n := G.len 0) (D := D9) (l := 9) (v := zb 0) (c := fun u => (G.mm u * G.f 8 u) * (G.f 12 u * G.f 9 u)) (L := G.f 11 :: I8.map G.f) (by decide) (by decide) G.B
  have r := sl_box (n := G.len 0) (D := D9) (l := 9) (v := zb 0) (c := fun u => (G.mm u * (1 - G.f 8 u)) * (G.f 10 u * G.f 11 u)) (L := G.f 9 :: [3, 4, 5, 0, 1, 2, 6, 7].map G.f) (by decide) (by decide) 0
  rw [zb_set] at l r
  have b' : G.YY G.B = 1 * box (G.len 0) D9 (fun u => (G.mm u * (1 - G.f 8 u)) * (G.f 10 u * G.f 11 u) * wd (G.f 9 :: [3, 4, 5, 0, 1, 2, 6, 7].map G.f) D9 u) (zb 0) :=
    l.symm.trans (b.trans (congrArg (1 * ·) r))
  rw [show (fun u => (G.mm u * (1 - G.f 8 u)) * (G.f 10 u * G.f 11 u) * wd (G.f 9 :: [3, 4, 5, 0, 1, 2, 6, 7].map G.f) D9 u) = fun u =>
    G.mm u * (G.f 10 u * G.f 11 u) * wd (G.f 9 :: [3, 4, 5, 0, 1, 2, 6, 7].map G.f) D9 u - (G.mm u * G.f 8 u) * (G.f 10 u * G.f 11 u) * wd (G.f 9 :: [3, 4, 5, 0, 1, 2, 6, 7].map G.f) D9 u from
    funext fun u => by grind, box_sub] at b'
  have c' : 2 ∣ G.XX 0 - box (G.len 0) D9 (fun u => (G.mm u * G.f 8 u) * (G.f 10 u * G.f 11 u) * wd (G.f 9 :: [3, 4, 5, 0, 1, 2, 6, 7].map G.f) D9 u) (zb 0) := c
  exact (show ∀ x0 xb yb z x : Int, 2 ∣ xb + yb → yb = 1 * (z - x) → 2 ∣ x0 - x → 2 ∣ z → 2 ∣ xb - x0 by omega) _ _ _ _ _ a b' c' e
/-! ## 5.1 -/
abbrev D10 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
abbrev J10 : List Nat := [8, 9, 0, 1, 2, 3, 4, 5, 6, 7]
theorem j1 {l x} : Inv (G.len l) D10 (zb x) exy := G.inv1 (by decide) (by decide) (by decide) (zb_1 x)
theorem j2 {l x} : Inv (G.len l) D10 (zb x) ezw := G.inv2 (by decide) (by decide) (by decide) (zb_2 x)
noncomputable def Om (u : V) : Int := wd (J10.map G.f) D10 u
noncomputable def P1 : Int := box (G.len 0) D10 (fun u => G.mm u * (G.f 10 u * G.f 11 u) * G.Om u) (zb 0)
theorem xb_p1 : 2 ∣ G.XX G.B - G.XX 0 - G.P1 := by
  let q : V → Int := fun u => G.f 8 u * (G.f 10 u * G.f 11 u)
  let W := wd (G.f 9 :: I8.map G.f)
  have nd : D10.Nodup := by decide
  have L : ∀ i, i < 6 → G.f i ∈ (9 :: I8).map G.f := fun i hi => G.mem_f (by revert i; decide)
  have H := homotopy_eq (n := G.len 0) (D := D9) (l := 9) (v := zb 0) (c := fun u => (G.mm u * G.f 8 u) * (G.f 10 u * G.f 11 u)) (L := (9 :: I8).map G.f) nd fun i hi =>
    G.faces (by revert i; decide) rfl (by revert i; decide) (.mul G (.mul G G.fam_mm (G.fam_f 8)) (.mul G (G.fam_f 10) (G.fam_f 11))) (G.fams _) (fun u h => ne_l (ne_l h)) L
  rw [sl_box (by decide) (by decide), sl_box (by decide) (by decide), show G.len 0 9 = G.B from rfl, zb_set, zb_set] at H
  have E := even_two (n := G.len 0) (D := D10) (v := zb 0) (c := G.mm) G.j1 G.j2 (e := G.f 9) (ψ := G.f 10) (e' := G.f 11) (ψ' := G.f 12) (z := fun i u => G.f 8 (Coch.up i u)) (w := wd (I8.map G.f)) (skew_cups _)
    fun u _ => ⟨G.mm_s1 u, G.mm_s2 u, fun m => ⟨fun x hx => G.flip (G.mm_ne m hx).1 (G.mm_ne m hx).2, fun i x _ =>
      ⟨by rw [← act_up exy_inv, G.f_same1 (by decide)], by rw [← act_up ezw_inv, G.f_same2 (by decide)]⟩, G.tr1 (G.j1 (l := 0) (x := 0)) I8 m, G.tr2 (G.j2 (l := 0) (x := 0)) I8 m⟩⟩
  have e : box (G.len 0) D10 (cup (dif fun u => (G.mm u * G.f 8 u) * (G.f 10 u * G.f 11 u)) W D10) (zb 0) = G.P1 +
      box (G.len 0) D10 (fun u => G.mm u * cup (fun i u => G.f 8 (Coch.up i u) * dif (fun u => G.f 10 u * G.f 11 u) i u) W D10 u) (zb 0) := by
    unfold P1; rw [← box_add]; refine box_congr nd fun u hu => ?_
    rw [show (fun u => (G.mm u * G.f 8 u) * (G.f 10 u * G.f 11 u)) = fun u => G.mm u * q u from funext fun u => Int.mul_assoc ..,
      show W = cups (((9 :: I8).map G.f).map dif) from rfl, cup_const nd fun h => G.const_mm (N := G.len 0) (v := zb 0) L u hu fun a ha => h _ (List.mem_map_of_mem ha), Int.mul_assoc, ← Int.mul_add]; congr 1
    exact cup_prod' (G.f 8) (fun u => G.f 10 u * G.f 11 u) W D10 u
  have H' : box (G.len 0) D10 (cup (dif fun u => (G.mm u * G.f 8 u) * (G.f 10 u * G.f 11 u)) W D10) (zb 0) = (-1) ^ 9 * (G.XX G.B - G.XX 0) := H
  have E' : 2 ∣ box (G.len 0) D10 (fun u => G.mm u * cup (fun i u => G.f 8 (Coch.up i u) * dif (fun u => G.f 10 u * G.f 11 u) i u) W D10 u) (zb 0) := E
  rw [e] at H'; omega
/-! ## 5.2 -/
theorem om1 {u} (m : G.mm u ≠ 0) : G.Om (act exy u) = G.Om u := by have := (G.j1 (l := 0) (x := 0)).tr (skew_cups _) (G.tr1 (G.j1 (l := 0) (x := 0)) J10 m); exact this.trans (Int.one_mul _)
theorem om2 {u} (m : G.mm u ≠ 0) : G.Om (act ezw u) = -G.Om u := by have := (G.j2 (l := 0) (x := 0)).tr (skew_cups _) (G.tr2 (G.j2 (l := 0) (x := 0)) J10 m); exact this.trans (Int.neg_one_mul _)
theorem om_hit {u} (h : G.Om u ≠ 0) : ∀ i, i < 9 → Hit D10 u (dif (G.f i)) := fun i hi => wd_ne (.top (by decide) u) h _ (G.mem_f (by revert i; decide))
noncomputable def T0 : Int := box (G.len 0) D10 (fun u => G.mm u * G.nr (Z u) (X u) * G.Om u) (zb 0)
theorem p1_t : 2 ∣ G.P1 - (G.T0 + G.T3) := by
  have nd : D10.Nodup := by decide
  let zx : V → Int := fun u => G.nr (Z u) (X u)
  let zy : V → Int := fun u => G.nr (Z u) (Y u)
  let wx : V → Int := fun u => G.nr (W u) (X u)
  let wy : V → Int := fun u => G.nr (W u) (Y u)
  let e2' : V → Int := fun u => zx u + zy u - zy u * wx u
  let R : V → Int := fun u => G.mm u * G.f 10 u * (G.f 11 u - e2' u) * G.Om u
  have a := (G.j2 (l := 0) (x := 0)).half (f := R) (q := G.f 12) fun u _ => by
    by_cases m : G.mm u = 0
    · dsimp only [R]; rw [G.mm_s2, m]; simp
    refine ⟨?_, fun _ => G.ps2 m⟩
    dsimp only [R]; rw [G.mm_s2, G.f_same2 (by decide), G.es2 m, G.om2 m]
    by_cases o : G.Om u = 0
    · rw [o]; simp
    have ⟨p, q, r, s, t⟩ := (G.S2 (G.om_hit o) m (.refl D10 u)).one
    have k : e2' (act ezw u) = 1 - e2' u := by
      show wx u + wy u - wy u * zx u = 1 - (zx u + zy u - zy u * wx u)
      dsimp only [zx, zy, wx, wy]
      rcases G.nr_01 (Z u) (X u) with a | a <;> rcases G.nr_01 (Z u) (Y u) with b | b <;> rcases G.nr_01 (W u) (X u) with c | c <;> rcases G.nr_01 (W u) (Y u) with d | d <;>
        rw [a, b, c, d] <;> rw [a, b, c, d] at t <;> rw [a, b] at p <;> rw [c, d] at q <;> rw [a, c] at r <;> rw [b, d] at s <;> omega
    rw [k]; grind
  have b := (G.j1 (l := 0) (x := 0)).box fun u => G.mm u * G.f 10 u * zy u * G.Om u
  rw [box_congr nd (g := fun u => G.mm u * zx u * G.Om u - G.mm u * G.f 10 u * zx u * G.Om u) fun u _ => by
    rw [G.mm_s1, show zy (act exy u) = zx u from rfl]; by_cases m : G.mm u = 0
    · rw [m]; simp
    rw [G.ps1 m, G.om1 m]; grind, box_sub] at b
  have c := (G.j2 (l := 0) (x := 0)).box fun u => G.mm u * G.f 10 u * (zy u * wx u) * G.Om u
  rw [box_congr nd (g := fun u => -1 * (G.mm u * G.f 10 u * (zx u * wy u) * G.Om u)) fun u _ => by
    rw [G.mm_s2, G.f_same2 (by decide), show zy (act ezw u) = wy u from rfl, show wx (act ezw u) = zx u from rfl]; by_cases m : G.mm u = 0
    · rw [m]; simp
    rw [G.om2 m]; grind, box_mul] at c
  have s : box (G.len 0) D10 R (zb 0) = G.P1 - (box (G.len 0) D10 (fun u => G.mm u * G.f 10 u * zx u * G.Om u) (zb 0) + box (G.len 0) D10 (fun u => G.mm u * G.f 10 u * zy u * G.Om u) (zb 0) -
      box (G.len 0) D10 (fun u => G.mm u * G.f 10 u * (zy u * wx u) * G.Om u) (zb 0)) := by
    unfold P1; rw [← box_add, ← box_sub, ← box_sub]; congr 1; funext u; dsimp only [R, e2']; grind
  have t0 : box (G.len 0) D10 (fun u => G.mm u * zx u * G.Om u) (zb 0) = G.T0 := rfl
  have t3 : box (G.len 0) D10 (fun u => G.mm u * G.f 10 u * (zx u * wy u) * G.Om u) (zb 0) = G.T3 := rfl
  omega
/-! ## 5.3 -/
/-- e is replaced by 1 at l = 1; the length of l is 1 -/
noncomputable def g53 (i : Nat) (u : V) : Int := if i = 9 ∧ 1 ≤ u 11 then 1 else G.f i u
theorem t0 : 2 ∣ G.T0 := by
  have e : ∀ i, i ≠ 9 → G.g53 i = G.f i := fun i h => funext fun u => by unfold g53; simp [h]
  have L : ∀ i, i < 9 → G.f i ∈ J10.map G.g53 := fun i hi => List.mem_map.2 ⟨i, by revert i; decide, e i (by omega)⟩
  have Fa : ∀ a ∈ J10.map G.g53, G.Fam PS a := fun a ha => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha; intro u z p q; unfold g53; rw [G.fam_f j u z p q, q 11 (by omega)]
  have H := homotopy_free (D := D10) (l := 11) (n := G.len 1) (v := zb 0) (c := fun u => G.mm u * G.nr (Z u) (X u)) (L := J10.map G.g53) (by decide) (fun i hi => by
    by_cases h : i = 9
    · subst h; exact G.face_b rfl (fun u h => ne_l h) L
    have h8 : i < 9 := by have : i < 10 := (by revert i; decide); omega
    exact G.faces h8 (G.len_8 i h8) (by revert i; decide) (.mul G G.fam_mm (.nr G (by simp) (by simp))) Fa (fun u h => ne_l h) fun i hi => L i (by omega)) fun u _ h i hi => by
      have E : Cube (D10 ++ [11]) u (Coch.up i u) := Edge.up ⟨hi, rfl, .refl _ u⟩
      dsimp only; rw [(G.S1m (fun i hi => h _ (L i (by omega))) E).1]; by_cases m : G.mm u = 0
      · rw [m]; simp
      rw [(G.S2 (fun i hi => h _ (L i hi)) m E).nzx]
  rw [sl_box (by decide) (by decide), sl_box (by decide) (by decide), box_dead (a := G.g53 9) (by decide) (List.mem_map_of_mem (by decide)) fun x y h => by
    have := h 11 (by decide); have q : Coch.set 11 (G.len 1 11) (zb 0) 11 = 1 := rfl
    unfold g53; rw [ite_eq_left (by omega), ite_eq_left (by omega)], show Coch.set 11 0 (zb 0) = zb 0 from set_self 11 (zb 0)] at H
  have z0 : box (G.len 1) D10 (fun u => G.mm u * G.nr (Z u) (X u) * wd (J10.map G.g53) D10 u) (zb 0) = G.T0 := by
    refine Eq.trans ?_ (show box (G.len 1) D10 (fun u => G.mm u * G.nr (Z u) (X u) * wd (J10.map G.f) D10 u) (zb 0) = G.T0 from rfl)
    refine box_congr (by decide) fun u hu => ?_
    have k : Coch.set 11 0 u = u := by have := (hu 11).2 (by decide); rw [show zb 0 11 = 0 from rfl] at this; rw [← this]; exact set_self ..
    have w := fun L => wd_set (L := L) (D := D10) (v := u) (i := 11) (by decide) (by decide) 0
    rw [k] at w; rw [w, w (J10.map G.f)]; simp [g53, Coch.set]
  rw [z0] at H; omega
/-- PART A -/
theorem t3_even : 2 ∣ G.T3 := by
  have := G.xb_x0; have := G.xb_p1; have := G.p1_t; have := G.t0; omega
end Grid
end Sheets
