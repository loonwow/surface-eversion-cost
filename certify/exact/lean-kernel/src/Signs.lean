/- When the integral of a product of differences does not change: closed boxes, homotopies, permutations of the functions, parity under exchanges.
   All statements that are used later are statements mod 2. -/
import Cochain
namespace Coch
section
variable {n : Nat → Nat} {D : List Nat} {v : V} {c : V → Int}

/-! ## Faces that contribute nothing (2.2) -/
/-- a takes the same values at the two ends of direction i -/
def Per (n : Nat → Nat) (i : Nat) (a : V → Int) : Prop := ∀ u, a (set i (n i) u) = a (set i 0 u)
/-- at both ends of direction i, a does not depend on coordinate j -/
def Pole (n : Nat → Nat) (i j : Nat) (a : V → Int) : Prop := ∀ y, y = 0 ∨ y = (n i : Int) → ∀ x u, a (set j x (set i y u)) = a (set i y u)
/-- The faces of direction i vanish for the prefix c and a list of functions: all are periodic, or a direction j is dead there, or c is 0 where all change. -/
def Face (n : Nat → Nat) (D : List Nat) (v : V) (c : V → Int) (L : List (V → Int)) (i : Nat) : Prop :=
  (Per n i c ∧ ∀ a ∈ L, Per n i a) ∨ (∃ j ∈ D, j ≠ i ∧ ∀ a ∈ L, Pole n i j a) ∨
  ∀ E u, (i :: E).Perm D → Rg n D v u → u i = 0 ∨ u i = n i → (∀ a ∈ L, Hit E u (dif a)) → c u = 0
/-- the same for a list of 1-cochains -/
def FaceC (n : Nat → Nat) (D : List Nat) (v : V) (c : V → Int) (C : List (Nat → V → Int)) (i : Nat) : Prop :=
  (Per n i c ∧ ∀ x ∈ C, ∀ j, j ≠ i → Per n i (x j)) ∨ (∃ j ∈ D, j ≠ i ∧ ∀ x ∈ C, ∀ y, y = 0 ∨ y = (n i : Int) → ∀ u, x j (set i y u) = 0) ∨
  ∀ E u, (i :: E).Perm D → Rg n D v u → u i = 0 ∨ u i = n i → (∀ x ∈ C, Hit E u x) → c u = 0
theorem Per.dif {i j a} (h : Per n i a) (k : j ≠ i) : Per n i (dif a j) := fun u => by
  unfold Coch.dif; rw [← set_up k.symm, ← set_up k.symm, h, h]
theorem Pole.dif {i j a} (h : Pole n i j a) (y) (hy : y = 0 ∨ y = (n i : Int)) (u) : dif a j (set i y u) = 0 := by
  unfold Coch.dif; rw [up_eq, h y hy]; omega
/-- products of two differences on one edge may occur among the 1-cochains -/
theorem Face.toC {L C i} (h : Face n D v c L i) (h1 : ∀ x ∈ C, (∃ a ∈ L, x = dif a) ∨ ∃ a ∈ L, ∃ b ∈ L, x = sq a b)
    (h2 : ∀ a ∈ L, ∃ x ∈ C, x = dif a ∨ ∃ b, x = sq a b ∨ x = sq b a) : FaceC n D v c C i := by
  rcases h with ⟨h, k⟩ | ⟨j, hj, ne, k⟩ | h
  · refine .inl ⟨h, fun x hx j ne => ?_⟩
    rcases h1 x hx with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
    · exact (k a ha).dif ne
    · intro u; unfold sq; rw [(k a ha).dif ne, (k b hb).dif ne]
  · refine .inr (.inl ⟨j, hj, ne, fun x hx y hy u => ?_⟩)
    rcases h1 x hx with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
    · exact (k a ha).dif y hy u
    · unfold sq; rw [(k a ha).dif y hy u, Int.zero_mul]
  · refine .inr (.inr fun E u p r e H => h E u p r e fun a ha => ?_)
    obtain ⟨x, hx, k⟩ := h2 a ha; obtain ⟨j, z, s, ne⟩ := H x hx
    refine ⟨j, z, s, fun e => ne ?_⟩
    rcases k with rfl | ⟨b, rfl | rfl⟩
    · exact e
    · unfold sq; rw [e, Int.zero_mul]
    · unfold sq; rw [e, Int.mul_zero]
theorem Face.wd {L i} (h : Face n D v c L i) : FaceC n D v c (L.map dif) i :=
  h.toC (fun x hx => by obtain ⟨a, ha, e⟩ := List.mem_map.1 hx; exact .inl ⟨a, ha, e.symm⟩) fun a ha => ⟨_, List.mem_map_of_mem ha, .inl rfl⟩
theorem FaceC.zero {C P i Q} (nd : (P ++ i :: Q).Nodup) (h : FaceC n (P ++ i :: Q) v c C i) :
    box n (P ++ Q) (fun u => c u * cups C (P ++ Q) u) (set i (n i) v) - box n (P ++ Q) (fun u => c u * cups C (P ++ Q) u) (set i 0 v) = 0 := by
  have m := List.perm_middle (l₁ := P) (a := i) (l₂ := Q)
  have ⟨ni, nq⟩ := List.nodup_cons.1 (m.nodup_iff.1 nd)
  rcases h with ⟨h, k⟩ | h
  · rw [box_set ni, box_set ni, ← box_sub]; refine box_zero nq fun u _ => ?_
    have T := fun y (hy : ∀ x ∈ C, ∀ j, j ≠ i → ∀ u, x j (set i y u) = x j (set i 0 u)) =>
      Tr.cups (θ := id) (J := set i y) (D := P ++ Q) (v := u) C (y := id) (x := fun x j u => x j (set i 0 u)) (ε := fun _ => 1)
        (fun j hj u => set_up (by rintro rfl; exact ni hj) ..) (fun x hx j u e => by rw [Int.one_mul]; exact hy x hx j (by rintro rfl; exact ni e.1) u) _ _ (.top nq u)
    have a := T (n i) k; have b := T 0 fun _ _ _ _ _ => rfl
    simp only [List.map_id] at a b; rw [a, b, h]; omega
  · have : ∀ y, y = 0 ∨ y = (n i : Int) → box n (P ++ Q) (fun u => c u * cups C (P ++ Q) u) (set i y v) = 0 := fun y hy => by
      refine box_zero nq fun u hu => ?_
      have ui : u i = y := by rw [(hu i).2 ni]; simp [set]
      by_cases e : cups C (P ++ Q) u = 0
      · rw [e, Int.mul_zero]
      rcases h with ⟨j, hj, ne, k⟩ | h
      · refine absurd (cups_dead (.top nq u) ((List.mem_cons.1 (m.subset hj)).resolve_left ne) fun x hx z hz => ?_) e
        have : z = set i y z := by rw [← ui, ← (hz.2.2 i).resolve_right fun q => ni q.1, set_self]
        rw [this]; exact k x hx y hy z
      · rw [h (P ++ Q) u m.symm (fun k => ?_) (ui ▸ hy) fun x hx => cups_ne (.top nq u) e x hx, Int.zero_mul]
        have a := hu k; have b := @List.Perm.mem_iff _ k _ _ m; simp only [set, List.mem_cons] at *; grind
    rw [this _ (.inr rfl), this _ (.inl rfl)]; rfl
/-- 2.2 a closed box -/
theorem closed_box {C} (nd : D.Nodup) (h : ∀ i ∈ D, FaceC n D v c C i) : box n D (d (fun E u => c u * cups C E u) D) v = 0 := by
  rw [stokes nd]; refine alt_zero fun P i Q e => ?_
  subst e; exact FaceC.zero nd (h i (by simp))
/-- c is constant on the cubes where all functions change -/
def Const (n : Nat → Nat) (D : List Nat) (v : V) (c : V → Int) (L : List (V → Int)) : Prop :=
  ∀ u, In n D v u → (∀ a ∈ L, Hit D u (dif a)) → ∀ i ∈ D, c (up i u) = c u
/-- then c can be taken out of the derivative -/
theorem cup_const {C} {q : V → Int} {u} (nd : D.Nodup) (h : (∀ x ∈ C, Hit D u x) → ∀ i ∈ D, c (up i u) = c u) :
    cup (dif fun u => c u * q u) (cups C) D u = c u * cup (dif q) (cups C) D u := by
  unfold cup; rw [← alt_mul]; refine alt_congr fun P i Q e => ?_
  subst e; have s := Cell.top nd u
  by_cases e : cups C (P ++ Q) (up i u) = 0
  · rw [e]; simp
  · have := h (cups_ne s.step e) i s.edge.1; simp only [dif, this]; grind
theorem cup_const' {C} {u} (nd : D.Nodup) (h : (∀ x ∈ C, Hit D u x) → ∀ i ∈ D, c (up i u) = c u) : cup (dif c) (cups C) D u = 0 := by
  have := cup_const (q := fun _ => 1) nd h; simp only [Int.mul_one] at this; rw [this]
  unfold cup; rw [alt_zero fun _ _ _ _ => by simp [dif], Int.mul_zero]

/-! ## Homotopies (2.3) -/
/-- the function a at l = x -/
def sl (l : Nat) (x : Int) (a : V → Int) : V → Int := fun u => a (set l x u)
/-- the ends of a homotopy with parameter l, exactly -/
theorem homotopy_eq {l L} (nd : (D ++ [l]).Nodup) (hF : ∀ i ∈ D, Face n (D ++ [l]) v c L i) :
    box n (D ++ [l]) (cup (dif c) (wd L) (D ++ [l])) v = (-1) ^ D.length *
      (box n D (fun u => sl l (n l) c u * wd (L.map (sl l (n l))) D u) v - box n D (fun u => sl l 0 c u * wd (L.map (sl l 0)) D u) v) := by
  have ⟨nD, _, q⟩ := List.nodup_append.1 nd
  have hl : l ∉ D := fun h => q l h l (by simp) rfl
  have e : d (fun E u => c u * wd L E u) (D ++ [l]) = cup (dif c) (wd L) (D ++ [l]) := by funext u; rw [d_mul, d_wd]; simp
  rw [← e, stokes nd, alt_last fun P i Q e => ?_]
  · congr 1; rw [box_set hl, box_set hl]; congr 1
    · congr 1; funext u; rw [wd_set nD hl]; rfl
    · congr 1; funext u; rw [wd_set nD hl]; rfl
  · subst e; have h := (hF i (by simp)).wd
    rw [List.append_assoc, List.cons_append] at nd h; rw [List.append_assoc]; exact h.zero nd
theorem homotopy {l L} (nd : (D ++ [l]).Nodup) (hF : ∀ i ∈ D, Face n (D ++ [l]) v c L i)
    (hd : 2 ∣ box n (D ++ [l]) (cup (dif c) (wd L) (D ++ [l])) v) :
    2 ∣ box n D (fun u => sl l (n l) c u * wd (L.map (sl l (n l))) D u) v - box n D (fun u => sl l 0 c u * wd (L.map (sl l 0)) D u) v := by
  rw [homotopy_eq nd hF] at hd
  rcases (show ∀ k : Nat, (-1 : Int) ^ k = 1 ∨ (-1 : Int) ^ k = -1 from fun k => by induction k with | zero => simp | succ k ih => rw [Int.pow_succ]; omega) D.length with e | e <;>
    rw [e] at hd <;> omega
/-- 2.3 -/
theorem homotopy_free {l L} (nd : (D ++ [l]).Nodup) (hF : ∀ i ∈ D, Face n (D ++ [l]) v c L i) (hc : Const n (D ++ [l]) v c L) :
    2 ∣ box n D (fun u => sl l (n l) c u * wd (L.map (sl l (n l))) D u) v - box n D (fun u => sl l 0 c u * wd (L.map (sl l 0)) D u) v :=
  homotopy nd hF (box_dvd nd fun u hu => by
    unfold wd; rw [cup_const' nd fun h => hc u hu fun a ha => h _ (List.mem_map_of_mem ha)]; exact Int.dvd_zero 2)

/-! ## Permutations of the functions (2.4) -/
section
variable {ι : Type _} (f : ι → V → Int)
/-- the product in which two neighbours a, b are replaced by sq a b -/
def mid (A : List (V → Int)) (a b : V → Int) (R : List (V → Int)) : List (Nat → V → Int) := A.map dif ++ sq a b :: R.map dif
theorem mid_hit {A a b R u} (h : ∀ x ∈ mid A a b R, Hit D u x) : ∀ y ∈ A ++ a :: b :: R, Hit D u (dif y) := fun y hy => by
  have ⟨i, z, s, ne⟩ := h (sq a b) (by simp [mid])
  rcases List.mem_append.1 hy with hy | hy
  · exact h _ (List.mem_append_left _ (List.mem_map_of_mem hy))
  rcases List.mem_cons.1 hy with rfl | hy
  · exact ⟨i, z, s, fun e => ne (by unfold sq; rw [e, Int.zero_mul])⟩
  rcases List.mem_cons.1 hy with rfl | hy
  · exact ⟨i, z, s, fun e => ne (by unfold sq; rw [e, Int.mul_zero])⟩
  · exact h _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hy)))
/-- exchange of two neighbours -/
theorem swap_step {A a b R} (nd : D.Nodup) (hF : ∀ i ∈ D, Face n D v c (A ++ a :: b :: R) i)
    (hd : 2 ∣ box n D (cup (dif c) (cups (mid A a b R)) D) v) :
    2 ∣ box n D (fun u => c u * wd (A ++ a :: b :: R) D u) v - box n D (fun u => c u * wd (A ++ b :: a :: R) D u) v := by
  have k := closed_box (c := c) (C := mid A a b R) nd fun i hi => (hF i hi).toC (fun x hx => by
    simp only [mid, List.mem_append, List.mem_cons, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | rfl | ⟨y, hy, rfl⟩
    · exact .inl ⟨y, by simp [hy], rfl⟩
    · exact .inr ⟨a, by simp, b, by simp, rfl⟩
    · exact .inl ⟨y, by simp [hy], rfl⟩) fun y hy => by
    simp only [List.mem_append, List.mem_cons] at hy
    rcases hy with hy | rfl | rfl | hy
    · exact ⟨dif y, by simp only [mid, List.mem_append, List.mem_map]; exact .inl ⟨y, hy, rfl⟩, .inl rfl⟩
    · exact ⟨sq y b, by simp [mid], .inr ⟨b, .inl rfl⟩⟩
    · exact ⟨sq a y, by simp [mid], .inr ⟨a, .inr rfl⟩⟩
    · exact ⟨dif y, by simp only [mid, List.mem_append, List.mem_cons, List.mem_map]; exact .inr (.inr ⟨y, hy, rfl⟩), .inl rfl⟩
  have e : ∀ L : List (V → Int), wd (A ++ L) = (A.map dif).foldr cup (wd L) := fun L => by simp only [wd, cups, List.map_append, List.foldr_append]
  have F := d_front A (w := cup (sq a b) (wd R)) (w' := fun D v => wd (a :: b :: R) D v + wd (b :: a :: R) D v) (s := -1) fun D v => by
    rw [d_sq, show d (wd R) = fun _ _ => 0 from funext fun D => funext fun v => d_wd R D v]
    have := cup_mul' (sq a b) (wd R) 0 D v; simp only [Int.zero_mul] at this; rw [this]; simp only [wd_cons]; omega
  have G : ∀ (A : List (V → Int)) w w' D v, (A.map dif).foldr cup (fun D v => w D v + w' D v) D v = (A.map dif).foldr cup w D v + (A.map dif).foldr cup w' D v := by
    intro A w w'; induction A with
    | nil => intros; rfl
    | cons x A ih => intro D v; simp only [List.map_cons, List.foldr_cons]; rw [show (A.map dif).foldr cup _ = _ from funext fun D => funext fun v => ih D v, cup_add']
  have m : cups (mid A a b R) = (A.map dif).foldr cup (cup (sq a b) (wd R)) := by simp only [mid, cups, wd, List.foldr_append, List.foldr_cons]
  rw [show d (fun E u => c u * cups (mid A a b R) E u) D = fun u => cup (dif c) (cups (mid A a b R)) D u + (-1) ^ A.length * -1 *
    (c u * wd (A ++ a :: b :: R) D u + c u * wd (A ++ b :: a :: R) D u) from funext fun u => by rw [d_mul, m, F, G, e, e]; grind, box_add, box_mul, box_add] at k
  rcases (show ∀ k : Nat, (-1 : Int) ^ k = 1 ∨ (-1 : Int) ^ k = -1 from fun k => by induction k with | zero => simp | succ k ih => rw [Int.pow_succ]; omega) A.length with e | e <;>
    rw [e] at k <;> omega
/-- The functions f i, i in I, may be permuted behind a fixed front A if all the corrections are even. -/
theorem permute {I I' : List ι} (p : I.Perm I') : ∀ (A) (_ : D.Nodup) (_ : ∀ i ∈ D, Face n D v c (A ++ I.map f) i)
    (_ : ∀ X a b R, (X ++ a :: b :: R).Perm I → 2 ∣ box n D (cup (dif c) (cups (mid (A ++ X.map f) (f a) (f b) (R.map f))) D) v),
    2 ∣ box n D (fun u => c u * wd (A ++ I.map f) D u) v - box n D (fun u => c u * wd (A ++ I'.map f) D u) v := by
  induction p with
  | nil => intros; simp
  | cons x p ih =>
    intro A nd hF hd; have := ih (A ++ [f x]) nd (by simpa using hF) fun X a b R q => by simpa using hd (x :: X) a b R (q.cons x)
    simpa using this
  | swap x y R => intro A nd hF hd; exact swap_step nd (by simpa using hF) (by simpa using hd [] y x R (.refl _))
  | trans p q ih ih' =>
    intro A nd hF hd
    have a := ih A nd hF hd
    have b := ih' A nd (fun i hi => by
      have m : ∀ a, a ∈ A ++ List.map f _ ↔ a ∈ A ++ List.map f _ := fun a => ((p.map f).append_left A).mem_iff
      have := hF i hi; simp only [Face, m] at this; exact this) fun X a b R r => hd X a b R (r.trans p.symm)
    omega
/-- 2.4 -/
theorem permute_free {L L' : List (V → Int)} (p : L.Perm L') (nd : D.Nodup) (hF : ∀ i ∈ D, Face n D v c L i) (hc : Const n D v c L) :
    2 ∣ box n D (fun u => c u * wd L D u) v - box n D (fun u => c u * wd L' D u) v := by
  have := permute id p [] nd (by simpa using hF) fun X a b R q => box_dvd nd fun u hu => by
    rw [cup_const' nd fun h => hc u hu fun y hy => mid_hit h y (by simpa using q.symm.subset hy)]; exact Int.dvd_zero 2
  simpa using this
end

/-! ## Parity under exchanges (2.5, 2.6) -/
section
variable {σ s1 s2 : Nat → Nat}
theorem act_up' (h : Inv n D v σ) : ∀ i ∈ D, ∀ u, act σ (up i u) = up (σ i) (act σ u) := fun i _ u => act_up h.inv i u
/-- 2.6: one exchange changes the signs of dψ and of w; z is an invariant 1-cochain. -/
theorem even_one (h : Inv n D v σ) {ψ : V → Int} {z : Nat → V → Int} {w : Co} (sk : Skew w)
    (H : ∀ u, In n D v u → c (act σ u) = c u ∧ (c u ≠ 0 → (∀ x, Cube D u x → ψ (act σ x) = 1 - ψ x) ∧
      (∀ i x, Edge D u i x → z (σ i) (act σ x) = z i x) ∧ Tr σ (act σ) D u (-1) w w)) :
    2 ∣ box n D (fun u => c u * cup (fun i u => z i u * dif ψ i u) w D u) v := by
  rw [h.half (q := ψ) fun u hu => ?_]
  · omega
  have ⟨a, b⟩ := H u hu; rw [a]; by_cases e : c u = 0
  · simp [e]
  have ⟨b, k, t⟩ := b e
  have T := h.tr (sk.cup _) (Tr.cup (c := fun i u => z i u * dif ψ i u) (c' := fun i u => z i u * dif ψ i u) (δ := -1) (act_up' h) (fun i x s => by
    have := Rel.dif (ε := -1) (f := ψ) (g := ψ) (act_up' h) (fun x hx => by unfold Rel; rw [b x hx]; omega) i x s; rw [k i x s, this]; grind) t)
  exact ⟨by rw [T]; grind, fun _ => b u (.refl D u)⟩
/-- What 2.5 needs of the functions e, ψ (of x and y), e', ψ' (of z and w) at the points of one cube. -/
structure Flip (s1 s2 : Nat → Nat) (e ψ e' ψ' : V → Int) (x : V) : Prop where
  e1 : e (act s1 x) = 1 - e x
  e2 : e (act s2 x) = e x
  ψ1 : ψ (act s1 x) = 1 - ψ x
  ψ2 : ψ (act s2 x) = ψ x
  e'1 : e' (act s1 x) = e' x
  e'2 : e' (act s2 x) = 1 - e' x
  ψ'2 : ψ' (act s2 x) = 1 - ψ' x
/-- 2.5, the basic parity lemma -/
theorem even_two (h1 : Inv n D v s1) (h2 : Inv n D v s2) {e ψ e' ψ' : V → Int} {z : Nat → V → Int} {w : Co} (sk : Skew w)
    (H : ∀ u, In n D v u → c (act s1 u) = c u ∧ c (act s2 u) = c u ∧ (c u ≠ 0 → (∀ x, Cube D u x → Flip s1 s2 e ψ e' ψ' x) ∧
      (∀ i x, Edge D u i x → z (s1 i) (act s1 x) = z i x ∧ z (s2 i) (act s2 x) = z i x) ∧ Tr s1 (act s1) D u (-1) w w ∧ Tr s2 (act s2) D u (-1) w w)) :
    2 ∣ box n D (fun u => c u * cup (fun i u => z i u * dif (fun u => ψ u * e' u) i u) (cup (dif e) w) D u) v := by
  let W := cup (dif e) w
  have R : ∀ {σ : Nat → Nat} {a : V → Int} {u ε}, Inv n D v σ → (∀ x, Cube D u x → Rel ε (a x) (a (act σ x))) →
      ∀ i x, Edge D u i x → dif a (σ i) (act σ x) = ε * dif a i x := fun h k => Rel.dif (act_up' h) k
  have r : ∀ x y : Int, y = 1 - x → Rel (-1) x y := fun x y h => by unfold Rel; omega
  have r' : ∀ x y : Int, y = x → Rel 1 x y := fun x y h => by unfold Rel; omega
  -- e' dψ and dψ de' change sign under the first exchange
  have A := h1.int (c := fun u => c u * e' u) (c' := fun u => c u * e' u) (w := cup (fun i u => z i u * dif ψ i u) W) (w' := cup (fun i u => z i u * dif ψ i u) W)
    (ε := -1 * (-1 * -1)) ((sk.cup _).cup _) fun u hu => by
      have ⟨a, _, b⟩ := H u hu; rw [a]; by_cases q : c u = 0
      · simp [q]
      have ⟨f, k, t, _⟩ := b q
      exact ⟨by rw [(f u (.refl D u)).e'1], fun _ => .cup (act_up' h1) (fun i x s => by rw [(k i x s).1, R h1 (fun x hx => r _ _ (f x hx).ψ1) i x s]; grind)
        (.cup (act_up' h1) (R h1 fun x hx => r _ _ (f x hx).e1) t)⟩
  have B := h1.int (c := c) (c' := c) (w := cup (fun i u => z i u * sq ψ e' i u) W) (w' := cup (fun i u => z i u * sq ψ e' i u) W)
    (ε := -1 * (-1 * -1)) ((sk.cup _).cup _) fun u hu => by
      have ⟨a, _, b⟩ := H u hu
      refine ⟨a, fun q => ?_⟩
      have ⟨f, k, t, _⟩ := b q
      exact .cup (act_up' h1) (fun i x s => by
        unfold sq; rw [(k i x s).1, R h1 (fun x hx => r _ _ (f x hx).ψ1) i x s, R h1 (fun x hx => r' _ _ (f x hx).e'1) i x s]; grind)
        (.cup (act_up' h1) (R h1 fun x hx => r _ _ (f x hx).e1) t)
  -- ψ de' is invariant under the second one, which exchanges ψ' and 1 - ψ'
  have C : 2 ∣ box n D (fun u => (c u * ψ u) * cup (fun i u => z i u * dif e' i u) W D u) v := by
    rw [h2.half (q := ψ') fun u hu => ?_]
    · omega
    have ⟨_, a, b⟩ := H u hu; rw [a]; by_cases q : c u = 0
    · simp [q]
    have ⟨f, k, _, t⟩ := b q
    have T := h2.tr ((sk.cup _).cup _) (Tr.cup (c := fun i u => z i u * dif e' i u) (c' := fun i u => z i u * dif e' i u) (δ := -1) (act_up' h2)
      (fun i x s => by rw [(k i x s).2, R h2 (fun x hx => r _ _ (f x hx).e'2) i x s]; grind) (.cup (act_up' h2) (R h2 fun x hx => r' _ _ (f x hx).e2) t))
    have := f u (.refl D u); exact ⟨by rw [T, this.ψ2]; grind, fun _ => this.ψ'2⟩
  rw [show (fun u => c u * cup (fun i u => z i u * dif (fun u => ψ u * e' u) i u) (cup (dif e) w) D u) = fun u =>
    (c u * e' u) * cup (fun i u => z i u * dif ψ i u) W D u + c u * cup (fun i u => z i u * sq ψ e' i u) W D u + (c u * ψ u) * cup (fun i u => z i u * dif e' i u) W D u from
    funext fun u => by
      rw [show cup (dif e) w = W from rfl, Int.mul_assoc, Int.mul_assoc, ← Int.mul_add, ← Int.mul_add]; congr 1
      simp only [cup, ← alt_mul, ← alt_add]; exact alt_congr fun _ _ _ _ => by simp only [sq, dif]; grind, box_add, box_add]
  omega

/-! ## 2.3 and 2.4 with symmetry. The functions are f i, i in I; ε i = -1 if the exchange changes f i into 1 - f i, and 1 if it keeps it. -/
variable {ι : Type _} {I I' : List ι} {f : ι → V → Int} {ε ε1 ε2 : ι → Int}
theorem tr_wd (h : Inv n D v σ) {u} (k : ∀ i ∈ I, ∀ x, Cube D u x → Rel (ε i) (f i x) (f i (act σ x))) (s : (I.map ε).prod = -1) :
    Tr σ (act σ) D u (-1) (wd (I.map f)) (wd (I.map f)) := s ▸ Tr.wd I (act_up' h) k
theorem tr_mid (h : Inv n D v σ) {u X a b R} (p : (X ++ a :: b :: R).Perm I) (k : ∀ i ∈ I, ∀ x, Cube D u x → Rel (ε i) (f i x) (f i (act σ x)))
    (s : (I.map ε).prod = -1) : Tr σ (act σ) D u (-1) (cups (mid (X.map f) (f a) (f b) (R.map f))) (cups (mid (X.map f) (f a) (f b) (R.map f))) := by
  have K := fun i hi => Rel.dif (act_up' h) (k i (p.subset hi))
  have T := Tr.front X (x := fun i => dif (f i)) (y := fun i => dif (f i)) (act_up' h) (fun i hi => K i (by simp [hi]))
    (.cup (c := sq (f a) (f b)) (c' := sq (f a) (f b)) (δ := ε a * ε b) (act_up' h) (fun i x s => by unfold sq; rw [K a (by simp) i x s, K b (by simp) i x s]; grind)
      (Tr.wd R (act_up' h) fun i hi => k i (p.subset (by simp [hi]))))
  have e : (I.map ε).prod = (X.map ε).prod * (ε a * ε b * (R.map ε).prod) := by
    have : ((X ++ a :: b :: R).map ε).prod = (I.map ε).prod := (p.map ε).foldr_eq' (f := (· * ·)) (fun a _ b _ c => Int.mul_left_comm b a c) 1
    rw [← this]; simp [Int.mul_assoc]
  rw [← s, e]; simpa [mid, cups, wd, List.foldr_append, List.map_map, Function.comp_def] using T
/-- hypotheses of the symmetric versions with one exchange: prefix c ψ -/
structure Sym1 (n : Nat → Nat) (D : List Nat) (v : V) (σ : Nat → Nat) (c ψ : V → Int) (I : List ι) (f : ι → V → Int) (ε : ι → Int) : Prop where
  inv : Inv n D v σ
  sign : (I.map ε).prod = -1
  const : Const n D v c (I.map f)
  mask : ∀ u, In n D v u → c (act σ u) = c u
  flip : ∀ u, In n D v u → c u ≠ 0 → ∀ x, Cube D u x → ψ (act σ x) = 1 - ψ x ∧ ∀ i ∈ I, Rel (ε i) (f i x) (f i (act σ x))
/-- and with two exchanges: prefix c ψ e', the first function is e -/
structure Sym2 (n : Nat → Nat) (D : List Nat) (v : V) (s1 s2 : Nat → Nat) (c e ψ e' ψ' : V → Int) (I : List ι) (f : ι → V → Int) (ε1 ε2 : ι → Int) : Prop where
  inv1 : Inv n D v s1
  inv2 : Inv n D v s2
  sign1 : (I.map ε1).prod = -1
  sign2 : (I.map ε2).prod = -1
  const : Const n D v c (e :: I.map f)
  mask : ∀ u, In n D v u → c (act s1 u) = c u ∧ c (act s2 u) = c u
  flip : ∀ u, In n D v u → c u ≠ 0 → ∀ x, Cube D u x → Flip s1 s2 e ψ e' ψ' x ∧
    ∀ i ∈ I, Rel (ε1 i) (f i x) (f i (act s1 x)) ∧ Rel (ε2 i) (f i x) (f i (act s2 x))
theorem Sym1.even {ψ : V → Int} (h : Sym1 n D v σ c ψ I f ε) {C} (hC : ∀ u, (∀ x ∈ C, Hit D u x) → ∀ a ∈ I.map f, Hit D u (dif a))
    (t : ∀ u, In n D v u → c u ≠ 0 → Tr σ (act σ) D u (-1) (cups C) (cups C)) : 2 ∣ box n D (cup (dif fun u => c u * ψ u) (cups C) D) v := by
  have E := even_one h.inv (z := fun _ _ => 1) (skew_cups C) fun u hu =>
    ⟨h.mask u hu, fun q => ⟨fun x hx => (h.flip u hu q x hx).1, fun _ _ _ => rfl, t u hu q⟩⟩
  rw [box_congr h.inv.nd fun u hu => cup_const h.inv.nd fun k => h.const u hu (hC u k)]; simp only [Int.one_mul] at E; exact E
theorem Sym2.even {e ψ e' ψ' : V → Int} (h : Sym2 n D v s1 s2 c e ψ e' ψ' I f ε1 ε2) {C}
    (hC : ∀ u, (∀ x ∈ C, Hit D u x) → ∀ a ∈ I.map f, Hit D u (dif a))
    (t : ∀ u, In n D v u → c u ≠ 0 → Tr s1 (act s1) D u (-1) (cups C) (cups C) ∧ Tr s2 (act s2) D u (-1) (cups C) (cups C)) :
    2 ∣ box n D (cup (dif fun u => c u * (ψ u * e' u)) (cups (dif e :: C)) D) v := by
  have E := even_two h.inv1 h.inv2 (z := fun _ _ => 1) (skew_cups C) fun u hu =>
    ⟨(h.mask u hu).1, (h.mask u hu).2, fun q => ⟨fun x hx => (h.flip u hu q x hx).1, fun _ _ _ => ⟨rfl, rfl⟩, t u hu q⟩⟩
  rw [box_congr h.inv1.nd fun u hu => cup_const h.inv1.nd fun k => h.const u hu fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact k _ (by simp)
    · exact hC u (fun x hx => k x (by simp [hx])) a ha]
  simp only [Int.one_mul] at E; exact E
theorem hit_wd {L : List (V → Int)} {u} (h : ∀ x ∈ L.map dif, Hit D u x) : ∀ a ∈ L, Hit D u (dif a) := fun _ ha => h _ (List.mem_map_of_mem ha)
theorem hit_mid {X a b R u} (p : (X ++ a :: b :: R).Perm I) (h : ∀ x ∈ mid (X.map f) (f a) (f b) (R.map f), Hit D u x) : ∀ y ∈ I.map f, Hit D u (dif y) :=
  fun y hy => mid_hit h y (by simpa using (p.map f).symm.subset hy)
theorem homotopy_one {l} {ψ : V → Int} (h : Sym1 n (D ++ [l]) v σ c ψ I f ε) (hF : ∀ i ∈ D, Face n (D ++ [l]) v (fun u => c u * ψ u) (I.map f) i) :
    2 ∣ box n D (fun u => sl l (n l) (fun u => c u * ψ u) u * wd ((I.map f).map (sl l (n l))) D u) v -
      box n D (fun u => sl l 0 (fun u => c u * ψ u) u * wd ((I.map f).map (sl l 0)) D u) v :=
  homotopy h.inv.nd hF (h.even (fun _ => hit_wd) fun u hu q => tr_wd h.inv (fun i hi x hx => (h.flip u hu q x hx).2 i hi) h.sign)
theorem homotopy_two {l} {e ψ e' ψ' : V → Int} (h : Sym2 n (D ++ [l]) v s1 s2 c e ψ e' ψ' I f ε1 ε2)
    (hF : ∀ i ∈ D, Face n (D ++ [l]) v (fun u => c u * (ψ u * e' u)) (e :: I.map f) i) :
    2 ∣ box n D (fun u => sl l (n l) (fun u => c u * (ψ u * e' u)) u * wd ((e :: I.map f).map (sl l (n l))) D u) v -
      box n D (fun u => sl l 0 (fun u => c u * (ψ u * e' u)) u * wd ((e :: I.map f).map (sl l 0)) D u) v :=
  homotopy h.inv1.nd hF (h.even (fun _ => hit_wd) fun u hu q =>
    ⟨tr_wd h.inv1 (fun i hi x hx => ((h.flip u hu q x hx).2 i hi).1) h.sign1, tr_wd h.inv2 (fun i hi x hx => ((h.flip u hu q x hx).2 i hi).2) h.sign2⟩)
theorem permute_one {ψ : V → Int} (p : I.Perm I') (h : Sym1 n D v σ c ψ I f ε) (hF : ∀ i ∈ D, Face n D v (fun u => c u * ψ u) (I.map f) i) :
    2 ∣ box n D (fun u => (c u * ψ u) * wd (I.map f) D u) v - box n D (fun u => (c u * ψ u) * wd (I'.map f) D u) v :=
  permute f p [] h.inv.nd hF fun _ _ _ _ q => h.even (fun _ => hit_mid q) fun u hu k => tr_mid h.inv q (fun i hi x hx => (h.flip u hu k x hx).2 i hi) h.sign
theorem permute_two {e ψ e' ψ' : V → Int} (p : I.Perm I') (h : Sym2 n D v s1 s2 c e ψ e' ψ' I f ε1 ε2)
    (hF : ∀ i ∈ D, Face n D v (fun u => c u * (ψ u * e' u)) (e :: I.map f) i) :
    2 ∣ box n D (fun u => (c u * (ψ u * e' u)) * wd (e :: I.map f) D u) v - box n D (fun u => (c u * (ψ u * e' u)) * wd (e :: I'.map f) D u) v :=
  permute f p [e] h.inv1.nd hF fun _ _ _ _ q => h.even (fun _ => hit_mid q) fun u hu k =>
    ⟨tr_mid h.inv1 q (fun i hi x hx => ((h.flip u hu k x hx).2 i hi).1) h.sign1, tr_mid h.inv2 q (fun i hi x hx => ((h.flip u hu k x hx).2 i hi).2) h.sign2⟩
end
end

/-! ## The coordinates and their exchanges -/
section
abbrev kx := 0
abbrev ky := 1
abbrev px := 2
abbrev py := 3
abbrev kz := 4
abbrev kw := 5
abbrev pz := 6
abbrev pw := 7
/-- x ↔ y; z ↔ w; both; (x,y) ↔ (z,w). The other directions (t, b, b', l, ...) are 8, 9, ... and stay fixed. -/
def exy : Nat → Nat | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | i => i
def ezw : Nat → Nat | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6 | i => i
def eJ (i : Nat) : Nat := exy (ezw i)
def tau : Nat → Nat | 0 => 4 | 4 => 0 | 1 => 5 | 5 => 1 | 2 => 6 | 6 => 2 | 3 => 7 | 7 => 3 | i => i
theorem exy_inv (i) : exy (exy i) = i := by match i with | 0 | 1 | 2 | 3 | _ + 4 => rfl
theorem ezw_inv (i) : ezw (ezw i) = i := by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl
theorem eJ_inv (i) : eJ (eJ i) = i := by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl
theorem tau_inv (i) : tau (tau i) = i := by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl
/-- for a given list D the last three hypotheses are proved by `decide` -/
theorem Inv.of {n D v σ} (inv : ∀ i, σ (σ i) = i) (len : ∀ i, n (σ i) = n i) (base : ∀ i, v (σ i) = v i)
    (nd : D.Nodup) (perm : (D.map σ).Perm D) (sign : sgn (D.map σ) = sgn D) : Inv n D v σ := ⟨nd, inv, fun i _ => len i, perm, sign, base⟩
end

/-! ## Signs of real functions (2.1) -/
section
open Lean Lean.Grind Std
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- s is a sign of g, free where |g| ≤ η -/
def IsSign (η : α) (g : V → α) (s : V → Int) : Prop := ∀ v, (η < g v → s v = 1) ∧ (g v < -η → s v = 0)
/-- g changes by at most η in the cube at v -/
def Slow (η : α) (g : V → α) (D : List Nat) (v : V) : Prop := ∀ x y, Cube D v x → Cube D v y → g x ≤ g y + η
/-- where the sign changes, g is small on the whole cube -/
theorem support {η : α} {g s D v} (h : IsSign η g s) (k : Slow η g D v) (c : Hit D v (dif s)) : ∀ x, Cube D v x → -(2 * η) ≤ g x ∧ g x ≤ 2 * η := fun x hx => by
  obtain ⟨i, u, e, ne⟩ := c; unfold dif at ne
  have a := h u; have b := h (up i u); have := k _ _ e.up e.2.2; have := k _ _ e.2.2 e.up
  have := k _ _ e.up hx; have := k _ _ hx e.up; have := k _ _ e.2.2 hx; have := k _ _ hx e.2.2
  by_cases p : η < g u <;> by_cases q : η < g (up i u) <;> by_cases r : g u < -η <;> by_cases t : g (up i u) < -η <;> grind
open Classical in
/-- the sign of g, with the value o where g = 0 -/
noncomputable def sign (g : V → α) (o : V → Int) (v : V) : Int := if 0 < g v then 1 else if g v < 0 then 0 else o v
theorem sign_ok {η : α} (h : 0 ≤ η) (g : V → α) (o) : IsSign η g (sign g o) := fun v => by unfold sign; constructor <;> intro <;> grind
/-- symmetry of the sign, points u and u' -/
theorem sign_neg {g : V → α} {o u u'} (h : g u' = -g u) (k : g u = 0 → o u' = 1 - o u) : sign g o u' = 1 - sign g o u := by unfold sign; grind
theorem sign_same {g : V → α} {o u u'} (h : g u' = g u) (k : g u = 0 → o u' = o u) : sign g o u' = sign g o u := by unfold sign; grind
theorem sign_01 (g : V → α) {o v} (h : o v = 0 ∨ o v = 1) : sign g o v = 0 ∨ sign g o v = 1 := by unfold sign; grind
end
end Coch
