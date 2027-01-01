/- When the integral of a product of differences does not change: closed boxes, homotopies, permutations of the functions.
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
  ∀ E u, (i :: E).Perm D → Rg D v u → u i = 0 ∨ u i = n i → (∀ a ∈ L, Hit E u (dif a)) → c u = 0
theorem Per.dif {i j a} (h : Per n i a) (k : j ≠ i) : Per n i (dif a j) := fun u => by
  unfold Coch.dif; rw [← set_up k.symm, ← set_up k.symm, h, h]
/-- the product of the differences of the functions in l on the same edge: df [a] = dif a, df [a, b] = sq a b -/
def df : List (V → Int) → Nat → V → Int
  | [] => fun _ _ => 0
  | [a] => dif a
  | a :: l => fun i v => dif a i v * df l i v
theorem df_ne {l i u} (h : df l i u ≠ 0) : (∃ a ∈ l, dif a i u ≠ 0) ∧ ∀ a ∈ l, dif a i u ≠ 0 := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih => match l with
    | [] => exact ⟨⟨a, by simp, h⟩, by simpa using show dif a i u ≠ 0 from h⟩
    | b :: l =>
      have h : dif a i u * df (b :: l) i u ≠ 0 := h
      have p : dif a i u ≠ 0 := fun e => h (by rw [e, Int.zero_mul])
      exact ⟨⟨a, by simp, p⟩, List.forall_mem_cons.2 ⟨p, (ih fun e => h (by rw [e, Int.mul_zero])).2⟩⟩
theorem df_hit {K : List (List (V → Int))} {u} (h : ∀ x ∈ K.map df, Hit D u x) : ∀ a ∈ K.flatten, Hit D u (dif a) := fun a ha => by
  obtain ⟨l, hl, k⟩ := List.mem_flatten.1 ha; obtain ⟨i, z, e, ne⟩ := h _ (List.mem_map_of_mem hl); exact ⟨i, z, e, (df_ne ne).2 a k⟩
/-- signs of a product under an exchange -/
theorem df_map {ι} {f : ι → V → Int} {ε : ι → Int} {l : List ι} {i j u z} (h : ∀ a ∈ l, dif (f a) j z = ε a * dif (f a) i u) :
    df (l.map f) j z = (l.map ε).prod * df (l.map f) i u := by
  induction l with
  | nil => simp [df]
  | cons a l ih => match l with
    | [] => simpa [df] using h a (by simp)
    | b :: l =>
      show dif (f a) j z * df ((b :: l).map f) j z = _ * (dif (f a) i u * df ((b :: l).map f) i u)
      rw [h a (by simp), ih fun c hc => h c (by simp [hc]), List.map_cons (a := a), List.prod_cons]; grind
theorem Tr.dfs {ι} {f : ι → V → Int} {ε : ι → Int} {θ : Nat → Nat} {J : V → V} (hJ : ∀ i ∈ D, ∀ u, J (up i u) = up (θ i) (J u)) (K : List (List ι))
    (h : ∀ a ∈ K.flatten, ∀ i u, Edge D v i u → dif (f a) (θ i) (J u) = ε a * dif (f a) i u) :
    Tr θ J D v (K.flatten.map ε).prod (cups (K.map fun l => df (l.map f))) (cups (K.map fun l => df (l.map f))) := by
  induction K with
  | nil => exact .one
  | cons l K ih =>
    rw [List.flatten_cons, List.map_append, List.prod_append]
    exact .cup hJ (fun i u s => df_map fun a ha => h a (by simp [ha]) i u s) (ih fun a ha => h a (by rw [List.flatten_cons]; simp only [List.mem_append]; exact .inr ha))
theorem prod_perm {ι} {ε : ι → Int} {L M : List ι} (p : L.Perm M) : (L.map ε).prod = (M.map ε).prod :=
  (p.map ε).foldr_eq' (f := (· * ·)) (fun a _ b _ c => Int.mul_left_comm b a c) 1
/-- one face y of direction i: a direction j is dead there, or c is 0 where all functions change -/
theorem end_zero {K : List (List (V → Int))} {P i Q} {y : Int} (nd : (P ++ i :: Q).Nodup) (hy : y = 0 ∨ y = n i)
    (h : (∃ j ∈ P ++ i :: Q, j ≠ i ∧ ∀ a ∈ K.flatten, ∀ x u, a (set j x (set i y u)) = a (set i y u)) ∨
      ∀ E u, (i :: E).Perm (P ++ i :: Q) → Rg (P ++ i :: Q) v u → u i = 0 ∨ u i = n i → (∀ a ∈ K.flatten, Hit E u (dif a)) → c u = 0) :
    box n (P ++ Q) (fun u => c u * cups (K.map df) (P ++ Q) u) (set i y v) = 0 := by
  have m := List.perm_middle (l₁ := P) (a := i) (l₂ := Q)
  have ⟨ni, nq⟩ := List.nodup_cons.1 (m.nodup_iff.1 nd)
  refine box_zero nq fun u hu => ?_
  have ui : u i = y := by rw [(hu i).2 ni]; simp [set]
  by_cases e : cups (K.map df) (P ++ Q) u = 0
  · rw [e, Int.mul_zero]
  have ⟨p, q⟩ := cups_ne (.top nq u) e
  rcases h with ⟨j, hj, ne, k⟩ | h
  · obtain ⟨_, hx, z, hz, r⟩ := q j ((List.mem_cons.1 (m.subset hj)).resolve_left ne)
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx; obtain ⟨a, ha, r⟩ := (df_ne r).1
    have : z = set i y z := by rw [← ui, ← (hz.2.2 i).resolve_right fun q => ni q.1, set_self]
    refine absurd ?_ r; unfold dif; rw [this, up_eq, k a (List.mem_flatten.2 ⟨l, hl, ha⟩)]; omega
  · rw [h (P ++ Q) u m.symm (fun k hk => ?_) (ui ▸ hy) (df_hit p), Int.zero_mul]
    simp only [m.mem_iff, List.mem_cons, not_or] at hk; rw [(hu k).2 hk.2]; simp [set, hk.1]
/-- a product of differences as a product of `df` -/
theorem singles (L : List (V → Int)) : ∃ K : List (List (V → Int)), L.map dif = K.map df ∧ K.flatten = L :=
  ⟨L.map fun a => [a], by rw [List.map_map]; rfl, by rw [← List.flatMap_def, List.flatMap_singleton']⟩
theorem Face.zero {K : List (List (V → Int))} {P i Q} (nd : (P ++ i :: Q).Nodup) (h : Face n (P ++ i :: Q) v c K.flatten i) :
    box n (P ++ Q) (fun u => c u * cups (K.map df) (P ++ Q) u) (set i (n i) v) = box n (P ++ Q) (fun u => c u * cups (K.map df) (P ++ Q) u) (set i 0 v) := by
  have ⟨ni, nq⟩ := List.nodup_cons.1 (List.perm_middle.nodup_iff.1 nd)
  rcases h with ⟨h, k⟩ | h
  · rw [box_set ni, box_set ni]; congr 1; funext u
    have T := Tr.dfs (θ := id) (J := set i (n i)) (D := P ++ Q) (v := set i 0 u) (f := id) (ε := fun _ => 1) (fun j hj _ => set_up (by rintro rfl; exact ni hj) ..) K
      (fun a ha j z e => by
        have z0 : set i 0 z = z := by rw [← show z i = 0 by rw [(e.2.2 i).resolve_right fun q => ni q.1]; simp [set], set_self]
        have := (k a ha).dif (j := j) (by rintro rfl; exact ni e.1) z; rw [z0] at this; rw [Int.one_mul]; exact this) _ _ (.top nq _)
    simp only [List.map_id, prod_one, Int.one_mul] at T; rw [show set i (n i) (set i 0 u) = set i (n i) u by funext k; simp only [set]; grind] at T
    rw [T, h]
  · have E := fun y hy => end_zero (c := c) (n := n) (v := v) (K := K) (y := y) nd hy (h.imp (fun ⟨j, hj, ne, k⟩ => ⟨j, hj, ne, fun a ha => k a ha y hy⟩) id)
    rw [E _ (.inr rfl), E _ (.inl rfl)]
/-- `Face` for the cochains of a product -/
def FaceC (n : Nat → Nat) (D : List Nat) (v : V) (c : V → Int) (C : List (Nat → V → Int)) (i : Nat) : Prop :=
  ∃ K : List (List (V → Int)), C = K.map df ∧ Face n D v c K.flatten i
theorem Face.wd {L i} (h : Face n D v c L i) : FaceC n D v c (L.map dif) i :=
  have ⟨K, k, e⟩ := singles L; ⟨K, k, e.symm ▸ h⟩
/-- 2.2 a closed box -/
theorem closed_box {C} (nd : D.Nodup) (h : ∀ i ∈ D, FaceC n D v c C i) : box n D (d (fun E u => c u * cups C E u) D) v = 0 := by
  rw [stokes nd]; refine alt_zero fun P i Q e => ?_
  subst e; obtain ⟨K, rfl, k⟩ := h i (by simp); rw [k.zero nd, Int.sub_self]
theorem d_wd' (c : V → Int) (L D) : d (fun E u => c u * wd L E u) D = cup (dif c) (wd L) D := by funext u; rw [d_mul, d_wd]; simp
theorem closed_wd {L} (nd : D.Nodup) (h : ∀ i ∈ D, Face n D v c L i) : box n D (cup (dif c) (wd L) D) v = 0 := by
  rw [← d_wd']; exact closed_box nd fun i hi => (h i hi).wd
/-- c is constant on the cubes where all functions change -/
def Const (n : Nat → Nat) (D : List Nat) (v : V) (c : V → Int) (L : List (V → Int)) : Prop :=
  ∀ u, In n D v u → (∀ a ∈ L, Hit D u (dif a)) → ∀ i ∈ D, c (up i u) = c u
/-- then c can be taken out of the derivative, if all factors of C are not 0 only where all functions of L change -/
theorem Const.out {C L} {q : V → Int} (nd : D.Nodup) (h : Const n D v c L) (hC : ∀ u, (∀ x ∈ C, Hit D u x) → ∀ a ∈ L, Hit D u (dif a)) :
    box n D (cup (dif fun u => c u * q u) (cups C) D) v = box n D (fun u => c u * cup (dif q) (cups C) D u) v := box_congr nd fun u hu => by
  unfold cup; rw [← alt_mul]; refine alt_congr fun P i Q e => ?_
  subst e; have s := Cell.top nd u
  by_cases e : cups C (P ++ Q) (up i u) = 0
  · rw [e]; simp
  · have := h u hu (hC u (cups_ne s.step e).1) i s.edge.1; simp only [dif, this]; grind
theorem Const.zero {K : List (List (V → Int))} (nd : D.Nodup) (h : Const n D v c K.flatten) : box n D (cup (dif c) (cups (K.map df)) D) v = 0 := by
  have := h.out (q := fun _ => 1) nd fun _ => df_hit (K := K); simp only [Int.mul_one] at this; rw [this]
  exact box_zero nd fun u _ => by unfold cup; rw [alt_zero fun _ _ _ _ => by simp [dif], Int.mul_zero]

/-! ## Homotopies (2.3) -/
/-- the function a at l = x -/
def sl (l : Nat) (x : Int) (a : V → Int) : V → Int := fun u => a (set l x u)
/-- the ends of a homotopy with parameter l -/
theorem homotopy {l L} (nd : (D ++ [l]).Nodup) (hF : ∀ i ∈ D, Face n (D ++ [l]) v c L i) :
    2 ∣ box n (D ++ [l]) (cup (dif c) (wd L) (D ++ [l])) v -
      (box n D (fun u => sl l (n l) c u * wd (L.map (sl l (n l))) D u) v - box n D (fun u => sl l 0 c u * wd (L.map (sl l 0)) D u) v) := by
  have ⟨nD, _, q⟩ := List.nodup_append.1 nd
  have hl : l ∉ D := fun h => q l h l (by simp) rfl
  have e : ∀ x, box n D (fun u => c u * wd L D u) (set l x v) = box n D (fun u => sl l x c u * wd (L.map (sl l x)) D u) v := fun x => by
    rw [box_set hl]; congr 1; funext u; rw [wd_set nD hl]; rfl
  rw [← d_wd', stokes nd, ← e, ← e]; refine alt_last fun P i Q k => ?_
  subst k; obtain ⟨K, k, e⟩ := singles L; have h := hF i (by simp); rw [← e] at h
  rw [List.append_assoc, List.cons_append] at nd h; unfold Coch.wd; rw [k, List.append_assoc, h.zero nd, Int.sub_self]
/-- 2.3 -/
theorem homotopy_free {l L} (nd : (D ++ [l]).Nodup) (hF : ∀ i ∈ D, Face n (D ++ [l]) v c L i) (hc : Const n (D ++ [l]) v c L) :
    2 ∣ box n D (fun u => sl l (n l) c u * wd (L.map (sl l (n l))) D u) v - box n D (fun u => sl l 0 c u * wd (L.map (sl l 0)) D u) v := by
  have h := homotopy nd hF; obtain ⟨K, k, e⟩ := singles L; unfold wd at h ⊢; rw [k, Const.zero nd (by rwa [e])] at h; omega

/-! ## Permutations of the functions (2.4) -/
section
variable {ι : Type _} (f : ι → V → Int)
/-- the product in which two neighbours a, b are replaced by sq a b -/
def mid (A : List ι) (a b : ι) (R : List ι) : List (List ι) := A.map (fun i => [i]) ++ [a, b] :: R.map fun i => [i]
theorem mid_flat (A : List ι) (a b R) : (mid A a b R).flatten = A ++ a :: b :: R := by simp [mid, ← List.flatMap_def]
/-- The functions f i, i in I, may be permuted if all the corrections are even. -/
theorem permute {I I' : List ι} (p : I.Perm I') : ∀ (A : List ι) (_ : D.Nodup) (_ : ∀ i ∈ D, Face n D v c ((A ++ I).map f) i)
    (_ : ∀ X a b R, (X ++ a :: b :: R).Perm (A ++ I) → 2 ∣ box n D (cup (dif c) (cups ((mid X a b R).map fun l => df (l.map f))) D) v),
    2 ∣ box n D (fun u => c u * wd ((A ++ I).map f) D u) v - box n D (fun u => c u * wd ((A ++ I').map f) D u) v := by
  induction p with
  | nil => intros; simp
  | cons x p ih => intro A nd hF hd; simpa using ih (A ++ [x]) nd (by simpa using hF) (by simpa using hd)
  | swap y x R =>
    intro A nd hF hd
    have h := hd A x y R (.refl _)
    have k := closed_box (c := c) nd fun i hi => ⟨(mid A x y R).map (List.map f), rfl, by rw [← List.map_flatten, mid_flat]; exact hF i hi⟩
    simp only [List.map_map, Function.comp_def] at k
    have e : (mid A x y R).map (fun l => df (l.map f)) = (A.map f).map dif ++ sq (f x) (f y) :: (R.map f).map dif := by simp [mid]; rfl
    have q := box_dvd (n := n) (v := v) nd fun u _ => Int.dvd_mul_of_dvd_right (b := c u) (d_mid (A.map f) (f x) (f y) (R.map f) D u)
    have s : ∀ C (w w' : V → Int), box n D (d (fun E u => c u * cups C E u) D) v = box n D (cup (dif c) (cups C) D) v +
        (box n D (fun u => c u * (d (cups C) D u - (w u + w' u))) v + (box n D (fun u => c u * w u) v + box n D (fun u => c u * w' u) v)) := fun C w w' => by
      rw [← box_add, ← box_add, ← box_add]; congr 1; funext u; rw [d_mul]; grind
    rw [s _ (wd ((A ++ x :: y :: R).map f) D) (wd ((A ++ y :: x :: R).map f) D)] at k
    rw [e] at h k; simp only [← List.map_cons, ← List.map_append] at h k q; omega
  | trans p q ih ih' =>
    intro A nd hF hd
    have a := ih A nd hF hd
    have b := ih' A nd (fun i hi => by
      have m : ∀ a, a ∈ (A ++ _).map f ↔ a ∈ (A ++ _).map f := fun a => ((p.append_left A).map f).mem_iff
      have := hF i hi; simp only [Face, m] at this; exact this) fun X a b R r => hd X a b R (r.trans (p.append_left A).symm)
    omega
/-- 2.4 -/
theorem permute_free {L L' : List (V → Int)} (p : L.Perm L') (nd : D.Nodup) (hF : ∀ i ∈ D, Face n D v c L i) (hc : Const n D v c L) :
    2 ∣ box n D (fun u => c u * wd L D u) v - box n D (fun u => c u * wd L' D u) v := by
  have := permute id p [] nd (by simpa using hF) fun X a b R q => by
    have := Const.zero (c := c) (n := n) (v := v) (K := mid X a b R) nd fun u hu h => hc u hu fun y hy => h y (by rw [mid_flat]; exact q.symm.subset hy)
    simp only [List.map_id]; rw [this]; exact Int.dvd_zero 2
  simpa using this
end
end

/-! ## The coordinates and their exchanges -/
section
/-- x ↔ y; z ↔ w; (x,y) ↔ (z,w). The other directions (t, b, b', l, ...) are 8, 9, ... and stay fixed. -/
def exy : Nat → Nat | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | i => i
def ezw : Nat → Nat | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6 | i => i
def tau : Nat → Nat | 0 => 4 | 4 => 0 | 1 => 5 | 5 => 1 | 2 => 6 | 6 => 2 | 3 => 7 | 7 => 3 | i => i
theorem exy_inv (i) : exy (exy i) = i := by match i with | 0 | 1 | 2 | 3 | _ + 4 => rfl
theorem ezw_inv (i) : ezw (ezw i) = i := by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl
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
end
end Coch
