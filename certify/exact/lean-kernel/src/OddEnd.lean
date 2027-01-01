/- 6.3: three functions on (half sphere) × (time) that are exchanged with 1 - a between the two times, and between opposite points of the equator,
   have an odd integral of da1 da2 da3. Coordinates: i (pole at 0, equator at n i), j (the angle, half of a turn is M), t (time). -/
import Signs
namespace Coch
/-- half a turn -/
def sh (j : Nat) (M : Int) (u : V) : V := set j (u j + M) u
theorem sh_up (j M i u) : sh j M (up i u) = up i (sh j M u) := by funext k; simp only [sh, set, up]; grind
/-- half of the box -/
def hf (n : Nat → Nat) (j M : Nat) : Nat → Nat := fun k => if k = j then M else n k
theorem box_half {n : Nat → Nat} {j M E v} {g : V → Int} (h : n j = M + M) (hj : j ∉ E) :
    box n (j :: E) g v = box (hf n j M) (j :: E) g v + box (hf n j M) (j :: E) (fun u => g (sh j M u)) v := by
  have e : ∀ u, box n E g u = box (hf n j M) E g u := fun u => by
    have := box_map (n := n) (m := hf n j M) (D := E) (θ := id) (J := id) (f := g) (v := u) fun k hk => ⟨by simp only [hf, id]; grind, fun _ _ => rfl⟩
    simpa using this
  simp only [box, h, sm_split, hf, if_pos, e]; congr 1; refine sm_congr fun x _ _ => ?_
  rw [box_set hj, box_set hj]; congr 1; funext u; congr 1; funext k; simp only [sh, set]; grind
theorem wd_single (b l u) : wd [b] [l] u = b (up l u) - b u := by simp [wd, cups, cup, alt, one, dif]
theorem wd_flip {D u L} {J J' : V → V} (nd : D.Nodup) (hJ : ∀ i ∈ D, ∀ u, J (up i u) = up i (J u)) (hJ' : ∀ i ∈ D, ∀ u, J' (up i u) = up i (J' u))
    (h : ∀ a ∈ L, ∀ x, Cube D u x → a (J x) = 1 - a (J' x)) : wd L D (J u) = (L.map fun _ => (-1 : Int)).prod * wd L D (J' u) := by
  have := Tr.wd (θ := id) L (g := id) (f := fun a u => a (J' u)) (ε := fun _ => -1) hJ (fun a ha x hx => by unfold Rel; rw [id, h a ha x hx]; omega) D u (.top nd u)
  rw [List.map_id, List.map_id] at this; rw [this, wd_map nd hJ']
theorem neg_prod {ι} (L : List ι) : (L.map fun _ => (-1 : Int)).prod = 1 ∨ (L.map fun _ => (-1 : Int)).prod = -1 := by
  induction L with | nil => exact .inl rfl | cons a L ih => rw [List.map_cons, List.prod_cons]; omega
section
variable {n : Nat → Nat} {D L : List _} {a : V → Int} {v : V} {J J' : V → V}
/-- the integral of a dL at two places where all functions are exchanged with 1 - f: the sum is the integral of dL, mod 2 -/
theorem pair (nd : D.Nodup) (hJ : ∀ i ∈ D, ∀ u, J (up i u) = up i (J u)) (hJ' : ∀ i ∈ D, ∀ u, J' (up i u) = up i (J' u))
    (h : ∀ f ∈ a :: L, ∀ u, Rg D v u → f (J u) = 1 - f (J' u)) :
    2 ∣ box n D (fun u => a (J u) * wd L D (J u)) v + box n D (fun u => a (J' u) * wd L D (J' u)) v - box n D (fun u => wd L D (J' u)) v := by
  rw [← box_add, ← box_sub]; refine box_dvd nd fun u hu => ?_
  rw [wd_flip nd hJ hJ' fun f hf x hx => h f (by simp [hf]) x (hu.cube hx), h a (by simp) u (hu.cube (.refl D u))]
  rcases neg_prod L with e | e <;> rw [e]
  · exact ⟨0, by grind⟩
  · exact ⟨(a (J' u) - 1) * wd L D (J' u), by grind⟩
/-- on a line, if b is exchanged from one end to the other -/
theorem line_pair {l b} (hJ : ∀ u, J (up l u) = up l (J u)) (hJ' : ∀ u, J' (up l u) = up l (J' u)) (h : ∀ f ∈ [a, b], ∀ u, Rg [l] v u → f (J u) = 1 - f (J' u))
    (k : b (J' (set l (n l) v)) = 1 - b (J' (set l 0 v))) :
    (box n [l] (fun u => a (J u) * wd [b] [l] (J u)) v + box n [l] (fun u => a (J' u) * wd [b] [l] (J' u)) v) % 2 = 1 := by
  have p := pair (n := n) (by simp) (by simpa using hJ) (by simpa using hJ') h
  have T : box n [l] (fun u => wd [b] [l] (J' u)) v = b (J' (set l (n l) v)) - b (J' (set l 0 v)) := by
    simp only [box, wd_single, ← hJ', up_set]; exact sm_tel (n l) fun x => b (J' (set l x v))
  rw [T, k] at p; omega
/-- Stokes for d(a dL) -/
theorem stokes_wd (nd : D.Nodup) : box n D (wd (a :: L) D) v =
    alt D fun i E => box n E (fun u => a u * wd L E u) (set i (n i) v) - box n E (fun u => a u * wd L E u) (set i 0 v) := by
  rw [← stokes nd fun E u => a u * wd L E u, d_wd']; rfl
end
/-- 6.3 -/
theorem odd_end {n : Nat → Nat} {i j t M : Nat} {v : V} {a b c : V → Int} (nd : [i, j, t].Nodup) (hM : n j = M + M) (per : ∀ f ∈ [a, b, c], Per n j f)
    (pole : ∀ f ∈ [a, b, c], ∀ x u, f (set j x (set i 0 u)) = f (set i 0 u)) (ends : ∀ f ∈ [a, b, c], ∀ u, f (set t (n t) u) = 1 - f (set t 0 u))
    (opp : ∀ f ∈ [a, b, c], ∀ u : V, u i = (n i : Int) → f (sh j M u) = 1 - f u) : box n [i, j, t] (wd [a, b, c] [i, j, t]) v % 2 = 1 := by
  have ⟨ij, it, jt⟩ : i ≠ j ∧ i ≠ t ∧ j ≠ t := by simp at nd; grind
  let m := hf n j M
  have mj : m j = M := by simp [m, hf]
  have mt : m t = n t := by simp [m, hf, jt.symm]
  obtain ⟨w, hw⟩ : ∃ w, w = set i (n i) v := ⟨_, rfl⟩
  have wi : w i = n i := by rw [hw]; simp [set]
  have bc : ∀ f ∈ [b, c], f ∈ [a, b, c] := fun f h => .tail _ h
  have up1 : ∀ {l : Nat} {x : Int} {D : List Nat}, l ∉ D → ∀ k ∈ D, ∀ u, set l x (up k u) = up k (set l x u) := fun h k hk => set_up (by rintro rfl; exact h hk) _
  -- half a turn on the equator, from j = 0 to j = M
  have sj : ∀ u, sh j M (set j 0 u) = set j M u := fun u => by funext k; simp only [sh, set]; grind
  have st : ∀ x u, sh j M (set t x u) = set t x (sh j M u) := fun x u => by funext k; simp only [sh, set]; grind
  have K : ∀ {D : List Nat} {u}, i ∉ D → Rg D w u → u i = n i := fun h hu => (hu i h).trans wi
  have K' : ∀ {u : V} {l x}, i ≠ l → u i = n i → set l x u i = n i := fun h hu => by simpa [set, h] using hu
  have J : ∀ x, c (set t x (set j M w)) = 1 - c (set t x (set j 0 w)) := fun x => by
    rw [← sj, ← st]; exact opp c (by simp) _ (K' it (K' ij wi))
  -- the circle at the first time
  have C : box n [j] (fun u => b u * wd [c] [j] u) (set t 0 w) % 2 = 1 := by
    rw [box_half hM (by simp), box_set (by simp [jt.symm]), box_set (by simp [jt.symm]), Int.add_comm]
    exact line_pair (n := m) (J := fun u => sh j M (set t 0 u)) (J' := set t 0) (fun u => by rw [set_up jt.symm, sh_up]) (fun u => set_up jt.symm ..)
      (fun f hf u hu => opp f (bc f hf) _ (K' it (K (by simp [ij]) hu))) (by rw [mj]; exact J 0)
  -- the half circle times the time
  have F : 2 ∣ box m [j, t] (wd [b, c] [j, t]) w := by
    have A := line_pair (n := m) (l := t) (v := w) (a := b) (b := c) (J := set j M) (J' := set j 0) (fun u => set_up jt ..) (fun u => set_up jt ..)
      (fun f hf u hu => by rw [← sj]; exact opp f (bc f hf) _ (K' ij (K (by simp [it]) hu))) (by rw [mt, set_set jt, set_set jt, ends c (by simp)])
    have B := line_pair (n := m) (l := j) (v := w) (a := b) (b := c) (J := set t (n t)) (J' := set t 0) (fun u => set_up jt.symm ..) (fun u => set_up jt.symm ..)
      (fun f hf u _ => ends f (bc f hf) u) (by rw [mj]; exact J 0)
    rw [stokes_wd (by simp [jt])]; simp only [alt]
    rw [box_set (by simp [jt]), box_set (by simp [jt]), box_set (by simp [jt.symm]), box_set (by simp [jt.symm]), mj, mt]; omega
  have G : 2 ∣ box n [j, t] (fun u => a u * wd [b, c] [j, t] u) w := by
    have := pair (n := m) (D := [j, t]) (L := [b, c]) (a := a) (v := w) (J := sh j M) (J' := id) (by simp [jt]) (fun _ _ _ => sh_up ..) (fun _ _ _ => rfl)
      fun f hf u hu => opp f hf u (K (by simp [ij, it]) hu)
    rw [box_half hM (by simp [jt]), show hf n j M = m from rfl]; exact (show ∀ x y z : Int, 2 ∣ x + y - z → 2 ∣ z → 2 ∣ y + x by omega) _ _ _ this F
  -- the two times
  have tn : t ∉ [i, j] := by simp [it.symm, jt.symm]
  have T := pair (n := n) (D := [i, j]) (L := [b, c]) (a := a) (v := v) (J := set t (n t)) (J' := set t 0) (by simp [ij]) (up1 tn) (up1 tn)
    fun f hf u _ => ends f hf u
  have B := fun f x => (box_set (n := n) (f := f) (v := v) tn x).symm
  rw [B fun u => a u * wd [b, c] [i, j] u, B fun u => a u * wd [b, c] [i, j] u, B (wd [b, c] [i, j]), stokes_wd (by simp [ij])] at T
  have p1 : box n [i] (fun u => b u * wd [c] [i] u) (set j (n j) (set t 0 v)) = box n [i] (fun u => b u * wd [c] [i] u) (set j 0 (set t 0 v)) :=
    Face.zero (K := [[c]]) (P := [i]) (Q := []) (by simp [ij]) (.inl ⟨per b (by simp), by simpa using per c (by simp)⟩)
  have z1 : box n [j] (fun u => b u * wd [c] [j] u) (set i 0 (set t 0 v)) = 0 :=
    end_zero (K := [[c]]) (P := []) (Q := [j]) (by simp [ij]) (.inl rfl) (.inl ⟨j, by simp, ij.symm, by simpa using pole c (by simp)⟩)
  have p2 : box n [i, t] (fun u => a u * wd [b, c] [i, t] u) (set j (n j) v) = box n [i, t] (fun u => a u * wd [b, c] [i, t] u) (set j 0 v) :=
    Face.zero (K := [[b], [c]]) (P := [i]) (Q := [t]) nd (.inl ⟨per a (by simp), fun f hf => per f (bc f hf)⟩)
  have z2 : box n [j, t] (fun u => a u * wd [b, c] [j, t] u) (set i 0 v) = 0 :=
    end_zero (K := [[b], [c]]) (P := []) (Q := [j, t]) nd (.inl rfl) (.inl ⟨j, by simp, ij.symm, fun f hf => pole f (bc f hf)⟩)
  rw [stokes_wd nd]; simp only [alt] at T ⊢; rw [set_set it, p1, z1, ← hw] at T; rw [p2, z2, ← hw]; omega
end Coch
