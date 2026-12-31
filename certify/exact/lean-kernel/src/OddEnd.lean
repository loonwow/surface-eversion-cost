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
/-- a db along two lines on which a and b are exchanged with 1 - a and 1 - b, if b is so exchanged from one end to the other -/
theorem line_pair {n : Nat → Nat} {l v} {a b : V → Int} {J J' : V → V} (hJ : ∀ u, J (up l u) = up l (J u)) (hJ' : ∀ u, J' (up l u) = up l (J' u))
    (h : ∀ u, Rg n [l] v u → a (J u) = 1 - a (J' u) ∧ b (J u) = 1 - b (J' u)) (k : b (J' (set l (n l) v)) = 1 - b (J' (set l 0 v))) :
    (box n [l] (fun u => a (J u) * wd [b] [l] (J u)) v + box n [l] (fun u => a (J' u) * wd [b] [l] (J' u)) v) % 2 = 1 := by
  have e : box n [l] (fun u => a (J u) * wd [b] [l] (J u)) v = box n [l] (fun u => a (J' u) * wd [b] [l] (J' u) + -1 * (b (J' (up l u)) - b (J' u))) v :=
    box_congr (by simp) fun u hu => by
      have p := h u hu.rg; have q := h (up l u) fun k => by have := hu k; simp only [up, List.mem_singleton] at *; grind
      rw [wd_single, wd_single, ← hJ, ← hJ', p.1, p.2, q.2]; grind
  have T : box n [l] (fun u => b (J' (up l u)) - b (J' u)) v = b (J' (set l (n l) v)) - b (J' (set l 0 v)) := by
    simp only [box, up_set]; exact sm_tel (n l) fun x => b (J' (set l x v))
  rw [e, box_add, box_mul, T, k]; omega
theorem wd_flip {D u L} {J J' : V → V} (nd : D.Nodup) (hJ : ∀ i ∈ D, ∀ u, J (up i u) = up i (J u)) (hJ' : ∀ i ∈ D, ∀ u, J' (up i u) = up i (J' u))
    (h : ∀ a ∈ L, ∀ x, Cube D u x → a (J x) = 1 - a (J' x)) : wd L D (J u) = (L.map fun _ => (-1 : Int)).prod * wd L D (J' u) := by
  have := Tr.wd (θ := id) L (g := id) (f := fun a u => a (J' u)) (ε := fun _ => -1) hJ (fun a ha x hx => by unfold Rel; rw [id, h a ha x hx]; omega) D u (.top nd u)
  rw [List.map_id, List.map_id] at this; rw [this, wd_map nd hJ']
section
variable {n : Nat → Nat} {i j t M : Nat} {v : V} {a b c : V → Int}
/-- Stokes on a rectangle -/
theorem rect {m : Nat → Nat} {p q : Nat} (h : p ≠ q) : box m [p, q] (wd [a, b] [p, q]) v =
    box m [q] (fun u => a u * wd [b] [q] u) (set p (m p) v) - box m [q] (fun u => a u * wd [b] [q] u) (set p 0 v) -
    (box m [p] (fun u => a u * wd [b] [p] u) (set q (m q) v) - box m [p] (fun u => a u * wd [b] [p] u) (set q 0 v)) := by
  have := stokes (n := m) (D := [p, q]) (v := v) (by simp [h]) fun D u => a u * wd [b] D u
  rw [show d (fun D u => a u * wd [b] D u) [p, q] = wd [a, b] [p, q] from funext fun u => by rw [d_mul, d_wd, wd_cons a]; simp] at this
  rw [this]; simp only [alt]; omega
/-- a pole contributes nothing -/
theorem pole_zero {L D m} {c : V → Int} (nd : D.Nodup) (hi : i ∉ D) (hj : j ∈ D) (h : ∀ a ∈ L, ∀ x u, a (set j x (set i 0 u)) = a (set i 0 u)) :
    box m D (fun u => c u * wd L D u) (set i 0 v) = 0 := by
  rw [box_set hi]; refine box_zero nd fun u _ => ?_
  rw [wd_set nd hi, show wd _ D u = 0 from cups_dead (.top nd u) hj fun x hx z _ => ?_, Int.mul_zero]
  simp only [List.map_map, List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx
  simp only [Function.comp_def, dif]; rw [up_eq, set_set (by rintro rfl; exact hi hj), h a ha]; omega
/-- 6.3 -/
theorem odd_end (nd : [i, j, t].Nodup) (hM : n j = M + M) (per : ∀ f ∈ [a, b, c], Per n j f)
    (pole : ∀ f ∈ [a, b, c], ∀ x u, f (set j x (set i 0 u)) = f (set i 0 u))
    (ends : ∀ f ∈ [a, b, c], ∀ u, Rg n [i, j, t] v u → f (set t (n t) u) = 1 - f (set t 0 u))
    (opp : ∀ f ∈ [a, b, c], ∀ u, Rg n [i, j, t] v u → u i = n i → u j ≤ M → f (set j (u j + M) u) = 1 - f u) :
    box n [i, j, t] (wd [a, b, c] [i, j, t]) v % 2 = 1 := by
  have ⟨ij, it, jt⟩ : i ≠ j ∧ i ≠ t ∧ j ≠ t := by simp at nd; grind
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at per pole ends opp
  let m := hf n j M
  have mj : m j = M := by simp [m, hf]
  have mt : m t = n t := by simp [m, hf, jt.symm]
  obtain ⟨vK, hK⟩ : ∃ w, w = set i (n i) v := ⟨_, rfl⟩
  -- opposite points of the equator, and the two times
  have O : ∀ u, Rg m [j, t] vK u → a (sh j M u) = 1 - a u ∧ b (sh j M u) = 1 - b u ∧ c (sh j M u) = 1 - c u := fun u hu => by
    have r : Rg n [i, j, t] v u := fun k => by clear ends opp pole per; have := hu k; simp only [List.mem_cons, hK, set, m, hf] at *; grind
    have p : u i = n i := by rw [(hu i).2 (by simp [ij, it])]; simp [hK, set]
    have q : u j ≤ M := by have := (hu j).1 (by simp); omega
    exact ⟨opp.1 u r p q, opp.2.1 u r p q, opp.2.2 u r p q⟩
  have E : ∀ u, Rg n [i, j] v u → a (set t (n t) u) = 1 - a (set t 0 u) ∧ b (set t (n t) u) = 1 - b (set t 0 u) ∧ c (set t (n t) u) = 1 - c (set t 0 u) := fun u hu => by
    have r : Rg n [i, j, t] v (set t 0 u) := fun k => by clear ends opp pole per O; have := hu k; simp only [List.mem_cons, set] at *; grind
    have s : ∀ x, set t x (set t 0 u) = set t x u := fun x => by funext k; simp only [set]; grind
    have := ends.1 _ r; have := ends.2.1 _ r; have := ends.2.2 _ r; simp only [s] at *; and_intros <;> assumption
  have EK : ∀ u, Rg m [j] vK u → Rg n [i, j] v u := fun u hu k => by clear ends opp pole per; have := hu k; simp only [List.mem_cons, hK, set, m, hf] at *; grind
  have OK : ∀ l x, l ∈ [j, t] → (x = 0 ∨ x = (m l : Int)) → ∀ l', l' ∈ [j, t] → l ≠ l' → ∀ u, Rg m [l'] vK u → Rg m [j, t] vK (set l x u) := fun l x h k l' h' ne u hu q => by
    clear ends opp pole per O E EK; have := hu q; simp only [List.mem_cons, set] at *; grind
  have base : ∀ l x, (x = 0 ∨ x = (m l : Int)) → Rg m [l] vK (set l x vK) := fun l x h k => by clear ends opp pole per O E EK OK; simp only [List.mem_cons, set]; grind
  have oc : ∀ x : Int, (x = 0 ∨ x = (n t : Int)) → c (set t x (set j M vK)) = 1 - c (set t x (set j 0 vK)) := fun x hx => by
    have := (O _ (OK t x (by simp) (by rw [mt]; exact hx) j (by simp) jt.symm _ (base j 0 (.inl rfl)))).2.2
    rw [← this]; congr 1; funext k; simp only [sh, set]; grind
  -- the circle k = 1/2 at the first time
  have C : box n [j] (fun u => b u * wd [c] [j] u) (set t 0 vK) % 2 = 1 := by
    rw [box_half hM (by simp), box_set (by simp [jt.symm]), box_set (by simp [jt.symm]), Int.add_comm]
    refine line_pair (n := m) (l := j) (v := vK) (a := b) (b := c) (J := fun u => sh j M (set t 0 u)) (J' := set t 0)
      (fun u => by rw [set_up jt.symm, sh_up]) (fun u => set_up jt.symm ..) (fun u hu => (O _ (OK t 0 (by simp) (.inl rfl) j (by simp) jt.symm u hu)).2) ?_
    rw [mj]; exact oc 0 (.inl rfl)
  -- the half circle times the time
  have F : 2 ∣ box m [j, t] (wd [b, c] [j, t]) vK := by
    have A := line_pair (n := m) (l := t) (v := vK) (a := b) (b := c) (J := set j M) (J' := set j 0) (fun u => set_up jt ..) (fun u => set_up jt ..)
      (fun u hu => by
        have := (O _ (OK j 0 (by simp) (.inl rfl) t (by simp) jt u hu)).2
        rwa [show sh j M (set j 0 u) = set j M u by funext k; simp only [sh, set]; grind] at this)
      (by rw [mt, set_set jt, set_set jt, (E _ (EK _ (base j 0 (.inl rfl)))).2.2])
    have B := line_pair (n := m) (l := j) (v := vK) (a := b) (b := c) (J := set t (n t)) (J' := set t 0) (fun u => set_up jt.symm ..) (fun u => set_up jt.symm ..)
      (fun u hu => (E u (EK u hu)).2) (by rw [mj]; exact oc 0 (.inl rfl))
    rw [rect jt, box_set (by simp [jt]), box_set (by simp [jt]), box_set (by simp [jt.symm]), box_set (by simp [jt.symm]), mj, mt]; omega
  have G : 2 ∣ box n [j, t] (fun u => a u * wd [b, c] [j, t] u) vK := by
    rw [box_half hM (by simp [jt]), ← box_add, box_congr (g := fun u => wd [b, c] [j, t] u) (by simp [jt]) fun u hu => ?_]; exact F
    have := wd_flip (D := [j, t]) (u := u) (L := [b, c]) (J := sh j M) (J' := id) (by simp [jt]) (fun _ _ _ => sh_up ..) (fun _ _ _ => rfl) fun f hf x hx => by
      have := O x (hu.cube hx); simp at hf; rcases hf with rfl | rfl <;> simp [this]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, id] at this
    rw [this, (O u hu.rg).1]; grind
  -- the two times
  have T : (box n [i, j] (fun u => a u * wd [b, c] [i, j] u) (set t (n t) v) - box n [i, j] (fun u => a u * wd [b, c] [i, j] u) (set t 0 v)) % 2 = 1 := by
    have tn : t ∉ [i, j] := by simp [it.symm, jt.symm]
    have e : box n [i, j] (wd [b, c] [i, j]) (set t 0 v) % 2 = 1 := by
      have z := FaceC.zero (n := n) (v := set t 0 v) (c := b) (C := [dif c]) (P := [i]) (i := j) (Q := []) (by simp [ij]) (.inl ⟨per.2.1, fun x hx l ne => by
        simp at hx; subst hx; exact per.2.2.dif ne⟩)
      have y := pole_zero (i := i) (j := j) (m := n) (v := set t 0 v) (L := [c]) (D := [j]) (c := b) (by simp) (by simp [ij]) (by simp) (by simpa using pole.2.2)
      rw [rect ij, y, set_set it]; simp only [List.append_nil] at z; rw [show cups [dif c] = wd [c] from rfl] at z; rw [z, ← hK]; simpa using C
    rw [box_set tn, box_set tn, ← box_sub]; rw [box_set tn] at e
    rw [box_congr (g := fun u => wd [b, c] [i, j] (set t 0 u) + 2 * (-a (set t 0 u) * wd [b, c] [i, j] (set t 0 u))) (by simp [ij]) fun u hu => ?_, box_add, box_mul]
    · omega
    have := wd_flip (D := [i, j]) (u := u) (L := [b, c]) (J := set t (n t)) (J' := set t 0) (by simp [ij])
      (fun k hk _ => set_up (by rintro rfl; exact tn hk) ..) (fun k hk _ => set_up (by rintro rfl; exact tn hk) ..) fun f hf x hx => by
        have := E x (hu.cube hx); simp at hf; rcases hf with rfl | rfl <;> simp [this]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at this
    rw [this, (E u hu.rg).1]; grind
  have S := stokes (n := n) (D := [i, j, t]) (v := v) nd fun D u => a u * wd [b, c] D u
  rw [show d (fun D u => a u * wd [b, c] D u) [i, j, t] = wd [a, b, c] [i, j, t] from funext fun u => by rw [d_mul, d_wd, wd_cons a]; simp] at S
  have z := FaceC.zero (n := n) (v := v) (c := a) (C := [dif b, dif c]) (P := [i]) (i := j) (Q := [t]) (by simp; grind) (.inl ⟨per.1, fun x hx l ne => by
    simp at hx; rcases hx with rfl | rfl
    · exact per.2.1.dif ne
    · exact per.2.2.dif ne⟩)
  have y := pole_zero (i := i) (j := j) (m := n) (v := v) (L := [b, c]) (D := [j, t]) (c := a) (by simp [jt]) (by simp [ij, it]) (by simp) (by simpa using pole.2)
  rw [show cups [dif b, dif c] = wd [b, c] from rfl] at z; simp only [List.cons_append, List.nil_append] at z
  rw [S]; simp only [alt]; rw [y, z]; rw [hK] at G; omega
end
end Coch
