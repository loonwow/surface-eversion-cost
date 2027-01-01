import Grid
/- The statements that join the three parts of the last step. (AI-written, not read by a person.)
   Halve.lean: `2 ∣ G.T3`.   Slide.lean: `(∀ v, DlOdd v) → (∀ v, NxOk v) → 2 ∣ G.T3 - G.MM`.   Ends.lean: `DlOdd v`, `NxOk v`, `2 ∣ G.MM - 1`. -/
open Lean Lean.Grind Std Spec Energy
open Cert hiding dot lin
open Plane
universe w
namespace Sheets
open Coch hiding d
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-! ## General lemmas -/
/-- three functions; statements for all elements of the list -/
abbrev L3 (f : Fin 3 → V → Int) : List (V → Int) := [f 0, f 1, f 2]
theorem mem_L3 (f c) : f c ∈ L3 f := by match c with | 0 | 1 | 2 => simp
theorem all_L3 {f} {p : (V → Int) → Prop} (h : ∀ c, p (f c)) : ∀ a ∈ L3 f, p a := by simp [h]
/-- a product sees its functions only on the cube -/
theorem wd_eq {ι} {I : List ι} {f g : ι → V → Int} {D u} (nd : D.Nodup) (h : ∀ i ∈ I, ∀ x, Cube D u x → f i x = g i x) : wd (I.map f) D u = wd (I.map g) D u := by
  have := Tr.wd (θ := id) (J := id) I (f := g) (g := f) (ε := fun _ => 1) (D := D) (v := u) (fun _ _ _ => rfl) (fun i hi x hx => by simp [Rel, h i hi x hx]) D u (.top nd u)
  have e : ∀ L : List ι, (L.map fun _ => (1 : Int)).prod = 1 := fun L => by induction L <;> simp_all
  rw [List.map_id, e, Int.one_mul] at this; exact this
/-- a sum with one term -/
theorem sm_one {n : Nat} {f : Int → Int} {k : Int} (h0 : 0 ≤ k) (h1 : k < n) (h : ∀ x : Int, 0 ≤ x → x < n → x ≠ k → f x = 0) : sm n f = f k := by
  have := sm_tel n fun x => if k < x then f k else 0
  rw [sm_congr fun x a b => ?_, this, ite_eq_left h1, ite_eq_right (by omega), Int.sub_zero]
  by_cases e : x = k
  · subst e; rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega
  · rw [h x a b e]; split <;> split <;> omega
/-- lengths matter only in the directions of the sum -/
theorem box_len {n m : Nat → Nat} {D : List Nat} {f : V → Int} {v} (h : ∀ i ∈ D, m i = n i) : box n D f v = box m D f v := by
  have := box_map (n := n) (m := m) (D := D) (θ := id) (J := id) (f := f) (v := v) fun k hk => ⟨h k hk, fun _ _ => rfl⟩
  simpa using this
/-- the sum along one direction -/
theorem box_tel {n : Nat → Nat} {l} {g : V → Int} {v} : box n [l] (fun u => wd [g] [l] u) v = g (Coch.set l (n l) v) - g (Coch.set l 0 v) := by
  simp only [Coch.box, wd_single, up_set]; exact sm_tel (n l) fun x => g (Coch.set l x v)
/-- a function with one step, at u i = K: the sum is that over the wall -/
theorem wall {n : Nat → Nat} {i D v} {K : Nat} {a b : Int} {g : V → Int} (w : Co) (h0 : 1 ≤ K) (h1 : K ≤ n i) (hg : ∀ u, g u = if (K : Int) ≤ u i then b else a) (hi : i ∉ D) :
    box n (i :: D) (cup (dif g) w (i :: D)) v = (b - a) * box n D (w D) (Coch.set i K v) := by
  have e : ∀ u, cup (dif g) w (i :: D) u = (if u i = K - 1 then b - a else 0) * w D (Coch.up i u) := fun u => by
    simp only [cup, alt]; rw [alt_zero fun P j Q e => ?_, Int.sub_zero]
    · congr 1; simp only [dif, hg, Coch.up, if_pos]; grind
    · have : j ≠ i := by rintro rfl; exact hi (by simp [e])
      have : Coch.up j u i = u i := ite_eq_right (Ne.symm this)
      simp only [dif, hg, this]; simp
  simp only [Coch.box]; rw [sm_one (k := (K : Int) - 1) (by omega) (by omega) fun x _ _ h => ?_]
  · rw [box_set hi, box_set hi, ← box_mul]; congr 1; funext u; rw [e, up_set, ite_eq_left (by simp [Coch.set])]; congr 3; omega
  · rw [box_set hi, funext fun u => (e _).trans (by rw [ite_eq_right (show ¬Coch.set i x u i = K - 1 by simpa [Coch.set] using h)]), box_mul, Int.zero_mul]
theorem ups_set {M : List Nat} {i} (h : i ∉ M) (x u) : ups M (Coch.set i x u) = Coch.set i x (ups M u) := by
  induction M with
  | nil => rfl
  | cons j M ih => simp only [List.mem_cons, _root_.not_or] at h; simp only [ups, List.foldr_cons] at *; rw [ih h.2, set_up h.1]
/-- One elimination, mod 2: the part p of the mask does not see the fibre F, the other part is taken at the far corner of the base M; r is the sum over the fibre. -/
theorem elim {n : Nat → Nat} {A L : List (V → Int)} {M F : List Nat} {p q r : V → Int} {v} (h : ∀ a ∈ A, Free F a) (hp : Free F p) (e : A.length = M.length) (nd : (M ++ F).Nodup)
    (H : ∀ u, In n M v u → 2 ∣ box n F (fun z => q z * wd L F z) (ups M u) - r (ups M u)) :
    2 ∣ box n (M ++ F) (fun u => (p u * q (ups M u)) * wd (A ++ L) (M ++ F) u) v - box n M (fun u => p u * r (ups M u) * wd A M u) v := by
  have ⟨a, b, c⟩ := List.nodup_append.1 nd
  rw [box_elim h e nd, ← box_sub]; refine box_dvd a fun u hu => ?_
  have s := box_map (n := n) (m := n) (D := F) (f := fun z => q z * wd L F z) (v := u) (J := ups M) (θ := id) fun i hi => ⟨rfl, fun x u => ups_set (fun m => c i m i hi rfl) x u⟩
  rw [List.map_id] at s
  rw [box_congr b (g := fun z => p u * (q (ups M z) * wd L F (ups M z))) fun z hz => by rw [hp z u fun k hk => (hz k).2 hk, Int.mul_assoc], box_mul, s,
    show ∀ w p b r : Int, w * (p * b) - p * r * w = w * p * (b - r) by intros; grind]
  exact Int.dvd_mul_of_dvd_right (H u hu)
/-- a function that does not see the coordinates in F -/
theorem free_of {F : List Nat} {a : V → Int} (h : ∀ u, a (fun k => if k ∈ F then 0 else u k) = a u) : Free F a := fun u z e => by
  rw [← h u, ← h z]; congr 1; funext k; split <;> simp_all
/-- a bound of a product and a lower bound of one factor -/
theorem cut {m k x r : α} (m0 : 0 < m) (h : m ≤ k) (b : Bd (k * x) (m * r)) : Bd x r := by
  have r0 : 0 ≤ r := Classical.byContradiction fun n => by have := OrderedRing.mul_pos m0 (show 0 < -r by grind); have := b.nonneg; grind
  constructor <;> refine Classical.byContradiction fun n => ?_
  · have := OrderedRing.mul_pos m0 (show 0 < -x - r by grind); have := mul_nn (show 0 ≤ k - m by grind) (show 0 ≤ -x by grind); grind [Bd]
  · have := OrderedRing.mul_pos m0 (show 0 < x - r by grind); have := mul_nn (show 0 ≤ k - m by grind) (show 0 ≤ x by grind); grind [Bd]
theorem prod_small {p q r s : α} (r0 : 0 < r) (h : Bd (p * q) (r * s)) : Bd p r ∨ Bd q s := by
  by_cases k : Bd p r
  · exact .inl k
  rcases (show r ≤ p ∨ r ≤ -p by grind [Bd]) with k | k
  · exact .inr (cut r0 k h)
  · exact .inr (bdt (cut r0 k (x := -q) (bdt h (by grind) (Std.le_refl _))).neg (by grind) (Std.le_refl _))
namespace Grid
variable (G : Grid α)
/-- T3 of 5.2 -/
noncomputable def T3 : Int := box (G.len 0) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] (fun u => G.mm u * G.f 10 u * (G.nr (Z u) (X u) * G.nr (W u) (Y u)) *
  wd ([8, 9, 0, 1, 2, 3, 4, 5, 6, 7].map G.f) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] u) (zb 0)
/-- the signs of the difference of the sheets at x and at the reflected point -/
noncomputable def r : Fin 3 → V → Int := G.al2 X fun u => G.rf (X u)
/-- [kx < K] -/
def lo (u : V) : Int := if u 0 < G.K then 1 else 0
noncomputable def MM : Int := box (G.len 0) [0, 2, 8] (fun u => G.mu (X u) (G.rf (X u)) * G.lo u * wd (L3 G.r) [0, 2, 8] u) (zb 0)
/-- 5.6: the local degree at (x, t) -/
def gu (c : Fin 3) (u : V) : α := G.F (u 8) (G.bt (u 9)) (Z u) c - G.F (u 8) (-G.bt (u 9)) (X u) c
noncomputable def su (c : Fin 3) : V → Int := sign (G.gu c) fun _ => 0
noncomputable def Dl (v : V) : Int := box (G.len 0) [4, 6, 9] (fun u => G.nr (Z u) (X u) * wd (L3 G.su) [4, 6, 9] u) v
/-- the sign of U2(x) - U2(y) -/
noncomputable def f2 : V → Int := sign (fun u => G.U (X u) 1 - G.U (Y u) 1) fun u => G.O (X u) (Y u)
noncomputable def nx (v : V) : Int := box (G.len 0) [1, 3] (fun u => G.mu (X u) (Y u) * G.f 10 u * wd [G.f 9, G.f2] [1, 3] u) v
/-- 5.7 -/
def DlOdd (v : V) : Prop := (∀ i, 0 ≤ v i) → 2 ∣ G.Dl v - 1
/-- 5.8 -/
def NxOk (v : V) : Prop := (∀ c, Bd (G.F (v 8) 0 (X v) c - G.F (v 8) 0 (G.rf (X v)) c) (2 * G.a)) → 2 ∣ G.nx v - G.mu (X v) (G.rf (X v)) * if v 0 ≤ G.K then 1 else 0
/-- two points of the sphere with nearly the same first two coordinates have nearly the same height, or nearly opposite heights -/
theorem two_unit {x y : Gp} {κ r s : α} (h0 : Bd (G.U x 0 - G.U y 0) κ) (h1 : Bd (G.U x 1 - G.U y 1) κ) (r0 : 0 < r) (hk : 4 * κ ≤ r * s) :
    Bd (G.U x 2 - G.U y 2) r ∨ Bd (G.U y 2 + G.U x 2) s := by
  have a := h0.mul ((unit_bd (G.unit x) 0).add (unit_bd (G.unit y) 0)); have b := h1.mul ((unit_bd (G.unit x) 1).add (unit_bd (G.unit y) 1))
  have p := G.unit x; have q := G.unit y; unfold Spec.dot at p q
  exact prod_small r0 (bdt (a.add b).neg (by grind) (by grind))
end Grid
end Sheets
