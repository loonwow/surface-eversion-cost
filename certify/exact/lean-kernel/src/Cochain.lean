/- Cochains on the grid Z^n: products, differences, sums over boxes. Everything is a finite sum of integers.
   A direction is a natural number, a point is a function Nat → Int, a cochain is a function of a list of directions and a point. -/
namespace Coch
abbrev V := Nat → Int
abbrev Co := List Nat → V → Int
/-- one step in direction i; the point v with coordinate i replaced by x -/
def up (i : Nat) (v : V) : V := fun j => if j = i then v j + 1 else v j
def set (i : Nat) (x : Int) (v : V) : V := fun j => if j = i then x else v j
theorem up_up (i j v) : up i (up j v) = up j (up i v) := by funext k; simp only [up]; split <;> split <;> rfl
theorem set_set {i j} (h : i ≠ j) (x y v) : set i x (set j y v) = set j y (set i x v) := by funext k; simp only [set]; grind
theorem set_up {i j} (h : i ≠ j) (x v) : set i x (up j v) = up j (set i x v) := by funext k; simp only [set, up]; grind
theorem up_set (i x v) : up i (set i x v) = set i (x + 1) v := by funext k; simp only [set, up]; grind
theorem up_eq (i v) : up i v = set i (v i + 1) v := by funext k; simp only [set, up]; grind
theorem set_self (i v) : set i (v i) v = v := by funext k; simp only [set]; grind

/-! ## The alternating sum Σ_k (-1)^k g(D_k, D without D_k) -/
def alt : List Nat → (Nat → List Nat → Int) → Int
  | [], _ => 0
  | i :: D, g => g i D - alt D fun j E => g j (i :: E)
/-- two alternating sums agree if the terms agree -/
theorem alt_congr {D g h} (H : ∀ P i Q, D = P ++ i :: Q → g i (P ++ Q) = h i (P ++ Q)) : alt D g = alt D h := by
  induction D generalizing g h with
  | nil => rfl
  | cons i D ih =>
    unfold alt; rw [show g i D = h i D from H [] i D rfl]
    rw [ih (g := fun j E => g j (i :: E)) (h := fun j E => h j (i :: E)) fun P j Q e => H (i :: P) j Q (by rw [e]; rfl)]
theorem alt_zero {D g} (H : ∀ P i Q, D = P ++ i :: Q → g i (P ++ Q) = 0) : alt D g = 0 := by
  rw [alt_congr (h := fun _ _ => 0) H]; clear H; induction D with
  | nil => rfl
  | cons i D ih => simp only [alt, ih]; rfl
theorem alt_add (D g h) : alt D (fun i E => g i E + h i E) = alt D g + alt D h := by
  induction D generalizing g h with
  | nil => rfl
  | cons i D ih => simp only [alt, ih]; omega
theorem alt_mul (D x g) : alt D (fun i E => x * g i E) = x * alt D g := by
  induction D generalizing g with
  | nil => simp [alt]
  | cons i D ih => simp only [alt, ih, Int.mul_sub]
theorem alt_dvd {D g} (H : ∀ P i Q, D = P ++ i :: Q → 2 ∣ g i (P ++ Q)) : 2 ∣ alt D g := by
  rw [alt_congr (h := fun i E => 2 * (g i E / 2)) fun P i Q e => by have := H P i Q e; omega, alt_mul]; omega
theorem alt_left {M F g} (H : ∀ i ∈ F, ∀ E, g i E = 0) : alt (M ++ F) g = alt M fun i E => g i (E ++ F) := by
  induction M generalizing g with
  | nil => exact alt_zero fun P i Q e => H i (by simp_all) _
  | cons i M ih => simp only [List.cons_append, alt]; rw [ih fun j h E => H j h _]
theorem alt_last {M l g} (H : ∀ P i Q, M = P ++ i :: Q → g i (P ++ Q ++ [l]) = 0) : alt (M ++ [l]) g = (-1) ^ M.length * g l M := by
  induction M generalizing g with
  | nil => simp [alt]
  | cons i M ih =>
    simp only [List.cons_append, alt]; rw [ih (g := fun j E => g j (i :: E)) fun P j Q e => H (i :: P) j Q (by rw [e]; rfl), show g i (M ++ [l]) = 0 from H [] i M rfl, List.length_cons, Int.pow_succ]; grind
theorem alt_sub (D g h) : alt D (fun i E => g i E - h i E) = alt D g - alt D h := by
  have := alt_add D g fun i E => -1 * h i E; rw [alt_mul] at this
  rw [Int.sub_eq_add_neg, ← Int.neg_one_mul, ← this]; congr 1; funext i E; omega
/-- the double sum changes sign if the two directions are exchanged -/
theorem alt_swap (D) (g : Nat → Nat → List Nat → Int) :
    alt D (fun i E => alt E fun j F => g i j F) = -alt D fun i E => alt E fun j F => g j i F := by
  induction D generalizing g with
  | nil => rfl
  | cons i D ih => simp only [alt, alt_sub]; rw [ih fun j k E => g j k (i :: E)]; grind
theorem alt_symm {D} {g : Nat → Nat → List Nat → Int} (H : ∀ i j F, g i j F = g j i F) : alt D (fun i E => alt E fun j F => g i j F) = 0 := by
  have := alt_swap D g; simp only [fun i j F => H j i F] at this; omega

theorem alt_two {D} {g h : Nat → Nat → List Nat → Int} (H : ∀ i j F, g i j F - h j i F = g j i F - h i j F) :
    alt D (fun i E => alt E fun j F => g i j F) = -alt D fun i E => alt E fun j F => h i j F := by
  have a := alt_symm (D := D) H; have b := alt_swap D h; simp only [alt_sub] at a; grind

/-! ## Products and the derivative -/
/-- 1-cochain c times cochain w -/
def cup (c : Nat → V → Int) (w : Co) : Co := fun D v => alt D fun i E => c i v * w E (up i v)
def dif (a : V → Int) (i : Nat) (v : V) : Int := a (up i v) - a v
def d (w : Co) : Co := fun D v => alt D fun i E => w E (up i v) - w E v
def one : Co := fun D _ => match D with | [] => 1 | _ => 0
/-- the product of a list of 1-cochains, and of the differences of a list of functions -/
def cups (C : List (Nat → V → Int)) : Co := C.foldr cup one
def wd (L : List (V → Int)) : Co := cups (L.map dif)
/-- the product of the differences of two functions on the same edge -/
def sq (a b : V → Int) (i : Nat) (v : V) : Int := dif a i v * dif b i v
theorem cups_cons (c C) : cups (c :: C) = cup c (cups C) := rfl
theorem wd_cons (a L) : wd (a :: L) = cup (dif a) (wd L) := rfl
theorem cup_add (c c' w D v) : cup (fun i v => c i v + c' i v) w D v = cup c w D v + cup c' w D v := by
  simp only [cup, Int.add_mul, alt_add]
theorem cup_add' (c w w' D v) : cup c (fun D v => w D v + w' D v) D v = cup c w D v + cup c w' D v := by
  simp only [cup, Int.mul_add, alt_add]
theorem cup_mul' (c w x D v) : cup c (fun D v => x * w D v) D v = x * cup c w D v := by
  simp only [cup, ← alt_mul]; exact alt_congr fun _ _ _ _ => by grind
/-- 1.1 Leibniz -/
theorem d_mul (a : V → Int) (w D v) : d (fun D v => a v * w D v) D v = cup (dif a) w D v + a v * d w D v := by
  simp only [d, cup, dif, ← alt_mul, ← alt_add]; exact alt_congr fun _ _ _ _ => by grind
/-- 1.2 -/
theorem d_d (w D v) : d (d w) D v = 0 := by
  rw [← alt_symm (D := D) (g := fun i j F => w F (up j (up i v)) - w F (up i v) - (w F (up j v) - w F v)) fun i j F => by rw [up_up i j]; omega]
  exact alt_congr fun _ _ _ _ => (alt_sub ..).symm
theorem d_cup' (c w D v) : d (cup c w) D v = alt D fun i E => alt E fun j F => c j (up i v) * w F (up j (up i v)) - c j v * w F (up j v) :=
  alt_congr fun _ _ _ _ => (alt_sub ..).symm
/-- 1.3 -/
theorem d_cup (a w D v) : d (cup (dif a) w) D v = -cup (dif a) (d w) D v := by
  rw [d_cup']; simp only [cup, d, ← alt_mul]; exact alt_two fun i j F => by simp only [dif]; rw [up_up i j]; grind
/-- 1.5 -/
theorem d_sq (a b w D v) : d (cup (sq a b) w) D v = -(cup (sq a b) (d w) D v + cup (dif a) (cup (dif b) w) D v + cup (dif b) (cup (dif a) w) D v) := by
  rw [d_cup']; simp only [cup, d, ← alt_mul, ← alt_add]; exact alt_two fun i j F => by simp only [dif, sq]; rw [up_up i j]; grind
theorem d_one (D v) : d one D v = 0 := by
  unfold d; rcases D with _ | ⟨i, _ | ⟨j, D⟩⟩
  · rfl
  · rfl
  · exact alt_zero fun P k Q e => by cases P <;> cases Q <;> simp_all [one]
/-- the derivative goes through a front of differences -/
theorem d_front (A : List (V → Int)) {w w' : Co} {s : Int} (h : ∀ D v, d w D v = s * w' D v) (D v) :
    d ((A.map dif).foldr cup w) D v = (-1) ^ A.length * s * (A.map dif).foldr cup w' D v := by
  induction A generalizing D v with
  | nil => simp [h]
  | cons a A ih =>
    simp only [List.map_cons, List.foldr_cons, d_cup, List.length_cons, Int.pow_succ]
    rw [show d ((A.map dif).foldr cup w) = _ from funext fun D => funext fun v => ih D v, cup_mul']; grind
theorem d_wd (L D v) : d (wd L) D v = 0 := by
  have := d_front L (w := one) (w' := one) (s := 0) (fun D v => by rw [d_one]; simp) D v; rw [show d (wd L) D v = _ from this]; simp

/-! ## Directions alternate (1.4) -/
def Skew (w : Co) : Prop := ∀ P i j Q v, w (P ++ j :: i :: Q) v = -w (P ++ i :: j :: Q) v
theorem alt_skew {g : Nat → List Nat → Int} (H : ∀ k P i j Q, g k (P ++ j :: i :: Q) = -g k (P ++ i :: j :: Q)) (P i j Q) :
    alt (P ++ j :: i :: Q) g = -alt (P ++ i :: j :: Q) g := by
  induction P generalizing g with
  | nil =>
    simp only [List.nil_append, alt]
    rw [alt_congr (h := fun k E => -1 * g k (i :: j :: E)) fun P k Q _ => by have := H k [] i j (P ++ Q); simp at this ⊢; exact this, alt_mul]; omega
  | cons k P ih => simp only [List.cons_append, alt]; rw [ih fun k P i j Q => H k (_ :: P) i j Q, H]; omega
theorem Skew.cup {w} (h : Skew w) (c) : Skew (cup c w) := fun P i j Q v => alt_skew (fun k P i j Q => by rw [h]; grind) P i j Q
theorem Skew.one : Skew one := fun P i j Q v => by cases P <;> rfl
theorem skew_cups (C) : Skew (cups C) := by
  induction C with
  | nil => exact .one
  | cons c C ih => exact ih.cup c
/-- the sign of a list: -1 to the number of pairs in the wrong order -/
def sg1 (i : Nat) (D : List Nat) : Int := D.foldr (fun j s => if i < j then s else -s) 1
def sgn : List Nat → Int
  | [] => 1
  | i :: D => sg1 i D * sgn D
theorem sg1_unit (i D) : sg1 i D * sg1 i D = 1 := by induction D with | nil => rfl | cons j D ih => simp only [sg1, List.foldr_cons] at *; split <;> grind
theorem sgn_unit (D) : sgn D * sgn D = 1 := by induction D with | nil => rfl | cons j D ih => have := sg1_unit j D; simp only [sgn]; grind
theorem sg1_perm (i) {D E : List Nat} (h : D.Perm E) : sg1 i D = sg1 i E := h.foldr_eq' (fun _ _ _ _ _ => by split <;> split <;> rfl) 1
/-- an alternating cochain at two orders of the same directions -/
theorem Skew.perm {D E} (p : D.Perm E) : ∀ {w} (_ : Skew w) (_ : D.Nodup) (v), w D v = sgn D * sgn E * w E v := by
  induction p with
  | nil => intro w _ _ v; simp [sgn]
  | cons i p ih =>
    intro w h n v; rw [ih (w := fun D => w (i :: D)) (fun P => h (i :: P)) (List.nodup_cons.1 n).2 v]
    have := sg1_unit i; simp only [sgn, sg1_perm i p]; grind
  | swap i j D =>
    intro w h n v; rw [show w (j :: i :: D) v = _ from h [] i j D v]
    have : i ≠ j := by simp at n; omega
    have a := sg1_unit i D; have b := sg1_unit j D; have c := sgn_unit D
    have e : sgn (j :: i :: D) = -sgn (i :: j :: D) := by simp only [sgn, sg1, List.foldr_cons]; split <;> split <;> first | omega | grind
    have := sgn_unit (i :: j :: D); rw [e]; simp only [List.nil_append]; grind
  | trans p q ih ih' =>
    intro w h n v; rw [ih h n, ih' h (p.nodup_iff.1 n)]; have := sgn_unit; grind

/-! ## Sums over boxes -/
def sm : Nat → (Int → Int) → Int
  | 0, _ => 0
  | n + 1, f => sm n f + f n
theorem sm_congr {n : Nat} {f g : Int → Int} (h : ∀ x : Int, 0 ≤ x → x < n → f x = g x) : sm n f = sm n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sm]; rw [ih fun x a b => h x a (by omega), h n (by omega) (by omega)]
theorem sm_add (n) (f g : Int → Int) : sm n (fun x => f x + g x) = sm n f + sm n g := by induction n with | zero => rfl | succ n ih => simp only [sm, ih]; omega
theorem sm_mul (n) (c : Int) (f : Int → Int) : sm n (fun x => c * f x) = c * sm n f := by induction n with | zero => simp [sm] | succ n ih => simp only [sm, ih]; grind
theorem sm_swap (n m) (f : Int → Int → Int) : sm n (fun x => sm m (f x)) = sm m fun y => sm n fun x => f x y := by
  induction n with
  | zero => have := sm_mul m 0 fun _ => 0; simp only [sm, Int.zero_mul] at *; exact this.symm
  | succ n ih => simp only [sm, ih, sm_add]
theorem sm_tel (n) (f : Int → Int) : sm n (fun x => f (x + 1) - f x) = f n - f 0 := by induction n with | zero => simp [sm] | succ n ih => simp only [sm, ih]; push_cast; omega
theorem sm_split (n m) (f : Int → Int) : sm (n + m) f = sm n f + sm m fun x => f (x + n) := by
  induction m with
  | zero => simp [sm]
  | succ m ih => rw [← Nat.add_assoc]; simp only [sm, ih]; rw [show ((n + m : Nat) : Int) = m + n by omega]; omega
/-- the sum over 0 ≤ v_i < n i for i in D; the other coordinates are those of v -/
def box (n : Nat → Nat) : List Nat → (V → Int) → V → Int
  | [], g, v => g v
  | i :: D, g, v => sm (n i) fun x => box n D g (set i x v)
/-- u is in the box / in the closed box -/
def In (n : Nat → Nat) (D : List Nat) (v u : V) : Prop := ∀ k, (k ∈ D → 0 ≤ u k ∧ u k < n k) ∧ (k ∉ D → u k = v k)
def Rg (n : Nat → Nat) (D : List Nat) (v u : V) : Prop := ∀ k, (k ∈ D → 0 ≤ u k ∧ u k ≤ n k) ∧ (k ∉ D → u k = v k)
theorem In.rg {n D v u} (h : In n D v u) : Rg n D v u := fun k => ⟨fun m => by have := (h k).1 m; omega, (h k).2⟩
section
variable {n : Nat → Nat} {D E : List Nat} {f g : V → Int} {v : V} {i : Nat}
theorem box_congr (nd : D.Nodup) (h : ∀ u, In n D v u → f u = g u) : box n D f v = box n D g v := by
  induction D generalizing v with
  | nil => exact h v fun k => by simp
  | cons i D ih =>
    have ⟨a, b⟩ := List.nodup_cons.1 nd
    refine sm_congr fun x p q => ih b fun u hu => h u fun k => ?_
    have := hu k; simp only [set, List.mem_cons] at *; grind
theorem box_add : box n D (fun u => f u + g u) v = box n D f v + box n D g v := by
  induction D generalizing v with | nil => rfl | cons i D ih => simp only [box, ih, sm_add]
theorem box_mul (c : Int) : box n D (fun u => c * f u) v = c * box n D f v := by
  induction D generalizing v with | nil => rfl | cons i D ih => simp only [box, ih, sm_mul]
theorem box_sub : box n D (fun u => f u - g u) v = box n D f v - box n D g v := by
  have := box_add (n := n) (D := D) (f := f) (g := fun u => -1 * g u) (v := v); rw [box_mul] at this
  rw [Int.sub_eq_add_neg, ← Int.neg_one_mul, ← this]; congr 1; funext u; omega
theorem box_zero (nd : D.Nodup) (h : ∀ u, In n D v u → f u = 0) : box n D f v = 0 := by
  have := box_mul (n := n) (D := D) (f := fun _ => 0) (v := v) 0; rw [box_congr nd (g := fun _ => 0 * 0) h, this]; omega
theorem box_dvd (nd : D.Nodup) (h : ∀ u, In n D v u → 2 ∣ f u) : 2 ∣ box n D f v := by
  rw [box_congr nd (g := fun u => 2 * (f u / 2)) fun u hu => by have := h u hu; omega, box_mul]; omega
theorem box_append (D E) : box n (D ++ E) f v = box n D (box n E f) v := by
  induction D generalizing v with | nil => rfl | cons i D ih => simp only [box, List.cons_append, ih]
theorem box_perm (p : D.Perm E) : ∀ v, D.Nodup → box n D f v = box n E f v := by
  induction p with
  | nil => intros; rfl
  | cons i p ih => intro v h; simp only [box]; congr 1; funext x; exact ih _ (List.nodup_cons.1 h).2
  | swap i j D =>
    intro v h; simp only [box]; rw [sm_swap]; congr 1; funext x; congr 1; funext y; rw [set_set]; simp at h; omega
  | trans p q ih ih' => intro v h; rw [ih v h, ih' v (p.nodup_iff.1 h)]
/-- J moves the coordinates in D and commutes with the changes there -/
theorem box_map {J : V → V} {θ : Nat → Nat} {m : Nat → Nat} (hJ : ∀ i ∈ D, m (θ i) = n i ∧ ∀ x u, J (set i x u) = set (θ i) x (J u)) :
    box n D (fun u => f (J u)) v = box m (D.map θ) f (J v) := by
  induction D generalizing v with
  | nil => rfl
  | cons i D ih =>
    have ⟨a, b⟩ := hJ i (by simp); simp only [box, List.map_cons, a, ← b]; congr 1; funext x; exact ih fun j h => hJ j (by simp [h])
theorem box_set (h : i ∉ D) (x) : box n D f (set i x v) = box n D (fun u => f (set i x u)) v := by
  have := box_map (n := n) (m := n) (D := D) (f := f) (v := v) (J := set i x) (θ := id) fun j hj => ⟨rfl, fun y u => set_set (by intro e; exact h (e ▸ hj)) ..⟩
  rw [this, List.map_id]
/-- the last direction summed first -/
theorem box_out (P Q) (nd : (P ++ i :: Q).Nodup) : box n (P ++ i :: Q) f v = box n (P ++ Q) (fun u => sm (n i) fun x => f (set i x u)) v := by
  have m : (P ++ i :: Q).Perm ((P ++ Q) ++ [i]) := List.perm_middle.trans (List.perm_append_comm (l₁ := [i]) (l₂ := P ++ Q))
  rw [box_perm m v nd, box_append]; rfl
theorem box_alt {A} {g : Nat → List Nat → V → Int} : box n D (fun u => alt A fun i E => g i E u) v = alt A fun i E => box n D (g i E) v := by
  induction A generalizing g with
  | nil => have := box_mul (n := n) (D := D) (f := fun _ => 0) (v := v) 0; simpa [alt] using this
  | cons i A ih => simp only [alt, box_sub, ih]
/-- 1.6 Stokes -/
theorem stokes (nd : D.Nodup) (w : Co) :
    box n D (d w D) v = alt D fun i E => box n E (w E) (set i (n i) v) - box n E (w E) (set i 0 v) := by
  unfold d; rw [box_alt (g := fun i E u => w E (up i u) - w E u)]; refine alt_congr fun P i Q e => ?_
  subst e; have h : i ∉ P ++ Q := (List.nodup_cons.1 (List.perm_middle.nodup_iff.1 nd)).1
  rw [box_out P Q nd, box_set h, box_set h, ← box_sub]; congr 1; funext u; simp only [up_set]
  exact sm_tel (n i) fun x => w (P ++ Q) (set i x u)
end

/-! ## What a product sees: the cells of the cube v + {0,1}^D (1.9, 1.10) -/
def Cube (D : List Nat) (v u : V) : Prop := ∀ k, u k = v k ∨ k ∈ D ∧ u k = v k + 1
/-- the edge from u in direction i lies in the cube -/
def Edge (D : List Nat) (v : V) (i : Nat) (u : V) : Prop := i ∈ D ∧ u i = v i ∧ Cube D v u
def Cell (D : List Nat) (v : V) (E : List Nat) (u : V) : Prop := E.Nodup ∧ (∀ i ∈ E, i ∈ D ∧ u i = v i) ∧ Cube D v u
theorem Cube.refl (D v) : Cube D v v := fun _ => .inl rfl
theorem Edge.up {D v i u} (h : Edge D v i u) : Cube D v (up i u) := fun k => by have := h.2.2 k; have := h.1; have := h.2.1; simp only [Coch.up]; grind
theorem In.cube {n D v u z} (h : In n D v u) (k : Cube D u z) : Rg n D v z := fun i => by have := h i; have := k i; grind
theorem Cell.top {D} (h : D.Nodup) (v) : Cell D v D v := ⟨h, fun _ h => ⟨h, rfl⟩, .refl D v⟩
theorem Cell.edge {D v P i Q u} (h : Cell D v (P ++ i :: Q) u) : Edge D v i u := ⟨(h.2.1 i (by simp)).1, (h.2.1 i (by simp)).2, h.2.2⟩
theorem Cell.step {D v P i Q u} (h : Cell D v (P ++ i :: Q) u) : Cell D v (P ++ Q) (up i u) := by
  have ⟨a, b⟩ := List.nodup_cons.1 (List.perm_middle.nodup_iff.1 h.1)
  refine ⟨b, fun j hj => ?_, h.edge.up⟩
  have := h.2.1 j (by simp at hj ⊢; grind); simp only [up]; grind
theorem alt_ne {D g} (h : alt D g ≠ 0) : ∃ P i Q, D = P ++ i :: Q ∧ g i (P ++ Q) ≠ 0 :=
  Classical.byContradiction fun n => h (alt_zero fun P i Q e => Classical.byContradiction fun k => n ⟨P, i, Q, e, k⟩)
/-- if a product is not 0 then each factor is not 0 on some edge of the cube -/
theorem cups_ne {D v C} : ∀ {E u}, Cell D v E u → cups C E u ≠ 0 → ∀ c ∈ C, ∃ i z, Edge D v i z ∧ c i z ≠ 0 := by
  induction C with
  | nil => intro _ _ _ _ c h; cases h
  | cons b C ih =>
    intro E u s h c hc; obtain ⟨P, i, Q, e, k⟩ := alt_ne h
    subst e; rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨i, u, s.edge, fun e => k (by rw [e, Int.zero_mul])⟩
    · exact ih s.step (fun e => k (by rw [show List.foldr cup one C _ _ = 0 from e, Int.mul_zero])) c hc
/-- all functions of a nonzero product change in the cube -/
def Hit (D : List Nat) (v : V) (c : Nat → V → Int) : Prop := ∃ i u, Edge D v i u ∧ c i u ≠ 0
theorem wd_ne {D v L E u} (s : Cell D v E u) (h : wd L E u ≠ 0) : ∀ a ∈ L, Hit D v (dif a) :=
  fun a ha => cups_ne s h (dif a) (List.mem_map_of_mem ha)
/-- a direction in which no factor changes -/
theorem cups_dead {D v C j} : ∀ {E u}, Cell D v E u → j ∈ E → (∀ c ∈ C, ∀ u, Edge D v j u → c j u = 0) → cups C E u = 0 := by
  induction C with
  | nil => intro E u _ h _; cases E <;> simp_all [cups, one]
  | cons b C ih =>
    intro E u s h H; refine alt_zero fun P i Q e => ?_
    subst e; by_cases e : j = i
    · subst e; simp [H b (by simp) u s.edge]
    · rw [show List.foldr cup one C (P ++ Q) (up i u) = 0 from ih s.step (by simp_all) fun c hc => H c (by simp [hc])]; simp

/-! ## Change of the names of directions, of the point and of the functions -/
/-- w' at the renamed cell is ε times w, for all cells of the cube -/
def Tr (θ : Nat → Nat) (J : V → V) (D : List Nat) (v : V) (ε : Int) (w' w : Co) : Prop := ∀ E u, Cell D v E u → w' (E.map θ) (J u) = ε * w E u
theorem alt_map (θ : Nat → Nat) (D g) : alt (D.map θ) g = alt D fun i E => g (θ i) (E.map θ) := by
  induction D generalizing g with | nil => rfl | cons i D ih => simp only [alt, List.map_cons, ih]
theorem Tr.one {θ J D v} : Tr θ J D v 1 one one := fun E u _ => by cases E <;> rfl
section
variable {θ : Nat → Nat} {J : V → V} {D : List Nat} {v : V}
theorem Tr.cup {c c' : Nat → V → Int} {w w' : Co} {δ ε : Int} (hJ : ∀ i ∈ D, ∀ u, J (up i u) = up (θ i) (J u))
    (hc : ∀ i u, Edge D v i u → c' (θ i) (J u) = δ * c i u) (h : Tr θ J D v ε w' w) : Tr θ J D v (δ * ε) (cup c' w') (cup c w) := fun E u s => by
  unfold Coch.cup; rw [alt_map, ← alt_mul]; refine alt_congr fun P i Q e => ?_
  subst e; have := s.edge; rw [hc i u this, ← hJ i this.1, h _ _ s.step]; grind
theorem Tr.front {ι} (I : List ι) {x y : ι → Nat → V → Int} {ε : ι → Int} {w w' : Co} {δ : Int} (hJ : ∀ i ∈ D, ∀ u, J (up i u) = up (θ i) (J u))
    (h : ∀ a ∈ I, ∀ i u, Edge D v i u → y a (θ i) (J u) = ε a * x a i u) (t : Tr θ J D v δ w' w) :
    Tr θ J D v ((I.map ε).prod * δ) ((I.map y).foldr Coch.cup w') ((I.map x).foldr Coch.cup w) := by
  induction I with
  | nil => simpa using t
  | cons a I ih => rw [List.map_cons, List.prod_cons, Int.mul_assoc]; exact .cup hJ (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
theorem Tr.cups {ι} (I : List ι) {x y : ι → Nat → V → Int} {ε : ι → Int} (hJ : ∀ i ∈ D, ∀ u, J (up i u) = up (θ i) (J u))
    (h : ∀ a ∈ I, ∀ i u, Edge D v i u → y a (θ i) (J u) = ε a * x a i u) : Tr θ J D v (I.map ε).prod (cups (I.map y)) (cups (I.map x)) := by
  have := Tr.front I hJ h .one; rwa [Int.mul_one] at this
/-- g(Ju) = f u if ε = 1, and g(Ju) = 1 - f u if ε = -1 -/
def Rel (ε : Int) (x y : Int) : Prop := 2 * y - 1 = ε * (2 * x - 1)
theorem Rel.dif {f g : V → Int} {ε : Int} (hJ : ∀ i ∈ D, ∀ u, J (up i u) = up (θ i) (J u)) (h : ∀ u, Cube D v u → Rel ε (f u) (g (J u))) :
    ∀ i u, Edge D v i u → dif g (θ i) (J u) = ε * dif f i u := fun i u s => by
  have a := h _ s.up; have b := h u s.2.2; rw [hJ i s.1] at a; unfold Rel at a b; unfold Coch.dif
  have : 2 * (g (up (θ i) (J u)) - g (J u)) = 2 * (ε * (f (up i u) - f u)) := by grind
  omega
theorem Tr.wd {ι} (I : List ι) {f g : ι → V → Int} {ε : ι → Int} (hJ : ∀ i ∈ D, ∀ u, J (up i u) = up (θ i) (J u))
    (h : ∀ a ∈ I, ∀ u, Cube D v u → Rel (ε a) (f a u) (g a (J u))) : Tr θ J D v (I.map ε).prod (wd (I.map g)) (wd (I.map f)) := by
  unfold Coch.wd; rw [List.map_map, List.map_map]; exact .cups I hJ fun a ha => Rel.dif hJ (h a ha)
end
/-- the product at another point, if the change of the point commutes with the steps -/
theorem wd_map {D L v} {J : V → V} (nd : D.Nodup) (hJ : ∀ i ∈ D, ∀ u, J (up i u) = up i (J u)) : wd L D (J v) = wd (L.map fun a u => a (J u)) D v := by
  have := Tr.wd (θ := id) (D := D) (v := v) L (f := fun a u => a (J u)) (g := id) (ε := fun _ => 1) hJ (fun _ _ _ _ => by simp [Rel]) D v (.top nd v)
  have e : ∀ L : List (V → Int), (L.map fun _ => (1 : Int)).prod = 1 := fun L => by induction L <;> simp_all
  rw [List.map_id, List.map_id, e, Int.one_mul] at this; exact this
theorem wd_set {D L v i} (nd : D.Nodup) (h : i ∉ D) (x) : wd L D (set i x v) = wd (L.map fun a u => a (set i x u)) D v :=
  wd_map nd fun _ hj _ => set_up (by rintro rfl; exact h hj) ..

/-! ## Elimination (1.8) -/
def ups (M : List Nat) (v : V) : V := M.foldr up v
theorem ups_up (M i v) : ups M (up i v) = up i (ups M v) := by induction M with | nil => rfl | cons j M ih => simp only [ups, List.foldr_cons] at *; rw [ih, up_up]
theorem ups_app (P i Q v) : ups (P ++ Q) (up i v) = ups (P ++ i :: Q) v := by
  induction P with | nil => exact ups_up .. | cons j P ih => simp only [ups, List.cons_append, List.foldr_cons] at *; rw [ih]
/-- a does not depend on the coordinates in F -/
def Free (F : List Nat) (a : V → Int) : Prop := ∀ u z : V, (∀ k, k ∉ F → u k = z k) → a u = a z
theorem Free.dif {F a} (h : Free F a) {i} (hi : i ∈ F) (v) : dif a i v = 0 := by
  have := h (up i v) v fun k hk => by simp only [up]; grind
  unfold Coch.dif; omega
theorem wd_elim {A L F} (h : ∀ a ∈ A, Free F a) : ∀ {M v}, A.length = M.length → wd (A ++ L) (M ++ F) v = wd A M v * wd L F (ups M v) := by
  induction A with
  | nil => intro M v e; cases M <;> simp_all [wd, cups, one, ups]
  | cons a A ih =>
    intro M v e; rw [List.cons_append, wd_cons, wd_cons]; unfold cup
    rw [alt_left fun i hi E => by rw [(h a (by simp)).dif hi]; simp, Int.mul_comm, ← alt_mul]
    refine alt_congr fun P i Q k => ?_
    subst k; rw [ih (fun b hb => h b (by simp [hb])) (by simp at e ⊢; omega), ups_app]; grind
section
variable {n : Nat → Nat} {D : List Nat} {v : V} {σ : Nat → Nat}
/-- in an integral: base M, fibre F. The fibre sees the far corner of the cube of the base. -/
theorem box_elim {A L M F} {c : V → Int} (h : ∀ a ∈ A, Free F a) (e : A.length = M.length) (nd : (M ++ F).Nodup) :
    box n (M ++ F) (fun u => c u * wd (A ++ L) (M ++ F) u) v = box n M (fun u => wd A M u * box n F (fun z => c z * wd L F (ups M z)) u) v := by
  have ⟨a, b, q⟩ := List.nodup_append.1 nd
  rw [box_append]; congr 1; funext u; rw [← box_mul]; refine box_congr b fun z hz => ?_
  have J := wd_map (L := A) (v := u) (J := fun w k => if k ∈ F then z k else w k) a fun i hi w => by
    funext k; have := q i hi; simp only [up]; grind
  rw [show (fun k => if k ∈ F then z k else u k) = z by funext k; have := (hz k).2; grind] at J
  rw [wd_elim h e, J, show A.map (fun a (w : V) => a fun k => if k ∈ F then z k else w k) = A.map id from
    List.map_congr_left fun a ha => funext fun w => h a ha _ _ fun k hk => by simp [hk], List.map_id]; grind

/-! ## Exchange of coordinates (1.7) and halving (1.11) -/
def act (σ : Nat → Nat) (u : V) : V := fun k => u (σ k)
/-- σ exchanges directions in pairs, an even number of them, and keeps the box -/
structure Inv (n : Nat → Nat) (D : List Nat) (v : V) (σ : Nat → Nat) : Prop where
  nd : D.Nodup
  inv : ∀ i, σ (σ i) = i
  len : ∀ i ∈ D, n (σ i) = n i
  perm : (D.map σ).Perm D
  sign : sgn (D.map σ) = sgn D
  base : ∀ i, v (σ i) = v i
theorem act_up (h : ∀ i, σ (σ i) = i) (i u) : act σ (up i u) = up (σ i) (act σ u) := by
  funext k; simp only [act, up]; have := h k; have := h i; grind
theorem Inv.box (h : Inv n D v σ) (f : V → Int) : Coch.box n D (fun u => f (act σ u)) v = Coch.box n D f v := by
  rw [box_map (m := n) (θ := σ) fun i hi => ⟨h.len i hi, fun x u => ?_⟩, box_perm h.perm _ (h.perm.nodup_iff.2 h.nd), show act σ v = v from funext h.base]
  funext k; simp only [act, set]; have := h.inv k; have := h.inv i; grind
theorem Inv.tr (h : Inv n D v σ) {w w' ε u} (sk : Skew w') (t : Tr σ (act σ) D u ε w' w) : w' D (act σ u) = ε * w D u := by
  rw [← t D u (.top h.nd u), sk.perm h.perm.symm h.nd, h.sign, sgn_unit]; simp
/-- 1.7 -/
theorem Inv.int (h : Inv n D v σ) {c c' : V → Int} {w w' ε} (sk : Skew w')
    (H : ∀ u, In n D v u → c' (act σ u) = c u ∧ (c u ≠ 0 → Tr σ (act σ) D u ε w' w)) :
    Coch.box n D (fun u => c' u * w' D u) v = ε * Coch.box n D (fun u => c u * w D u) v := by
  rw [← h.box, ← box_mul]; refine box_congr h.nd fun u hu => ?_
  have ⟨a, b⟩ := H u hu; rw [a]; by_cases e : c u = 0
  · simp [e]
  · rw [h.tr sk (b e)]; grind
theorem Inv.odd (h : Inv n D v σ) {f : V → Int} (H : ∀ u, In n D v u → f (act σ u) = -f u) : Coch.box n D f v = 0 := by
  have := h.box f; rw [box_congr h.nd (g := fun u => -1 * f u) fun u hu => by have := H u hu; omega, box_mul] at this; omega
theorem Inv.half (h : Inv n D v σ) {f q : V → Int} (H : ∀ u, In n D v u → f (act σ u) = f u ∧ (f u ≠ 0 → q (act σ u) = 1 - q u)) :
    Coch.box n D f v = 2 * Coch.box n D (fun u => q u * f u) v := by
  have := h.box fun u => q u * f u
  rw [box_congr h.nd (g := fun u => f u - q u * f u) fun u hu => by
    have ⟨a, b⟩ := H u hu; rw [a]; by_cases e : f u = 0
    · simp [e]
    · rw [b e]; grind, box_sub] at this
  omega
end
end Coch
