/- Finite sums and the meaning of a coefficient array. -/
import PA
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-- Σ_{i<n} f i -/
def S : Nat → (Nat → α) → α
  | 0, _ => 0
  | n + 1, f => S n f + f n
theorem S_congr {n : Nat} {f g : Nat → α} (h : ∀ i, i < n → f i = g i) : S n f = S n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [S]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]
theorem S_add (n : Nat) (f g : Nat → α) : S n (fun i => f i + g i) = S n f + S n g := by
  induction n with
  | zero => simp only [S]; grind
  | succ n ih => simp only [S]; rw [ih]; grind
theorem S_mul (n : Nat) (c : α) (f : Nat → α) : S n (fun i => c * f i) = c * S n f := by
  induction n with
  | zero => simp only [S]; grind
  | succ n ih => simp only [S]; rw [ih]; grind
theorem S_zero (n : Nat) {f : Nat → α} (h : ∀ i, i < n → f i = 0) : S n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [S]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]; grind
theorem S_bd (n : Nat) {f g : Nat → α} (h : ∀ i, i < n → Bd (f i) (g i)) : Bd (S n f) (S n g) := by
  induction n with
  | zero => exact Bd.zero
  | succ n ih => simp only [S]; exact (ih (fun i hi => h i (by omega))).add (h n (by omega))
theorem S_app (m n : Nat) (f : Nat → α) : S (m + n) f = S m f + S n (fun i => f (m + i)) := by
  induction n with
  | zero => simp only [S, Nat.add_zero]; grind
  | succ n ih => rw [← Nat.add_assoc]; simp only [S]; rw [ih]; grind
theorem S_head (n : Nat) (f : Nat → α) : S (n + 1) f = f 0 + S n (fun i => f (i + 1)) := by
  rw [Nat.add_comm, S_app 1 n f]; simp only [S, Nat.add_comm 1]; grind
/-- only a window contributes -/
theorem S_window {m lo n : Nat} {f : Nat → α} (hm : lo + n ≤ m) (h0 : ∀ i, i < lo → f i = 0)
    (h1 : ∀ i, lo + n ≤ i → i < m → f i = 0) : S m f = S n (fun i => f (lo + i)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [S_app, S_app, S_zero lo h0, S_zero k (fun i hi => h1 _ (by omega) (by omega))]; grind
theorem S_swap (m n : Nat) (f : Nat → Nat → α) : S m (fun i => S n (fun j => f i j)) = S n (fun j => S m (fun i => f i j)) := by
  induction m with
  | zero => simp only [S]; rw [S_zero n (fun _ _ => rfl)]
  | succ m ih => simp only [S]; rw [ih, S_add]
/-- Σ_{p≤N} Σ_{q≤N-p} f p q = Σ_{d≤N} Σ_{p≤d} f p (d-p) -/
theorem S_tri (n : Nat) (f : Nat → Nat → α) :
    S n (fun p => S (n - p) (fun q => f p q)) = S n (fun d => S (d + 1) (fun p => f p (d - p))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : S (n + 1) (fun p => S (n + 1 - p) (fun q => f p q)) =
        S (n + 1) (fun p => (if p < n then S (n - p) (fun q => f p q) else 0) + f p (n - p)) := by
      apply S_congr; intro p hp
      have h1 : n + 1 - p = (n - p) + 1 := by omega
      rw [h1]; simp only [S]
      split
      · rfl
      · have : n - p = 0 := by omega
        rw [this]; rfl
    rw [e, S_add]
    have e2 : S (n + 1) (fun p => if p < n then S (n - p) (fun q => f p q) else 0) = S n (fun p => S (n - p) (fun q => f p q)) := by
      simp only [S, Nat.lt_irrefl, ite_false]
      rw [S_congr (g := fun p => S (n - p) (fun q => f p q)) (by intro i hi; simp only [hi, ite_true])]; grind
    rw [e2, ih]; rfl

/-- position (d,j) of the flat index i = d(d+1)/2 + j -/
def idx : Nat → Nat × Nat
  | 0 => (0, 0)
  | i + 1 => if (idx i).2 < (idx i).1 then ((idx i).1, (idx i).2 + 1) else ((idx i).1 + 1, 0)
theorem tri_succ (d : Nat) : tri (d + 1) = tri d + d + 1 := by
  unfold tri
  have : (d + 1) * (d + 1 + 1) = d * (d + 1) + 2 * (d + 1) := by grind
  rw [this]; omega
theorem idx_tri (d j : Nat) (h : j ≤ d) : idx (tri d + j) = (d, j) := by
  induction d generalizing j with
  | zero => have : j = 0 := by omega
            subst this; rfl
  | succ d ihd =>
    induction j with
    | zero => rw [tri_succ]; show idx (tri d + d + 1) = _; simp only [idx]; rw [ihd d (Nat.le_refl _)]; simp
    | succ j ihj => 
      show idx (tri (d + 1) + j + 1) = _
      simp only [idx]; rw [ihj (by omega)]; simp only; rw [ite_eq_left (by omega)]
theorem idx_le (i : Nat) : (idx i).2 ≤ (idx i).1 := by
  induction i with
  | zero => simp [idx]
  | succ i ih => simp only [idx]; split <;> simp only <;> omega
/-- the monomial of the flat index i -/
def mon (u v : α) (i : Nat) : α := u ^ ((idx i).1 - (idx i).2) * v ^ (idx i).2
theorem mon_bd {u v : α} (hu : Bd u 1) (hv : Bd v 1) (i : Nat) : Bd (mon u v i) 1 := by
  have := (hu.pow1 ((idx i).1 - (idx i).2)).mul (hv.pow1 (idx i).2); rwa [Semiring.mul_one] at this
theorem S_flat (n : Nat) (f : Nat → α) : S (tri n) f = S n (fun d => S (d + 1) (fun j => f (tri d + j))) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tri_succ, Nat.add_assoc, S_app, ih]; rfl
/-- coefficient i -/
def cf (a : Array Nat) (i : Nat) : α := ((z (dec a[i]!) : Int) : α)
/-- Σ c_i mon_i -/
def evA (u v : α) (a : Array Nat) : α := S a.size (fun i => cf a i * mon u v i)
/-- the model t encloses the value f at the point (u,v) -/
def En (u v : α) (t : F) (f : α) : Prop := Bd (f - P t.s * evA u v t.c) (P t.s * ((t.e : Int) : α))
/-- the same for arrays of machine integers -/
def evZ (u v : α) (a : Array Int64) : α := S a.size (fun i => ((z a[i]! : Int) : α) * mon u v i)

theorem get_push_lt {β : Type} [Inhabited β] (a : Array β) (x : β) {i : Nat} (h : i < a.size) : (a.push x)[i]! = a[i]! := by
  rw [getElem!_pos (a.push x) i (by simp; omega), getElem!_pos a i h, Array.getElem_push_lt h]
theorem get_push_eq {β : Type} [Inhabited β] (a : Array β) (x : β) : (a.push x)[a.size]! = x := by
  rw [getElem!_pos (a.push x) a.size (by simp)]; simp
theorem get_map {β γ : Type} [Inhabited β] [Inhabited γ] (a : Array β) (f : β → γ) {i : Nat} (h : i < a.size) :
    (a.map f)[i]! = f a[i]! := by
  rw [getElem!_pos (a.map f) i (by simp; omega), getElem!_pos a i h]; simp
theorem evA_push (u v : α) (a : Array Nat) (x : Int64) :
    evA u v (a.push (enc x)) = evA u v a + ((z x : Int) : α) * mon u v a.size := by
  unfold evA; rw [Array.size_push]; simp only [S]
  rw [S_congr (g := fun i => cf a i * mon u v i)]
  · unfold cf; rw [get_push_eq, dec_enc]
  · intro i hi; unfold cf; rw [get_push_lt _ _ hi]
theorem evZ_push (u v : α) (a : Array Int64) (x : Int64) :
    evZ u v (a.push x) = evZ u v a + ((z x : Int) : α) * mon u v a.size := by
  unfold evZ; rw [Array.size_push]; simp only [S]
  rw [S_congr (g := fun i => ((z a[i]! : Int) : α) * mon u v i)]
  · rw [get_push_eq]
  · intro i hi; rw [get_push_lt _ _ hi]
end Cert
