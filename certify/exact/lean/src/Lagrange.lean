/- METHOD C1: interpolation at n distinct nodes reproduces polynomials of degree < n (coefficient lists of length ≤ n).
   (The assembler does not need this: it bounds x^k - I x^k for every k, also k < n, by direct computation.) -/
import Basic0
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
namespace Cert
universe w
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
open Classical

def ap (x : α) : List α → α
  | [] => 0
  | c :: cs => c + x * ap x cs
def addA : List α → List α → List α
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: addA a b
def smulA (c : α) (p : List α) : List α := p.map (c * ·)
theorem ap_add (x : α) : ∀ a b, ap x (addA a b) = ap x a + ap x b
  | [], b => by simp only [addA, ap]; grind
  | _ :: _, [] => by simp only [addA, ap]; grind
  | _ :: a, _ :: b => by simp only [addA, ap, ap_add x a b]; grind
theorem ap_smul (x c : α) : ∀ a, ap x (smulA c a) = c * ap x a
  | [] => by simp only [smulA, List.map_nil, ap]; grind
  | _ :: a => by have := ap_smul x c a; simp only [smulA, List.map_cons, ap] at *; rw [this]; grind
theorem addA_len : ∀ (a b : List α) (n : Nat), a.length ≤ n → b.length ≤ n → (addA a b).length ≤ n
  | [], _, _, _, h => by simpa [addA] using h
  | _ :: _, [], _, h, _ => by simpa [addA] using h
  | _ :: a, _ :: b, n, h, k => by
    simp only [List.length_cons, addA] at *
    have := addA_len a b (n - 1) (by omega) (by omega); omega
/-- synthetic division by (X - y) -/
def quo (y : α) : List α → List α
  | [] => []
  | _ :: cs => addA cs (smulA y (quo y cs))
theorem quo_len (y : α) : ∀ q : List α, (quo y q).length ≤ q.length - 1
  | [] => by simp [quo]
  | c :: cs => by
    have := quo_len y cs
    exact addA_len _ _ _ (by simp) (by simp only [smulA, List.length_map, List.length_cons]; omega)
theorem quo_ap (x y : α) : ∀ q : List α, ap x q = ap y q + (x - y) * ap x (quo y q)
  | [] => by simp only [ap, quo]; grind
  | c :: cs => by have := quo_ap x y cs; simp only [ap, quo, ap_add, ap_smul]; grind
/-- a polynomial with fewer coefficients than (distinct) roots, or equally many, vanishes everywhere -/
theorem roots : ∀ (xs : List α) (q : List α), xs.Nodup → q.length ≤ xs.length → (∀ y ∈ xs, ap y q = 0) → ∀ x, ap x q = 0
  | [], q, _, h, _, x => by
    have : q = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    rw [this]; rfl
  | y :: ys, q, hn, h, H, x => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp hn
    have hy := H y (.head _)
    have := roots ys (quo y q) n2 (by have := quo_len y q; simp only [List.length_cons] at h; omega) (by
      intro z hz
      have h1 := H z (.tail _ hz); rw [quo_ap z y, hy] at h1
      have h2 : z - y ≠ 0 := by intro h3; exact n1 (by have : z = y := by grind
                                                       rwa [← this])
      have h3 : (z - y) * ap z (quo y q) = 0 := by grind
      cases Field.of_mul_eq_zero h3 with
      | inl h => exact absurd h h2
      | inr h => exact h) x
    rw [quo_ap x y, hy, this]; grind
/-- the Lagrange basis polynomial of the node xi, Π_{y ≠ xi} (X - y)/(xi - y) -/
noncomputable def lagA (xi : α) : List α → List α
  | [] => [1]
  | y :: ys => if y = xi then lagA xi ys else
      addA (smulA (-y * (xi - y)⁻¹) (lagA xi ys)) (0 :: smulA (xi - y)⁻¹ (lagA xi ys))
theorem lagA_step (x xi y : α) (p : List α) :
    ap x (addA (smulA (-y * (xi - y)⁻¹) p) (0 :: smulA (xi - y)⁻¹ p)) = (x - y) * (xi - y)⁻¹ * ap x p := by
  simp only [ap_add, ap, ap_smul]; grind
theorem lagA_self (xi : α) : ∀ xs, ap xi (lagA xi xs) = 1
  | [] => by simp only [lagA, ap]; grind
  | y :: ys => by
    simp only [lagA]; split
    · exact lagA_self xi ys
    · rename_i h
      have : (xi - y) * (xi - y)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
      rw [lagA_step, lagA_self xi ys, this]; grind
theorem lagA_other {xi y : α} (hy : y ≠ xi) : ∀ xs, y ∈ xs → ap y (lagA xi xs) = 0
  | z :: ys, h => by
    simp only [lagA]; split
    · rename_i hz
      cases h with
      | head => exact absurd hz hy
      | tail _ h => exact lagA_other hy ys h
    · rw [lagA_step]
      cases h with
      | head => grind
      | tail _ h => rw [lagA_other hy ys h]; grind
theorem lagA_len_le (xi : α) : ∀ xs, (lagA xi xs).length ≤ xs.length + 1
  | [] => by simp [lagA]
  | y :: ys => by
    have := lagA_len_le xi ys
    simp only [lagA]; split
    · simp only [List.length_cons]; omega
    · exact addA_len _ _ _ (by simp only [smulA, List.length_map, List.length_cons]; omega)
        (by simp only [smulA, List.length_map, List.length_cons]; omega)
theorem lagA_len {xi : α} : ∀ xs, xi ∈ xs → (lagA xi xs).length ≤ xs.length
  | y :: ys, h => by
    simp only [lagA]; split
    · exact lagA_len_le xi ys
    · rename_i hy
      have h' : xi ∈ ys := by cases h with
        | head => exact absurd rfl hy
        | tail _ h => exact h
      have := lagA_len ys h'
      exact addA_len _ _ _ (by simp only [smulA, List.length_map, List.length_cons]; omega)
        (by simp only [smulA, List.length_map, List.length_cons]; omega)
/-- the interpolation polynomial Σ_i f(x_i) ℓ_i, summed over `ys` -/
noncomputable def interp (f : α → α) (xs : List α) : List α → List α
  | [] => []
  | y :: ys => addA (smulA (f y) (lagA y xs)) (interp f xs ys)
theorem interp_len (f : α → α) (xs : List α) : ∀ ys, (∀ y ∈ ys, y ∈ xs) → (interp f xs ys).length ≤ xs.length
  | [], _ => by simp [interp]
  | y :: ys, h => addA_len _ _ _ (by simp only [smulA, List.length_map]; exact lagA_len xs (h y (.head _)))
      (interp_len f xs ys (fun z hz => h z (.tail _ hz)))
theorem interp_at (f : α → α) (xs : List α) {z : α} (hz : z ∈ xs) : ∀ ys : List α, ys.Nodup →
    ap z (interp f xs ys) = if z ∈ ys then f z else 0
  | [], _ => by simp [interp, ap]
  | y :: ys, h => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp h
    simp only [interp, ap_add, ap_smul, interp_at f xs hz ys n2]
    by_cases c : z = y
    · subst c; rw [lagA_self]; simp only [n1, ite_false, List.mem_cons, true_or, ite_true]; grind
    · rw [lagA_other c xs hz]; simp only [List.mem_cons, c, false_or]; grind
/-- interpolation takes the prescribed values ... -/
theorem interp_values (f : α → α) {xs : List α} (hn : xs.Nodup) : ∀ z ∈ xs, ap z (interp f xs xs) = f z := by
  intro z hz; rw [interp_at f xs hz xs hn]; simp [hz]
/-- ... and reproduces every polynomial with at most n coefficients. -/
theorem interp_reproduces {xs : List α} (hn : xs.Nodup) (p : List α) (hp : p.length ≤ xs.length) (x : α) :
    ap x (interp (fun y => ap y p) xs xs) = ap x p := by
  have h := roots xs (addA (interp (fun y => ap y p) xs xs) (smulA (-1) p)) hn
    (addA_len _ _ _ (interp_len _ xs xs (fun _ h => h)) (by simpa [smulA] using hp))
    (by intro z hz; rw [ap_add, ap_smul, interp_values _ hn z hz]; grind) x
  rw [ap_add, ap_smul] at h; grind
end Cert
