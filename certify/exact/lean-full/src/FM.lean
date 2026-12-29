/- Soundness of the product of two models. -/
import FB
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-! ## the loops -/
theorem dotG_sound (a b : Array Nat) (ha : amax a ≤ 2 ^ 37) (hb : amax b ≤ 2 ^ 37) :
    ∀ n ia ib acc c, (∀ j, j < n → ia + j < a.size) → ib < b.size → (z acc).natAbs ≤ c * 2 ^ 57 → c + n < 64 →
      (z (dotG a b n ia ib acc)).natAbs ≤ (c + n) * 2 ^ 57 ∧
      Bd (S n (fun j => cf a (ia + j) * cf b (ib - j)) - (2:α) ^ 18 * (((z (dotG a b n ia ib acc) : Int) : α) - ((z acc : Int) : α))) ((2:α) ^ 18 * nc n) := by
  intro n; induction n with
  | zero =>
    intro ia ib acc c _ _ h _; simp only [dotG, S]; refine ⟨by omega, ?_⟩
    rw [nc_zero]
    have e : ∀ p x : α, 0 - p * (x - x) = 0 ∧ p * 0 = 0 := by intros; grind
    rw [(e _ _).1, (e _ 0).2]; exact Bd.zero
  | succ n ih =>
    intro ia ib acc c h1 h2 h3 h4
    have A := amax_le a (i := ia) (h1 0 (by omega)); have B := amax_le b (i := ib) h2
    unfold ab at A B
    obtain ⟨m1, m2, m3⟩ := z_m18 (x := dec a[ia]!) (y := dec b[ib]!) (by omega) (by omega)
    simp only [dotG]
    have za : z (acc + m18 (dec a[ia]!) (dec b[ib]!)) = z acc + z (m18 (dec a[ia]!) (dec b[ib]!)) := z_add (by omega) (by omega)
    obtain ⟨r1, r2⟩ := ih (ia + 1) (ib - 1) (acc + m18 (dec a[ia]!) (dec b[ib]!)) (c + 1) (fun j hj => by have := h1 (j + 1) (by omega); omega) (by omega) (by rw [za]; omega) (by omega)
    refine ⟨by rw [show c + (n + 1) = c + 1 + n by omega]; exact r1, ?_⟩
    rw [za, Ring.intCast_add] at r2
    rw [S_head]
    rw [S_congr (g := fun j => cf a (ia + (j + 1)) * cf b (ib - (j + 1))) (fun j _ => by rw [show ia + 1 + j = ia + (j + 1) by omega, show ib - 1 - j = ib - (j + 1) by omega])] at r2
    have E : Bd (cf a ia * cf b ib - 2 ^ 18 * ((z (m18 (dec a[ia]!) (dec b[ib]!)) : Int) : α)) ((2:α) ^ 18) := by
      have t1 := cast_le (α := α) m1; have t2 := cast_le (α := α) (Int.le_of_lt m2)
      simp only [Ring.intCast_sub, Ring.intCast_mul, cast_two_pow, Ring.intCast_zero] at t1 t2
      unfold cf; constructor <;> grind
    have T := r2.add E
    simp only [Nat.add_zero, Nat.sub_zero]; rw [nc_add, nc_one]
    have e : ∀ X Y p r a m N : α, X - p * (r - (a + m)) + (Y - p * m) = Y + X - p * (r - a) ∧ p * N + p = p * (N + 1) := by
      intros; constructor <;> grind
    rw [(e _ _ _ _ _ _ 0).1] at T; rw [← (e 0 0 _ 0 0 0 _).2]; exact T

/-- extended coefficients: 0 outside the triangle j ≤ d ≤ D -/
def Z (a : Array Nat) (D p i : Nat) : α := if p ≤ D ∧ i ≤ p then cf a (tri p + i) else 0
theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [tri_succ]; omega
theorem tri_lt {p i D : Nat} (h : p ≤ D) (hi : i ≤ p) : tri p + i < tri (D + 1) := by
  have : tri (p + 1) ≤ tri (D + 1) := tri_mono (by omega)
  rw [tri_succ p] at this; omega
section
variable {a b : Array Nat} {da db : Nat} (sa : a.size = tri (da + 1)) (sb : b.size = tri (db + 1))
include sa sb
theorem inner_eq {p q k : Nat} (hp : p ≤ da) (hq : q ≤ db) :
    S (k + 1) (fun i => (Z a da p i : α) * Z b db q (k - i)) =
      S (min p k + 1 - (k - q)) (fun j => cf a (tri p + (k - q) + j) * cf b (tri q + (k - (k - q)) - j)) := by
  rw [S_window (lo := k - q) (n := min p k + 1 - (k - q)) (by omega)]
  · apply S_congr; intro j hj; unfold Z
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    congr 2 <;> omega
  · intro i hi; unfold Z; rw [ite_eq_right (c := q ≤ db ∧ k - i ≤ q) (by omega)]; grind
  · intro i h1 h2; unfold Z; rw [ite_eq_right (c := p ≤ da ∧ i ≤ p) (by omega)]; grind
def conv2 (a b : Array Nat) (da db d k : Nat) : α := S (d + 1) (fun p => S (k + 1) (fun i => Z a da p i * Z b db (d - p) (k - i)))
theorem coefG_loop (ha : amax a ≤ 2 ^ 37) (hb : amax b ≤ 2 ^ 37) {d k : Nat} (hd : d ≤ 6) :
    ∀ n p acc c, p + n ≤ d + 1 → (∀ j, j < n → p + j ≤ da ∧ d - (p + j) ≤ db) → (z acc).natAbs ≤ 7 * c * 2 ^ 57 → c + n ≤ 7 →
      (z (coefG a b d k n p acc)).natAbs ≤ 7 * (c + n) * 2 ^ 57 ∧
      Bd (S n (fun j => S (k + 1) (fun i => (Z a da (p + j) i : α) * Z b db (d - (p + j)) (k - i)))
        - (2:α) ^ 18 * (((z (coefG a b d k n p acc) : Int) : α) - ((z acc : Int) : α))) ((2:α) ^ 18 * (7 * nc n)) := by
  intro n; induction n with
  | zero =>
    intro p acc c _ _ h _; simp only [coefG, S]; refine ⟨by omega, ?_⟩
    rw [nc_zero]
    have e : ∀ p x : α, 0 - p * (x - x) = 0 ∧ p * (7 * 0) = 0 := by intros; grind
    rw [(e _ _).1, (e _ 0).2]; exact Bd.zero
  | succ n ih =>
    intro p acc c h1 h2 h3 h4
    have ⟨p1, p2⟩ := h2 0 (by omega); rw [Nat.add_zero] at p1 p2
    simp only [coefG]
    have t1 := tri_lt (i := min p k) p1 (Nat.min_le_left _ _)
    have t2 := tri_lt (i := k - (k - (d - p))) p2 (by omega)
    obtain ⟨r1, r2⟩ := dotG_sound (α := α) a b ha hb (min p k + 1 - (k - (d - p))) (tri p + (k - (d - p))) (tri (d - p) + (k - (k - (d - p)))) acc (7 * c)
      (fun j hj => by have := tri_lt (i := k - (d - p) + j) p1 (by omega); omega) (by omega) h3 (by omega)
    rw [← inner_eq sa sb p1 p2] at r2
    have m7 : min p k + 1 - (k - (d - p)) ≤ 7 := by omega
    generalize dotG a b _ _ _ acc = acc2 at *
    have A2 : (z acc2).natAbs ≤ 7 * (c + 1) * 2 ^ 57 := by
      refine Nat.le_trans r1 (Nat.mul_le_mul_right _ ?_); omega
    obtain ⟨q1, q2⟩ := ih (p + 1) acc2 (c + 1) (by omega) (fun j hj => by have := h2 (j + 1) (by omega); constructor <;> omega) A2 (by omega)
    refine ⟨by rw [show c + (n + 1) = c + 1 + n by omega]; exact q1, ?_⟩
    rw [S_head]
    rw [S_congr (g := fun j => S (k + 1) (fun i => (Z a da (p + (j + 1)) i : α) * Z b db (d - (p + (j + 1))) (k - i))) (fun j _ => by rw [show p + 1 + j = p + (j + 1) by omega])] at q2
    have T := q2.add r2
    have e : ∀ X Y p r a m : α, X - p * (r - m) + (Y - p * (m - a)) = Y + X - p * (r - a) := by intros; grind
    rw [e] at T; simp only [Nat.add_zero]; refine T.mono ?_
    have := nc_le (α := α) (show min p k + 1 - (k - (d - p)) ≤ 7 by omega)
    have e7 : (nc 7 : α) = 7 := Ring.intCast_ofNat 7
    rw [e7] at this
    have := OrderedRing.mul_le_mul_of_nonneg_left this (pow_nn (lle (two_pos (α := α))) 18)
    rw [nc_add, nc_one]; grind
theorem coefG_sound (ha : amax a ≤ 2 ^ 37) (hb : amax b ≤ 2 ^ 37) {d : Nat} (k : Nat) (hd : d ≤ 6) :
    Bd (conv2 a b da db d k - 2 ^ 18 * ((z (coefG a b d k (min d da + 1 - (d - db)) (d - db) 0) : Int) : α)) ((2:α) ^ 18 * 49) := by
  obtain ⟨_, h⟩ := coefG_loop (α := α) sa sb ha hb (k := k) hd (min d da + 1 - (d - db)) (d - db) 0 0 
    (by omega) (fun j hj => by omega) (by decide) (by omega)
  have z0 : z 0 = 0 := rfl
  rw [z0, Ring.intCast_zero] at h
  have W : (conv2 a b da db d k : α) = _ := S_window (m := d + 1) (lo := d - db) (n := min d da + 1 - (d - db)) (f := fun p => S (k + 1) (fun i => (Z a da p i : α) * Z b db (d - p) (k - i)))
    (by omega) (by
      intro p hp; apply S_zero; intro i _; unfold Z; rw [ite_eq_right (c := d - p ≤ db ∧ k - i ≤ d - p) (by omega)]; grind) (by
      intro p h1 h2; apply S_zero; intro i _; unfold Z; rw [ite_eq_right (c := p ≤ da ∧ i ≤ p) (by omega)]; grind)
  rw [W]
  have e : ∀ x : α, x - 0 = x := by intros; grind
  rw [e] at h; refine h.mono ?_
  have := nc_le (α := α) (show min d da + 1 - (d - db) ≤ 7 by omega)
  have e7 : (nc 7 : α) = 7 := Ring.intCast_ofNat 7
  rw [e7] at this
  have := OrderedRing.mul_le_mul_of_nonneg_left this (pow_nn (lle (two_pos (α := α))) 18)
  grind
end
end Cert
