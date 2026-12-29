/- Soundness of the product of two models, part 2. -/
import FM
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v : α}

/-! ## the result array -/
def co (a b : Array Nat) (da db d k : Nat) : Int64 := coefG a b d k (min d da + 1 - (d - db)) (d - db) 0
theorem rowG_eq (a b : Array Nat) (da db d : Nat) : ∀ n k r, (rowG a b da db d n k r).size = r.size + n ∧
    evZ u v (rowG a b da db d n k r) = evZ u v r + S n (fun j => ((z (co a b da db d (k + j)) : Int) : α) * mon u v (r.size + j)) := by
  intro n; induction n with
  | zero => intro k r; simp only [rowG, S]; exact ⟨rfl, by grind⟩
  | succ n ih =>
    intro k r; simp only [rowG]
    obtain ⟨h1, h2⟩ := ih (k + 1) (r.push (co a b da db d k))
    unfold co at h1 h2; rw [h1, h2]
    refine ⟨by rw [Array.size_push]; omega, ?_⟩
    rw [evZ_push, S_head, Array.size_push]
    rw [S_congr (g := fun j => ((z (co a b da db d (k + (j + 1))) : Int) : α) * mon u v (r.size + (j + 1))) (fun j _ => by
      unfold co; rw [show k + 1 + j = k + (j + 1) by omega, show r.size + 1 + j = r.size + (j + 1) by omega])]
    simp only [Nat.add_zero]; unfold co; grind
theorem mulG_eq (a b : Array Nat) (da db : Nat) : ∀ n d r, r.size = tri d → 
    evZ u v (mulG a b da db n d r) = evZ u v r + S n (fun e => S (d + e + 1) (fun k => ((z (co a b da db (d + e) k) : Int) : α) * mon u v (tri (d + e) + k))) := by
  intro n; induction n with
  | zero => intro d r _; simp only [mulG, S]; grind
  | succ n ih =>
    intro d r hr; simp only [mulG]
    obtain ⟨h1, h2⟩ := rowG_eq (α := α) (u := u) (v := v) a b da db d (d + 1) 0 r
    rw [ih _ _ (by rw [h1, hr, tri_succ]; omega), h2, S_head n, hr]
    rw [S_congr (f := fun e => S (d + 1 + e + 1) _) (g := fun e => S (d + (e + 1) + 1) (fun k => ((z (co a b da db (d + (e + 1)) k) : Int) : α) * mon u v (tri (d + (e + 1)) + k)))
      (fun e _ => by rw [show d + 1 + e = d + (e + 1) by omega])]
    simp only [Nat.add_zero, Nat.zero_add]
    rw [show ∀ x y z : α, x + y + z = x + (y + z) by intros; grind]
theorem mon_tri {d k : Nat} (h : k ≤ d) : mon u v (tri d + k) = u ^ (d - k) * v ^ k := by
  unfold mon; rw [idx_tri d k h]

/-! ## products of rows -/
/-- row p as polynomial -/
def Rw (u v : α) (a : Array Nat) (D p : Nat) : α := S (p + 1) (fun i => Z a D p i * mon u v (tri p + i))
theorem Rw_zero {a : Array Nat} {D p : Nat} (h : D < p) : Rw u v a D p = 0 := by
  unfold Rw; apply S_zero; intro i _; unfold Z; rw [ite_eq_right (by omega)]; grind
theorem Rw_eq {a : Array Nat} {D p : Nat} (h : p ≤ D) : Rw u v a D p = S (p + 1) (fun i => cf a (tri p + i) * mon u v (tri p + i)) := by
  unfold Rw; apply S_congr; intro i hi; unfold Z; rw [ite_eq_left (by omega)]
theorem pow_mon {p q i j d : Nat} (hd : p + q = d) (hi : i ≤ p) (hj : j ≤ q) :
    mon u v (tri p + i) * mon u v (tri q + j) = mon u v (tri d + (i + j)) := by
  rw [mon_tri hi, mon_tri hj, mon_tri (by omega), show d - (i + j) = (p - i) + (q - j) by omega, Semiring.pow_add, Semiring.pow_add]; grind
theorem S_ext {m n : Nat} {f : Nat → α} (h : ∀ i, min m n ≤ i → f i = 0) : S m f = S n f := by
  have key : ∀ a b, a ≤ b → (∀ i, a ≤ i → f i = 0) → S a f = S b f := by
    intro a b hab h; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [S_app, S_zero k (fun i _ => h _ (by omega))]; grind
  by_cases c : m ≤ n
  · exact key m n c (fun i hi => h i (by omega))
  · exact (key n m (by omega) (fun i hi => h i (by omega))).symm
theorem S_mulS (m n : Nat) (f g : Nat → α) : S m f * S n g = S m (fun i => S n (fun j => f i * g j)) := by
  rw [show S m f * S n g = S n g * S m f by grind, ← S_mul]
  apply S_congr; intro i _; rw [S_mul]; grind
theorem row_mul (a b : Array Nat) (da db : Nat) {p d : Nat} (hp : p ≤ d) :
    Rw u v a da p * Rw u v b db (d - p) = S (d + 1) (fun k => S (k + 1) (fun i => Z a da p i * Z b db (d - p) (k - i)) * mon u v (tri d + k)) := by
  have e1 : S (d + 1) (fun k => S (k + 1) (fun i => Z a da p i * Z b db (d - p) (k - i)) * mon u v (tri d + k)) =
      S (d + 1) (fun k => S (k + 1) (fun i => (Z a da p i * Z b db (d - p) (k - i)) * mon u v (tri d + (i + (k - i))))) := by
    apply S_congr; intro k _
    rw [show ∀ x y : α, x * y = y * x by intros; grind, ← S_mul]
    apply S_congr; intro i hi; rw [show i + (k - i) = k by omega]; grind
  rw [e1, ← S_tri (d + 1) (fun i j => (Z a da p i * Z b db (d - p) j) * mon u v (tri d + (i + j)))]
  unfold Rw; rw [S_mulS]
  have z1 : ∀ i j, p < i → (Z a da p i : α) * Z b db (d - p) j = 0 := by
    intro i j h; unfold Z; rw [ite_eq_right (c := p ≤ da ∧ i ≤ p) (by omega)]; grind
  have z2 : ∀ i j, d - p < j → (Z a da p i : α) * Z b db (d - p) j = 0 := by
    intro i j h; unfold Z; rw [ite_eq_right (c := d - p ≤ db ∧ j ≤ d - p) (by omega)]; grind
  rw [S_ext (m := d + 1) (n := p + 1) (fun i hi => S_zero _ (fun j _ => by rw [z1 i j (by omega)]; grind))]
  apply S_congr; intro i hi
  rw [S_ext (m := d + 1 - i) (n := d - p + 1) (fun j hj => by rw [z2 i j (by omega)]; grind)]
  apply S_congr; intro j hj
  rw [← pow_mon (u := u) (v := v) (p := p) (q := d - p) (d := d) (by omega) (show i ≤ p by omega) (show j ≤ d - p by omega)]; grind

/-- the kept part of the product -/
theorem main_eq (a b : Array Nat) (da db N : Nat) :
    S (min N (da + db) + 1) (fun d => S (d + 1) (fun k => conv2 a b da db d k * mon u v (tri d + k))) =
      S (da + 1) (fun p => Rw u v a da p * S (min (N + 1 - p) (db + 1)) (fun q => Rw u v b db q)) := by
  have e1 : S (min N (da + db) + 1) (fun d => S (d + 1) (fun k => conv2 a b da db d k * mon u v (tri d + k))) =
      S (min N (da + db) + 1) (fun d => S (d + 1) (fun p => Rw u v a da p * Rw u v b db (d - p))) := by
    apply S_congr; intro d _
    rw [S_congr (f := fun p => Rw u v a da p * Rw u v b db (d - p)) (fun p hp => row_mul a b da db (show p ≤ d by omega)), S_swap]
    apply S_congr; intro k _
    unfold conv2
    rw [show ∀ x y : α, x * y = y * x by intros; grind, ← S_mul]
    apply S_congr; intro p _; grind
  rw [e1, ← S_tri _ (fun p q => Rw u v a da p * Rw u v b db q)]
  have e2 : ∀ p, p ≤ da → S (min N (da + db) + 1 - p) (fun q => Rw u v a da p * Rw u v b db q) = Rw u v a da p * S (min (N + 1 - p) (db + 1)) (fun q => Rw u v b db q) := by
    intro p hp; rw [S_mul]; congr 1
    by_cases c : min N (da + db) + 1 - p = min (N + 1 - p) (db + 1)
    · rw [c]
    · apply S_ext; intro q hq; exact Rw_zero (by omega)
  rw [S_ext (n := da + 1) (by
    intro p hp
    by_cases c : p ≤ da
    · rw [show min N (da + db) + 1 - p = 0 by omega]; rfl
    · apply S_zero; intro q _; rw [Rw_zero (by omega)]; grind)]
  apply S_congr; intro p hp; exact e2 p (by omega)
theorem evA_rows {a : Array Nat} {D : Nat} (h : a.size = tri (D + 1)) : evA u v a = S (D + 1) (fun p => Rw u v a D p) := by
  unfold evA; rw [h, S_flat]; apply S_congr; intro p hp; rw [Rw_eq (by omega)]
section
variable (hu : Bd u 1) (hv : Bd v 1)
include hu hv
theorem Rw_bd {a : Array Nat} {D p : Nat} (h : p ≤ D) : Bd (Rw u v a D p) (nc (rowSum a (p + 1) (tri p) 0)) := by
  rw [Rw_eq h, rowSum_eq, nc_zero]
  refine (S_bd _ (g := fun j => nc (ab a (tri p + j))) (fun j _ => term_bd hu hv (cf_bd a _) _)).mono (by grind)
theorem rest_bd {b : Array Nat} {D q : Nat} (h : b.size = tri (D + 1)) (hq : q ≤ D + 1) :
    Bd (evA u v b - S q (fun q => Rw u v b D q)) (nc (rowSum b (tri (D + 1) - tri q) (tri q) 0)) := by
  have e : S q (fun q => Rw u v b D q) = S (tri q) (fun i => cf b i * mon u v i) := by
    rw [S_flat]; apply S_congr; intro p hp; rw [Rw_eq (by omega)]
  have e2 : evA u v b = S (tri q + (tri (D + 1) - tri q)) (fun i => cf b i * mon u v i) := by
    unfold evA; rw [h]; congr 1; have := tri_mono hq; omega
  rw [e, e2, S_app, rowSum_eq, nc_zero]
  have e3 : ∀ x y : α, x + y - x = y := by intros; grind
  rw [e3]
  refine (S_bd _ (g := fun j => nc (ab b (tri q + j))) (fun j _ => term_bd hu hv (cf_bd b _) _)).mono (by grind)
theorem tail_bd {a b : Array Nat} {da db N : Nat} (sb : b.size = tri (db + 1)) : ∀ n p x, p + n = da + 1 →
    Bd (S n (fun j => Rw u v a da (p + j) * (evA u v b - S (min (N + 1 - (p + j)) (db + 1)) (fun q => Rw u v b db q))))
      (nc (tailG a b db N n p x) - nc x) := by
  intro n; induction n with
  | zero => intro p x _; simp only [tailG, S]; have e : nc x - nc x = (0:α) := by grind
            rw [e]; exact Bd.zero
  | succ n ih =>
    intro p x hp
    simp only [tailG]; rw [S_head]
    have IH := ih (p + 1) (x + if min (N + 1 - p) (db + 1) ≤ db then rowSum a (p + 1) (tri p) 0 * rowSum b (tri (db + 1) - tri (min (N + 1 - p) (db + 1))) (tri (min (N + 1 - p) (db + 1))) 0 else 0) (by omega)
    rw [S_congr (g := fun j => Rw u v a da (p + (j + 1)) * (evA u v b - S (min (N + 1 - (p + (j + 1))) (db + 1)) (fun q => Rw u v b db q)))
      (fun j _ => by rw [show p + 1 + j = p + (j + 1) by omega])] at IH
    have H : Bd (Rw u v a da p * (evA u v b - S (min (N + 1 - p) (db + 1)) (fun q => Rw u v b db q)))
        (nc (if min (N + 1 - p) (db + 1) ≤ db then rowSum a (p + 1) (tri p) 0 * rowSum b (tri (db + 1) - tri (min (N + 1 - p) (db + 1))) (tri (min (N + 1 - p) (db + 1))) 0 else 0)) := by
      split
      · rw [nc_mul]; exact (Rw_bd hu hv (by omega)).mul (rest_bd hu hv sb (by omega))
      · rw [show min (N + 1 - p) (db + 1) = db + 1 by omega, ← evA_rows sb, nc_zero]
        have e : ∀ x y : α, x * (y - y) = 0 := by intros; grind
        rw [e]; exact Bd.zero
    rw [nc_add] at IH
    have T := H.add IH
    simp only [Nat.add_zero]; exact T.mono (by grind)

theorem prod_bd {a b : Array Nat} {da db : Nat} (sa : a.size = tri (da + 1)) (sb : b.size = tri (db + 1))
    (ha : amax a ≤ 2 ^ 37) (hb : amax b ≤ 2 ^ 37) :
    Bd (evA u v a * evA u v b - (2:α) ^ 18 * evZ u v (mulG a b da db (min NDEG (da + db) + 1) 0 (Array.mkEmpty (tri (min NDEG (da + db) + 1)))))
      (nc (tailG a b db NDEG (da + 1) 0 0) + (2:α) ^ 18 * 2048) := by
  have hN : NDEG = 6 := rfl
  have T := tail_bd hu hv (a := a) (b := b) (da := da) (N := NDEG) sb (da + 1) 0 0 (by omega)
  simp only [Nat.zero_add] at T
  have e1 : S (da + 1) (fun p => Rw u v a da p * (evA u v b - S (min (NDEG + 1 - p) (db + 1)) (fun q => Rw u v b db q))) =
      evA u v a * evA u v b - S (min NDEG (da + db) + 1) (fun d => S (d + 1) (fun k => conv2 a b da db d k * mon u v (tri d + k))) := by
    rw [main_eq, evA_rows sa]
    rw [show ∀ x y z : α, x * y - z = y * x + (-1) * z by intros; grind, ← S_mul, ← S_mul, ← S_add]
    apply S_congr; intro p _; grind
  rw [e1, nc_zero] at T
  rw [mulG_eq a b da db _ 0 _ rfl]
  have e0 : evZ u v (Array.mkEmpty (tri (min NDEG (da + db) + 1)) : Array Int64) = 0 := rfl
  rw [e0]; simp only [Nat.zero_add]
  have K : Bd (S (min NDEG (da + db) + 1) (fun d => S (d + 1) (fun k => conv2 a b da db d k * mon u v (tri d + k)))
      - (2:α) ^ 18 * (S (min NDEG (da + db) + 1) (fun d => S (d + 1) (fun k => ((z (co a b da db d k) : Int) : α) * mon u v (tri d + k)))))
      (S (min NDEG (da + db) + 1) (fun d => S (d + 1) (fun _ => (2:α) ^ 18 * 49))) := by
    rw [show ∀ x y z : α, x - y * z = x + (-y) * z by intros; grind, ← S_mul, ← S_add]
    apply S_bd; intro d hd
    rw [← S_mul, ← S_add]; apply S_bd; intro k _
    have := term_bd hu hv (coefG_sound (α := α) sa sb ha hb k (show d ≤ 6 by omega)) (tri d + k)
    rw [show ∀ x y m : α, x * m + -(2:α) ^ 18 * (y * m) = (x - 2 ^ 18 * y) * m by intros; grind]
    exact this
  rw [← S_flat _ (fun _ => (2:α) ^ 18 * 49)] at K
  have Sc : ∀ n (c : α), S n (fun _ => c) = nc n * c := by
    intro n c; induction n with
    | zero => rw [nc_zero]; simp only [S]; grind
    | succ n ih => simp only [S]; rw [ih, nc_add, nc_one]; grind
  rw [Sc] at K
  have hm : tri (min NDEG (da + db) + 1) ≤ 28 := by
    have : tri (min NDEG (da + db) + 1) ≤ tri 7 := tri_mono (by omega)
    exact this
  have h28 := OrderedRing.mul_le_mul_of_nonneg_right (nc_le (α := α) hm) (mul_nn (pow_nn (lle (two_pos (α := α))) 18) (show (0:α) ≤ 49 by grind))
  have e28 : (nc 28 : α) = 28 := Ring.intCast_ofNat 28
  rw [e28] at h28
  have p18 := pow_nn (lle (two_pos (α := α))) 18
  have T2 := T.add K
  rw [show ∀ x y z w : α, x - y + (y - w * z) = x - w * (0 + z) by intros; grind] at T2
  refine T2.mono ?_
  grind
theorem mul1_sound {a b : F} {f g : α} (h : En u v a f) (k : En u v b g) : En u v (a.mul1 b) (f * g) := by
  unfold F.mul1; split
  · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨ha, hb⟩, sa⟩, sb⟩ := hc
    have P1 := prod_bd hu hv sa sb ha hb
    simp only
    apply pack_sound hu hv
    generalize mulG a.c b.c a.deg b.deg (min NDEG (a.deg + b.deg) + 1) 0 (Array.mkEmpty (tri (min NDEG (a.deg + b.deg) + 1))) = r at *
    generalize tailG a.c b.c b.deg NDEG (a.deg + 1) 0 0 = tl at *
    unfold EnZ
    have hA := evA_bd hu hv a.c; have hB := evA_bd hu hv b.c
    have ha' : Bd (f - P a.s * evA u v a.c) (P a.s * nc a.e) := h
    have hb' : Bd (g - P b.s * evA u v b.c) (P b.s * nc b.e) := k
    have t1 := (hA.scale (Pn a.s)).mul hb'
    have t2 := (hB.scale (Pn b.s)).mul ha'
    have t3 := ha'.mul hb'
    have t4 := P1.scale (mul_nn (Pn (α := α) a.s) (Pn b.s))
    have T := ((t1.add t2).add t3).add t4
    have hs : (P (a.s + b.s - 18) : α) = P a.s * P b.s * 2 ^ 18 := by
      have := P_sub_nat (α := α) (a.s + b.s) 18; rw [P_add] at this; exact this
    rw [show ∀ f g p q A B R t : α, p * A * (g - q * B) + q * B * (f - p * A) + (f - p * A) * (g - q * B) + p * q * (A * B - t * R) = f * g - p * q * t * R by
      intros; grind, ← hs] at T
    refine T.mono ?_
    have D := nc_div (α := α) (asum a.c * b.e + asum b.c * a.e + a.e * b.e + tl) 18
    have D2 := OrderedRing.mul_le_mul_of_nonneg_left D (mul_nn (Pn (α := α) a.s) (Pn b.s))
    rw [hs, nc_add _ 2048]
    have e2 : (nc 2048 : α) = 2048 := Ring.intCast_ofNat 2048
    rw [e2]
    generalize (nc ((asum a.c * b.e + asum b.c * a.e + a.e * b.e + tl) / 2 ^ 18 + 1) : α) = X at *
    simp only [nc_add, nc_mul] at D2
    grind
  · exact mulB_sound hu hv h k
theorem mul_sound' {a b : F} {f g : α} (h : En u v a f) (k : En u v b g) : En u v (a.mul b) (f * g) := by
  unfold F.mul; split
  · exact mulB_sound hu hv h k
  · exact mul1_sound hu hv (nrm_sound hu hv h) (nrm_sound hu hv k)
end
end Cert
