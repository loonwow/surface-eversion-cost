/- Soundness of the model operations of Fast.lean except the product. -/
import EV
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

def nc (n : Nat) : α := ((n : Int) : α)
theorem nc_add (a b : Nat) : (nc (a + b) : α) = nc a + nc b := by unfold nc; rw [Int.natCast_add, Ring.intCast_add]
theorem nc_mul (a b : Nat) : (nc (a * b) : α) = nc a * nc b := by unfold nc; rw [Int.natCast_mul, Ring.intCast_mul]
theorem nc_le {a b : Nat} (h : a ≤ b) : (nc a : α) ≤ nc b := cast_le (by omega)
theorem nc_nn (a : Nat) : (0:α) ≤ nc a := castnn (by omega)
theorem nc_zero : (nc 0 : α) = 0 := Ring.intCast_zero
theorem nc_one : (nc 1 : α) = 1 := Ring.intCast_one
theorem nc_pow (k : Nat) : (nc (2 ^ k) : α) = 2 ^ k := by unfold nc; rw [Int.natCast_pow]; exact cast_two_pow k
theorem Pn (s : Int) : (0:α) ≤ P s := lle (P_pos s)
theorem P_sub_nat (s : Int) (k : Nat) : (P (s - k) : α) = P s * 2 ^ k := by
  rw [Int.sub_eq_add_neg, P_add, P_neg_nat]
theorem P_add_nat (s : Int) (k : Nat) : (P (s + k) : α) * 2 ^ k = P s := by
  rw [P_add]; have := P_mul_pow (α := α) k; grind
/-- division rounded up -/
theorem nc_div (x k : Nat) : (nc x : α) ≤ 2 ^ k * nc (x / 2 ^ k + 1) := by
  rw [← nc_pow, ← nc_mul]; apply nc_le
  have := Nat.lt_div_mul_add (a := x) (Nat.two_pow_pos k)
  have := Nat.div_add_mod x (2 ^ k); have := Nat.mod_lt x (Nat.two_pow_pos k)
  rw [Nat.mul_add]; omega
theorem Bd.scale {x b : α} (h : Bd x b) {c : α} (hc : 0 ≤ c) : Bd (c * x) (c * b) := (Bd.self hc).mul h

/-! ## loops -/
def ab (a : Array Nat) (i : Nat) : Nat := (z (dec a[i]!)).natAbs
theorem amaxG_le (a : Array Nat) : ∀ n i m, m ≤ amaxG a n i m ∧ ∀ j, j < n → ab a (i + j) ≤ amaxG a n i m := by
  intro n; induction n with
  | zero => intro i m; exact ⟨Nat.le_refl _, fun j h => by omega⟩
  | succ n ih =>
    intro i m; simp only [amaxG, z_abs]
    have ⟨h1, h2⟩ := ih (i + 1) (max m (z (dec a[i]!)).natAbs)
    refine ⟨by omega, fun j hj => ?_⟩
    cases j with
    | zero => simp only [Nat.add_zero]; unfold ab; omega
    | succ j => have := h2 j (by omega); rwa [show i + 1 + j = i + (j + 1) by omega] at this
theorem amax_le (a : Array Nat) {i : Nat} (h : i < a.size) : ab a i ≤ amax a := by
  have := (amaxG_le a a.size 0 0).2 i h; rwa [Nat.zero_add] at this
theorem max64G_le (a : Array Int64) : ∀ n i m, m ≤ max64G a n i m ∧ ∀ j, j < n → (z a[i + j]!).natAbs ≤ max64G a n i m := by
  intro n; induction n with
  | zero => intro i m; exact ⟨Nat.le_refl _, fun j h => by omega⟩
  | succ n ih =>
    intro i m; simp only [max64G, z_abs]
    have ⟨h1, h2⟩ := ih (i + 1) (max m (z a[i]!).natAbs)
    refine ⟨by omega, fun j hj => ?_⟩
    cases j with
    | zero => simp only [Nat.add_zero]; omega
    | succ j => have := h2 j (by omega); rwa [show i + 1 + j = i + (j + 1) by omega] at this
theorem max64_le (a : Array Int64) {i : Nat} (h : i < a.size) : (z a[i]!).natAbs ≤ max64 a := by
  have := (max64G_le a a.size 0 0).2 i h; rwa [Nat.zero_add] at this
theorem rowSum_eq (a : Array Nat) : ∀ n i x, (nc (rowSum a n i x) : α) = nc x + S n (fun j => nc (ab a (i + j))) := by
  intro n; induction n with
  | zero => intro i x; simp only [rowSum, S]; grind
  | succ n ih =>
    intro i x; simp only [rowSum, z_abs]; rw [ih, S_head, nc_add]
    rw [S_congr (g := fun j => nc (ab a (i + (j + 1)))) (fun j _ => by rw [show i + 1 + j = i + (j + 1) by omega])]
    simp only [Nat.add_zero]; unfold ab; grind
theorem sum64G_eq (a : Array Int64) : ∀ n i x, (nc (sum64G a n i x) : α) = nc x + S n (fun j => nc (z a[i + j]!).natAbs) := by
  intro n; induction n with
  | zero => intro i x; simp only [sum64G, S]; grind
  | succ n ih =>
    intro i x; simp only [sum64G, z_abs]; rw [ih, S_head, nc_add]
    rw [S_congr (g := fun j => nc (z a[i + (j + 1)]!).natAbs) (fun j _ => by rw [show i + 1 + j = i + (j + 1) by omega])]
    simp only [Nat.add_zero]; grind
theorem cf_bd (a : Array Nat) (i : Nat) : Bd (cf a i : α) (nc (ab a i)) := cast_abs _
theorem term_bd {u v x b : α} (hu : Bd u 1) (hv : Bd v 1) (h : Bd x b) (i : Nat) : Bd (x * mon u v i) b := by
  have := h.mul (mon_bd hu hv i); rwa [Semiring.mul_one] at this
section
variable {u v : α} (hu : Bd u 1) (hv : Bd v 1)
include hu hv
theorem evA_bd (a : Array Nat) : Bd (evA u v a) (nc (asum a)) := by
  unfold asum; rw [rowSum_eq, nc_zero]
  have := S_bd (α := α) a.size (f := fun i => cf a i * mon u v i) (g := fun i => nc (ab a i)) (fun i _ => term_bd hu hv (cf_bd a i) i)
  simp only [Nat.zero_add]; unfold evA; refine this.mono (by grind)
theorem evZ_bd (a : Array Int64) : Bd (evZ u v a) (nc (sum64 a)) := by
  unfold sum64; rw [sum64G_eq, nc_zero]
  have := S_bd (α := α) a.size (f := fun i => ((z a[i]! : Int) : α) * mon u v i) (g := fun i => nc (z a[i]!).natAbs)
    (fun i _ => term_bd hu hv (cast_abs _) i)
  simp only [Nat.zero_add]; unfold evZ; refine this.mono (by grind)
theorem sup_sound' {t : F} {f : α} (h : En u v t f) : Bd f (P t.s * nc t.supI) := by
  have h1 := (evA_bd hu hv t.c).scale (Pn t.s)
  have h2 := h.add h1
  unfold F.supI; rw [nc_add]
  have e : f - P t.s * evA u v t.c + P t.s * evA u v t.c = f := by grind
  rw [e] at h2; refine h2.mono ?_; unfold nc; grind
end
theorem ev_z0 (u v : α) : evA u v #[2 ^ 40] = 0 := by
  have : z (dec (#[2 ^ 40] : Array Nat)[0]!) = 0 := by decide
  unfold evA cf; show S 1 _ = 0; simp only [S]; rw [this, Ring.intCast_zero]; grind
section
variable {u v : α}
theorem pure_sound {x : Nat} {s : Int} {f : α} (h : Bd f (P s * nc x)) : En u v (F.pure x s) f := by
  unfold En F.pure; simp only; rw [ev_z0]; have : f - P s * 0 = f := by grind
  rw [this]; exact h
theorem zero_sound : En u v F.zero (0:α) := by
  apply pure_sound; rw [nc_zero]; have : P 0 * (0:α) = 0 := by grind
  rw [this]; exact Bd.zero
theorem shift_bd {x k : Nat} {s : Int} {f : α} (h : Bd f (P s * nc x)) : Bd f (P (s - k) * nc (x / 2 ^ k + 1)) := by
  refine h.mono ?_
  have := OrderedRing.mul_le_mul_of_nonneg_left (nc_div (α := α) x k) (Pn s)
  rw [P_sub_nat]; grind
theorem err_sound {x : Nat} {s : Int} {f : α} (h : Bd f (P s * nc x)) : En u v (F.err x s) f := by
  unfold F.err; simp only; split
  · exact pure_sound h
  · exact pure_sound (shift_bd h)
theorem isZ_sound {t : F} {f : α} (h : En u v t f) (hz : t.isZ = true) : f = 0 := by
  unfold F.isZ at hz; simp only [Bool.and_eq_true, beq_iff_eq] at hz
  obtain ⟨h1, h2⟩ := hz
  have : evA u v t.c = 0 := by
    unfold evA; apply S_zero; intro i hi
    have := amax_le t.c hi; rw [h2] at this; unfold ab at this
    have : z (dec t.c[i]!) = 0 := by omega
    unfold cf; rw [this, Ring.intCast_zero]; grind
  unfold En at h; rw [this, h1] at h
  have e : P t.s * (((0:Nat):Int) : α) = 0 := by rw [show (((0:Nat):Int):α) = 0 from Ring.intCast_zero]; grind
  rw [e] at h; have := h.eq_zero; grind
theorem mulB_sound (hu : Bd u 1) (hv : Bd v 1) {a b : F} {f g : α} (h : En u v a f) (k : En u v b g) : En u v (a.mulB b) (f * g) := by
  unfold F.mulB; split
  · rename_i hz; simp only [Bool.or_eq_true] at hz
    have : f * g = 0 := by
      cases hz with
      | inl hz => rw [isZ_sound h hz]; grind
      | inr hz => rw [isZ_sound k hz]; grind
    rw [this]; exact zero_sound
  · apply err_sound; have := (sup_sound' hu hv h).mul (sup_sound' hu hv k)
    refine this.mono ?_; rw [P_add, nc_mul]; grind
theorem crush_sound (hu : Bd u 1) (hv : Bd v 1) {a : F} {f : α} (h : En u v a f) : En u v a.crush f := by
  unfold F.crush; split
  · rename_i hz; rw [isZ_sound h hz]; exact zero_sound
  · exact err_sound (sup_sound' hu hv h)

/-! ## rounding -/
theorem rnd_step {x : Int64} {k : Nat} (hk0 : 1 ≤ k) (hk : k ≤ 50) (hx : (z x).natAbs < 2 ^ 62) :
    let y := (x + Int64.ofNat (2 ^ (k - 1))) >>> Int64.ofNat k
    z (x - (y <<< Int64.ofNat k)) = z x - z y * 2 ^ k := by
  intro y
  have hp : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hp2 : 2 ^ (k - 1) ≤ 2 ^ 49 := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : z (Int64.ofNat (2 ^ (k - 1))) = ((2 ^ (k - 1) : Nat) : Int) := z_ofNat (by omega)
  have h2 : z (x + Int64.ofNat (2 ^ (k - 1))) = z x + ((2 ^ (k - 1) : Nat) : Int) := by rw [z_add, h1] <;> rw [h1] <;> omega
  have h3 : z y = (z x + ((2 ^ (k - 1) : Nat) : Int)) / ((2 ^ k : Nat) : Int) := by
    show z (_ >>> _) = _; rw [z_shr _ (by omega), h2]; norm_cast
  have hc : ((2:Int) ^ k) = ((2 ^ k : Nat) : Int) := by norm_cast
  have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hs := z_shl y (k := k) (by omega)
  rw [hc] at hs ⊢; rw [hp] at hs h3 ⊢
  generalize 2 ^ (k - 1) = H at *
  have r1 := Int.lt_ediv_add_one_mul_self (z x + (H : Int)) (b := ((2 * H : Nat) : Int)) (by omega)
  have r2 := Int.ediv_mul_le (z x + (H : Int)) (b := ((2 * H : Nat) : Int)) (by omega)
  rw [← h3, Int.add_mul] at r1; rw [← h3] at r2
  generalize z y * ((2 * H : Nat) : Int) = Y at *
  rw [bmod_id (by omega) (by omega)] at hs
  rw [z_sub, hs] <;> rw [hs] <;> omega
end
end Cert
