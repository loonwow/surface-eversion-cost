/- From accepted patches to the integral over a whole stretch of s. -/
import TL3
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v σ : α}
/-! ## integrals of the monomials -/
section
variable {K : (α → α → α) → Prop} {J : (α → α → α) → α} (hJ : IsInt K J)
include hJ
theorem J_smul {f : α → α → α} (c : α) (h : K f) : K (fun u v => c * f u v) ∧ J (fun u v => c * f u v) = c * J f := hJ.smul c f h
theorem J_zero : K (fun _ _ => 0) ∧ J (fun _ _ => 0) = 0 := by
  have h := hJ.smul 0 _ (hJ.mon 0 0).1
  have e : (fun u v : α => 0 * (u ^ 0 * v ^ 0)) = fun _ _ => 0 := by funext u v; grind
  rw [e] at h; exact ⟨h.1, by rw [h.2]; grind⟩
theorem J_cst (c : α) : K (fun _ _ => c) ∧ J (fun _ _ => c) = 4 * c := by
  have h := hJ.smul c _ (hJ.mon 0 0).1
  have e : (fun u v : α => c * (u ^ 0 * v ^ 0)) = fun _ _ => c := by funext u v; rw [Semiring.pow_zero, Semiring.pow_zero]; grind
  have m : (mom 0 : α) = 2 := by
    unfold mom; rw [show ((0 + 1 : Nat) : α) = 1 from Semiring.natCast_one]; simp only [Nat.zero_mod, ite_true]; grind
  rw [e, (hJ.mon 0 0).2, m] at h; exact ⟨h.1, by rw [h.2]; grind⟩
def mm (σ : α) (i : Nat) : α := mom (i % 13) * mom (i / 13 % 13) * σ ^ (i / 169)
theorem evl_J (σ : α) : ∀ (n : Nat) (a : List Int), K (fun u v => evl (mo u v σ) n a) ∧ J (fun u v => evl (mo u v σ) n a) = evl (mm σ) n a
  | _, [] => J_zero hJ
  | n, z :: a => by
    have h := evl_J σ (n + 1) a
    have M := hJ.mon (n % 13) (n / 13 % 13)
    have M2 := hJ.smul ((z : α) * σ ^ (n / 169)) _ M.1
    have A := hJ.add _ _ M2.1 h.1
    have e : (fun u v : α => evl (mo u v σ) n (z :: a)) = fun u v => (z : α) * σ ^ (n / 169) * (u ^ (n % 13) * v ^ (n / 13 % 13)) + evl (mo u v σ) (n + 1) a := by
      funext u v; show (z:α) * mo u v σ n + _ = _; unfold mo; grind
    rw [e]; refine ⟨A.1, ?_⟩
    rw [A.2, M2.2, M.2, h.2]; show _ = (z:α) * mm σ n + _; unfold mm; grind
/-- F is close to a polynomial, so its integral is close to the integral of the polynomial -/
theorem int_bd {F : α → α → α} (hF : K F) {a : List Int} {E : α} (h : ∀ u v, Bd u 1 → Bd v 1 → Bd (QQ * F u v - evl (mo u v σ) 0 a) E) :
    Bd (QQ * J F - evl (mm σ) 0 a) (4 * E) := by
  have k0 := hJ.smul QQ _ hF
  have k1 := evl_J hJ σ 0 a
  have c1 := J_cst hJ E; have c2 := J_cst hJ (-E)
  have a1 := hJ.add _ _ k1.1 c1.1; have a2 := hJ.add _ _ k1.1 c2.1
  have m1 := hJ.mono _ _ k0.1 a1.1 (fun u v h1 h2 h3 h4 => by have := (h u v ⟨h1, h2⟩ ⟨h3, h4⟩).2; grind)
  have m2 := hJ.mono _ _ a2.1 k0.1 (fun u v h1 h2 h3 h4 => by have := (h u v ⟨h1, h2⟩ ⟨h3, h4⟩).1; grind)
  rw [a1.2, c1.2, k0.2, k1.2] at m1; rw [a2.2, c2.2, k0.2, k1.2] at m2
  exact ⟨by grind, by grind⟩
end
/-! ## the integral as a sum over few slots -/
def sR (w : Nat → α) (g : Nat → Int) : Nat → Nat → α
  | _, 0 => 0
  | n, N + 1 => (g n : α) * w n + sR w g (n + 1) N
def sF (w : Nat → α) (g : Nat → Int) : List Nat → α
  | [] => 0
  | i :: L => (g i : α) * w i + sF w g L
theorem sR_0 (w : Nat → α) (g : Nat → Int) : ∀ N n, (∀ i, n ≤ i → g i = 0) → sR w g n N = 0
  | 0, _, _ => rfl
  | N + 1, n, h => by
    unfold sR; rw [h n (Nat.le_refl _), sR_0 w g N (n + 1) (fun i hi => h i (by omega)), Ring.intCast_zero]; grind
theorem evl_sR (w : Nat → α) (g : Nat → Int) : ∀ (a : List Int) (n N : Nat), (∀ i, g (n + i) = a.getD i 0) → a.length ≤ N → evl w n a = sR w g n N
  | [], n, N, h, _ => (sR_0 w g N n (fun i hi => by have := h (i - n); rw [show n + (i - n) = i by omega] at this; exact this)).symm
  | x :: a, n, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | x :: a, n, N + 1, h, hl => by
    unfold sR; rw [← evl_sR w g a (n + 1) N (fun i => by rw [show n + 1 + i = n + (i + 1) by omega]; exact h (i + 1)) (Nat.le_of_succ_le_succ hl)]
    have : g n = x := h 0
    rw [this]; rfl
def rng : Nat → Nat → List Nat
  | _, 0 => []
  | n, N + 1 => n :: rng (n + 1) N
theorem sR_filter (w : Nat → α) (g : Nat → Int) (q : Nat → Bool) (h : ∀ i, q i = false → g i = 0 ∨ w i = 0) : ∀ N n, sR w g n N = sF w g ((rng n N).filter q)
  | 0, _ => rfl
  | N + 1, n => by
    unfold sR rng; rw [List.filter_cons, sR_filter w g q h N (n + 1)]
    cases c : q n with
    | true => rfl
    | false =>
      have : (g n : α) * w n = 0 := by 
        rcases h n c with e | e
        · rw [e, Ring.intCast_zero]; grind
        · rw [e]; grind
      rw [this]; show 0 + sF w g _ = sF w g _; grind
theorem sp_gd {kp : Nat → Bool} : ∀ (a : List Int) (n i : Nat), Sp kp n a → kp (n + i) = false → a.getD i 0 = 0
  | [], _, _, _, _ => rfl
  | x :: a, n, 0, h, k => h.1 k
  | x :: a, n, i + 1, h, k => sp_gd a (n + 1) i h.2 (by rw [show n + 1 + i = n + (i + 1) by omega]; exact k)
def qk (i : Nat) : Bool := kp3 i && decide (i % 13 % 2 = 0) && decide (i / 13 % 13 % 2 = 0)
def J10 : List Nat := [0, 2, 4, 6, 26, 28, 30, 52, 54, 78]
def J50 : List Nat := J10 ++ (J10.map (169 + ·) ++ (J10.map (338 + ·) ++ (J10.map (507 + ·) ++ J10.map (676 + ·))))
set_option maxRecDepth 20000 in
theorem J50_eq : (rng 0 755).filter qk = J50 := by decide +kernel
theorem sF_app (w : Nat → α) (g : Nat → Int) : ∀ L M, sF w g (L ++ M) = sF w g L + sF w g M
  | [], M => by show _ = 0 + _; exact (by grind : sF w g M = 0 + sF w g M)
  | i :: L, M => by have := sF_app w g L M; show _ + sF w g (L ++ M) = _ + sF w g L + _; rw [this]; grind
theorem mom_odd {n : Nat} (h : ¬ n % 2 = 0) : (mom n : α) = 0 := by unfold mom; rw [ite_eq_right h, Field.div_eq_mul_inv]; grind
theorem mom_eq (n : Nat) : (mom n : α) * nc (n + 1) = if n % 2 = 0 then 2 else 0 := by
  unfold mom
  have e : ((n + 1 : Nat) : α) = nc (n + 1) := (Ring.intCast_natCast (n + 1)).symm
  rw [e]
  have p : (0:α) < nc (n + 1) := by have := nc_le (α := α) (show 1 ≤ n + 1 by omega); rw [nc_one] at this; have : (0:α) < 1 := OrderedRing.zero_lt_one; grind
  have i : (nc (n + 1) : α) * (nc (n + 1))⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  rw [Field.div_eq_mul_inv]; grind
theorem mv : (mom 0 : α) = 2 ∧ (mom 2 : α) = 2 / 3 ∧ (mom 4 : α) = 2 / 5 ∧ (mom 6 : α) = 2 / 7 := by
  have t : ∀ n : Nat, (nc n : α) = (((n : Nat) : Int) : α) := fun _ => rfl
  have h0 := mom_eq (α := α) 0; have h2 := mom_eq (α := α) 2; have h4 := mom_eq (α := α) 4; have h6 := mom_eq (α := α) 6
  simp only [Nat.zero_mod, Nat.reduceMod, ite_true] at h0 h2 h4 h6
  rw [show (nc (0 + 1) : α) = 1 from nc_one] at h0
  rw [show (nc (2 + 1) : α) = 3 from Ring.intCast_ofNat 3] at h2
  rw [show (nc (4 + 1) : α) = 5 from Ring.intCast_ofNat 5] at h4
  rw [show (nc (6 + 1) : α) = 7 from Ring.intCast_ofNat 7] at h6
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
theorem blk (g : Nat → Int) (σ : α) (k b : Nat) (hb : b = 169 * k) : 315 * sF (mm σ) g (J10.map (b + ·)) = σ ^ k *
    ((1260 * g b + (420 * (g (b + 2) + g (b + 26)) + (252 * (g (b + 4) + g (b + 52)) + (180 * (g (b + 6) + g (b + 78)) + (140 * g (b + 28) + 84 * (g (b + 30) + g (b + 54)))))) : Int) : α) := by
  have M : ∀ j, j < 169 → mm σ (b + j) = mom (j % 13) * mom (j / 13) * σ ^ k := fun j hj => by
    unfold mm; rw [show (b + j) % 13 = j % 13 by omega, show (b + j) / 13 % 13 = j / 13 by omega, show (b + j) / 169 = k by omega]
  obtain ⟨m0, m2, m4, m6⟩ := mv (α := α)
  simp only [J10, List.map_cons, List.map_nil, sF]
  rw [M 0 (by decide), M 2 (by decide), M 4 (by decide), M 6 (by decide), M 26 (by decide), M 28 (by decide), M 30 (by decide), M 52 (by decide), M 54 (by decide), M 78 (by decide)]
  simp only [Nat.reduceMod, Nat.reduceDiv, Nat.zero_mod, Nat.zero_div, m0, m2, m4, m6, Nat.add_zero, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_ofNat]
  generalize σ ^ k = S
  grind
theorem intK_eq {t : F} {a : List Int} (r : Rp kp3 755 t a) (hm : t.m < 2 ^ 114) (σ : α) :
    let T := (t.c + (L3.H : Nat)).toNat
    315 * evl (mm σ) 0 a = (intK T 0 : α) + σ * (intK T 169 : α) + σ ^ 2 * (intK T 338 : α) + σ ^ 3 * (intK T 507 : α) + σ ^ 4 * (intK T 676 : α) := by
  intro T
  have D : ∀ i, i < 1521 → dgt T i = a.getD i 0 := fun i hi => dgt_ok r hm hi
  have I : ∀ b, b < 1000 → intK T b = 1260 * a.getD b 0 + (420 * (a.getD (b + 2) 0 + a.getD (b + 26) 0) + (252 * (a.getD (b + 4) 0 + a.getD (b + 52) 0) + (180 * (a.getD (b + 6) 0 + a.getD (b + 78) 0) +
      (140 * a.getD (b + 28) 0 + 84 * (a.getD (b + 30) 0 + a.getD (b + 54) 0))))) := fun b hb => by
    rw [← D b (by omega), ← D (b + 2) (by omega), ← D (b + 26) (by omega), ← D (b + 4) (by omega), ← D (b + 52) (by omega), ← D (b + 6) (by omega), ← D (b + 78) (by omega),
      ← D (b + 28) (by omega), ← D (b + 30) (by omega), ← D (b + 54) (by omega)]; rfl
  rw [evl_sR (mm σ) (fun i => a.getD i 0) a 0 755 (fun i => by rw [Nat.zero_add]) r.l, sR_filter (mm σ) _ qk (fun i h => by
      unfold qk at h
      cases k : kp3 i with
      | false => exact .inl (sp_gd a 0 i r.s (by rw [Nat.zero_add]; exact k))
      | true =>
        right; rw [k] at h; unfold mm
        by_cases c : i % 13 % 2 = 0
        · by_cases c2 : i / 13 % 13 % 2 = 0
          · rw [decide_eq_true c, decide_eq_true c2] at h; cases h
          · rw [mom_odd c2]; grind
        · rw [mom_odd c]; grind), J50_eq]
  unfold J50
  rw [sF_app, sF_app, sF_app, sF_app, I 0 (by decide), I 169 (by decide), I 338 (by decide), I 507 (by decide), I 676 (by decide)]
  have b0 := blk (fun i => a.getD i 0) σ 0 0 rfl
  have b1 := blk (fun i => a.getD i 0) σ 1 169 rfl
  have b2 := blk (fun i => a.getD i 0) σ 2 338 rfl
  have b3 := blk (fun i => a.getD i 0) σ 3 507 rfl
  have b4 := blk (fun i => a.getD i 0) σ 4 676 rfl
  have e0 : J10.map (0 + ·) = J10 := by decide
  rw [e0, Semiring.pow_zero] at b0
  rw [show (σ : α) ^ 1 = σ by grind] at b1
  rw [← b2, ← b3, ← b4, ← b1]
  rw [show ∀ x : α, 1 * x = x by intros; grind] at b0
  rw [← b0]; grind
end Cert
