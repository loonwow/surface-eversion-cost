/- Exact integration of the polynomial parts and the enclosure of the integral over one cell. -/
import CT
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {σ : α}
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
omit hJ in
theorem mom_eq (n : Nat) : (mom n : α) * nc (n + 1) = if n % 2 = 0 then 2 else 0 := by
  unfold mom
  have e : ((n + 1 : Nat) : α) = nc (n + 1) := (Ring.intCast_natCast (n + 1)).symm
  rw [e]
  have p : (0:α) < nc (n + 1) := by have := nc_le (α := α) (show 1 ≤ n + 1 by omega); rw [nc_one] at this; have : (0:α) < 1 := OrderedRing.zero_lt_one; grind
  have i : (nc (n + 1) : α) * (nc (n + 1))⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  rw [Field.div_eq_mul_inv]; grind
omit hJ in
theorem cancel0 {a c : α} (h : a * c = 0) (hc : 0 < c) : a = 0 := by
  have i : c * c⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have : a = a * c * c⁻¹ := by grind
  rw [this, h]; grind
/-- one coefficient -/
theorem term_int (c : Int) (p q : Nat) :
    let t : Int := if p % 2 = 0 ∧ q % 2 = 0 then c * 2 ^ 22 / (((p + 1) * (q + 1) : Nat) : Int) else 0
    (t : α) ≤ 2 ^ 20 * ((c : α) * (mom p * mom q)) ∧ 2 ^ 20 * ((c : α) * (mom p * mom q)) ≤ (t : α) + 1 := by
  intro t
  have h1 := mom_eq (α := α) p; have h2 := mom_eq (α := α) q
  have np : (0:α) < nc ((p + 1) * (q + 1)) := by
    have := nc_le (α := α) (show 1 ≤ (p + 1) * (q + 1) from Nat.mul_pos (by omega) (by omega)); rw [nc_one] at this
    have : (0:α) < 1 := OrderedRing.zero_lt_one; grind
  have hN : (nc ((p + 1) * (q + 1)) : α) = nc (p + 1) * nc (q + 1) := nc_mul _ _
  have key : (mom p * mom q : α) * nc ((p + 1) * (q + 1)) = (if p % 2 = 0 then 2 else 0) * (if q % 2 = 0 then 2 else 0) := by
    rw [hN, ← h1, ← h2]; grind
  by_cases c0 : p % 2 = 0 ∧ q % 2 = 0
  · have et : t = c * 2 ^ 22 / (((p + 1) * (q + 1) : Nat) : Int) := by show (if _ then _ else _) = _; rw [ite_eq_left c0]
    rw [c0.1, c0.2] at key; simp only [ite_true] at key
    obtain ⟨f1, f2⟩ := fdiv (α := α) (c * 2 ^ 22) (m := (((p + 1) * (q + 1) : Nat) : Int)) (by have : 0 < (p + 1) * (q + 1) := Nat.mul_pos (by omega) (by omega); omega)
    rw [← et, Ring.intCast_mul, cast_two_pow] at f1 f2
    change (t:α) * nc ((p + 1) * (q + 1)) ≤ _ at f1
    change _ ≤ (t:α) * nc ((p + 1) * (q + 1)) + nc ((p + 1) * (q + 1)) at f2
    constructor
    · apply le_of_mul_le _ np
      rw [show 2 ^ 20 * ((c : α) * (mom p * mom q)) * nc ((p + 1) * (q + 1)) = 2 ^ 20 * ((c : α) * ((mom p * mom q) * nc ((p + 1) * (q + 1)))) by grind, key]; grind
    · apply le_of_mul_le _ np
      rw [show 2 ^ 20 * ((c : α) * (mom p * mom q)) * nc ((p + 1) * (q + 1)) = 2 ^ 20 * ((c : α) * ((mom p * mom q) * nc ((p + 1) * (q + 1)))) by grind, key]; grind
  · have et : t = 0 := by show (if _ then _ else _) = _; rw [ite_eq_right c0]
    have z : (mom p * mom q : α) = 0 := by
      apply cancel0 (c := nc ((p + 1) * (q + 1))) _ np
      rw [key]; by_cases c1 : p % 2 = 0
      · rw [ite_eq_right (c := q % 2 = 0) (fun h => c0 ⟨c1, h⟩)]; grind
      · rw [ite_eq_right (c := p % 2 = 0) c1]; grind
    rw [et, z, Ring.intCast_zero]
    have : (0:α) < 1 := OrderedRing.zero_lt_one
    constructor <;> grind
theorem intG_sound (a : Array Nat) : ∀ n i x, 
    K (fun u v => S n (fun t => cf a (i + t) * mon u v (i + t))) ∧
    ((intG a n i (idx i).1 (idx i).2 x : Int) : α) ≤ (x : α) + 2 ^ 20 * J (fun u v => S n (fun t => cf a (i + t) * mon u v (i + t))) ∧
    (x : α) + 2 ^ 20 * J (fun u v => S n (fun t => cf a (i + t) * mon u v (i + t))) ≤ ((intG a n i (idx i).1 (idx i).2 x : Int) : α) + nc n := by
  intro n; induction n with
  | zero =>
    intro i x
    have := J_zero hJ
    refine ⟨this.1, ?_, ?_⟩ <;> (show _ ≤ _; unfold intG; first | rw [show J (fun u v => S 0 (fun t => cf a (i + t) * mon u v (i + t))) = 0 from this.2] | skip) 
    · grind
    · rw [nc_zero]; grind
  | succ n ih =>
    intro i x
    have T := term_int hJ (z (dec a[i]!)) ((idx i).1 - (idx i).2) (idx i).2
    dsimp only at T
    -- the updated accumulator
    obtain ⟨x', hx', hI⟩ : ∃ x' : Int, x' = x + (if ((idx i).1 - (idx i).2) % 2 = 0 ∧ (idx i).2 % 2 = 0 then z (dec a[i]!) * 2 ^ 22 / ((((idx i).1 - (idx i).2 + 1) * ((idx i).2 + 1) : Nat) : Int) else 0) ∧
        intG a (n + 1) i (idx i).1 (idx i).2 x = intG a n (i + 1) (idx (i + 1)).1 (idx (i + 1)).2 x' := by
      refine ⟨_, rfl, ?_⟩
      have hle := idx_le i
      have hpar : (((idx i).1 - (idx i).2) % 2 = 0 ∧ (idx i).2 % 2 = 0) ↔ ((idx i).1 % 2 = 0 ∧ (idx i).2 % 2 = 0) := by omega
      have hx : (if (idx i).1 % 2 = 0 ∧ (idx i).2 % 2 = 0 then x + z (dec a[i]!) * 2 ^ 22 / ((((idx i).1 - (idx i).2 + 1) * ((idx i).2 + 1) : Nat) : Int) else x) =
          x + (if ((idx i).1 - (idx i).2) % 2 = 0 ∧ (idx i).2 % 2 = 0 then z (dec a[i]!) * 2 ^ 22 / ((((idx i).1 - (idx i).2 + 1) * ((idx i).2 + 1) : Nat) : Int) else 0) := by
        by_cases c : (idx i).1 % 2 = 0 ∧ (idx i).2 % 2 = 0
        · rw [ite_eq_left c, ite_eq_left (hpar.mpr c)]
        · rw [ite_eq_right c, ite_eq_right (fun h => c (hpar.mp h))]; omega
      rw [← hx]
      by_cases c : (idx i).2 < (idx i).1
      · have e : idx (i + 1) = ((idx i).1, (idx i).2 + 1) := by simp only [idx]; rw [ite_eq_left c]
        rw [e]; show intG a (n + 1) i _ _ x = _
        rw [intG]; simp only; rw [ite_eq_left c]
      · have e : idx (i + 1) = ((idx i).1 + 1, 0) := by simp only [idx]; rw [ite_eq_right c]
        rw [e]; show intG a (n + 1) i _ _ x = _
        rw [intG]; simp only; rw [ite_eq_right c]
    obtain ⟨k1, l1, l2⟩ := ih (i + 1) x'
    have M := hJ.mon ((idx i).1 - (idx i).2) (idx i).2
    have M2 := hJ.smul (cf a i) _ M.1
    have A := hJ.add _ _ M2.1 k1
    have e : (fun u v : α => S (n + 1) (fun t => cf a (i + t) * mon u v (i + t))) =
        fun u v => cf a i * (u ^ ((idx i).1 - (idx i).2) * v ^ (idx i).2) + S n (fun t => cf a (i + 1 + t) * mon u v (i + 1 + t)) := by
      funext u v; rw [S_head]
      rw [S_congr (g := fun t => cf a (i + 1 + t) * mon u v (i + 1 + t)) (fun t _ => by rw [show i + 1 + t = i + (t + 1) by omega])]; rfl
    rw [e, hI, A.2, M2.2, M.2, nc_add, nc_one]
    refine ⟨A.1, ?_⟩
    have ex : (x' : α) = (x : α) + ((if ((idx i).1 - (idx i).2) % 2 = 0 ∧ (idx i).2 % 2 = 0 then z (dec a[i]!) * 2 ^ 22 / ((((idx i).1 - (idx i).2 + 1) * ((idx i).2 + 1) : Nat) : Int) else 0 : Int) : α) := by
      rw [hx', Ring.intCast_add]
    rw [ex] at l1 l2
    unfold cf at l1 l2 ⊢
    generalize J (fun u v => S n (fun t => ((z (dec a[i + 1 + t]!) : Int) : α) * mon u v (i + 1 + t))) = J1 at *
    generalize (if ((idx i).1 - (idx i).2) % 2 = 0 ∧ (idx i).2 % 2 = 0 then z (dec a[i]!) * 2 ^ 22 / ((((idx i).1 - (idx i).2 + 1) * ((idx i).2 + 1) : Nat) : Int) else 0) = t at *
    obtain ⟨T1, T2⟩ := T
    generalize (mom ((idx i).1 - (idx i).2) * mom (idx i).2 : α) = mm at *
    generalize ((z (dec a[i]!) : Int) : α) = cc at *
    constructor <;> grind
theorem evA_int (a : Array Nat) : K (fun u v => evA u v a) ∧ ((intG a a.size 0 0 0 0 : Int) : α) ≤ 2 ^ 20 * J (fun u v => evA u v a) ∧
    2 ^ 20 * J (fun u v => evA u v a) ≤ ((intG a a.size 0 0 0 0 + a.size : Int) : α) := by
  have h := intG_sound hJ a a.size 0 0
  simp only [Nat.zero_add, Ring.intCast_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · have : (0:α) + 2 ^ 20 * J (fun u v => evA u v a) = 2 ^ 20 * J (fun u v => evA u v a) := by grind
    rw [← this]; exact h2
  · rw [Ring.intCast_add]
    have : (0:α) + 2 ^ 20 * J (fun u v => evA u v a) = 2 ^ 20 * J (fun u v => evA u v a) := by grind
    rw [← this]; exact h3
/-- the integrals of the polynomial parts, times the scale q -/
def jL (J : (α → α → α) → α) (q : α) (l : List F) : List α := l.map fun f => q * (P f.s * J (fun u v => evA u v f.c))
theorem selfL_int (q : α) : ∀ l : List F, K (fun u v => evL σ (selfL u v l)) ∧ q * J (fun u v => evL σ (selfL u v l)) = evL σ (jL J q l)
  | [] => ⟨(J_zero hJ).1, by show q * J (fun _ _ => 0) = 0; rw [(J_zero hJ).2]; grind⟩
  | f :: fs => by
    obtain ⟨h1, h2⟩ := selfL_int q fs
    have a := hJ.smul (P f.s) _ (evA_int hJ f.c).1
    have b := hJ.smul σ _ h1
    have c := hJ.add _ _ a.1 b.1
    refine ⟨c.1, ?_⟩
    show q * J (fun u v => P f.s * evA u v f.c + σ * evL σ (selfL u v fs)) = q * (P f.s * J (fun u v => evA u v f.c)) + σ * evL σ (jL J q fs)
    rw [c.2, a.2, b.2, ← h2]; grind
/-- p_k lies between lo_k 2^-50 and hi_k 2^-50 -/
inductive Wn : List Int → List Int → List α → Prop
  | nil : Wn [] [] []
  | cons {l h p ls hs ps} : P 50 * ((l : Int) : α) ≤ p → p ≤ P 50 * ((h : Int) : α) → Wn ls hs ps → Wn (l :: ls) (h :: hs) (p :: ps)
/-- what an `Out` says about a quantity X -/
def OutOK (σ : α) (o : Out) (X : α) : Prop := ∃ ps, Wn o.lo o.hi ps ∧ Bd (X - evL σ ps) (P 50 * (o.er : α))
theorem jL_wn (sh : Int) : ∀ l : List F, Wn (l.map (·.ilo sh)) (l.map (·.ihi sh)) (jL J (P sh) l)
  | [] => .nil
  | f :: fs => by
    obtain ⟨_, h1, h2⟩ := evA_int hJ f.c
    have pp : (P (f.s + sh + 20) : α) = P sh * P f.s * P 20 := by rw [P_add, P_add]; grind
    have p20 := P_mul_pow (α := α) 20
    rw [show ((20:Nat):Int) = 20 from rfl] at p20
    have q0 := Pn (α := α) (f.s + sh + 20)
    refine .cons ?_ ?_ (jL_wn sh fs)
    · have a := dnT_P (α := α) (intG f.c f.c.size 0 0 0 0) (f.s + sh + 20) 50
      have b := OrderedRing.mul_le_mul_of_nonneg_left h1 q0
      rw [show 50 - (f.s + sh + 20) = 30 - f.s - sh by omega] at a
      refine Std.le_trans a (Std.le_trans b ?_)
      rw [pp, show ∀ a b c d e : α, a * b * c * (d * e) = a * b * (c * d) * e by intros; grind, p20]; grind
    · have a := upT_P (α := α) (intG f.c f.c.size 0 0 0 0 + f.c.size) (f.s + sh + 20) 50
      have b := OrderedRing.mul_le_mul_of_nonneg_left h2 q0
      rw [show 50 - (f.s + sh + 20) = 30 - f.s - sh by omega] at a
      refine Std.le_trans ?_ (Std.le_trans b a)
      rw [pp, show ∀ a b c d e : α, a * b * c * (d * e) = a * b * (c * d) * e by intros; grind, p20]; grind
omit hJ in
/-- total error of a list of models -/
def errE : List F → α
  | [] => 0
  | f :: fs => P f.s * nc f.e + errE fs
omit hJ in
theorem errE_nn : ∀ l : List F, (0:α) ≤ errE l
  | [] => by unfold errE; grind
  | f :: fs => by unfold errE; have := errE_nn fs; have := mul_nn (Pn (α := α) f.s) (nc_nn f.e); grind
omit hJ in
theorem LR_err {u v : α} (hs : Bd σ 1) : ∀ {fs : List F} {xs : List α}, LR u v fs xs → Bd (evL σ xs - evL σ (selfL u v fs)) (errE fs)
  | _, _, .nil => by show Bd ((0:α) - 0) 0; constructor <;> grind
  | _, _, .cons (a := f) (b := x) (as := fs) (bs := xs) h hl => by
    have h1 : Bd (x - P f.s * evA u v f.c) (P f.s * nc f.e) := h
    have h2 := h1.add (hs.mul (LR_err hs hl))
    show Bd ((x + σ * evL σ xs) - (P f.s * evA u v f.c + σ * evL σ (selfL u v fs))) (P f.s * nc f.e + errE fs)
    rw [show x - P f.s * evA u v f.c + σ * (evL σ xs - evL σ (selfL u v fs)) = (x + σ * evL σ xs) - (P f.s * evA u v f.c + σ * evL σ (selfL u v fs)) by grind] at h2
    exact h2.mono (by grind)
omit hJ in
theorem ier_sound (sh : Int) : ∀ l : List F, P sh * (4 * errE l) ≤ P 50 * ((ierL sh l : Int) : α)
  | [] => by unfold ierL errE; rw [Ring.intCast_zero]; grind
  | f :: fs => by
    have ih := ier_sound sh fs
    unfold ierL errE; rw [Ring.intCast_add]
    have a := upT_P (α := α) ((f.e : Int) * 2 ^ 22) (f.s + sh + 20) 50
    rw [show 50 - (f.s + sh + 20) = 30 - f.s - sh by omega, Ring.intCast_mul, cast_two_pow] at a
    have pp : (P (f.s + sh + 20) : α) = P sh * P f.s * P 20 := by rw [P_add, P_add]; grind
    have p20 := P_mul_pow (α := α) 20
    rw [show ((20:Nat):Int) = 20 from rfl] at p20
    rw [pp, show ∀ a b c d : α, a * b * c * (d * 2 ^ 22) = 4 * (a * b * d * (c * 2 ^ 20)) by intros; grind, p20] at a
    unfold F.ier nc; grind
/-- integral over one accepted cell; X = 4 · area factor · ∫ -/
theorem cell_int (hs : Bd σ 1) {f : α → α → α} (hf : K f) {tot : List F} {ks sh : Int}
    (h : ∀ u v, Bd u 1 → Bd v 1 → ∃ xs, LR u v tot xs ∧ Bd (f u v - evL σ xs) (P 40 * (ks : α))) (n : Nat) :
    OutOK σ ⟨tot.map (·.ilo sh), tot.map (·.ihi sh), ierL sh tot + upT (ks * 4) (10 - sh), n⟩ (P sh * J f) := by
  refine ⟨_, jL_wn hJ sh tot, ?_⟩
  obtain ⟨k1, k2⟩ := selfL_int hJ (σ := σ) (P sh) tot
  have e : ∀ u v, Bd u 1 → Bd v 1 → Bd (f u v - evL σ (selfL u v tot)) (P 40 * (ks : α) + errE tot) := by
    intro u v hu hv
    obtain ⟨xs, a, b⟩ := h u v hu hv
    have := b.add (LR_err hs a)
    rw [show f u v - evL σ xs + (evL σ xs - evL σ (selfL u v tot)) = f u v - evL σ (selfL u v tot) by grind] at this; exact this
  generalize hE : P 40 * (ks : α) + errE tot = E at *
  have c1 := J_cst hJ E; have c2 := J_cst hJ (-E)
  have a1 := hJ.add _ _ k1 c1.1; have a2 := hJ.add _ _ k1 c2.1
  have m1 := hJ.mono _ _ hf a1.1 (fun u v h1 h2 h3 h4 => by have := (e u v ⟨h1, h2⟩ ⟨h3, h4⟩).2; grind)
  have m2 := hJ.mono _ _ a2.1 hf (fun u v h1 h2 h3 h4 => by have := (e u v ⟨h1, h2⟩ ⟨h3, h4⟩).1; grind)
  rw [a1.2, c1.2] at m1; rw [a2.2, c2.2] at m2
  have B : Bd (J f - J (fun u v => evL σ (selfL u v tot))) (4 * E) := ⟨by grind, by grind⟩
  have B2 := B.scale (Pn (α := α) sh)
  rw [show P sh * (J f - J (fun u v => evL σ (selfL u v tot))) = P sh * J f - P sh * J (fun u v => evL σ (selfL u v tot)) by grind, k2] at B2
  refine B2.mono ?_
  simp only; rw [Ring.intCast_add]
  have i1 := ier_sound (α := α) sh tot
  have i2 := upT_P (α := α) (ks * 4) (40 + sh) 50
  rw [show 50 - (40 + sh) = 10 - sh by omega, P_add, Ring.intCast_mul, show ((4:Int):α) = 4 from Ring.intCast_ofNat 4] at i2
  rw [← hE]; grind
end Cert
