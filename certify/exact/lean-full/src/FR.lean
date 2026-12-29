/- Scales, verified inverse, and the relation "model encloses value" for all generic operations. -/
import FN
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v : α}

theorem upT_sound (x k : Int) : (x : α) * P (-k) ≤ (upT x k : α) := by
  unfold upT; split
  · have : (-k) = -((k.toNat : Nat) : Int) := by omega
    rw [this, P_neg_nat, Ring.intCast_mul, cast_two_pow]; grind
  · obtain ⟨_, f2⟩ := fdiv (α := α) x (m := 2 ^ (-k).toNat) (Int.pow_pos (by omega))
    have h0 := P_nat_pos (α := α) (-k).toNat
    have h1 := P_mul_pow (α := α) (-k).toNat
    have : ((-k).toNat : Int) = -k := by omega
    rw [this] at h0 h1; rw [cast_two_pow] at f2
    have h3 := OrderedRing.mul_le_mul_of_nonneg_right f2 (lle h0)
    rw [Ring.intCast_add, Ring.intCast_one]
    rw [show ∀ y N p : α, (y * N + N) * p = (y + 1) * (p * N) by intros; grind, h1] at h3; grind
theorem upT_nn {x : Int} (h : 0 ≤ x) (k : Int) : 0 ≤ upT x k := by
  unfold upT; split
  · exact Int.mul_nonneg h (Int.le_of_lt (Int.pow_pos (by omega)))
  · have := Int.ediv_nonneg h (Int.le_of_lt (Int.pow_pos (n := 2) (m := (-k).toNat) (by omega))); omega
theorem dnT_sound (x k : Int) : (dnT x k : α) ≤ (x : α) * P (-k) := by
  unfold dnT; split
  · have : (-k) = -((k.toNat : Nat) : Int) := by omega
    rw [this, P_neg_nat, Ring.intCast_mul, cast_two_pow]; grind
  · obtain ⟨f2, _⟩ := fdiv (α := α) x (m := 2 ^ (-k).toNat) (Int.pow_pos (by omega))
    have h0 := P_nat_pos (α := α) (-k).toNat
    have h1 := P_mul_pow (α := α) (-k).toNat
    have : ((-k).toNat : Int) = -k := by omega
    rw [this] at h0 h1; rw [cast_two_pow] at f2
    have h3 := OrderedRing.mul_le_mul_of_nonneg_right f2 (lle h0)
    rw [show ∀ y N p : α, (y * N) * p = y * (p * N) by intros; grind, h1] at h3; grind
/-- change of scale -/
theorem upT_P (x s q : Int) : P s * (x : α) ≤ P q * (upT x (q - s) : α) := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left (upT_sound (α := α) x (q - s)) (Pn q)
  have : (P q : α) * P (-(q - s)) = P s := by rw [← P_add]; congr 1; omega
  rw [show ∀ a b c : α, a * (b * c) = a * c * b by intros; grind, this] at h; exact h
theorem dnT_P (x s q : Int) : P q * (dnT x (q - s) : α) ≤ P s * (x : α) := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left (dnT_sound (α := α) x (q - s)) (Pn q)
  have : (P q : α) * P (-(q - s)) = P s := by rw [← P_add]; congr 1; omega
  rw [show ∀ a b c : α, a * (b * c) = a * c * b by intros; grind, this] at h; exact h
theorem supQ_sound' (hu : Bd u 1) (hv : Bd v 1) {t : F} {f : α} (h : En u v t f) (q : Int) : Bd f (P q * (t.supQ q : α)) :=
  (sup_sound' hu hv h).mono (upT_P _ _ _)
theorem supQ_nn (t : F) (q : Int) : 0 ≤ t.supQ q := upT_nn (by omega) _
/-- the polynomial of a model is itself enclosed -/
theorem self_sound (t : F) : En u v t (P t.s * (evA u v t.c : α)) := by
  unfold En; rw [show ∀ x : α, x - x = 0 by intros; grind]
  exact Bd.zero.mono (mul_nn (Pn _) (nc_nn _))
theorem inverse_sound (hu : Bd u 1) (hv : Bd v 1) {f r : F} {x : α} (h : En u v f x) (hr : inverse f = some r) : x ≠ 0 ∧ En u v r x⁻¹ := by
  unfold inverse at hr
  generalize guessInv f = q at *
  simp only at hr; split at hr
  · cases hr
  rename_i hd; cases hr
  have hq := self_sound (α := α) (u := u) (v := v) q
  have c1 : En u v (F.cst 1 0) (1:α) := by
    have := cst_sound' (α := α) (u := u) (v := v) 1 0
    rwa [P_zero, Ring.intCast_one, show (1:α) * 1 = 1 by grind] at this
  have E := supQ_sound' hu hv (sub_sound' hu hv c1 (mul_sound' hu hv h hq)) 40
  have dnn : 0 ≤ ((F.cst 1 0).sub (f.mul q)).supQ 40 := supQ_nn _ 40
  have hd' : ¬ ((F.cst 1 0).sub (f.mul q)).supQ 40 ≥ 2 ^ 38 := hd
  show _ ∧ En u v (q.add (F.err (q.supI * ((((F.cst 1 0).sub (f.mul q)).supQ 40).toNat * 2 ^ 40 / (2 ^ 40 - (((F.cst 1 0).sub (f.mul q)).supQ 40).toNat) + 1)) (q.s + 40))) x⁻¹
  generalize ((F.cst 1 0).sub (f.mul q)).supQ 40 = d at *
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le dnn
  have hn : n < 2 ^ 38 := by omega
  rw [Int.toNat_natCast]
  have hsq := sup_sound' hu hv hq
  have p40' := p40 (α := α)
  have hP := P_pos (α := α) 40
  have hlt : P 40 * (((n:Nat):Int):α) < 1 := by
    have := cast_lt (α := α) (show ((n:Nat):Int) < 2 ^ 40 by omega)
    have := OrderedRing.mul_lt_mul_of_pos_left this hP; rwa [p40'] at this
  obtain ⟨h0, B⟩ := inverse_bound E hlt hsq
  refine ⟨h0, ?_⟩
  have B2 : Bd (x⁻¹ - P q.s * evA u v q.c) (P (q.s + 40) * nc (q.supI * (n * 2 ^ 40 / (2 ^ 40 - n) + 1))) := by
    refine B.mono ?_
    rw [nc_mul, P_add]
    have key : P 40 * (((n:Nat):Int):α) / (1 - P 40 * (((n:Nat):Int):α)) ≤ P 40 * nc (n * 2 ^ 40 / (2 ^ 40 - n) + 1) := by
      have hpos : 0 < 1 - P 40 * (((n:Nat):Int):α) := by grind
      have hi : (1 - P 40 * (((n:Nat):Int):α)) * (1 - P 40 * (((n:Nat):Int):α))⁻¹ = 1 := Field.mul_inv_cancel (by grind)
      rw [Field.div_eq_mul_inv]
      apply le_of_mul_le _ hpos
      rw [show ∀ a b c : α, a * b * c = a * (c * b) by intros; grind, hi]
      have m : n * 2 ^ 40 ≤ (n * 2 ^ 40 / (2 ^ 40 - n) + 1) * (2 ^ 40 - n) := by
        have h1 := Nat.div_add_mod (n * 2 ^ 40) (2 ^ 40 - n); have h2 := Nat.mod_lt (n * 2 ^ 40) (show 0 < 2 ^ 40 - n by omega)
        rw [Nat.add_mul, Nat.mul_comm (_ / _) _]; omega
      have m2 := nc_le (α := α) m
      rw [nc_mul, nc_mul _ (2 ^ 40 - n)] at m2
      generalize n * 2 ^ 40 / (2 ^ 40 - n) + 1 = K at *
      have e1 : (nc (2 ^ 40 - n) : α) = nc (2 ^ 40) - nc n := by
        have := nc_add (α := α) (2 ^ 40 - n) n; rw [show 2 ^ 40 - n + n = 2 ^ 40 by omega] at this; grind
      rw [e1] at m2
      have e2 : (P 40 : α) * nc (2 ^ 40) = 1 := by rw [nc_pow]; exact P_mul_pow 40
      have m3 := OrderedRing.mul_le_mul_of_nonneg_left m2 (mul_nn (lle hP) (lle hP))
      show P 40 * nc n * 1 ≤ P 40 * nc K * (1 - P 40 * nc n)
      generalize (nc (2 ^ 40) : α) = N at *
      grind
    have := OrderedRing.mul_le_mul_of_nonneg_left key (mul_nn (Pn (α := α) q.s) (nc_nn q.supI))
    grind
  have := add_sound' hu hv hq (err_sound B2)
  rw [show ∀ a b : α, a + (b - a) = b by intros; grind] at this; exact this
theorem r3_sound {r : α} (h0 : 0 ≤ r) (h : r ^ 2 = 3) : En u v r3F r := by
  have hh : r * r = 3 := by grind
  have p := P_mul_pow (α := α) 35
  have hp := Pn (α := α) 35
  rw [show ((35:Nat):Int) = 35 from rfl] at p
  have q : P 35 * P 35 * (1180591620717411303424 : α) = 1 := by
    have : P 35 * P 35 * (1180591620717411303424 : α) = (P 35 * 2 ^ 35) * (P 35 * 2 ^ 35) := by grind
    rw [this, p]; grind
  have qp := mul_nn hp hp
  have k1 : (59512812588 : α) * P 35 ≤ r := by
    apply sq_le _ h0; rw [hh]
    rw [show (59512812588 : α) * P 35 * (59512812588 * P 35) = (P 35 * P 35) * 3541774862134411257744 by grind]
    generalize (P 35 * P 35 : α) = Q at *; grind
  have k2 : r ≤ (59512812589 : α) * P 35 := by
    apply sq_le _ (by grind); rw [hh]
    rw [show (59512812589 : α) * P 35 * (59512812589 * P 35) = (P 35 * P 35) * 3541774862253436882921 by grind]
    generalize (P 35 * P 35 : α) = Q at *; grind
  unfold En evA r3F; simp only
  show Bd (_ - _ * S 1 _) _
  simp only [S]; unfold cf
  rw [g1, dec_enc, mon_0, show z 59512812588 = 59512812588 from by decide]
  rw [show ((59512812588 : Int) : α) = 59512812588 from Ring.intCast_ofNat _, show (((1:Nat):Int) : α) = 1 from Ring.intCast_one]
  constructor <;> grind

/-! ## The generic operations over α and the relation between models and values -/
/-- exact arithmetic -/
@[reducible] def arA : Ar α where
  add := fun a b => a + b
  sub := fun a b => a - b
  mul := fun a b => a * b
  neg := fun a => -a
  sc := fun x k j => x * (k : α) * P j
  cst := fun n j => (n : α) * P j
  mulB := fun a b => a * b
  crush := fun a => a
  isZ := fun _ => false
section
attribute [local instance] arA
variable (hu : Bd u 1) (hv : Bd v 1)
include hu hv
theorem Eadd {a b : F} {x y : α} (h : En u v a x) (k : En u v b y) : En u v (a + b) (Ar.toAdd.add x y) := add_sound' hu hv h k
theorem Esub {a b : F} {x y : α} (h : En u v a x) (k : En u v b y) : En u v (a - b) (Ar.toSub.sub x y) := sub_sound' hu hv h k
theorem Emul {a b : F} {x y : α} (h : En u v a x) (k : En u v b y) : En u v (a * b) (Ar.toMul.mul x y) := mul_sound' hu hv h k
theorem EmulB {a b : F} {x y : α} (h : En u v a x) (k : En u v b y) : En u v (Ar.mulB a b) (Ar.mulB x y) := mulB_sound hu hv h k
theorem Eneg {a : F} {x : α} (h : En u v a x) : En u v (-a) (Ar.toNeg.neg x) := neg_sound' hu hv h
theorem Ecr {a : F} {x : α} (h : En u v a x) : En u v (Ar.crush a) (Ar.crush x) := crush_sound hu hv h
theorem Esc {a : F} {x : α} (h : En u v a x) (k j : Int) : En u v (Ar.sc a k j) (Ar.sc x k j) := sc_sound hu hv h k j
end
end Cert
