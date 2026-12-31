/- Soundness of the arithmetic of Mdl.lean. -/
import Pk
import Mdl
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
local notation "𝔹" => 340282366920938463463374607431768211456
local notation "ℍ" => 20769187434139310514121985316880384

/-! ## the slots -/
def kl (kp : Nat → Bool) : Nat → Nat → List Nat
  | _, 0 => []
  | i, n + 1 => (if kp i then 1 else 0) :: kl kp (i + 1) n
/-- number of kept slots -/
def kc (kp : Nat → Bool) : Nat → Nat → Nat
  | _, 0 => 0
  | i, n + 1 => (if kp i then 1 else 0) + kc kp (i + 1) n
/-- the constants of l are right for the predicate kp; kept slots are below h, products of kept slots below n -/
structure LvOK (l : Lv) (kp : Nat → Bool) (h : Nat) : Prop where
  o1 : l.ones = pn (kl (fun _ => true) 0 l.n)
  o2 : l.ko = pn (kl kp 0 l.n)
  o3 : l.nk = kc kp 0 l.n
  o4 : ∀ i, kp i = true → i < h
  o5 : 2 * h ≤ l.n
def kp2 (i : Nat) : Bool := decide (i % 13 + i / 13 ≤ 6)
def kp3 (i : Nat) : Bool := decide (i % 13 + i / 13 % 13 ≤ 6 ∧ i / 169 ≤ 4)
theorem ok2 : LvOK L2 kp2 79 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun i h => by unfold kp2 at h; have := _root_.of_decide_eq_true h; omega, by decide⟩
set_option maxRecDepth 20000 in
theorem ok3 : LvOK L3 kp3 755 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun i h => by unfold kp3 at h; have := _root_.of_decide_eq_true h; omega, by decide⟩
/-- the coefficients with their positions -/
def ixl : Nat → List Int → List (Nat × Int)
  | _, [] => []
  | n, a :: l => (n, a) :: ixl (n + 1) l
theorem ixl_snd : ∀ n l, (ixl n l).map (fun x => x.2) = l
  | _, [] => rfl
  | n, a :: l => by show a :: _ = _; rw [ixl_snd (n + 1) l]
theorem ixl_kl (kp : Nat → Bool) : ∀ n l, (ixl n l).map (fun x => if kp x.1 then 1 else 0) = kl kp n l.length
  | _, [] => rfl
  | n, a :: l => by show _ :: _ = _; rw [ixl_kl kp (n + 1) l]; rfl
theorem ixl_ab : ∀ n l, ∀ x ∈ ixl n l, x.2.natAbs ≤ abL l
  | _, [], x, h => by cases h
  | n, a :: l, x, h => by
    show _ ≤ a.natAbs + abL l
    rcases List.mem_cons.mp h with rfl | h
    · show a.natAbs ≤ _; omega
    · have := ixl_ab (n + 1) l x h; omega
theorem abL_map {l : List (Nat × Int)} : sN (l.map fun x => x.2.natAbs) = abL (l.map fun x => x.2) := by
  induction l with
  | nil => rfl
  | cons a l ih => show _ + _ = _ + _; rw [ih]
/-! ## bits -/
theorem land_split {k x m y t : Nat} (hx : x < 2 ^ k) (hm : m < 2 ^ k) : (x + 2 ^ k * y) &&& (m + 2 ^ k * t) = (x &&& m) + 2 ^ k * (y &&& t) := by
  have h1 := Nat.and_mod_two_pow (a := x + 2 ^ k * y) (b := m + 2 ^ k * t) (n := k)
  have h2 := Nat.and_div_two_pow (a := x + 2 ^ k * y) (b := m + 2 ^ k * t) (n := k)
  have p := Nat.two_pow_pos k
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hm] at h1
  rw [Nat.add_mul_div_left _ _ p, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hm, Nat.zero_add, Nat.zero_add] at h2
  rw [← Nat.mod_add_div (_ &&& _) (2 ^ k), h1, h2]
theorem land_top {d : Nat} (h : d < 2 * ℍ) : d &&& ℍ = if ℍ ≤ d then ℍ else 0 := by
  have e : ℍ = 0 + 2 ^ 114 * 1 := by decide
  have := land_split (k := 114) (x := d % ℍ) (m := 0) (y := d / ℍ) (t := 1) (by have := Nat.mod_lt d (show ℍ > 0 by decide); omega) (by decide)
  rw [show d % ℍ + 2 ^ 114 * (d / ℍ) = d by omega, ← e, Nat.and_zero] at this
  rw [this]
  split
  · rw [show d / ℍ = 1 by omega]; decide
  · rw [show d / ℍ = 0 by omega]; decide
theorem land_low (d : Nat) : d &&& (ℍ - 1) = d % ℍ := by
  have := Nat.and_two_pow_sub_one_eq_mod d 114; rwa [show (2:Nat) ^ 114 = ℍ by decide] at this
theorem land_full {d : Nat} (h : d < 𝔹) : d &&& (𝔹 - 1) = d := by
  have := Nat.and_two_pow_sub_one_eq_mod d 128; rw [show (2:Nat) ^ 128 = 𝔹 by decide, Nat.mod_eq_of_lt h] at this; exact this
theorem land_high {d : Nat} (h : d < 𝔹) : d &&& (𝔹 - 2 ^ 40) = 2 ^ 40 * (d / 2 ^ 40) := by
  have := land_split (k := 40) (x := d % 2 ^ 40) (m := 0) (y := d / 2 ^ 40) (t := 2 ^ 88 - 1) (by omega) (by decide)
  rw [show d % 2 ^ 40 + 2 ^ 40 * (d / 2 ^ 40) = d by omega, show 0 + 2 ^ 40 * (2 ^ 88 - 1) = 𝔹 - 2 ^ 40 by decide, Nat.and_zero, Nat.zero_add,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)] at this
  exact this
/-! ## the normalisation -/
section
variable {l : Lv} {kp : Nat → Bool} {h : Nat} (ok : LvOK l kp h) {t : List Int} (hl : t.length = l.n)
include ok hl
theorem ones_eq : l.ones = pn ((ixl 0 t).map fun _ => 1) := by
  rw [ok.o1, ← hl, ← ixl_kl]; rfl
theorem ko_eq : l.ko = pn ((ixl 0 t).map fun x => if kp x.1 then 1 else 0) := by rw [ok.o2, ← hl, ← ixl_kl]
variable (hs : abL t < ℍ)
include hs
/-- the slot a + 2^114 -/
def dg (x : Nat × Int) : Nat := (x.2 + ℍ).toNat
omit ok hl in
theorem dg_lt : ∀ x ∈ ixl 0 t, dg x < 2 * ℍ ∧ (dg x : Int) = x.2 + ℍ := fun x hx => by
  have := ixl_ab 0 t x hx; unfold dg; omega
theorem T_eq : (pk t + (l.H : Nat)).toNat = pn ((ixl 0 t).map dg) := by
  have := pn_pk dg (fun x => x.2) 0 (fun _ => ℍ) (L := ixl 0 t) (fun x hx => (dg_lt hs x hx).2)
  rw [ixl_snd] at this
  have e : l.H = pn ((ixl 0 t).map fun _ => ℍ) := by
    unfold Lv.H; rw [ones_eq ok hl, Nat.shiftLeft_eq, Nat.mul_comm, pn_mul]
  rw [e]; omega
theorem abs_eq : absP l (pn ((ixl 0 t).map dg)) = pn ((ixl 0 t).map fun x => x.2.natAbs) := by
  have D := fun x hx => dg_lt hs x hx
  have eH : l.H = pn ((ixl 0 t).map fun _ => ℍ) := by
    unfold Lv.H; rw [ones_eq ok hl, Nat.shiftLeft_eq, Nat.mul_comm, pn_mul]
  have eL : l.LM = pn ((ixl 0 t).map fun _ => ℍ - 1) := by
    unfold Lv.LM; rw [ones_eq ok hl, Nat.mul_comm, pn_mul]
  have e1 : pn ((ixl 0 t).map dg) &&& l.H = pn ((ixl 0 t).map fun x => if x.2 < 0 then 0 else ℍ) := by
    rw [eH, pn_land (fun x hx => by have := (D x hx).1; omega) (fun _ _ => by decide)]
    refine pn_congr fun x hx => ?_
    obtain ⟨a, b⟩ := D x hx
    rw [land_top a]; by_cases c : x.2 < 0
    · rw [ite_eq_left c, ite_eq_right (by omega)]
    · rw [ite_eq_right c, ite_eq_left (by omega)]
  have e2 : l.H - (pn ((ixl 0 t).map dg) &&& l.H) = ℍ * pn ((ixl 0 t).map fun x => if x.2 < 0 then 1 else 0) := by
    rw [e1]
    have := pn_add (fun x : Nat × Int => if x.2 < 0 then 0 else ℍ) (fun x => ℍ * if x.2 < 0 then 1 else 0) (ixl 0 t)
    have c1 : pn ((ixl 0 t).map fun x => (if x.2 < 0 then 0 else ℍ) + ℍ * if x.2 < 0 then 1 else 0) = pn ((ixl 0 t).map fun _ => ℍ) :=
      pn_congr fun x _ => by split <;> rfl
    rw [c1, ← eH, ← pn_mul] at this; omega
  have e3 : (l.H - (pn ((ixl 0 t).map dg) &&& l.H)) - (l.H - (pn ((ixl 0 t).map dg) &&& l.H)) >>> 114 = pn ((ixl 0 t).map fun x => if x.2 < 0 then ℍ - 1 else 0) := by
    rw [e2, Nat.shiftRight_eq_div_pow, show (2:Nat) ^ 114 = ℍ by decide, Nat.mul_div_cancel_left _ (by decide)]
    have := pn_mul (ℍ - 1) (fun x : Nat × Int => if x.2 < 0 then 1 else 0) (ixl 0 t)
    have c1 : pn ((ixl 0 t).map fun x => (ℍ - 1) * if x.2 < 0 then 1 else 0) = pn ((ixl 0 t).map fun x => if x.2 < 0 then ℍ - 1 else 0) :=
      pn_congr fun x _ => by split <;> rfl
    rw [c1] at this; omega
  have e4 : pn ((ixl 0 t).map dg) &&& pn ((ixl 0 t).map fun x => if x.2 < 0 then ℍ - 1 else 0) = pn ((ixl 0 t).map fun x => if x.2 < 0 then dg x else 0) := by
    rw [pn_land (fun x hx => by have := (D x hx).1; omega) (fun x _ => by split <;> decide)]
    refine pn_congr fun x hx => ?_
    obtain ⟨a, b⟩ := D x hx
    by_cases c : x.2 < 0
    · rw [ite_eq_left c, ite_eq_left c, land_low, Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right c, ite_eq_right c, Nat.and_zero]
  have e5 : pn ((ixl 0 t).map dg) &&& l.LM = pn ((ixl 0 t).map fun x => dg x % ℍ) := by
    rw [eL, pn_land (fun x hx => by have := (D x hx).1; omega) (fun _ _ => by decide)]
    exact pn_congr fun x hx => land_low _
  unfold absP; simp only
  rw [e3, e4, e5, e2, pn_mul, pn_mul, pn_add]
  have := pn_add (fun x : Nat × Int => x.2.natAbs) (fun x => 2 * if x.2 < 0 then dg x else 0) (ixl 0 t)
  have c1 : pn ((ixl 0 t).map fun x => x.2.natAbs + 2 * if x.2 < 0 then dg x else 0) = pn ((ixl 0 t).map fun x => dg x % ℍ + ℍ * if x.2 < 0 then 1 else 0) :=
    pn_congr fun x hx => by obtain ⟨a, b⟩ := D x hx; have := ixl_ab 0 t x hx; split <;> omega
  rw [c1] at this; omega
end
/-- the new coefficient of a slot -/
def nw (kp : Nat → Bool) (x : Nat × Int) : Int := if kp x.1 then x.2 / 2 ^ 40 else 0
theorem sN_split (kp : Nat → Bool) : ∀ L : List (Nat × Int), sN (L.map fun x => if kp x.1 then x.2.natAbs else 0) + sN (L.map fun x => if kp x.1 then 0 else x.2.natAbs) = sN (L.map fun x => x.2.natAbs)
  | [] => rfl
  | a :: L => by
    have := sN_split kp L
    show ((if kp a.1 then a.2.natAbs else 0) + _) + ((if kp a.1 then 0 else a.2.natAbs) + _) = a.2.natAbs + _; split <;> omega
theorem nw_ab (kp : Nat → Bool) : ∀ n t, 2 ^ 40 * abL ((ixl n t).map (nw kp)) ≤ sN ((ixl n t).map fun x => if kp x.1 then x.2.natAbs else 0) + 2 ^ 40 * kc kp n t.length
  | _, [] => by show 0 ≤ _; omega
  | n, a :: t => by
    have := nw_ab kp (n + 1) t
    show 2 ^ 40 * ((nw kp (n, a)).natAbs + abL _) ≤ ((if kp n then a.natAbs else 0) + sN _) + 2 ^ 40 * ((if kp n then 1 else 0) + kc kp (n + 1) t.length)
    unfold nw at *; simp only at *; split <;> omega
theorem nw_sp (kp : Nat → Bool) : ∀ n t, Sp kp n ((ixl n t).map (nw kp))
  | _, [] => trivial
  | n, a :: t => ⟨fun q => by unfold nw; simp only [q]; rfl, nw_sp kp (n + 1) t⟩
theorem nw_ev (w : Nat → α) (hw : ∀ i, Bd (w i) 1) (kp : Nat → Bool) : ∀ n t, Bd (evl w n t - nc (2 ^ 40) * evl w n ((ixl n t).map (nw kp)))
    (nc (sN ((ixl n t).map fun x => if kp x.1 then 0 else x.2.natAbs)) + nc (2 ^ 40 * kc kp n t.length))
  | _, [] => by show Bd ((0:α) - _ * 0) (nc 0 + nc 0); rw [nc_zero]; constructor <;> grind
  | n, a :: t => by
    have ih := nw_ev w hw kp (n + 1) t
    show Bd (((a:α) * w n + evl w (n + 1) t) - nc (2 ^ 40) * (((nw kp (n, a) : Int) : α) * w n + evl w (n + 1) ((ixl (n + 1) t).map (nw kp))))
      (nc ((if kp n then 0 else a.natAbs) + sN ((ixl (n + 1) t).map fun x => if kp x.1 then 0 else x.2.natAbs)) + nc (2 ^ 40 * ((if kp n then 1 else 0) + kc kp (n + 1) t.length)))
    have B : Bd ((a:α) - nc (2 ^ 40) * ((nw kp (n, a) : Int) : α)) (nc (if kp n then 0 else a.natAbs) + nc (2 ^ 40 * if kp n then 1 else 0)) := by
      unfold nw; simp only
      cases kp n with
      | true =>
        simp only [ite_true]; unfold nc; rw [← Ring.intCast_mul, ← Ring.intCast_sub, ← Ring.intCast_add]
        exact (cast_abs _).mono (cast_le (by omega))
      | false =>
        simp only [Bool.false_eq_true, ite_false]; rw [Ring.intCast_zero, nc_zero]
        have := cast_abs (α := α) a; unfold nc at *
        rw [show (a:α) - ((2 ^ 40 : Nat) : Int) * 0 = a by grind]; exact this.mono (by grind)
    have := (B.mul (hw n)).add ih
    rw [nc_add, Nat.mul_add, nc_add]
    refine Bd.mono (by
      rw [show ∀ a w1 E q b E' : α, (a * w1 + E) - q * (b * w1 + E') = (a - q * b) * w1 + (E - q * E') by intros; grind]; exact this) (by grind)
/-- `norm` keeps the enclosure -/
theorem norm_sound {l : Lv} {kp : Nat → Bool} {h : Nat} (ok : LvOK l kp h) {t : List Int} (hl : t.length = l.n) (hs : abL t < ℍ) (e : Nat) :
    ∃ a : List Int, a.length = l.n ∧ Sp kp 0 a ∧ pk a = (norm l (pk t) e).c ∧ abL a ≤ (norm l (pk t) e).m ∧
      ∀ (w : Nat → α), (∀ i, Bd (w i) 1) → ∀ x : α, Bd (nc (2 ^ 40) * nc (2 ^ 40) * x - evl w 0 t) (nc e) →
        Bd (nc (2 ^ 40) * x - evl w 0 a) (nc (norm l (pk t) e).e) := by
  have D := fun x hx => dg_lt hs x hx
  have eT := T_eq ok hl hs; have eA := abs_eq ok hl hs
  have Q : sN ((ixl 0 t).map fun x => x.2.natAbs) = abL t := by rw [abL_map, ixl_snd]
  have S0 := sN_split kp (ixl 0 t)
  have eK : absP l (pn ((ixl 0 t).map dg)) &&& l.K = pn ((ixl 0 t).map fun x => if kp x.1 then x.2.natAbs else 0) := by
    have : l.K = pn ((ixl 0 t).map fun x => if kp x.1 then 𝔹 - 1 else 0) := by
      unfold Lv.K; rw [ko_eq ok hl, Nat.mul_comm, pn_mul]; exact pn_congr fun x _ => by (split <;> rfl)
    rw [eA, this, pn_land (fun x hx => by have := ixl_ab 0 t x hx; omega) (fun x _ => by split <;> decide)]
    refine pn_congr fun x hx => ?_
    have := ixl_ab 0 t x hx
    split
    · exact land_full (by omega)
    · exact Nat.and_zero _
  have ek : (absP l (pn ((ixl 0 t).map dg)) &&& l.K) % (2 ^ 128 - 1) = sN ((ixl 0 t).map fun x => if kp x.1 then x.2.natAbs else 0) := by
    rw [eK, show (2:Nat) ^ 128 - 1 = 𝔹 - 1 by decide]; exact pn_mod _ (by omega)
  have ea : absP l (pn ((ixl 0 t).map dg)) % (2 ^ 128 - 1) = abL t := by
    rw [eA, show (2:Nat) ^ 128 - 1 = 𝔹 - 1 by decide, ← Q]; exact pn_mod _ (by omega)
  have ec : (((pn ((ixl 0 t).map dg) &&& l.KH) >>> 40 : Nat) : Int) - (l.kb : Nat) = pk ((ixl 0 t).map (nw kp)) := by
    have e1 : l.KH = pn ((ixl 0 t).map fun x => if kp x.1 then 𝔹 - 2 ^ 40 else 0) := by
      unfold Lv.KH; rw [ko_eq ok hl, Nat.mul_comm, pn_mul]; exact pn_congr fun x _ => by (split <;> rfl)
    have e2 : l.kb = pn ((ixl 0 t).map fun x => if kp x.1 then 2 ^ 74 else 0) := by
      unfold Lv.kb; rw [ko_eq ok hl, Nat.shiftLeft_eq, Nat.mul_comm, pn_mul]; exact pn_congr fun x _ => by (split <;> rfl)
    have e3 : pn ((ixl 0 t).map dg) &&& l.KH = 2 ^ 40 * pn ((ixl 0 t).map fun x => if kp x.1 then dg x / 2 ^ 40 else 0) := by
      rw [e1, pn_land (fun x hx => by have := (D x hx).1; omega) (fun x _ => by split <;> decide), pn_mul]
      refine pn_congr fun x hx => ?_
      split
      · exact land_high (by have := (D x hx).1; omega)
      · exact Nat.and_zero _
    rw [e3, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by decide), e2]
    have := pn_pk (fun x => if kp x.1 then dg x / 2 ^ 40 else 0) (nw kp) 0 (fun x => if kp x.1 then 2 ^ 74 else 0) (L := ixl 0 t) (fun x hx => by
      have := (D x hx).2; unfold nw; split <;> omega)
    omega
  have ln : ((ixl 0 t).map (nw kp)).length = l.n := by
    have : ∀ n t, (ixl n t).length = t.length := fun n t => by
      have := congrArg List.length (ixl_snd n t); rwa [List.length_map] at this
    rw [List.length_map, this, hl]
  have NA := nw_ab kp 0 t
  rw [hl, ← ok.o3] at NA
  unfold norm; simp only
  rw [eT, ek, ea, ec]
  refine ⟨_, ln, nw_sp kp 0 t, rfl, by omega, fun w hw x B => ?_⟩
  have B2 := B.add (nw_ev w hw kp 0 t)
  rw [hl, ← ok.o3, show ∀ q x E A : α, q * q * x - E + (E - q * A) = q * (q * x - A) by intros; grind] at B2
  generalize evl w 0 ((ixl 0 t).map (nw kp)) = A at *
  generalize sN ((ixl 0 t).map fun x => if kp x.1 then 0 else x.2.natAbs) = r at *
  rw [show abL t - sN ((ixl 0 t).map fun x => if kp x.1 then x.2.natAbs else 0) = r by omega]
  rw [← nc_add, ← nc_add] at B2
  have qp : (0:α) < nc (2 ^ 40) := by rw [nc_pow]; exact pow_ps two_pos 40
  have B3 := B2.mono (nc_le (show e + (r + 2 ^ 40 * l.nk) ≤ 2 ^ 40 * ((e + r) / 2 ^ 40 + 1 + l.nk) by omega))
  rw [nc_mul] at B3
  obtain ⟨b1, b2⟩ := B3
  constructor
  · exact le_of_mul_le (c := nc (2 ^ 40)) (by grind) qp
  · exact le_of_mul_le (c := nc (2 ^ 40)) (by grind) qp
end Cert
