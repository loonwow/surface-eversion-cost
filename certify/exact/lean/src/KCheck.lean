/- A second, integer-only computation of the slope bounds, light enough for Lean's kernel (no native code):
   tables for the two interpolation rules are verified once, then every disc uses them. Soundness: it delivers `Neg`. -/
import Assemble
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
namespace Cert

/-! ## Executable -/
abbrev ZP := List Int
def addZ : ZP → ZP → ZP
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: addZ a b
def smulZ (c : Int) : ZP → ZP
  | [] => []
  | x :: a => (c * x) :: smulZ c a
def goI (c p : Int) : ZP → ZP
  | [] => [p]
  | x :: xs => (p + c * x) :: goI c x xs
/-- coefficients of p(c + t) -/
def shiftZ (c : Int) : ZP → ZP
  | [] => []
  | a :: as => goI c a (shiftZ c as)
def absZ : ZP → Int
  | [] => 0
  | x :: a => (x.natAbs : Int) + absZ a
/-- upper bound of p on |y - c| ≤ 1 -/
def topZ (c : Int) (p : ZP) : Int :=
  match shiftZ c p with
  | [] => 0
  | a :: as => a + absZ as
structure NR where        -- rule node: x = X/1024 and D·(L ℓ_i) as a polynomial in y = 32x (or 64x)
  X : Int
  lz : ZP
def psumZ (g : NR → Int) : List NR → ZP
  | [] => []
  | n :: ns => addZ (smulZ (g n) n.lz) (psumZ g ns)
/-- D 1024^k (L x^k) as a polynomial in y -/
def LmonZ (z : Bool) (D : Int) (k : Nat) : ZP :=
  if z then List.replicate k 0 ++ [D * ((k + 2 : Nat) : Int) * 16 ^ k]
  else match k with
    | 0 => []
    | k + 1 => List.replicate k 0 ++ [D * ((k + 1 : Nat) : Int) * (1024 * 32 ^ k)]
def EZ (z : Bool) (D : Int) (ns : List NR) (k : Nat) : ZP := addZ (LmonZ z D k) (smulZ (-1) (psumZ (fun n => n.X ^ k) ns))
structure RuleT where
  z : Bool
  D : Int
  N : Nat                 -- table covers k < N
  La : Nat                -- bound of Σ_i sup|L ℓ_i|
  ns : List NR
  Es : List ZP
  tab : List (List Int × List Int)      -- per subinterval: sup|D L ℓ_i|, 2^60 sup|L(x^k - I x^k)|
def y0 (z : Bool) (j : Nat) : Int := if z then 2 * (j : Int) + 1 else 2 * (j : Int) + 1 - 32
def lamOK (c : Int) : List NR → List Int → Bool
  | [], [] => true
  | n :: ns, l :: ls => decide (absZ (shiftZ c n.lz) ≤ l) && lamOK c ns ls
  | _, _ => false
/-- W = D·1024^k at the current k -/
def monOK (c : Int) : Int → List ZP → List Int → Bool
  | _, [], [] => true
  | W, e :: es, m :: ms => decide (absZ (shiftZ c e) * 2 ^ 60 ≤ m * W) && monOK c (W * 1024) es ms
  | _, _, _ => false
def sumI : List Int → Int
  | [] => 0
  | a :: as => a + sumI as
def rowOK (R : RuleT) (j : Nat) : Bool :=
  match R.tab[j]? with
  | none => false
  | some (lam, mon) => lamOK (y0 R.z j) R.ns lam && monOK (y0 R.z j) R.D R.Es mon && decide (sumI lam ≤ R.La * R.D)
def eqZP : ZP → ZP → Bool
  | [], [] => true
  | a :: as, b :: bs => a == b && eqZP as bs
  | _, _ => false
def esOK (R : RuleT) : Nat → List ZP → Bool
  | k, [] => k == R.N
  | k, e :: es => eqZP e (EZ R.z R.D R.ns k) && esOK R (k + 1) es
def ruleOK (R : RuleT) : Bool := decide (0 < R.D) && esOK R 0 R.Es && (List.range 32).all (rowOK R)

structure NI where
  src : Nd
  r : NR
  M : Int
  R : Int
def niOK (n : NI) : Bool :=
  decide (n.src.x * 1024 = (n.r.X : Rat)) && decide (((n.M - n.R : Int) : Rat) ≤ (n.src.m - n.src.e) * 2 ^ 70) &&
  decide ((n.src.m + n.src.e) * 2 ^ 70 ≤ ((n.M + n.R : Int) : Rat))
def sumQ (qi : Int) : Int → List Int → Int
  | _, [] => 0
  | Q, m :: ms => Q * m + sumQ qi (Q * qi / 2 ^ 60 + 1) ms
def psumNI : List NI → ZP
  | [] => []
  | n :: ns => addZ (smulZ n.M n.r.lz) (psumNI ns)
def dotR : List NI → List Int → Int
  | n :: ns, l :: ls => n.R * l + dotR ns ls
  | _, _ => 0
/-- p = Σ M_i D L ℓ_i, qi ≥ 2^60 q, Bi ≥ 2^70 B, rest ≥ 2^120 (tail beyond the table) -/
def jobRow (R : RuleT) (nis : List NI) (p : ZP) (qi Bi rest : Int) (j : Nat) : Bool :=
  match R.tab[j]? with
  | none => false
  | some (lam, mon) =>
    decide ((topZ (y0 R.z j) p + dotR nis lam) * 2 ^ 120 + Bi * R.D * (sumQ qi (2 ^ 60) mon + rest) < 0)
structure JobK where        -- integers proposed for one job (untrusted, checked by jobK)
  MR : List (Int × Int)
  p : ZP
  qi : Int
  Bi : Int
  rest : Int
def mkNIs : List Nd → List NR → List (Int × Int) → List NI
  | n :: ns, r :: rs, (m, e) :: ms => ⟨n, r, m, e⟩ :: mkNIs ns rs ms
  | _, _, _ => []
def lenEq (R : RuleT) (ns : List Nd) (J : JobK) : Bool := ns.length == R.ns.length && ns.length == J.MR.length
def jobK (R : RuleT) (ns : List Nd) (q B : Rat) (J : JobK) : Bool :=
  let nis := mkNIs ns R.ns J.MR
  lenEq R ns J && nis.all niOK && eqZP J.p (psumNI nis) &&
  decide (0 ≤ q) && decide (q < 1) && decide (0 ≤ B) &&
  decide (q * 2 ^ 60 ≤ (J.qi : Rat)) && decide (B * 2 ^ 70 ≤ (J.Bi : Rat)) &&
  decide (tl q (R.La : Rat) (1 / (1 - q)) (q ^ R.N) R.N [] * 2 ^ 120 ≤ (J.rest : Rat)) &&
  (List.range 32).all (jobRow R nis J.p J.qi J.Bi J.rest)

def piLoQ : Rat := mkRat 314159265358979323846264338327 (10 ^ 29)
def piHiQ : Rat := mkRat 314159265358979323846264338328 (10 ^ 29)
def ruleFor (Rz Rn : RuleT) (j : Job) : RuleT := if j.c == 0 then Rz else Rn
def jobsK (Rz Rn : RuleT) (PL PH : Rat) : List (Job × Rat) → List JobK → Bool
  | [], [] => true
  | (j, h) :: ps, J :: Js =>
    ((ruleFor Rz Rn j).z == (j.c == 0)) &&
    jobK (ruleFor Rz Rn j) (mkNodes (j.c == 0) j h PL PH) (h / j.r) (jobB j) J && jobsK Rz Rn PL PH ps Js
  | _, _ => false

/-! ## Soundness -/
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
def iev (t : α) : ZP → α
  | [] => 0
  | c :: cs => (c : α) + t * iev t cs
theorem iev_add (x : α) : ∀ a b : ZP, iev x (addZ a b) = iev x a + iev x b
  | [], b => by simp only [addZ, iev]; grind
  | _ :: _, [] => by simp only [addZ, iev]; grind
  | _ :: a, _ :: b => by simp only [addZ, iev, Ring.intCast_add, iev_add x a b]; grind
theorem iev_smul (x : α) (c : Int) : ∀ a : ZP, iev x (smulZ c a) = (c : α) * iev x a
  | [] => by simp only [smulZ, iev]; grind
  | _ :: a => by simp only [smulZ, iev, Ring.intCast_mul, iev_smul x c a]; grind
theorem iev_go (t : α) (c : Int) : ∀ (p : Int) (s : ZP), iev t (goI c p s) = (p : α) + (t + (c : α)) * iev t s
  | p, [] => by simp only [goI, iev]; grind
  | p, x :: xs => by simp only [goI, iev, Ring.intCast_add, Ring.intCast_mul, iev_go t c x xs]; grind
theorem iev_shift (t : α) (c : Int) : ∀ p : ZP, iev t (shiftZ c p) = iev (t + (c : α)) p
  | [] => rfl
  | a :: as => by simp only [shiftZ, iev_go, iev_shift t c as, iev]
theorem absZ_bd {t : α} (h : Bd t 1) : ∀ p : ZP, Bd (iev t p) (absZ p : α)
  | [] => by simp only [iev, absZ, Ring.intCast_zero]; exact Bd.zero
  | c :: cs => by
    simp only [iev, absZ, Ring.intCast_add]
    have := h.mul (absZ_bd h cs); rw [Semiring.one_mul] at this
    exact (cast_abs c).add this
theorem shift_bd {y : α} {c : Int} (h : Bd (y - (c : α)) 1) (p : ZP) : Bd (iev y p) (absZ (shiftZ c p) : α) := by
  have := absZ_bd h (shiftZ c p); rw [iev_shift] at this
  have e : y - (c : α) + (c : α) = y := by grind
  rwa [e] at this
theorem top_bd {y : α} {c : Int} (h : Bd (y - (c : α)) 1) (p : ZP) : iev y p ≤ (topZ c p : α) := by
  have h1 := iev_shift (y - (c : α)) c p
  have e : y - (c : α) + (c : α) = y := by grind
  rw [e] at h1; rw [← h1]; unfold topZ; split
  · rename_i h2; rw [h2]; simp only [iev, Ring.intCast_zero]; exact Std.le_refl _
  · rename_i a as h2; rw [h2]; simp only [iev, Ring.intCast_add]
    have := (h.mul (absZ_bd h as)).2; rw [Semiring.one_mul] at this; grind
theorem eqZP_eq : ∀ {a b : ZP}, eqZP a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [eqZP, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, eqZP_eq h.2]
theorem iev_mono (x : α) (c : Int) : ∀ k, iev x (List.replicate k 0 ++ [c]) = (c : α) * x ^ k
  | 0 => by simp only [List.replicate_zero, List.nil_append, iev, Semiring.pow_zero]; grind
  | k + 1 => by simp only [List.replicate_succ, List.cons_append, iev, iev_mono x c k, Ring.intCast_zero, Semiring.pow_succ]; grind
def mz (α : Type w) [Field α] (z : Bool) : α := if z then 64 else 32
theorem ofN (n : Nat) [NeZero n] : ((OfNat.ofNat n : Int) : α) = OfNat.ofNat n := Ring.intCast_ofNat n
theorem iev_Lmon (z : Bool) (D : Int) (x : α) (k : Nat) :
    iev (mz α z * x) (LmonZ z D k) = (D : α) * 1024 ^ k * Lmon z x k := by
  cases z
  · cases k with
    | zero =>
      have : (((0:Nat):Int):α) = 0 := Ring.intCast_zero
      simp only [LmonZ, Bool.false_eq_true, ite_false, iev, Lmon, this]; grind
    | succ k =>
      have c1 : ((1024 : Int) : α) = 1024 := Ring.intCast_ofNat 1024
      have c2 : ((32 : Int) : α) = 32 := Ring.intCast_ofNat 32
      simp only [LmonZ, Bool.false_eq_true, ite_false, iev_mono, Lmon, mz, Ring.intCast_mul, Ring.intCast_pow, c1, c2,
        Nat.add_sub_cancel, mpow, Semiring.pow_succ]
      have : (1024 : α) ^ k = 32 ^ k * 32 ^ k := by rw [← mpow]; congr 1; grind
      rw [this]; grind
  · have c2 : ((16 : Int) : α) = 16 := Ring.intCast_ofNat 16
    simp only [LmonZ, ite_true, iev_mono, Lmon, mz, Ring.intCast_mul, Ring.intCast_pow, c2, mpow]
    have : (1024 : α) ^ k = 16 ^ k * 64 ^ k := by rw [← mpow]; congr 1; grind
    rw [this]; grind
theorem iev_psum (y : α) (g : NR → Int) : ∀ ns, iev y (psumZ g ns) = nsum (fun n => (g n : α) * iev y n.lz) ns
  | [] => rfl
  | n :: ns => by simp only [psumZ, iev_add, iev_smul, nsum, iev_psum y g ns]
theorem iev_psumNI (y : α) : ∀ ns, iev y (psumNI ns) = nsum (fun n : NI => (n.M : α) * iev y n.r.lz) ns
  | [] => rfl
  | n :: ns => by simp only [psumNI, iev_add, iev_smul, nsum, iev_psumNI y ns]
/-- pairs (node, lam) of one subinterval -/
theorem lamOK_sound {y : α} {c : Int} (h : Bd (y - (c : α)) 1) (g : NI → α) : ∀ {nis : List NI} {ls : List Int},
    lamOK c (nis.map NI.r) ls = true →
    nsum (fun p : NI × Int => g p.1) (nis.zip ls) = nsum g nis ∧
    nsum (fun p : NI × Int => (p.2 : α)) (nis.zip ls) = (sumI ls : α) ∧
    nsum (fun p : NI × Int => (p.1.R : α) * (p.2 : α)) (nis.zip ls) = (dotR nis ls : α) ∧
    ∀ p ∈ nis.zip ls, Bd (iev y p.1.r.lz) (p.2 : α)
  | [], [], _ => ⟨rfl, Ring.intCast_zero.symm, Ring.intCast_zero.symm, fun _ h => by cases h⟩
  | n :: ns, l :: ls, H => by
    simp only [List.map_cons, lamOK, Bool.and_eq_true, decide_eq_true_eq] at H
    obtain ⟨i1, i2, i3, i4⟩ := lamOK_sound h g H.2
    simp only [List.zip_cons_cons, nsum, i1, i2, i3, sumI, dotR, Ring.intCast_add, Ring.intCast_mul, true_and]
    intro p hp
    cases hp with
    | head => exact (shift_bd h n.r.lz).mono (cast_le H.1)
    | tail _ hp => exact i4 p hp
theorem esOK_sound {R : RuleT} : ∀ {k : Nat} {es : List ZP}, esOK R k es = true →
    k + es.length = R.N ∧ ∀ i, (h : i < es.length) → es[i] = EZ R.z R.D R.ns (k + i)
  | k, [], h => by simp only [esOK, beq_iff_eq] at h; exact ⟨by simpa using h, fun i h => by simp at h⟩
  | k, e :: es, h => by
    simp only [esOK, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := esOK_sound h.2
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    intro i hi
    cases i with
    | zero => simpa using eqZP_eq h.1
    | succ i => have := h2 i (by simpa using hi); simp only [List.getElem_cons_succ, this]; congr 1; omega
theorem monOK_sound {c : Int} : ∀ {W : Int} {es : List ZP} {ms : List Int}, monOK c W es ms = true →
    ms.length = es.length ∧ ∀ i, (h : i < es.length) → (h' : i < ms.length) →
      absZ (shiftZ c es[i]) * 2 ^ 60 ≤ ms[i] * (W * 1024 ^ i)
  | _, [], [], _ => ⟨rfl, fun i h => by simp at h⟩
  | W, e :: es, m :: ms, h => by
    simp only [monOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := monOK_sound h.2
    refine ⟨by simp [h1], ?_⟩
    intro i hi hi'
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := h2 i (by simpa using hi) (by simpa using hi')
      simp only [List.getElem_cons_succ]
      have e : W * 1024 ^ (i + 1) = W * 1024 * 1024 ^ i := by rw [Int.pow_succ (m := 1024), Int.mul_comm (1024 ^ i) 1024, Int.mul_assoc]
      rw [e]; exact this
theorem mkNIs_sound {P : NI → Prop} : ∀ {ns : List Nd} {rs : List NR} {ms : List (Int × Int)}, ns.length = rs.length → ns.length = ms.length →
    (mkNIs ns rs ms).map NI.r = rs ∧ ∀ n ∈ mkNIs ns rs ms, n.src ∈ ns
  | [], [], [], _, _ => ⟨rfl, fun _ h => by cases h⟩
  | n :: ns, r :: rs, m :: ms, h1, h2 => by
    obtain ⟨i1, i2⟩ := mkNIs_sound (P := P) (ns := ns) (rs := rs) (ms := ms) (by simpa using h1) (by simpa using h2)
    simp only [mkNIs, List.map_cons, i1, true_and]
    intro x hx
    cases hx with
    | head => exact .head _
    | tail _ hx => exact .tail _ (i2 x hx)
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | [], [], _ :: _, _, h => by simp at h
theorem nsum_map {ι κ : Type} (f : ι → κ) (g : κ → α) : ∀ l : List ι, nsum g (l.map f) = nsum (fun i => g (f i)) l
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, nsum, nsum_map f g l]

/-! ### the tail in integers -/
def c60 : Rat := 1 / 2 ^ 60
theorem c60_eq : c60 * 2 ^ 60 = 1 := by decide +kernel
theorem c60_pos : 0 < c60 := by decide +kernel
theorem ratcast_eq (n : Int) : (rc (n : Rat) : Rat) = (n : Rat) := by
  unfold rc; exact (Rat.div_def _ _).symm.trans ((Rat.mkRat_eq_div _ _).symm.trans (Rat.mkRat_self _))
theorem rle {a b : Int} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := Rat.intCast_le_intCast.mpr h
theorem tl_int {q La i : Rat} {qi rest : Int} (hq : 0 ≤ q) (hqi : q * 2 ^ 60 ≤ (qi : Rat)) :
    ∀ (ms : List Int) (qk : Rat) (k : Nat) (Q : Int), 0 ≤ qk → qk * 2 ^ 60 ≤ (Q : Rat) → (∀ m ∈ ms, 0 ≤ m) →
      tl q La i (qk * q ^ ms.length) (k + ms.length) [] * 2 ^ 120 ≤ (rest : Rat) →
      tl q La i qk k (ms.map fun m : Int => (m : Rat) * c60) * 2 ^ 120 ≤ ((sumQ qi Q ms + rest : Int) : Rat)
  | [], qk, k, Q, _, _, _, h => by
    simp only [List.length_nil, Rat.pow_zero, Rat.mul_one, Nat.add_zero] at h
    simpa [sumQ] using h
  | m :: ms, qk, k, Q, h0, hQ, hm, h => by
    have hm0 : (0:Rat) ≤ (m : Rat) := rle (hm m (.head _))
    have q1 : qk * q * 2 ^ 60 ≤ ((Q * qi / 2 ^ 60 + 1 : Int) : Rat) := by
      have a1 := mle hQ hqi (mul_nn h0 (by decide +kernel)) (Std.le_trans (mul_nn hq (by decide +kernel)) hqi)
      have a2 : Q * qi ≤ (Q * qi / 2 ^ 60 + 1) * 2 ^ 60 := Int.le_of_lt (Int.lt_ediv_add_one_mul_self _ (by decide))
      have a3 := rle a2
      rw [Rat.intCast_mul, Rat.intCast_mul] at a3
      have e : (((2:Int) ^ 60 : Int) : Rat) = 2 ^ 60 := by decide +kernel
      rw [e] at a3
      apply le_of_mul_le (c := (2:Rat) ^ 60) _ (by decide +kernel); grind
    have ih := tl_int hq hqi ms (qk * q) (k + 1) (Q * qi / 2 ^ 60 + 1) (mul_nn h0 hq) q1 (fun x hx => hm x (.tail _ hx)) (by
      have e1 : qk * q * q ^ ms.length = qk * q ^ (m :: ms).length := by
        rw [List.length_cons, Rat.pow_succ]; grind
      have e2 : k + 1 + ms.length = k + (m :: ms).length := by simp only [List.length_cons]; omega
      rw [e1, e2]; exact h)
    simp only [List.map_cons, tl, sumQ]
    have b := OrderedRing.mul_le_mul_of_nonneg_right hQ hm0
    have e : qk * ((m : Rat) * c60) * 2 ^ 120 = qk * 2 ^ 60 * (m : Rat) := by
      have e2 : (2:Rat) ^ 120 = 2 ^ 60 * 2 ^ 60 := by decide +kernel
      have := c60_eq; rw [e2]; grind
    rw [Int.add_assoc, Rat.intCast_add, Rat.intCast_mul, Rat.add_mul, e]
    exact OrderedAdd.add_le_add b ih

theorem mzb {z : Bool} {x : α} (hx : rc (if z then 0 else -1) ≤ x) (hx1 : x ≤ 1) :
    ∃ j, j < 32 ∧ Bd (mz α z * x - (y0 z j : α)) 1 := by
  have e3 : (rc 2 : α) = 2 := (rc_int (α := α) 2).trans (Ring.intCast_ofNat 2)
  have c32 : (rc ((32:Nat):Rat) : α) = 32 := by rw [rc_nat]; exact Ring.intCast_ofNat 32
  have c1 : ((1 : Int) : α) = 1 := Ring.intCast_one
  have c2 : ((2 : Int) : α) = 2 := Ring.intCast_ofNat 2
  have c3 : ((32 : Int) : α) = 32 := Ring.intCast_ofNat 32
  cases z
  · have d1 := rc_div (α := α) (a := 1) (b := 32) (by decide)
    have c4 : (rc 32 : α) = 32 := (rc_int (α := α) 32).trans (Ring.intCast_ofNat 32)
    rw [c4, rc_one] at d1
    simp only [Bool.false_eq_true, ite_false] at hx
    obtain ⟨j, hj, b⟩ := pick x (-1) (1 / 32) 32 hx (by rw [c32, rc_neg, rc_one]; grind) (by decide)
    refine ⟨j, hj, ?_⟩
    simp only [centre, rc_add, rc_mul, rc_one, rc_neg, e3, rc_nat] at b
    simp only [mz, y0, Bool.false_eq_true, ite_false, Ring.intCast_sub, Ring.intCast_add, Ring.intCast_mul, c1, c2, c3]
    generalize ((j : Int) : α) = J at *
    have b' := b.mul (Bd.self (show (0:α) ≤ 32 by grind))
    generalize (rc (1 / 32) : α) = δ at *
    obtain ⟨b1, b2⟩ := b'; constructor <;> grind
  · have d1 := rc_div (α := α) (a := 1) (b := 64) (by decide)
    have c4 : (rc 64 : α) = 64 := (rc_int (α := α) 64).trans (Ring.intCast_ofNat 64)
    rw [c4, rc_one] at d1
    simp only [ite_true] at hx
    obtain ⟨j, hj, b⟩ := pick x 0 (1 / 64) 32 hx (by rw [c32, rc_zero]; grind) (by decide)
    refine ⟨j, hj, ?_⟩
    simp only [centre, rc_add, rc_mul, rc_one, rc_zero, e3, rc_nat] at b
    simp only [mz, y0, ite_true, Ring.intCast_add, Ring.intCast_mul, c1, c2]
    generalize ((j : Int) : α) = J at *
    have b' := b.mul (Bd.self (show (0:α) ≤ 64 by grind))
    generalize (rc (1 / 64) : α) = δ at *
    obtain ⟨b1, b2⟩ := b'; constructor <;> grind

theorem jobK_sound {R : RuleT} {ns : List Nd} {q B : Rat} {J : JobK} (hR : ruleOK R = true) (hJ : jobK R ns q B J = true) :
    Neg α R.z ns q B := by
  intro x D a v hx hx1 hn ha hv hD
  simp only [ruleOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hR
  obtain ⟨⟨hDp, hEs⟩, hrow⟩ := hR
  simp only [jobK, lenEq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hJ
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl1, hl2⟩, hni⟩, hp⟩, hq⟩, hq1⟩, hB⟩, hqi⟩, hBi⟩, hrest⟩, hjr⟩ := hJ
  obtain ⟨mk1, mk2⟩ := mkNIs_sound (P := fun _ => True) hl1 hl2
  generalize mkNIs ns R.ns J.MR = nis at *
  obtain ⟨j, hj, hy⟩ := mzb (α := α) hx hx1
  have r1 := hrow j hj; have r2 := hjr j hj
  unfold rowOK at r1; unfold jobRow at r2
  split at r1
  · cases r1
  rename_i lam mon htab
  rw [htab] at r2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at r1 r2
  obtain ⟨⟨hlam, hmon⟩, hsum⟩ := r1
  obtain ⟨es1, es2⟩ := esOK_sound hEs
  obtain ⟨mo1, mo2⟩ := monOK_sound hmon
  -- basic numbers
  have aD : (0:α) < (R.D : α) := OrderedRing.pos_intCast_of_pos _ hDp
  have aDi : (R.D : α) * (R.D : α)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have aDp := inv_pos aD
  let y : α := mz α R.z * x
  let L : NI × Int → α := fun p => iev y p.1.r.lz * (R.D : α)⁻¹
  let xv : NI × Int → α := fun p => rc p.1.src.x
  have hx1' : Bd x 1 := by
    have : (rc (-1) : α) ≤ rc (if R.z then 0 else -1) := rc_le (by cases R.z <;> decide +kernel)
    rw [rc_neg, rc_one] at this; exact ⟨Std.le_trans this hx, hx1⟩
  rw [← mk1] at hlam
  obtain ⟨g1, g2, g3, g4⟩ := lamOK_sound hy (fun n => (n.M : α) * iev y n.r.lz) hlam
  have mem : ∀ p ∈ nis.zip lam, p.1 ∈ nis := fun p hp => (List.of_mem_zip hp).1
  have hLb : ∀ p ∈ nis.zip lam, Bd (L p) ((p.2 : α) * (R.D : α)⁻¹) := fun p hp => (g4 p hp).mul (Bd.self (lle aDp))
  have hX : ∀ n ∈ nis, (rc n.src.x : α) * 1024 = (n.r.X : α) := by
    intro n hn'
    have := hni n hn'
    simp only [niOK, Bool.and_eq_true, decide_eq_true_eq] at this
    have e := congrArg (rc (α := α)) this.1.1
    have c4 : (rc 1024 : α) = 1024 := (rc_int (α := α) 1024).trans (Ring.intCast_ofNat 1024)
    rwa [rc_mul, c4, rc_int] at e
  let Λ : α := (sumI lam : α) * (R.D : α)⁻¹
  have hΛ : nsum (fun p : NI × Int => (p.2 : α) * (R.D : α)⁻¹) (nis.zip lam) = Λ := by
    have := nsum_smul (R.D : α)⁻¹ (fun p : NI × Int => (p.2 : α)) (nis.zip lam)
    rw [g2] at this
    rw [show (fun p : NI × Int => (p.2 : α) * (R.D : α)⁻¹) = fun p => (R.D : α)⁻¹ * (p.2 : α) by funext p; grind, this]
    show _ = (sumI lam : α) * (R.D : α)⁻¹; grind
  have hΛ0 : 0 ≤ Λ := by rw [← hΛ]; exact (nsum_bd hLb).nonneg
  have hΛLa : Λ ≤ rc (R.La : Rat) := by
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right (cast_le (α := α) hsum) (lle aDp)
    rw [Ring.intCast_mul] at h1; rw [rc_nat]
    have : ∀ l : α, l * (R.D : α) * (R.D : α)⁻¹ = l := by intro l; grind
    rw [this] at h1; exact h1
  -- the remainder
  let Rm : Nat → α := fun k => Lmon R.z x k - nsum (fun p => xv p ^ k * L p) (nis.zip lam)
  have hEk : ∀ k, (R.D : α) * 1024 ^ k * Rm k = iev y (EZ R.z R.D R.ns k) := by
    intro k
    simp only [EZ, iev_add, iev_smul, iev_psum]
    rw [show iev y (LmonZ R.z R.D k) = _ from iev_Lmon R.z R.D x k, ← mk1, nsum_map]
    have h1 := (lamOK_sound hy (fun n => (n.r.X ^ k : Int) * iev y n.r.lz) hlam).1
    rw [← h1]
    have h2 : nsum (fun p : NI × Int => ((p.1.r.X ^ k : Int) : α) * iev y p.1.r.lz) (nis.zip lam)
        = (R.D : α) * 1024 ^ k * nsum (fun p => xv p ^ k * L p) (nis.zip lam) := by
      rw [← nsum_smul]; apply nsum_congr; intro p hp
      rw [Ring.intCast_pow, ← hX _ (mem p hp), mpow]
      show _ = (R.D : α) * 1024 ^ k * (rc p.1.src.x ^ k * (iev y p.1.r.lz * (R.D : α)⁻¹)); grind
    rw [h2]
    have c5 : ((-1 : Int) : α) = -1 := Ring.intCast_neg_one
    rw [c5]; show _ * (Lmon R.z x k - _) = _; grind
  have hRbig : ∀ k, Bd (Rm k) (rc (R.La : Rat) + 2 + rc (k : Rat)) := by
    intro k
    have h1 : Bd (nsum (fun p => xv p ^ k * L p) (nis.zip lam)) Λ := by
      rw [← hΛ]; apply nsum_bd; intro p hp
      have := ((hn _ (mk2 _ (mem p hp))).pow1 k).mul (hLb p hp); rwa [Semiring.one_mul] at this
    refine ((Lmon_bd R.z hx1' k).sub h1).mono ?_
    have : (((k + 2 : Nat) : Int) : α) = rc (k : Rat) + 2 := by
      rw [rc_nat]; have : ((k + 2 : Nat) : Int) = (k : Int) + 2 := by omega
      rw [this, Ring.intCast_add]; congr 1; exact Ring.intCast_ofNat 2
    rw [this]; grind
  have hRsm : ∀ k, (h : k < mon.length) → Bd (Rm k) (rc ((mon[k] : Rat) * c60)) := by
    intro k hk
    have b := shift_bd hy (EZ R.z R.D R.ns k)
    rw [← hEk k] at b
    have h1 := mo2 k (by omega) hk
    rw [es2 k (by omega), Nat.zero_add] at h1
    have h2 := cast_le (α := α) h1
    have c5 : ((1024 : Int) : α) = 1024 := Ring.intCast_ofNat 1024
    simp only [Ring.intCast_mul, Ring.intCast_pow, c5] at h2
    have c6 : ((2 : Int) : α) = 2 := Ring.intCast_ofNat 2
    rw [c6] at h2
    have hc := congrArg (rc (α := α)) c60_eq
    have c7 : (rc 2 : α) = 2 := (rc_int (α := α) 2).trans c6
    rw [rc_mul, rc_pow, c7, rc_one] at hc
    have hcp : (0:α) < rc c60 := rc_zero (α := α) ▸ rc_lt c60_pos
    rw [rc_mul, rc_int]
    have W : (0:α) < (R.D : α) * 1024 ^ k := OrderedRing.mul_pos aD (pow_ps (by grind) k)
    generalize (R.D : α) * 1024 ^ k = w0 at *
    generalize ((mon[k] : Int) : α) = m at *
    generalize ((absZ (shiftZ (y0 R.z j) (EZ R.z R.D R.ns k)) : Int) : α) = s at *
    generalize (2:α) ^ 60 = N at *
    have h3 := OrderedRing.mul_le_mul_of_nonneg_right h2 (lle hcp)
    have h4 : s ≤ m * rc c60 * w0 := by
      have : s * N * rc c60 = s := by grind
      rw [this] at h3; grind
    obtain ⟨b1, b2⟩ := b
    constructor
    · exact le_of_mul_le (c := w0) (by grind) W
    · exact le_of_mul_le (c := w0) (by grind) W
  -- tail
  let ms : List Rat := mon.map fun m : Int => (m : Rat) * c60
  have hmon0 : ∀ m ∈ mon, 0 ≤ m := by
    intro m hm
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    have h1 := mo2 k (by omega) hk
    have h2 : 0 ≤ absZ (shiftZ (y0 R.z j) R.Es[k]) := by
      generalize shiftZ (y0 R.z j) R.Es[k] = l
      induction l with
      | nil => simp [absZ]
      | cons a l ih => simp only [absZ]; omega
    have h3 : 0 < R.D * 1024 ^ k := Int.mul_pos hDp (Int.pow_pos (by decide))
    by_cases c : 0 ≤ mon[k]
    · exact c
    · have := Int.mul_neg_of_neg_of_pos (by omega : mon[k] < 0) h3
      have : 0 ≤ absZ (shiftZ (y0 R.z j) R.Es[k]) * 2 ^ 60 := Int.mul_nonneg h2 (by decide)
      omega
  have hi1 : 1 / (1 - q) * (1 - q) = 1 := Rat.div_mul_cancel (by grind)
  have hi0 : 0 ≤ 1 / (1 - q) := by
    have h1 : 0 < (1 - q)⁻¹ := inv_pos (by grind)
    rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt h1
  have hLa0 : (0:Rat) ≤ (R.La : Rat) := Rat.num_nonneg.mp (by show (0:Int) ≤ (R.La:Int); omega)
  let M : Nat → α := fun k => if h : k < ms.length then rc ms[k] else rc (R.La : Rat) + 2 + rc (k : Rat)
  have hlen : ms.length = mon.length := by simp [ms]
  have hRM : ∀ k, Bd (Rm k) (M k) := by
    intro k; show Bd _ (if h : _ then _ else _)
    split
    · rename_i h; have : ms[k] = (mon[k]'(by omega) : Rat) * c60 := by simp [ms]
      rw [this]; exact hRsm k (by omega)
    · exact hRbig k
  have T : ∀ K, S (fun k => rc q ^ k * M k) K 0 * 2 ^ 120 ≤ ((sumQ J.qi (2 ^ 60) mon + J.rest : Int) : α) := by
    intro K
    have t1 := tl_sound (α := α) hq hLa0 hi0 hi1 (M := M) K ms 0
      (by intro m hm; simp only [ms, List.mem_map] at hm; obtain ⟨m', h', rfl⟩ := hm
          exact mul_nn (rle (hmon0 m' h')) (lle c60_pos))
      (by intro j h; show (if h : _ then _ else _) ≤ _; simp only [Nat.zero_add, h, dite_true]; exact Std.le_refl _)
      (by intro j h; show (if h : _ then _ else _) ≤ _
          rw [dite_eq_right (show ¬ j < ms.length by omega)]; exact Std.le_refl _)
    have t2 := tl_int (La := (R.La : Rat)) (i := 1 / (1 - q)) (rest := J.rest) hq hqi mon 1 0 (2 ^ 60) (by decide) (by decide +kernel) hmon0 (by
      rw [Rat.one_mul, Nat.zero_add, mo1, show R.Es.length = R.N by omega]; exact hrest)
    have t3 := rc_le (α := α) t2
    have c7 : (rc 2 : α) = 2 := (rc_int (α := α) 2).trans (Ring.intCast_ofNat 2)
    rw [rc_mul, rc_pow, c7, rc_int] at t3
    rw [Rat.pow_zero] at t1
    exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right t1 (pow_nn (by grind) 120)) t3
  -- the scaled series
  have l70 : (0:α) < 2 ^ 70 := pow_ps two_pos 70
  let a' : Nat → α := fun k => a k * 2 ^ 70
  have hBi' : (0:α) ≤ (J.Bi : α) := by
    have := Std.le_trans (mul_nn hB (show (0:Rat) ≤ 2 ^ 70 by decide +kernel)) hBi
    have := rc_le (α := α) this; rwa [rc_zero, rc_int] at this
  have ha' : ∀ k, Bd (a' k) ((J.Bi : α) * rc q ^ k) := by
    intro k
    have b := (ha k).mul (Bd.self (lle l70))
    refine b.mono ?_
    have h1 := rc_le (α := α) hBi
    have c7 : (rc 2 : α) = 2 := (rc_int (α := α) 2).trans (Ring.intCast_ofNat 2)
    rw [rc_mul, rc_pow, c7, rc_int] at h1
    have := OrderedRing.mul_le_mul_of_nonneg_right h1 (pow_nn (rc_zero (α := α) ▸ rc_le hq) k); grind
  have hrem : ∀ K, S (fun k => a' k * Rm k) K 0 ≤ S (fun k => rc q ^ k * M k) K 0 * (J.Bi : α) := by
    intro K; rw [← S_mul]
    refine (S_bd (fun k => ?_) K 0).2
    have := (ha' k).mul (hRM k)
    have e : (J.Bi : α) * rc q ^ k * M k = rc q ^ k * M k * (J.Bi : α) := by grind
    rwa [e] at this
  -- the value U
  let U : α := ((topZ (y0 R.z j) J.p : Int) : α) * (R.D : α)⁻¹ + (dotR nis lam : α) * (R.D : α)⁻¹
  have hpsum : nsum (fun p : NI × Int => (p.1.M : α) * L p) (nis.zip lam) ≤ ((topZ (y0 R.z j) J.p : Int) : α) * (R.D : α)⁻¹ := by
    have t := OrderedRing.mul_le_mul_of_nonneg_right (top_bd hy J.p) (lle aDp)
    rw [eqZP_eq hp, iev_psumNI, ← g1] at t
    rw [eqZP_eq hp]
    refine Std.le_trans (Std.le_of_eq ?_) t
    have := nsum_smul (R.D : α)⁻¹ (fun p : NI × Int => (p.1.M : α) * iev y p.1.r.lz) (nis.zip lam)
    rw [CommRing.mul_comm, ← this]; apply nsum_congr; intro p _
    show _ * (iev y p.1.r.lz * (R.D : α)⁻¹) = _; grind
  have key : ∀ (K : Nat) (η : α), (∀ p ∈ nis.zip lam, Bd (S (fun k => a' k * xv p ^ k) K 0 - (p.1.M : α)) ((p.1.R : α) + η)) →
      S (fun k => a' k * Lmon R.z x k) K 0 ≤ U + S (fun k => rc q ^ k * M k) K 0 * (J.Bi : α) + η * Λ := by
    intro K η H
    have e1 : S (fun k => a' k * Lmon R.z x k) K 0
        = nsum (fun p => S (fun k => a' k * xv p ^ k) K 0 * L p) (nis.zip lam) + S (fun k => a' k * Rm k) K 0 := by
      have sw : ∀ K k, S (fun j => a' j * nsum (fun p => xv p ^ j * L p) (nis.zip lam)) K k
          = nsum (fun p => S (fun j => a' j * xv p ^ j) K k * L p) (nis.zip lam) := by
        intro K; induction K with
        | zero => intro k
                  have : nsum (fun p => S (fun j => a' j * xv p ^ j) 0 k * L p) (nis.zip lam) = nsum (fun p => 0 * L p) (nis.zip lam) := rfl
                  rw [this, nsum_smul]; simp only [S]; grind
        | succ K ih => intro k; simp only [S]; rw [ih (k + 1), ← nsum_smul, ← nsum_add]; apply nsum_congr; intros; grind
      rw [← sw, ← S_add]; apply S_congr; intro k _
      show _ = _ + a' k * (Lmon R.z x k - _); grind
    have e2 : nsum (fun p => S (fun k => a' k * xv p ^ k) K 0 * L p) (nis.zip lam)
        = nsum (fun p : NI × Int => (p.1.M : α) * L p) (nis.zip lam)
          + nsum (fun p => (S (fun k => a' k * xv p ^ k) K 0 - (p.1.M : α)) * L p) (nis.zip lam) := by
      rw [← nsum_add]; apply nsum_congr; intros; grind
    have h3 : Bd (nsum (fun p => (S (fun k => a' k * xv p ^ k) K 0 - (p.1.M : α)) * L p) (nis.zip lam))
        ((dotR nis lam : α) * (R.D : α)⁻¹ + η * Λ) := by
      have e3 : (dotR nis lam : α) * (R.D : α)⁻¹ + η * Λ
          = nsum (fun p : NI × Int => ((p.1.R : α) + η) * ((p.2 : α) * (R.D : α)⁻¹)) (nis.zip lam) := by
        rw [← hΛ, ← g3, CommRing.mul_comm, ← nsum_smul, ← nsum_smul, ← nsum_add]; apply nsum_congr; intros; grind
      rw [e3]; apply nsum_bd; intro p hp; exact (H p hp).mul (hLb p hp)
    have h4 := hrem K; have h5 := h3.2
    rw [e1, e2]; show _ ≤ _ * (R.D : α)⁻¹ + _ * (R.D : α)⁻¹ + _ + _; grind
  -- negativity of the total
  let U' : α := U + ((sumQ J.qi (2 ^ 60) mon + J.rest : Int) : α) * (J.Bi : α) * ((2:α) ^ 120)⁻¹
  have n120 : (0:α) < 2 ^ 120 := pow_ps two_pos 120
  have i120 : (2:α) ^ 120 * ((2:α) ^ 120)⁻¹ = 1 := Field.mul_inv_cancel (by intro h; rw [h] at n120; grind)
  have hU' : U' < 0 := by
    have h1 := cast_lt (α := α) r2
    have c6 : ((2 : Int) : α) = 2 := Ring.intCast_ofNat 2
    rw [Ring.intCast_zero] at h1
    rw [Ring.intCast_add, Ring.intCast_mul (_ + _) (2 ^ 120), Ring.intCast_mul (J.Bi * R.D), Ring.intCast_mul J.Bi,
      Ring.intCast_add (topZ _ _), Ring.intCast_pow, c6] at h1
    apply neg_of_mul_neg (OrderedRing.mul_pos aD n120)
    show ((_ * (R.D : α)⁻¹ + _ * (R.D : α)⁻¹) + _ * _ * _) * _ < 0
    generalize (R.D : α)⁻¹ = Di at *; generalize (2:α) ^ 120 = N at *; generalize N⁻¹ = Ni at *
    generalize ((sumQ J.qi (2 ^ 60) mon + J.rest : Int) : α) = s at *
    generalize ((topZ (y0 R.z j) J.p : Int) : α) = t at *; generalize ((dotR nis lam : Int) : α) = d at *
    have e : (t * Di + d * Di + s * (J.Bi : α) * Ni) * ((R.D : α) * N)
        = (t + d) * N * ((R.D : α) * Di) + (J.Bi : α) * (R.D : α) * s * (N * Ni) := by grind
    rw [e, aDi, i120, Semiring.mul_one, Semiring.mul_one]; exact h1
  have hTB : ∀ K, S (fun k => rc q ^ k * M k) K 0 * (J.Bi : α) ≤ ((sumQ J.qi (2 ^ 60) mon + J.rest : Int) : α) * (J.Bi : α) * ((2:α) ^ 120)⁻¹ := by
    intro K
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right (T K) (mul_nn hBi' (lle (inv_pos n120)))
    generalize (2:α) ^ 120 = N at *; generalize N⁻¹ = Ni at *
    have e : ∀ s : α, s * N * ((J.Bi : α) * Ni) = s * (J.Bi : α) * (N * Ni) := by intro s; grind
    rw [e, i120, Semiring.mul_one] at h1; grind
  -- limits
  have hfin : D * 2 ^ 70 ≤ U' := by
    apply le_of_eps hΛ0
    intro ε he
    have lims : ∀ p ∈ nis.zip lam, Lim (fun k => a' k * xv p ^ k) (v p.1.src * 2 ^ 70) := by
      intro p hp
      refine Lim_congr ?_ (Lim_mul l70 (hv _ (mk2 _ (mem p hp))).1)
      intro k; show _ = a k * 2 ^ 70 * rc p.1.src.x ^ k; grind
    obtain ⟨K1, h1⟩ := Lim_all lims he
    obtain ⟨K2, h2⟩ := Lim_mul l70 hD ε he
    have h3 := key (max K1 K2) ε (by
      intro p hp
      have b1 := h1 (max K1 K2) (by omega) p hp
      have b2 := (hv _ (mk2 _ (mem p hp))).2
      have b3 := hni _ (mem p hp)
      simp only [niOK, Bool.and_eq_true, decide_eq_true_eq] at b3
      have c7 : (rc 2 : α) = 2 := (rc_int (α := α) 2).trans (Ring.intCast_ofNat 2)
      have b4 := rc_le (α := α) b3.1.2; have b5 := rc_le (α := α) b3.2
      rw [rc_mul, rc_pow, c7, rc_int, rc_sub, Ring.intCast_sub] at b4
      rw [rc_mul, rc_pow, c7, rc_int, rc_add, Ring.intCast_add] at b5
      obtain ⟨b6, b7⟩ := b2; obtain ⟨b8, b9⟩ := b1
      have b10 := OrderedRing.mul_le_mul_of_nonneg_right (show v p.1.src ≤ rc p.1.src.m + rc p.1.src.e by grind) (lle l70)
      have b11 := OrderedRing.mul_le_mul_of_nonneg_right (show rc p.1.src.m - rc p.1.src.e ≤ v p.1.src by grind) (lle l70)
      generalize (2:α) ^ 70 = N at *
      constructor <;> grind)
    have h4 := (h2 (max K1 K2) (by omega)).1
    have h5 := hTB (max K1 K2)
    have e6 : S (fun k => a k * Lmon R.z x k * 2 ^ 70) (max K1 K2) 0 = S (fun k => a' k * Lmon R.z x k) (max K1 K2) 0 := by
      apply S_congr; intro k _; show _ = a k * 2 ^ 70 * _; grind
    rw [e6] at h4
    show _ ≤ U + _ + _ + _; grind
  exact neg_of_mul_neg l70 (by grind)
theorem jobsK_sound {Rz Rn : RuleT} {PL PH : Rat} (h1 : ruleOK Rz = true) (h2 : ruleOK Rn = true) :
    ∀ {ps : List (Job × Rat)} {Js : List JobK}, jobsK Rz Rn PL PH ps Js = true → ∀ p ∈ ps,
      Neg α (p.1.c == 0) (mkNodes (p.1.c == 0) p.1 p.2 PL PH) (p.2 / p.1.r) (jobB p.1)
  | [], [], _, _, h => by cases h
  | (j, x) :: ps, J :: Js, h, p, hp => by
    simp only [jobsK, Bool.and_eq_true, beq_iff_eq] at h
    cases hp with
    | head =>
      have hR : ruleOK (ruleFor Rz Rn j) = true := by unfold ruleFor; split <;> assumption
      have := jobK_sound (α := α) hR h.1.2
      rwa [h.1.1] at this
    | tail _ hp => exact jobsK_sound h1 h2 h.2 p hp
end Cert
