/- METHOD C1-C5: an executable assembler over exact rationals and its soundness in any ordered field. -/
import Q
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
namespace Cert

/-! ## Executable part (follows assemble.py) -/
abbrev QP := List Rat                     -- polynomial, coefficient of x^k at position k
def addL : QP → QP → QP
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: addL a b
def smulL (c : Rat) (p : QP) : QP := p.map (c * ·)
/-- coefficients of p(x0 + t) in t -/
def shiftP (x0 : Rat) : QP → QP
  | [] => []
  | c :: cs => let s := shiftP x0 cs; addL [c] (addL (smulL x0 s) (0 :: s))
def rabs (x : Rat) : Rat := if x ≤ 0 then -x else x
/-- Σ_{j≥0} |c_j| d^(j+1) -/
def tailB (d : Rat) : QP → Rat
  | [] => 0
  | c :: cs => d * (rabs c + tailB d cs)
/-- (value at x0, bound of the variation on |x-x0| ≤ d) -/
def shiftSup (p : QP) (x0 d : Rat) : Rat × Rat :=
  match shiftP x0 p with
  | [] => (0, 0)
  | c :: cs => (c, tailB d cs)
/-- round up to a multiple of 2^-80 -/
def up (x : Rat) : Rat := mkRat ((x * 2 ^ 80).ceil) (2 ^ 80)
def mulLin (a b : Rat) (p : QP) : QP := addL (smulL a p) (0 :: smulL b p)      -- (a + b x) p
def lagr (xs : List Rat) (x : Rat) : QP :=
  xs.foldl (fun p y => if y = x then p else mulLin (-y / (x - y)) (1 / (x - y)) p) [1]
/-- the operator L: p' (z = false) or 2p + x p' (z = true) -/
def scaleFrom (k : Rat) : QP → QP
  | [] => []
  | c :: cs => (k * c) :: scaleFrom (k + 1) cs
def Lop (z : Bool) (p : QP) : QP := if z then scaleFrom 2 p else (scaleFrom 0 p).tail
/-- L x^k as a polynomial -/
def LmonP (z : Bool) (k : Nat) : QP :=
  if z then List.replicate k 0 ++ [((k + 2 : Nat) : Rat)]
  else match k with
    | 0 => []
    | k + 1 => List.replicate k 0 ++ [((k + 1 : Nat) : Rat)]
structure Nd where          -- node: x, value in [m-e, m+e], L ℓ_i
  x : Rat
  m : Rat
  e : Rat
  l : QP
def psum (g : Nd → Rat) : List Nd → QP
  | [] => []
  | n :: ns => addL (smulL (g n) n.l) (psum g ns)
/-- L(x^k) - Σ_i x_i^k L ℓ_i -/
def errP (z : Bool) (ns : List Nd) (k : Nat) : QP := addL (LmonP z k) (smulL (-1) (psum (fun n => n.x ^ k) ns))
def supAbs (p : QP) (x0 d : Rat) : Rat := let r := shiftSup p x0 d; up (rabs r.1 + r.2)
/-- q^k m_k + q^(k+1) m_(k+1) + ... + geometric rest, i = 1/(1-q) -/
def tl (q La i : Rat) : Rat → Nat → List Rat → Rat          -- first argument: q^k
  | qk, k, [] => qk * ((La + 2 + (k : Rat)) * i + q * (i * i))
  | qk, k, m :: ms => qk * m + tl q La i (qk * q) (k + 1) ms
def eSum (x0 d : Rat) : List Nd → Rat
  | [] => 0
  | n :: ns => n.e * supAbs n.l x0 d + eSum x0 d ns
def laSum (x0 d : Rat) : List Nd → Rat
  | [] => 0
  | n :: ns => supAbs n.l x0 d + laSum x0 d ns
/-- upper bound of L f on |x-x0| ≤ d -/
def ubJ (ns : List Nd) (Es : List QP) (p : QP) (q B x0 d : Rat) : Rat :=
  let r := shiftSup p x0 d
  r.1 + r.2 + eSum x0 d ns + B * tl q (laSum x0 d ns) (1 / (1 - q)) 1 0 (Es.map (supAbs · x0 d))
def errs (z : Bool) (ns : List Nd) (K : Nat) : List QP := (List.range K).map (errP z ns)
def centre (lo d : Rat) (j : Nat) : Rat := lo + d * (2 * (j : Rat) + 1)
/-- bounds on the NJ intervals that cut [lo,1] -/
def ubs (z : Bool) (ns : List Nd) (q B : Rat) (K NJ : Nat) : List Rat :=
  let lo : Rat := if z then 0 else -1
  let d := (1 - lo) / (2 * (NJ : Rat))
  let Es := errs z ns K
  let p := psum Nd.m ns
  (List.range NJ).map fun j => ubJ ns Es p q B (centre lo d j) d
structure Job where
  id : Int
  c : Rat
  r : Rat
  B : Rat
  nodes : List (Rat × Rat × Rat)      -- s, lo, hi
def mkNodes (z : Bool) (j : Job) (h PL PH : Rat) : List Nd :=
  let xs := j.nodes.map fun n => (n.1 - j.c) / h
  j.nodes.map fun (s, lo, hi) =>
    let x := (s - j.c) / h
    let (a, b) := if z then ((lo - 16 * PH) / (s * s), (hi - 16 * PL) / (s * s)) else (lo, hi)
    ⟨x, (a + b) / 2, (b - a) / 2, Lop z (lagr xs x)⟩
def MAXK : Nat := 61      -- k = 0..60
def NJ : Nat := 32
def jobUbs (j : Job) (h PL PH : Rat) : List Rat :=
  let z := j.c == 0
  ubs z (mkNodes z j h PL PH) (h / j.r) (if z then j.B / (j.r * j.r) else j.B) MAXK NJ
/-- side conditions of one job -/
def jobPre (j : Job) (h : Rat) : Bool :=
  decide (0 < h) && decide (h < j.r) && decide (0 ≤ j.B) &&
  j.nodes.all (fun n => decide (rabs ((n.1 - j.c) / h) ≤ 1) && (if j.c == 0 then decide (n.1 ≠ 0) else true))
def jobOk (j : Job) (h PL PH : Rat) : Bool := jobPre j h && (jobUbs j h PL PH).all (fun u => decide (u < 0))
def jobB (j : Job) : Rat := if j.c == 0 then j.B / (j.r * j.r) else j.B
/-- the intervals, in the given order, cover [x,1] -/
def covers : Rat → List (Rat × Rat) → Bool
  | x, [] => decide (1 ≤ x)
  | x, (a, b) :: I => decide (a ≤ x) && covers (max x b) I

/-! ## Soundness -/
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

def pe (x : α) : QP → α
  | [] => 0
  | c :: cs => rc c + x * pe x cs
theorem pe_add (x : α) : ∀ a b : QP, pe x (addL a b) = pe x a + pe x b
  | [], b => by simp only [addL, pe]; grind
  | _ :: _, [] => by simp only [addL, pe]; grind
  | _ :: a, _ :: b => by simp only [addL, pe, rc_add, pe_add x a b]; grind
theorem pe_smul (x : α) (c : Rat) : ∀ a : QP, pe x (smulL c a) = rc c * pe x a
  | [] => by simp only [smulL, List.map_nil, pe]; grind
  | _ :: a => by have := pe_smul x c a; simp only [smulL, List.map_cons, pe, rc_mul] at *; rw [this]; grind
theorem pe_shift (x : α) (x0 : Rat) : ∀ p : QP, pe (x - rc x0) (shiftP x0 p) = pe x p
  | [] => rfl
  | c :: cs => by
    simp only [shiftP, pe_add, pe_smul, pe, pe_shift x x0 cs, rc_zero]; grind
theorem rabs_bd (c : Rat) : Bd (rc c : α) (rc (rabs c)) := by
  unfold rabs; split
  · rename_i h; have := rc_le (α := α) h; rw [rc_zero] at this; rw [rc_neg]; constructor <;> grind
  · rename_i h; have := rc_lt (α := α) (Rat.not_le.mp h); rw [rc_zero] at this; constructor <;> grind
theorem tailB_bd {t : α} {d : Rat} (h : Bd t (rc d)) : ∀ p : QP, Bd (t * pe t p) (rc (tailB d p))
  | [] => by simp only [tailB, pe, rc_zero]; have : t * 0 = 0 := by grind
             rw [this]; exact Bd.zero
  | c :: cs => by
    simp only [tailB, pe, rc_mul, rc_add]
    exact h.mul ((rabs_bd c).add (tailB_bd h cs))
theorem shiftSup_bd {x : α} {x0 d : Rat} (h : Bd (x - rc x0) (rc d)) (p : QP) :
    Bd (pe x p - rc (shiftSup p x0 d).1) (rc (shiftSup p x0 d).2) := by
  have h1 := pe_shift x x0 p
  unfold shiftSup; split
  · rename_i h2; rw [h2] at h1; rw [← h1]; simp only [pe, rc_zero]
    have : (0:α) - 0 = 0 := by grind
    rw [this]; exact Bd.zero
  · rename_i c cs h2; rw [h2] at h1; rw [← h1]; simp only [pe]
    have := tailB_bd h cs
    have e : ∀ a b : α, a + b - a = b := by intros; grind
    rw [e]; exact this
theorem up_le (x : Rat) : x ≤ up x := by
  unfold up
  have h1 : x * 2 ^ 80 ≤ (((x * 2 ^ 80).ceil : Int) : Rat) := Rat.ceil_le_iff.mp (Int.le_refl _)
  rw [Rat.mkRat_eq_div]
  have h2 : (0:Rat) < (2:Rat) ^ 80 := by decide +kernel
  have h3 : ((2 ^ 80 : Nat) : Rat) = 2 ^ 80 := by decide +kernel
  rw [h3]
  apply le_of_mul_le (c := (2:Rat) ^ 80) _ h2
  rw [Rat.div_mul_cancel (Rat.ne_of_gt h2)]; exact h1
theorem supAbs_bd {x : α} {x0 d : Rat} (h : Bd (x - rc x0) (rc d)) (p : QP) : Bd (pe x p) (rc (supAbs p x0 d)) := by
  have h1 := (shiftSup_bd h p).add (rabs_bd (shiftSup p x0 d).1)
  have e : ∀ a b : α, a - b + b = a := by intros; grind
  rw [e] at h1
  refine h1.mono ?_
  have := rc_le (α := α) (up_le (rabs (shiftSup p x0 d).1 + (shiftSup p x0 d).2))
  rw [rc_add] at this
  unfold supAbs; simp only; grind

/-! ### finite sums -/
/-- t k0 + t (k0+1) + ... (K terms) -/
def S (t : Nat → α) : Nat → Nat → α
  | 0, _ => 0
  | K + 1, k => t k + S t K (k + 1)
theorem S_congr {t t' : Nat → α} : ∀ (K k : Nat), (∀ j, k ≤ j → t j = t' j) → S t K k = S t' K k
  | 0, _, _ => rfl
  | K + 1, k, h => by simp only [S]; rw [h k (Nat.le_refl _), S_congr K (k+1) (fun j hj => h j (by omega))]
theorem S_add (t t' : Nat → α) : ∀ K k, S (fun j => t j + t' j) K k = S t K k + S t' K k
  | 0, _ => by simp only [S]; grind
  | K + 1, k => by simp only [S, S_add t t' K (k + 1)]; grind
theorem S_mul (c : α) (t : Nat → α) : ∀ K k, S (fun j => t j * c) K k = S t K k * c
  | 0, _ => by simp only [S]; grind
  | K + 1, k => by simp only [S, S_mul c t K (k + 1)]; grind
theorem S_bd {t b : Nat → α} (h : ∀ k, Bd (t k) (b k)) : ∀ K k, Bd (S t K k) (S b K k)
  | 0, _ => Bd.zero
  | K + 1, k => (h k).add (S_bd h K (k + 1))
theorem S_shift (t : Nat → α) : ∀ K k, S t K (k + 1) = S (fun j => t (j + 1)) K k
  | 0, _ => rfl
  | K + 1, k => by simp only [S, S_shift t K (k + 1)]
def nsum {ι : Type} (g : ι → α) : List ι → α
  | [] => 0
  | n :: ns => g n + nsum g ns
theorem nsum_add {ι : Type} (g h : ι → α) : ∀ ns, nsum (fun n => g n + h n) ns = nsum g ns + nsum h ns
  | [] => by simp only [nsum]; grind
  | _ :: ns => by simp only [nsum, nsum_add g h ns]; grind
theorem nsum_smul {ι : Type} (c : α) (g : ι → α) : ∀ ns, nsum (fun n => c * g n) ns = c * nsum g ns
  | [] => by simp only [nsum]; grind
  | _ :: ns => by simp only [nsum, nsum_smul c g ns]; grind
theorem nsum_congr {ι : Type} {g h : ι → α} : ∀ {ns : List ι}, (∀ n ∈ ns, g n = h n) → nsum g ns = nsum h ns
  | [], _ => rfl
  | n :: ns, H => by
    simp only [nsum]; rw [H n (.head _), nsum_congr (fun m hm => H m (.tail _ hm))]
theorem nsum_bd {ι : Type} {g b : ι → α} : ∀ {ns : List ι}, (∀ n ∈ ns, Bd (g n) (b n)) → Bd (nsum g ns) (nsum b ns)
  | [], _ => Bd.zero
  | n :: _, H => (H n (.head _)).add (nsum_bd (fun m hm => H m (.tail _ hm)))
theorem pe_psum (x : α) (g : Nd → Rat) : ∀ ns, pe x (psum g ns) = nsum (fun n => rc (g n) * pe x n.l) ns
  | [] => rfl
  | n :: ns => by simp only [psum, pe_add, pe_smul, nsum, pe_psum x g ns]
/-- Σ_k a_k Σ_i x_i^k L_i = Σ_i (Σ_k a_k x_i^k) L_i -/
theorem swap (a : Nat → α) (L : Nd → α) (ns : List Nd) : ∀ K k,
    S (fun j => a j * nsum (fun n => rc n.x ^ j * L n) ns) K k = nsum (fun n => S (fun j => a j * rc n.x ^ j) K k * L n) ns
  | 0, k => by
    have : nsum (fun n => S (fun j => a j * rc n.x ^ j) 0 k * L n) ns = nsum (fun n => 0 * L n) ns := rfl
    rw [this, nsum_smul]; simp only [S]; grind
  | K + 1, k => by
    simp only [S]; rw [swap a L ns K (k + 1), ← nsum_smul, ← nsum_add]
    apply nsum_congr; intros; grind

/-! ### the operator on monomials -/
/-- (L x^k)(x) -/
def Lmon (z : Bool) (x : α) (k : Nat) : α :=
  if z then (((k + 2 : Nat) : Int) : α) * x ^ k else ((k : Int) : α) * x ^ (k - 1)
theorem pe_mono (x : α) (c : Rat) : ∀ k, pe x (List.replicate k 0 ++ [c]) = rc c * x ^ k
  | 0 => by simp only [List.replicate_zero, List.nil_append, pe, Semiring.pow_zero]; grind
  | k + 1 => by simp only [List.replicate_succ, List.cons_append, pe, pe_mono x c k, rc_zero, Semiring.pow_succ]; grind
theorem pe_Lmon (z : Bool) (x : α) (k : Nat) : pe x (LmonP z k) = Lmon z x k := by
  unfold LmonP Lmon; cases z
  · cases k with
    | zero =>
      have : (((0:Nat):Int):α) = 0 := Ring.intCast_zero
      simp only [pe, Bool.false_eq_true, ite_false, this]; grind
    | succ k => simp only [Bool.false_eq_true, ite_false, pe_mono, rc_nat, Nat.add_sub_cancel]
  · simp only [ite_true, pe_mono, rc_nat]
theorem Lmon_bd (z : Bool) {x : α} (hx : Bd x 1) (k : Nat) : Bd (Lmon z x k) (((k + 2 : Nat) : Int) : α) := by
  unfold Lmon; split
  · have := (Bd.self (OrderedRing.nonneg_intCast_of_nonneg (R := α) ((k+2:Nat):Int) (by omega))).mul (hx.pow1 k)
    rwa [Semiring.mul_one] at this
  · have := (Bd.self (OrderedRing.nonneg_intCast_of_nonneg (R := α) ((k:Nat):Int) (by omega))).mul (hx.pow1 (k-1))
    rw [Semiring.mul_one] at this; exact this.mono (cast_le (by omega))

/-! ### the tail -/
theorem rcnat_succ (k : Nat) : (rc ((k + 1 : Nat) : Rat) : α) = rc (k : Rat) + 1 := by
  rw [rc_nat, rc_nat]
  have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
  rw [this, Ring.intCast_add, Ring.intCast_one]
theorem tl_nn {q La i : Rat} (hq : 0 ≤ q) (hL : 0 ≤ La) (hi : 0 ≤ i) : ∀ (ms : List Rat) (qk : Rat) (k : Nat),
    0 ≤ qk → (∀ m ∈ ms, 0 ≤ m) → 0 ≤ tl q La i qk k ms
  | [], qk, k, h, _ => by
    simp only [tl]
    have hk : (0:Rat) ≤ (k : Rat) := by have := rc_nn (α := Rat) (a := 0) (by decide); exact Rat.num_nonneg.mp (by show (0:Int) ≤ (k:Int); omega)
    have h1 := mul_nn (show 0 ≤ La + 2 + (k : Rat) by grind) hi
    have h2 := mul_nn hq (mul_nn hi hi)
    exact mul_nn h (by grind)
  | m :: ms, qk, k, h, H => by
    simp only [tl]
    have h1 := mul_nn h (H m (.head _))
    have h2 := tl_nn hq hL hi ms (qk * q) (k + 1) (mul_nn h hq) (fun m hm => H m (.tail _ hm))
    grind
/-- every finite partial sum Σ_{k0 ≤ k < k0+K} q^k M_k is below the closed-form tail (METHOD C2, last line) -/
theorem tl_sound {q La i : Rat} (hq : 0 ≤ q) (hL : 0 ≤ La) (hi : 0 ≤ i) (hi1 : i * (1 - q) = 1) {M : Nat → α} :
    ∀ (K : Nat) (ms : List Rat) (k : Nat), (∀ m ∈ ms, 0 ≤ m) →
      (∀ j, (h : j < ms.length) → M (k + j) ≤ rc ms[j]) →
      (∀ j, k + ms.length ≤ j → M j ≤ rc La + 2 + rc (j : Rat)) →
      S (fun j => rc q ^ j * M j) K k ≤ rc (tl q La i (q ^ k) k ms)
  | 0, ms, k, H0, _, _ => by
    simp only [S]; exact rc_zero (α := α) ▸ rc_le (tl_nn hq hL hi ms (q ^ k) k (pow_nn hq k) H0)
  | K + 1, [], k, H0, H1, H2 => by
    have ih := tl_sound hq hL hi hi1 (M := M) K [] (k + 1) H0 (fun j h => by simp at h) (fun j h => H2 j (by simp at h ⊢; omega))
    have h1 := H2 k (by simp)
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left h1 (pow_nn (rc_zero (α := α) ▸ rc_le hq) k)
    simp only [S, tl] at *
    have e := congrArg (rc (α := α)) hi1
    have e3 : (rc 2 : α) = 2 := (rc_int (α := α) 2).trans (Ring.intCast_ofNat 2)
    simp only [rc_mul, rc_add, rc_sub, rc_one, rc_pow, rcnat_succ, e3, Semiring.pow_succ] at *
    generalize S (fun j => rc q ^ j * M j) K (k + 1) = R at *
    generalize (rc q ^ k : α) = Q at *
    generalize (rc q : α) = q' at *; generalize (rc i : α) = i' at *; generalize (rc La : α) = l at *
    generalize (rc (k:Rat) : α) = k' at *
    have key : Q * q' * ((l + 2 + (k' + 1)) * i' + q' * (i' * i')) + Q * (l + 2 + k')
      = Q * ((l + 2 + k') * i' + q' * (i' * i')) := by
      have : q' * i' = i' - 1 := by grind
      grind
    grind
  | K + 1, m :: ms, k, H0, H1, H2 => by
    have ih := tl_sound hq hL hi hi1 (M := M) K ms (k + 1) (fun m hm => H0 m (.tail _ hm))
      (fun j h => by have := H1 (j + 1) (by simp; omega); rw [show k + 1 + j = k + (j + 1) by omega]; simpa using this)
      (fun j h => H2 j (by simp at h ⊢; omega))
    have h1 : M k ≤ rc m := by have := H1 0 (by simp); simpa using this
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left h1 (pow_nn (rc_zero (α := α) ▸ rc_le hq) k)
    simp only [S, tl, rc_add, rc_mul] at *
    have e : q ^ k * q = q ^ (k + 1) := (Rat.pow_succ q k).symm
    rw [e, rc_pow]; grind

/-! ### one subinterval -/
theorem laSum_eq (x0 d : Rat) : ∀ ns, (rc (laSum x0 d ns) : α) = nsum (fun n => rc (supAbs n.l x0 d)) ns
  | [] => rc_zero
  | n :: ns => by simp only [laSum, nsum, rc_add, laSum_eq x0 d ns]
theorem eSum_eq (x0 d : Rat) : ∀ ns, (rc (eSum x0 d ns) : α) = nsum (fun n => rc n.e * rc (supAbs n.l x0 d)) ns
  | [] => rc_zero
  | n :: ns => by simp only [eSum, nsum, rc_add, rc_mul, eSum_eq x0 d ns]
theorem supAbs_nn {x0 d : Rat} (hd : 0 ≤ d) (p : QP) : 0 ≤ supAbs p x0 d := by
  have h : Bd (x0 - rc x0 : Rat) (rc d) := by
    have e : (rc x0 : Rat) = x0 := by unfold rc; exact (Rat.div_def _ _).symm.trans ((Rat.mkRat_eq_div _ _).symm.trans (Rat.mkRat_self x0))
    have h1 := rc_nn (α := Rat) hd
    rw [e]; constructor <;> grind
  have h2 := (supAbs_bd h p).nonneg
  by_cases c : 0 ≤ supAbs p x0 d
  · exact c
  · have := rc_lt (α := Rat) (Rat.not_le.mp c); rw [rc_zero] at this; grind

/-- L of a K-term power sum f with |a_k| ≤ B q^k, whose node values are within η of [m_i-e_i, m_i+e_i],
    is ≤ ubJ + η Λ on |x-x0| ≤ d, for EVERY K. -/
theorem ubJ_sound {z : Bool} {ns : List Nd} {q B x0 d : Rat} {x η : α} {a : Nat → α} (N K : Nat)
    (hq : 0 ≤ q) (hq1 : q < 1) (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hx : Bd (x - rc x0) (rc d)) (hx1 : Bd x 1) (hn : ∀ n ∈ ns, Bd (rc n.x : α) 1)
    (ha : ∀ k, Bd (a k) (rc B * rc q ^ k))
    (hv : ∀ n ∈ ns, Bd (S (fun k => a k * rc n.x ^ k) K 0 - rc n.m) (rc n.e + η)) :
    S (fun k => a k * Lmon z x k) K 0 ≤ rc (ubJ ns (errs z ns N) (psum Nd.m ns) q B x0 d) + η * rc (laSum x0 d ns) := by
  let L : Nd → α := fun n => pe x n.l
  let R : Nat → α := fun k => pe x (errP z ns k)
  have hR : ∀ k, Lmon z x k = nsum (fun n => rc n.x ^ k * L n) ns + R k := by
    intro k
    show _ = _ + pe x (errP z ns k)
    simp only [errP, pe_add, pe_smul, pe_psum, pe_Lmon, rc_pow, rc_neg, rc_one]
    show _ = nsum (fun n => rc n.x ^ k * pe x n.l) ns + _
    grind
  have hL : ∀ n ∈ ns, Bd (L n) (rc (supAbs n.l x0 d)) := fun n _ => supAbs_bd hx n.l
  -- bound of the remainder
  have hRbig : ∀ k, Bd (R k) (rc (laSum x0 d ns) + 2 + rc (k : Rat)) := by
    intro k
    have h1 : Bd (nsum (fun n => rc n.x ^ k * L n) ns) (rc (laSum x0 d ns)) := by
      rw [laSum_eq]; apply nsum_bd; intro n hm
      have := ((hn n hm).pow1 k).mul (hL n hm); rwa [Semiring.one_mul] at this
    have h2 := (Lmon_bd z hx1 k).sub h1
    have e : Lmon z x k - nsum (fun n => rc n.x ^ k * L n) ns = R k := by rw [hR k]; grind
    rw [e] at h2; refine h2.mono ?_
    have : (((k + 2 : Nat) : Int) : α) = rc (k : Rat) + 2 := by
      rw [rc_nat]; have : ((k + 2 : Nat) : Int) = (k : Int) + 2 := by omega
      rw [this, Ring.intCast_add]; congr 1; exact Ring.intCast_ofNat 2
    rw [this]; grind
  let ms := (errs z ns N).map (supAbs · x0 d)
  have hlen : ms.length = N := by simp [ms, errs]
  let M : Nat → α := fun k => if h : k < ms.length then rc ms[k] else rc (laSum x0 d ns) + 2 + rc (k : Rat)
  have hRM : ∀ k, Bd (R k) (M k) := by
    intro k; show Bd _ (if h : _ then _ else _)
    split
    · have : ms[k] = supAbs (errP z ns k) x0 d := by simp [ms, errs]
      rw [this]; exact supAbs_bd hx _
    · exact hRbig k
  have hrem : Bd (S (fun k => a k * R k) K 0) (S (fun k => rc q ^ k * M k * rc B) K 0) := by
    apply S_bd; intro k
    have := (ha k).mul (hRM k)
    have e : rc B * rc q ^ k * M k = rc q ^ k * M k * rc B := by grind
    rwa [e] at this
  rw [S_mul] at hrem
  have hLa : 0 ≤ laSum x0 d ns := by
    have h0 : ∀ l : List Nd, 0 ≤ laSum x0 d l := by
      intro l; induction l with
      | nil => exact Rat.le_refl
      | cons n l ih => have := supAbs_nn (x0 := x0) hd n.l; simp only [laSum]; grind
    exact h0 ns
  have hi1 : 1 / (1 - q) * (1 - q) = 1 := Rat.div_mul_cancel (by grind)
  have hi0 : 0 ≤ 1 / (1 - q) := by
    have h1 : 0 < (1 - q)⁻¹ := inv_pos (by grind)
    rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt h1
  have htl := tl_sound (α := α) hq hLa hi0 hi1 (M := M) K ms 0
    (by intro m hm; simp only [ms, List.mem_map] at hm; obtain ⟨p, _, rfl⟩ := hm; exact supAbs_nn hd p)
    (by intro j h; show (if h : _ then _ else _) ≤ _; simp only [Nat.zero_add, h, dite_true]; exact Std.le_refl _)
    (by intro j h; show (if h : _ then _ else _) ≤ _
        rw [dite_eq_right (show ¬ j < ms.length by omega)]; exact Std.le_refl _)
  have hBq := OrderedRing.mul_le_mul_of_nonneg_right htl (rc_zero (α := α) ▸ rc_le hB)
  -- decomposition
  have e1 : S (fun k => a k * Lmon z x k) K 0
      = nsum (fun n => S (fun k => a k * rc n.x ^ k) K 0 * L n) ns + S (fun k => a k * R k) K 0 := by
    rw [← swap, ← S_add]; apply S_congr; intro k _; rw [hR k]; grind
  have e2 : nsum (fun n => S (fun k => a k * rc n.x ^ k) K 0 * L n) ns
      = pe x (psum Nd.m ns) + nsum (fun n => (S (fun k => a k * rc n.x ^ k) K 0 - rc n.m) * L n) ns := by
    rw [pe_psum, ← nsum_add]; apply nsum_congr; intros; show _ = _ * L _ + _; grind
  have h3 : Bd (nsum (fun n => (S (fun k => a k * rc n.x ^ k) K 0 - rc n.m) * L n) ns)
      (rc (eSum x0 d ns) + η * rc (laSum x0 d ns)) := by
    rw [eSum_eq, laSum_eq, ← nsum_smul, ← nsum_add]; apply nsum_bd; intro n hm
    have := (hv n hm).mul (hL n hm)
    have e : (rc n.e + η) * rc (supAbs n.l x0 d) = rc n.e * rc (supAbs n.l x0 d) + η * rc (supAbs n.l x0 d) := by grind
    rwa [e] at this
  have h4 := (shiftSup_bd hx (psum Nd.m ns)).2
  rw [e1, e2]
  have h5 := hrem.2; have h6 := h3.2
  simp only [ubJ, rc_add, rc_mul]
  show _ ≤ rc (shiftSup (psum Nd.m ns) x0 d).1 + rc (shiftSup (psum Nd.m ns) x0 d).2 + rc (eSum x0 d ns)
      + rc B * rc (tl q (laSum x0 d ns) (1 / (1 - q)) 1 0 ms) + _
  rw [Rat.pow_zero] at hBq
  grind

/-! ### the subintervals cover -/
theorem pick (x : α) (lo d : Rat) : ∀ n : Nat, rc lo ≤ x → x ≤ rc lo + rc d * (2 * rc (n : Rat)) → 0 < n →
    ∃ j, j < n ∧ Bd (x - rc (centre lo d j)) (rc d)
  | 0, _, _, h => absurd h (by omega)
  | n + 1, h1, h2, _ => by
    by_cases c : 0 < n ∧ x ≤ rc lo + rc d * (2 * rc (n : Rat))
    · obtain ⟨j, hj, b⟩ := pick x lo d n h1 c.2 c.1; exact ⟨j, by omega, b⟩
    · refine ⟨n, by omega, ?_⟩
      have e3 : (rc 2 : α) = 2 := (rc_int (α := α) 2).trans (Ring.intCast_ofNat 2)
      simp only [centre, rc_add, rc_mul, rc_one, e3]
      rw [rcnat_succ] at h2
      have h3 : rc lo + rc d * (2 * rc (n : Rat)) ≤ x := by
        by_cases k : 0 < n
        · have : ¬ x ≤ rc lo + rc d * (2 * rc (n : Rat)) := fun h => c ⟨k, h⟩
          grind
        · have : n = 0 := by omega
          subst this
          have : (rc ((0:Nat):Rat) : α) = 0 := rc_zero
          rw [this]; grind
      constructor <;> grind

/-- all bounds negative ⇒ one negative bound U for each x in [lo,1], up to η·Λ, uniformly in K -/
theorem ubs_sound {z : Bool} {ns : List Nd} {q B : Rat} (N : Nat) (hq : 0 ≤ q) (hq1 : q < 1) (hB : 0 ≤ B)
    {n : Nat} (hn0 : 0 < n) (hneg : ∀ u ∈ ubs z ns q B N n, u < 0) {x : α} {a : Nat → α}
    (hx : rc (if z then 0 else -1) ≤ x) (hx1 : x ≤ 1) (hn : ∀ n ∈ ns, Bd (rc n.x : α) 1)
    (ha : ∀ k, Bd (a k) (rc B * rc q ^ k)) :
    ∃ U Λ : α, U < 0 ∧ 0 ≤ Λ ∧ ∀ (K : Nat) (η : α),
      (∀ n ∈ ns, Bd (S (fun k => a k * rc n.x ^ k) K 0 - rc n.m) (rc n.e + η)) →
      S (fun k => a k * Lmon z x k) K 0 ≤ U + η * Λ := by
  let lo : Rat := if z then 0 else -1
  let d : Rat := (1 - lo) / (2 * (n : Rat))
  have hlo : lo ≤ 0 ∧ -1 ≤ lo := by show (if z then (0:Rat) else -1) ≤ 0 ∧ -1 ≤ (if z then (0:Rat) else -1); cases z <;> decide +kernel
  have hn' : (0:Rat) < 2 * (n : Rat) := by
    have : (0:Rat) < (n : Rat) := by
      rw [Rat.lt_iff]; show (0:Int) * 1 < (n:Int) * 1; omega
    grind
  have hd1 : d * (2 * (n : Rat)) = 1 - lo := Rat.div_mul_cancel (Rat.ne_of_gt hn')
  have hd : 0 ≤ d := by
    have h1 : 0 ≤ (2 * (n : Rat))⁻¹ := lle (inv_pos hn')
    show 0 ≤ (1 - lo) / (2 * (n : Rat)); rw [Rat.div_def]; exact mul_nn (by grind) h1
  have h2 : x ≤ rc lo + rc d * (2 * rc (n : Rat)) := by
    have e := congrArg (rc (α := α)) hd1
    have e3 : (rc 2 : α) = 2 := (rc_int (α := α) 2).trans (Ring.intCast_ofNat 2)
    rw [rc_mul, rc_mul, rc_sub, rc_one, e3] at e; rw [e]; grind
  obtain ⟨j, hj, b⟩ := pick x lo d n hx h2 hn0
  have hx1' : Bd x 1 := by
    have := rc_le (α := α) hlo.2; rw [rc_neg, rc_one] at this
    constructor
    · exact Std.le_trans this hx
    · exact hx1
  refine ⟨rc (ubJ ns (errs z ns N) (psum Nd.m ns) q B (centre lo d j) d), rc (laSum (centre lo d j) d ns), ?_, ?_, ?_⟩
  · have := hneg (ubJ ns (errs z ns N) (psum Nd.m ns) q B (centre lo d j) d)
      (by simp only [ubs, List.mem_map, List.mem_range]; exact ⟨j, hj, rfl⟩)
    exact rc_zero (α := α) ▸ rc_lt this
  · rw [laSum_eq]
    exact (nsum_bd (fun n _ => supAbs_bd b n.l)).nonneg
  · intro K η hv; exact ubJ_sound N K hq hq1 hB hd b hx1' hn ha hv

/-! ### convergence, inside the ordered field -/
/-- partial sums of t converge to v -/
def Lim (t : Nat → α) (v : α) : Prop := ∀ ε : α, 0 < ε → ∃ K0, ∀ K, K0 ≤ K → Bd (S t K 0 - v) ε
theorem Lim_all {ι : Type} {ns : List ι} {t : ι → Nat → α} {v : ι → α} (h : ∀ n ∈ ns, Lim (t n) (v n)) {ε : α} (he : 0 < ε) :
    ∃ K0, ∀ K, K0 ≤ K → ∀ n ∈ ns, Bd (S (t n) K 0 - v n) ε := by
  induction ns with
  | nil => exact ⟨0, fun _ _ _ hn => by cases hn⟩
  | cons m ns ih =>
    obtain ⟨K1, h1⟩ := ih (fun n hn => h n (.tail _ hn))
    obtain ⟨K2, h2⟩ := h m (.head _) ε he
    refine ⟨max K1 K2, fun K hK n hn => ?_⟩
    cases hn with
    | head => exact h2 K (by omega)
    | tail _ hn => exact h1 K (by omega) n hn
theorem le_of_eps {a b Λ : α} (hΛ : 0 ≤ Λ) (h : ∀ ε, 0 < ε → a ≤ b + ε * Λ + ε) : a ≤ b := by
  by_cases c : a ≤ b
  · exact c
  · have h1 : 0 < 2 * (Λ + 1) := by grind
    have h2 : 2 * (Λ + 1) * (2 * (Λ + 1))⁻¹ = 1 := Field.mul_inv_cancel (by grind)
    have h3 := h ((a - b) * (2 * (Λ + 1))⁻¹) (OrderedRing.mul_pos (by grind) (inv_pos h1))
    generalize (2 * (Λ + 1))⁻¹ = r at *
    have h4 : 2 * ((a - b) * r * Λ + (a - b) * r) = a - b := by
      have : 2 * ((a - b) * r * Λ + (a - b) * r) = (a - b) * (2 * (Λ + 1) * r) := by grind
      rw [this, h2, Semiring.mul_one]
    grind
theorem Lim_congr {t t' : Nat → α} {v : α} (h : ∀ k, t k = t' k) (hl : Lim t v) : Lim t' v := by
  have : t = t' := funext h
  rwa [← this]
theorem Lim_mul {t : Nat → α} {v c : α} (hc : 0 < c) (h : Lim t v) : Lim (fun k => t k * c) (v * c) := by
  intro ε he
  have hi := inv_pos hc
  have h2 : c * c⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  obtain ⟨K0, h0⟩ := h (ε * c⁻¹) (OrderedRing.mul_pos he hi)
  refine ⟨K0, fun K hK => ?_⟩
  have := (h0 K hK).mul (Bd.self (lle hc))
  rw [S_mul]
  have e1 : (S t K 0 - v) * c = S t K 0 * c - v * c := by grind
  have e2 : ε * c⁻¹ * c = ε := by grind
  rwa [e1, e2] at this
/-- dropping the first term -/
theorem Lim_tail {t : Nat → α} {v : α} (h : Lim t v) : Lim (fun k => t (k + 1)) (v - t 0) := by
  intro ε he
  obtain ⟨K0, h0⟩ := h ε he
  refine ⟨K0, fun K hK => ?_⟩
  have := h0 (K + 1) (by omega)
  simp only [S] at this
  rw [S_shift] at this
  have e : t 0 + S (fun j => t (j + 1)) K 0 - v = S (fun j => t (j + 1)) K 0 - (v - t 0) := by grind
  rwa [e] at this
/-- a series whose terms vanish after the first has the first term as limit -/
theorem Lim_first {t : Nat → α} {v : α} (h : Lim t v) (h0 : ∀ k, t (k + 1) = 0) : v = t 0 := by
  have h1 := Lim_tail h
  have z : ∀ K k, S (fun j => t (j + 1)) K k = 0 := by
    intro K; induction K with
    | zero => intro; rfl
    | succ K ih =>
      intro k
      show t (k + 1) + S (fun j => t (j + 1)) K (k + 1) = 0
      rw [h0, ih]; grind
  have key : ∀ y : α, (∀ ε, 0 < ε → y ≤ ε) → y ≤ 0 := by
    intro y hy
    by_cases c : y ≤ 0
    · exact c
    · have h2 := inv_pos (two_pos (α := α))
      have h3 : (2:α) * (2:α)⁻¹ = 1 := Field.mul_inv_cancel (by have := two_pos (α := α); grind)
      have := hy (y * (2:α)⁻¹) (OrderedRing.mul_pos (by grind) h2); grind
  have a1 := key (v - t 0) (by
    intro ε he; obtain ⟨K0, hK⟩ := h1 ε he; have := hK K0 (Nat.le_refl _); rw [z] at this; obtain ⟨_, _⟩ := this; grind)
  have a2 := key (-(v - t 0)) (by
    intro ε he; obtain ⟨K0, hK⟩ := h1 ε he; have := hK K0 (Nat.le_refl _); rw [z] at this; obtain ⟨_, _⟩ := this; grind)
  grind

/-- What the computation has to deliver for one disc: whenever |a_k| ≤ B q^k, the node series Σ a_k x_i^k converge into
    [m_i-e_i, m_i+e_i] and Σ a_k (L x^k)(x) converges to D, then D < 0; for every x in [lo,1], lo = 0 or -1. -/
def Neg (α : Type w) [Field α] [LE α] [LT α] (z : Bool) (ns : List Nd) (q B : Rat) : Prop :=
  ∀ (x D : α) (a : Nat → α) (v : Nd → α), rc (if z then 0 else -1) ≤ x → x ≤ 1 → (∀ n ∈ ns, Bd (rc n.x : α) 1) →
    (∀ k, Bd (a k) (rc B * rc q ^ k)) →
    (∀ n ∈ ns, Lim (fun k => a k * rc n.x ^ k) (v n) ∧ Bd (v n - rc n.m) (rc n.e)) →
    Lim (fun k => a k * Lmon z x k) D → D < 0

/-- limit form: node series converge into [m-e,m+e], L-series at x converges to D ⇒ D < 0 -/
theorem slope_neg {z : Bool} {ns : List Nd} {q B : Rat} (N : Nat) (hq : 0 ≤ q) (hq1 : q < 1) (hB : 0 ≤ B)
    {n : Nat} (hn0 : 0 < n) (hneg : ∀ u ∈ ubs z ns q B N n, u < 0) {x D : α} {a : Nat → α} {v : Nd → α}
    (hx : rc (if z then 0 else -1) ≤ x) (hx1 : x ≤ 1) (hn : ∀ n ∈ ns, Bd (rc n.x : α) 1)
    (ha : ∀ k, Bd (a k) (rc B * rc q ^ k))
    (hv : ∀ n ∈ ns, Lim (fun k => a k * rc n.x ^ k) (v n) ∧ Bd (v n - rc n.m) (rc n.e))
    (hD : Lim (fun k => a k * Lmon z x k) D) : D < 0 := by
  obtain ⟨U, Λ, hU, hΛ, H⟩ := ubs_sound N hq hq1 hB hn0 hneg hx hx1 hn ha
  have : D ≤ U := by
    apply le_of_eps hΛ
    intro ε he
    obtain ⟨K1, h1⟩ := Lim_all (fun n hn => (hv n hn).1) he
    obtain ⟨K2, h2⟩ := hD ε he
    have h3 := H (max K1 K2) ε (by
      intro n hn
      have := (h1 (max K1 K2) (by omega) n hn).add (hv n hn).2
      have e : ∀ a b c d : α, a - b + (b - c) = a - c := by intros; grind
      rw [e _ _ _ 0, Semiring.add_comm] at this; exact this)
    have h4 := (h2 (max K1 K2) (by omega)).1
    grind
  grind

theorem Neg_of_ubs {z : Bool} {ns : List Nd} {q B : Rat} (N : Nat) (hq : 0 ≤ q) (hq1 : q < 1) (hB : 0 ≤ B)
    {n : Nat} (hn0 : 0 < n) (hneg : ∀ u ∈ ubs z ns q B N n, u < 0) : Neg α z ns q B :=
  fun _ _ _ _ hx hx1 hn ha hv hD => slope_neg N hq hq1 hB hn0 hneg hx hx1 hn ha hv hD

theorem covers_sound : ∀ {I : List (Rat × Rat)} {x : Rat}, covers x I = true → ∀ y : α, y ≤ 1 → rc x ≤ y →
    y = rc x ∨ ∃ p ∈ I, rc p.1 ≤ y ∧ y ≤ rc p.2
  | [], x, h, y, h1, h2 => by
    simp only [covers, decide_eq_true_eq] at h
    have := rc_le (α := α) h; rw [rc_one] at this; exact .inl (by grind)
  | (a, b) :: I, x, h, y, h1, h2 => by
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    have ha := rc_le (α := α) h.1
    by_cases c : y ≤ rc b
    · exact .inr ⟨(a, b), .head _, by simp only; grind, c⟩
    · have h3 : (rc (max x b) : α) ≤ y := by
        have : max x b = x ∨ max x b = b := by grind
        cases this with
        | inl h => rw [h]; exact h2
        | inr h => rw [h]; grind
      cases covers_sound h.2 y h1 h3 with
      | inl h4 =>
        have : max x b = x ∨ max x b = b := by grind
        cases this with
        | inl h => rw [h] at h4; exact .inl h4
        | inr h => rw [h] at h4; exact .inr ⟨(a, b), .head _, by simp only; grind, by simp only; grind⟩
      | inr h4 => obtain ⟨p, hp, h5⟩ := h4; exact .inr ⟨p, .tail _ hp, h5⟩
end Cert
