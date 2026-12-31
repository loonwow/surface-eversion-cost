/- Coefficient lists packed into one whole number, 128 bits for each coefficient. -/
import Base
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-- 2^128, the size of one slot -/
local notation "𝔹" => 340282366920938463463374607431768211456
/-- 2^114, added to every signed coefficient -/
local notation "ℍ" => 20769187434139310514121985316880384

/-! ## signed lists -/
def pk : List Int → Int
  | [] => 0
  | a :: l => a + 𝔹 * pk l
def abL : List Int → Nat
  | [] => 0
  | a :: l => a.natAbs + abL l
def evl (w : Nat → α) : Nat → List Int → α
  | _, [] => 0
  | n, a :: l => (a : α) * w n + evl w (n + 1) l
/-- entries at positions that are not kept are 0 -/
def Sp (kp : Nat → Bool) : Nat → List Int → Prop
  | _, [] => True
  | n, a :: l => (kp n = false → a = 0) ∧ Sp kp (n + 1) l
def smL (x : Int) (l : List Int) : List Int := l.map (x * ·)
def adL : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: adL a b
def cvL : List Int → List Int → List Int
  | [], _ => []
  | x :: a, b => adL (smL x b) (0 :: cvL a b)

theorem pk_sm (x : Int) : ∀ l, pk (smL x l) = x * pk l
  | [] => by show (0:Int) = x * 0; grind
  | a :: l => by have := pk_sm x l; show x * a + 𝔹 * pk (smL x l) = x * (a + 𝔹 * pk l); rw [this]; grind
theorem pk_ad : ∀ a b, pk (adL a b) = pk a + pk b
  | [], b => by unfold adL; show _ = (0:Int) + _; omega
  | x :: a, [] => by unfold adL; show _ = _ + (0:Int); omega
  | x :: a, y :: b => by have := pk_ad a b; unfold adL; show x + y + 𝔹 * pk (adL a b) = (x + 𝔹 * pk a) + (y + 𝔹 * pk b); omega
theorem pk_cv : ∀ a b, pk (cvL a b) = pk a * pk b
  | [], b => by show (0:Int) = 0 * _; omega
  | x :: a, b => by
    unfold cvL; rw [pk_ad, pk_sm]; show x * pk b + (0 + 𝔹 * pk (cvL a b)) = (x + 𝔹 * pk a) * pk b; rw [pk_cv a b]; grind
theorem ab_sm (x : Int) : ∀ l, abL (smL x l) = x.natAbs * abL l
  | [] => rfl
  | a :: l => by have := ab_sm x l; show (x * a).natAbs + abL (smL x l) = _ * (_ + _); rw [this, Int.natAbs_mul, Nat.mul_add]
theorem ab_ad : ∀ a b, abL (adL a b) ≤ abL a + abL b
  | [], b => by unfold adL; show _ ≤ 0 + _; omega
  | x :: a, [] => by unfold adL; omega
  | x :: a, y :: b => by have := ab_ad a b; unfold adL; show (x + y).natAbs + abL (adL a b) ≤ (x.natAbs + abL a) + (y.natAbs + abL b); omega
theorem ab_cv : ∀ a b, abL (cvL a b) ≤ abL a * abL b
  | [], b => by unfold cvL; exact Nat.zero_le _
  | x :: a, b => by
    unfold cvL; have h := ab_ad (smL x b) (0 :: cvL a b); have h2 := ab_cv a b
    rw [ab_sm] at h
    have e : abL (0 :: cvL a b) = abL (cvL a b) := by show (0:Int).natAbs + _ = _; omega
    rw [e] at h; show _ ≤ (x.natAbs + abL a) * abL b; rw [Nat.add_mul]; omega
theorem len_ad : ∀ a b, (adL a b).length = max a.length b.length
  | [], b => by unfold adL; simp
  | x :: a, [] => by unfold adL; simp
  | x :: a, y :: b => by unfold adL; simp only [List.length_cons]; rw [len_ad]; omega
theorem len_sm (x : Int) (l) : (smL x l).length = l.length := by unfold smL; simp
theorem len_cv : ∀ a b, (cvL a b).length ≤ a.length + b.length
  | [], b => by unfold cvL; simp
  | x :: a, b => by unfold cvL; rw [len_ad, len_sm]; have := len_cv a b; simp only [List.length_cons]; omega
section
variable (w : Nat → α)
theorem ev_sm (x : Int) : ∀ n l, evl w n (smL x l) = (x : α) * evl w n l
  | _, [] => by show (0:α) = _ * 0; grind
  | n, a :: l => by
    have := ev_sm x (n + 1) l; show ((x * a : Int) : α) * w n + evl w (n + 1) (smL x l) = (x:α) * ((a:α) * w n + evl w (n + 1) l)
    rw [this, Ring.intCast_mul]; grind
theorem ev_ad : ∀ n a b, evl w n (adL a b) = evl w n a + evl w n b
  | n, [], b => by unfold adL; show _ = (0:α) + _; grind
  | n, x :: a, [] => by unfold adL; show _ = _ + (0:α); grind
  | n, x :: a, y :: b => by
    have := ev_ad (n + 1) a b; unfold adL
    show ((x + y : Int) : α) * w n + evl w (n + 1) (adL a b) = ((x:α) * w n + evl w (n + 1) a) + ((y:α) * w n + evl w (n + 1) b)
    rw [this, Ring.intCast_add]; grind
variable {kp : Nat → Bool}
theorem ev_shift (hw : ∀ i j, kp i = true → kp j = true → w (i + j) = w i * w j) {n : Nat} (hn : kp n = true) :
    ∀ m l, Sp kp m l → evl w (n + m) l = w n * evl w m l
  | _, [], _ => by show (0:α) = _ * 0; grind
  | m, a :: l, h => by
    have ih := ev_shift hw hn (m + 1) l h.2
    show (a:α) * w (n + m) + evl w (n + m + 1) l = w n * ((a:α) * w m + evl w (m + 1) l)
    rw [show n + m + 1 = n + (m + 1) by omega, ih]
    cases hm : kp m with
    | true => rw [hw n m hn hm]; grind
    | false => rw [h.1 hm, Ring.intCast_zero]; grind
theorem ev_cv (hw : ∀ i j, kp i = true → kp j = true → w (i + j) = w i * w j) {b : List Int} (hb : Sp kp 0 b) :
    ∀ n a, Sp kp n a → evl w n (cvL a b) = evl w n a * evl w 0 b
  | _, [], _ => by show (0:α) = 0 * _; grind
  | n, x :: a, h => by
    have ih := ev_cv hw hb (n + 1) a h.2
    unfold cvL; rw [ev_ad, ev_sm]
    show (x:α) * evl w n b + (((0:Int):α) * w n + evl w (n + 1) (cvL a b)) = ((x:α) * w n + evl w (n + 1) a) * evl w 0 b
    rw [ih, Ring.intCast_zero]
    cases hn : kp n with
    | true => have := ev_shift w hw hn 0 b hb; rw [Nat.add_zero] at this; rw [this]; grind
    | false => rw [h.1 hn, Ring.intCast_zero]; grind
theorem ev_bd (hw : ∀ i, Bd (w i) 1) : ∀ n l, Bd (evl w n l) (nc (abL l))
  | _, [] => by show Bd (0:α) (nc 0); rw [nc_zero]; exact Bd.zero
  | n, a :: l => by
    show Bd (_ + _) (nc (a.natAbs + abL l)); rw [nc_add]
    have := ((cast_abs (α := α) a).mul (hw n)).add (ev_bd hw (n + 1) l); exact this.mono (by unfold nc; grind)
end
theorem sp_ad {kp : Nat → Bool} : ∀ n a b, Sp kp n a → Sp kp n b → Sp kp n (adL a b)
  | n, [], b, _, h => by unfold adL; exact h
  | n, x :: a, [], h, _ => by unfold adL; exact h
  | n, x :: a, y :: b, h, k => by unfold adL; exact ⟨fun q => by rw [h.1 q, k.1 q]; rfl, sp_ad (n + 1) a b h.2 k.2⟩
theorem sp_sm {kp : Nat → Bool} (x : Int) : ∀ n l, Sp kp n l → Sp kp n (smL x l)
  | _, [], _ => trivial
  | n, a :: l, h => ⟨fun q => by show x * a = 0; rw [h.1 q]; omega, sp_sm x (n + 1) l h.2⟩
/-- zeros at the end -/
def zs (n : Nat) : List Int := List.replicate n 0
theorem zs_all (n : Nat) : ∀ x ∈ zs n, x = 0 := fun x h => (List.mem_replicate.mp h).2
theorem pk_z {z : List Int} (h : ∀ x ∈ z, x = 0) : ∀ l, pk (l ++ z) = pk l
  | [] => by
    show pk z = 0
    induction z with
    | nil => rfl
    | cons a z ih => show a + 𝔹 * pk z = 0; rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), h a (List.mem_cons_self ..)]; rfl
  | a :: l => by show a + 𝔹 * pk (l ++ z) = _; rw [pk_z h l]; rfl
theorem ab_z {z : List Int} (h : ∀ x ∈ z, x = 0) : ∀ l, abL (l ++ z) = abL l
  | [] => by
    show abL z = 0
    induction z with
    | nil => rfl
    | cons a z ih => show a.natAbs + abL z = 0; rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), h a (List.mem_cons_self ..)]; rfl
  | a :: l => by show a.natAbs + abL (l ++ z) = _; rw [ab_z h l]; rfl
theorem ev_z (w : Nat → α) {z : List Int} (h : ∀ x ∈ z, x = 0) : ∀ n l, evl w n (l ++ z) = evl w n l
  | n, [] => by
    show evl w n z = 0
    induction z generalizing n with
    | nil => rfl
    | cons a z ih =>
      show (a:α) * w n + evl w (n + 1) z = 0
      rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), h a (List.mem_cons_self ..), Ring.intCast_zero]; grind
  | n, a :: l => by show (a:α) * w n + evl w (n + 1) (l ++ z) = _; rw [ev_z w h (n + 1) l]; rfl
/-- small coefficients are determined by the packed number -/
theorem pk_inj : ∀ {a b : List Int}, a.length = b.length → abL a ≤ ℍ → abL b ≤ ℍ → pk a = pk b → a = b
  | [], [], _, _, _, _ => rfl
  | x :: a, y :: b, hl, ha, hb, h => by
    have h' : x + 𝔹 * pk a = y + 𝔹 * pk b := h
    have ha' : x.natAbs + abL a ≤ ℍ := ha
    have hb' : y.natAbs + abL b ≤ ℍ := hb
    have e : pk a = pk b := by omega
    have e2 : x = y := by omega
    rw [e2, pk_inj (by simpa using hl) (by omega) (by omega) e]

/-! ## natural numbers -/
def pn : List Nat → Nat
  | [] => 0
  | a :: l => a + 𝔹 * pn l
theorem land_step {x m y k : Nat} (hx : x < 𝔹) (hm : m < 𝔹) : (x + 𝔹 * y) &&& (m + 𝔹 * k) = (x &&& m) + 𝔹 * (y &&& k) := by
  have h1 := Nat.and_mod_two_pow (a := x + 𝔹 * y) (b := m + 𝔹 * k) (n := 128)
  have h2 := Nat.and_div_two_pow (a := x + 𝔹 * y) (b := m + 𝔹 * k) (n := 128)
  rw [show (2:Nat) ^ 128 = 𝔹 by decide] at h1 h2
  rw [show (x + 𝔹 * y) % 𝔹 = x by omega, show (m + 𝔹 * k) % 𝔹 = m by omega] at h1
  rw [show (x + 𝔹 * y) / 𝔹 = y by omega, show (m + 𝔹 * k) / 𝔹 = k by omega] at h2
  omega
section
universe z
variable {β : Type z}
theorem pn_land {f g : β → Nat} : ∀ {L : List β}, (∀ x ∈ L, f x < 𝔹) → (∀ x ∈ L, g x < 𝔹) →
    pn (L.map f) &&& pn (L.map g) = pn (L.map fun x => f x &&& g x)
  | [], _, _ => by show 0 &&& 0 = 0; decide
  | a :: L, h, k => by
    show (f a + 𝔹 * pn (L.map f)) &&& (g a + 𝔹 * pn (L.map g)) = (f a &&& g a) + 𝔹 * pn _
    rw [land_step (h a (List.mem_cons_self ..)) (k a (List.mem_cons_self ..)),
      pn_land (fun x hx => h x (List.mem_cons_of_mem _ hx)) (fun x hx => k x (List.mem_cons_of_mem _ hx))]
theorem pn_add (f g : β → Nat) : ∀ L : List β, pn (L.map f) + pn (L.map g) = pn (L.map fun x => f x + g x)
  | [] => rfl
  | a :: L => by have := pn_add f g L; show (f a + 𝔹 * pn (L.map f)) + (g a + 𝔹 * pn (L.map g)) = (f a + g a) + 𝔹 * pn _; omega
theorem pn_mul (k : Nat) (f : β → Nat) : ∀ L : List β, k * pn (L.map f) = pn (L.map fun x => k * f x)
  | [] => rfl
  | a :: L => by have := pn_mul k f L; show k * (f a + 𝔹 * pn (L.map f)) = k * f a + 𝔹 * pn _; rw [← this]; grind
theorem pn_congr {f g : β → Nat} : ∀ {L : List β}, (∀ x ∈ L, f x = g x) → pn (L.map f) = pn (L.map g)
  | [], _ => rfl
  | a :: L, h => by
    show f a + 𝔹 * pn (L.map f) = g a + 𝔹 * pn (L.map g)
    rw [h a (List.mem_cons_self ..), pn_congr (fun x hx => h x (List.mem_cons_of_mem _ hx))]
theorem pn_pk (f : β → Nat) (g : β → Int) (c : Nat) (d : β → Nat) : ∀ {L : List β}, (∀ x ∈ L, (f x : Int) = g x + d x) →
    ((pn (L.map f) : Nat) : Int) = pk (L.map g) + (pn (L.map d) : Nat)
  | [], _ => rfl
  | a :: L, h => by
    have h1 := h a (List.mem_cons_self ..)
    have := pn_pk f g c d (fun x hx => h x (List.mem_cons_of_mem _ hx))
    show ((f a + 𝔹 * pn (L.map f) : Nat) : Int) = (g a + 𝔹 * pk (L.map g)) + ((d a + 𝔹 * pn (L.map d) : Nat) : Int); omega
def sN : List Nat → Nat
  | [] => 0
  | a :: l => a + sN l
end
/-- the digit sum is the remainder modulo 2^128 - 1 -/
theorem pn_mod (l : List Nat) (h : sN l < 𝔹 - 1) : pn l % (𝔹 - 1) = sN l := by
  have : ∀ l, ∃ q, pn l = sN l + (𝔹 - 1) * q := by
    intro l; induction l with
    | nil => exact ⟨0, rfl⟩
    | cons a l ih => obtain ⟨q, hq⟩ := ih; refine ⟨pn l + q, ?_⟩; show a + 𝔹 * pn l = a + sN l + _; omega
  obtain ⟨q, hq⟩ := this l
  rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
theorem pn_digit : ∀ (l : List Nat) (i : Nat), (∀ x ∈ l, x < 𝔹) → pn l / 𝔹 ^ i % 𝔹 = l.getD i 0
  | [], i, _ => by show 0 / _ % _ = _; simp
  | a :: l, 0, h => by have := h a (List.mem_cons_self ..); show (a + 𝔹 * pn l) / 1 % 𝔹 = a; omega
  | a :: l, i + 1, h => by
    have h1 := h a (List.mem_cons_self ..)
    have := pn_digit l i (fun x hx => h x (List.mem_cons_of_mem _ hx))
    show (a + 𝔹 * pn l) / 𝔹 ^ (i + 1) % 𝔹 = l.getD i 0
    rw [Nat.pow_succ, Nat.mul_comm (𝔹 ^ i) 𝔹, ← Nat.div_div_eq_div_mul, show (a + 𝔹 * pn l) / 𝔹 = pn l by omega]; exact this
end Cert
