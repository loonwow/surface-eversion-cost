/- The integer ends of `node` and `disc` of an earlier cell test, with soundness (METHOD B7, B8). -/
import Geo
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
namespace Cert

/-! ## Executable -/
/-- (sum of floors, number of terms): 2^22 c /((i+1)(j+1)) over the entries u^i v^j of a row with i, j even -/
def rowInt : Nat → Row → Int × Int
  | _, [] => (0, 0)
  | j, c :: cs =>
    let r := rowInt (j + 1) cs
    if cs.length % 2 = 0 ∧ j % 2 = 0 then
      (c * 2 ^ 22 / (((cs.length + 1) * (j + 1) : Nat) : Int) + r.1, 1 + r.2) else r
def polyInt : Poly → Int × Int
  | [] => (0, 0)
  | r :: rs => ((rowInt 0 r).1 + (polyInt rs).1, (rowInt 0 r).2 + (polyInt rs).2)
/-- product of two numbers of scale 2^-40, rounded up -/
def upI (a b : Int) : Int := a * b / 2 ^ 40 + 1
/-- end of `node`: from the model of F0, the bound th/2^40 of |1-g p²| and the half widths 2^-kx, 2^-ky -/
def nodeTail (f0 : T) (th kx ky : Int) : Option (Int × Int) :=
  if th < 0 ∨ th ≥ 2 ^ 38 then none else
  let lo := (polyInt f0.c).1 - f0.e * 2 ^ 22
  let hi := (polyInt f0.c).1 + (polyInt f0.c).2 + f0.e * 2 ^ 22
  let iv := 2 ^ 80 / (2 ^ 40 - th) + 1
  let kap := upI (upI iv iv) iv - 2 ^ 40
  let sh := f0.s + 20 + 2 + kx + ky
  match shiftDn lo (60 - sh), shiftDn hi (60 - sh) with
  | some lo, some hi =>
    let lo := max lo 0; let hi := hi + 1
    let ex := upI hi kap
    some (lo - ex, hi + ex)
  | _, _ => none
/-- Σ g_k r^k, all scaled 2^-40 and rounded up; rk ≥ current power of r -/
def sumUp (rr : Int) : Int → List Int → Int
  | _, [] => 0
  | rk, g :: gs => upI g rk + sumUp rr (upI rk rr) gs
/-- end of `disc`: d0, |g_k p²| (k≥1), |M_k p³| (k≥0), |p g_0|, r and a claimed root sl ≤ sqrt(l), all ·2^40 -/
def discTail (d0 : Int) (gs ms : List Int) (a rr sl : Int) : Option Int :=
  let one : Int := 2 ^ 40
  let l := one - (d0 + sumUp rr (upI one rr) gs)
  if d0 < 0 ∨ d0 ≥ 2 ^ 38 ∨ rr < 0 ∨ l ≤ 0 ∨ sl ≤ 0 ∨ sl * sl > l * one then none else
  let m := sumUp rr one ms
  let ip := upI a (2 ^ 80 / (one - d0) + 1)
  let i := upI (upI (2 ^ 80 / l + 1) (2 ^ 80 / l + 1)) (2 ^ 80 / sl + 1)
  some (upI (upI (upI m m) ip) i)

/-! ## Soundness -/
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

theorem rmul_sub (a b c : α) : a * (b - c) = a * b - a * c := by grind
/-- floor division in α -/
theorem fdiv (c : Int) {m : Int} (hm : 0 < m) :
    ((c / m : Int) : α) * m ≤ c ∧ (c : α) ≤ ((c / m : Int) : α) * m + m := by
  have h1 := cast_le (α := α) (Int.ediv_mul_le c (b := m) (by omega))
  have h2 := cast_le (α := α) (Int.le_of_lt (Int.lt_ediv_add_one_mul_self c hm))
  simp only [Ring.intCast_mul, Ring.intCast_add, Ring.intCast_one] at h1 h2
  constructor <;> grind
theorem castnn {a : Int} (h : 0 ≤ a) : (0:α) ≤ (a : α) := OrderedRing.nonneg_intCast_of_nonneg _ h
theorem p40 : (P 40 : α) * ((2 ^ 40 : Int) : α) = 1 := by rw [cast_two_pow]; exact P_mul_pow 40
theorem upI_le (a b : Int) : (P 40 * (a : α)) * (P 40 * (b : α)) ≤ P 40 * (upI a b : α) := by
  obtain ⟨_, h⟩ := fdiv (α := α) (a * b) (m := 2 ^ 40) (by decide)
  have hp := P_pos (α := α) 40
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left h (lle (OrderedRing.mul_pos hp hp))
  have h2 := p40 (α := α)
  unfold upI; rw [Ring.intCast_add, Ring.intCast_one]; rw [Ring.intCast_mul] at h1
  generalize ((2 ^ 40 : Int) : α) = N at *
  have e1 : ∀ p x y a b: α, p * p * (a * b) = p * a * (p * b) := by intros; grind
  have e2 : ∀ p x : α, p * p * (x * N + N) = p * (x + 1) * (p * N) := by intros; grind
  rw [e1 _ 0 0, e2, h2, Semiring.mul_one] at h1; exact h1
theorem upI_mul {a b : Int} {x y : α} (hx : 0 ≤ x) (hb : 0 ≤ b) (h1 : x ≤ P 40 * (a : α)) (h2 : y ≤ P 40 * (b : α)) :
    x * y ≤ P 40 * (upI a b : α) :=
  Std.le_trans (mle h1 h2 hx (mul_nn (lle (P_pos _)) (castnn hb))) (upI_le a b)
theorem upI_nn {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ upI a b := by
  have := Int.ediv_nonneg (Int.mul_nonneg ha hb) (show (0:Int) ≤ 2 ^ 40 by decide); unfold upI; omega
/-- 2^80/m + 1 is at least 2^40/(m 2^-40) -/
theorem recip {m : Int} (hm : 0 < m) : 1 ≤ P 40 * ((2 ^ 80 / m + 1 : Int) : α) * (P 40 * (m : α)) := by
  obtain ⟨_, h⟩ := fdiv (α := α) (2 ^ 80) hm
  have hp := P_pos (α := α) 40
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left h (lle (OrderedRing.mul_pos hp hp))
  have h2 := p40 (α := α)
  have h3 : ((2 ^ 80 : Int) : α) = ((2 ^ 40 : Int) : α) * ((2 ^ 40 : Int) : α) := by rw [← Ring.intCast_mul]; rfl
  rw [h3] at h1; rw [Ring.intCast_add, Ring.intCast_one]
  generalize ((2 ^ 40 : Int) : α) = N at *
  have e1 : ∀ p : α, p * p * (N * N) = p * N * (p * N) := by intros; grind
  rw [e1, h2] at h1; grind

/-- moments of u^n on [-1,1] -/
def mo (n : Nat) : α := (if n % 2 = 0 then 2 else 0) * (((n + 1 : Nat) : Int) : α)⁻¹
/-- What is used about ∫∫ over [-1,1]²: linear, monotone, and correct on monomials, on a class Sf of functions.
    (The double Riemann integral on continuous functions has these properties: paper.) -/
structure IsIntegral (Sf : (α → α → α) → Prop) (I : (α → α → α) → α) : Prop where
  add : ∀ f g, Sf f → Sf g → Sf (fun u v => f u v + g u v) ∧ I (fun u v => f u v + g u v) = I f + I g
  smul : ∀ c f, Sf f → Sf (fun u v => c * f u v) ∧ I (fun u v => c * f u v) = c * I f
  mono : ∀ f g, Sf f → Sf g → (∀ u v, Bd u 1 → Bd v 1 → f u v ≤ g u v) → I f ≤ I g
  mon : ∀ i j, Sf (fun u v => u ^ i * v ^ j) ∧ I (fun u v => u ^ i * v ^ j) = mo i * mo j

section
variable {Sf : (α → α → α) → Prop} {I : (α → α → α) → α} (hI : IsIntegral Sf I)
include hI
theorem int_zero : Sf (fun _ _ => 0) ∧ I (fun _ _ => 0) = 0 := by
  have h := hI.smul 0 _ (hI.mon 0 0).1
  have e : (fun u v : α => 0 * (u ^ 0 * v ^ 0)) = fun _ _ => 0 := by funext u v; grind
  rw [e] at h; refine ⟨h.1, by rw [h.2]; grind⟩
theorem int_one : Sf (fun _ _ => 1) ∧ I (fun _ _ => 1) = 4 := by
  have h := hI.mon 0 0
  have e : (fun u v : α => u ^ 0 * v ^ 0) = fun _ _ => 1 := by funext u v; simp only [Semiring.pow_zero]; grind
  have m : (mo 0 : α) = 2 := by
    have h1 : (((0 + 1 : Nat) : Int) : α) = 1 := Ring.intCast_one
    unfold mo; rw [h1, Field.inv_one]; simp only [Nat.zero_mod, ite_true]; grind
  rw [e, m] at h; exact ⟨h.1, by rw [h.2]; grind⟩
theorem two20 : (2:α) ^ 22 = 4 * 2 ^ 20 := by grind
/-- exact integration of one row -/
theorem rowInt_sound : ∀ (r : Row) (j : Nat), Sf (fun u v => v ^ j * H u v r) ∧
    ((rowInt j r).1 : α) ≤ I (fun u v => v ^ j * H u v r) * 2 ^ 20 ∧
    I (fun u v => v ^ j * H u v r) * 2 ^ 20 ≤ ((rowInt j r).1 : α) + ((rowInt j r).2 : α)
  | [], j => by
    have e : (fun u v : α => v ^ j * H u v []) = fun _ _ => 0 := by funext u v; simp only [H]; grind
    rw [e, (int_zero hI).2]
    simp only [rowInt, Ring.intCast_zero]
    exact ⟨(int_zero hI).1, by grind, by grind⟩
  | c :: cs, j => by
    obtain ⟨s1, l1, u1⟩ := rowInt_sound cs (j + 1)
    obtain ⟨m1, m2⟩ := hI.mon cs.length j
    obtain ⟨c1, c2⟩ := hI.smul (c : α) _ m1
    obtain ⟨a1, a2⟩ := hI.add _ _ c1 s1
    have e : (fun u v : α => v ^ j * H u v (c :: cs)) = fun u v => (c : α) * (u ^ cs.length * v ^ j) + v ^ (j + 1) * H u v cs := by
      funext u v; simp only [H, Semiring.pow_succ]; grind
    rw [e, a2, c2, m2]
    refine ⟨a1, ?_⟩
    simp only [rowInt]
    split
    · rename_i hp
      have q0 : (0:Int) < (((cs.length + 1) * (j + 1) : Nat) : Int) := by
        exact Int.natCast_pos.mpr (Nat.mul_pos (Nat.succ_pos cs.length) (Nat.succ_pos j))
      obtain ⟨f1, f2⟩ := fdiv (α := α) (c * 2 ^ 22) q0
      have q1 : (0:α) < _ := OrderedRing.pos_intCast_of_pos _ q0
      have ea : (((cs.length + 1) * (j + 1) : Nat) : Int) = ((cs.length + 1 : Nat) : Int) * ((j + 1 : Nat) : Int) := Int.natCast_mul _ _
      have i1 : (((cs.length + 1 : Nat) : Int) : α) * (((cs.length + 1 : Nat) : Int) : α)⁻¹ = 1 :=
        Field.mul_inv_cancel (by have : (0:α) < (((cs.length + 1 : Nat) : Int) : α) := OrderedRing.pos_intCast_of_pos _ (by omega); grind)
      have i2 : (((j + 1 : Nat) : Int) : α) * (((j + 1 : Nat) : Int) : α)⁻¹ = 1 :=
        Field.mul_inv_cancel (by have : (0:α) < (((j + 1 : Nat) : Int) : α) := OrderedRing.pos_intCast_of_pos _ (by omega); grind)
      rw [Ring.intCast_mul, cast_two_pow] at f1 f2
      simp only [mo, hp.1, hp.2, ite_true, Ring.intCast_add, Ring.intCast_one]
      generalize ((c * 2 ^ 22 / (((cs.length + 1) * (j + 1) : Nat) : Int) : Int) : α) = Fl at *
      rw [ea, Ring.intCast_mul] at f1 f2 q1
      generalize (((cs.length + 1 : Nat) : Int) : α) = A at *
      generalize (((j + 1 : Nat) : Int) : α) = B at *
      have t22 := two20 (α := α) hI
      have key : (c : α) * (2 * A⁻¹ * (2 * B⁻¹)) * 2 ^ 20 * (A * B) = c * 2 ^ 22 := by
        rw [t22]
        have : ∀ c A B Ai Bi z : α, c * (2 * Ai * (2 * Bi)) * z * (A * B) = c * (4 * z) * (A * Ai) * (B * Bi) := by intros; grind
        rw [this, i1, i2]; grind
      have g1 : Fl ≤ (c : α) * (2 * A⁻¹ * (2 * B⁻¹)) * 2 ^ 20 := le_of_mul_le (c := A * B) (by rw [key]; exact f1) q1
      have g2 : (c : α) * (2 * A⁻¹ * (2 * B⁻¹)) * 2 ^ 20 ≤ Fl + 1 := le_of_mul_le (c := A * B) (by rw [key]; grind) q1
      constructor <;> grind
    · rename_i hp
      have : (mo cs.length * mo j : α) = 0 := by
        unfold mo
        by_cases h1 : cs.length % 2 = 0
        · have h2 : ¬ j % 2 = 0 := fun h => hp ⟨h1, h⟩
          simp only [h2, ite_false]; grind
        · simp only [h1, ite_false]; grind
      rw [this]; constructor <;> grind
theorem polyInt_sound : ∀ a : Poly, Sf (fun u v => ev u v a) ∧
    ((polyInt a).1 : α) ≤ I (fun u v => ev u v a) * 2 ^ 20 ∧
    I (fun u v => ev u v a) * 2 ^ 20 ≤ ((polyInt a).1 : α) + ((polyInt a).2 : α)
  | [] => by
    have e : (fun u v : α => ev u v []) = fun _ _ => 0 := rfl
    rw [e, (int_zero hI).2]; simp only [polyInt, Ring.intCast_zero]
    exact ⟨(int_zero hI).1, by grind, by grind⟩
  | r :: rs => by
    obtain ⟨s1, l1, u1⟩ := rowInt_sound hI r 0
    obtain ⟨s2, l2, u2⟩ := polyInt_sound rs
    have e0 : (fun u v : α => v ^ 0 * H u v r) = fun u v => H u v r := by funext u v; rw [Semiring.pow_zero, Semiring.one_mul]
    rw [e0] at s1 l1 u1
    obtain ⟨a1, a2⟩ := hI.add _ _ s1 s2
    have e : (fun u v : α => ev u v (r :: rs)) = fun u v => H u v r + ev u v rs := rfl
    rw [e, a2]; simp only [polyInt, Ring.intCast_add]
    exact ⟨a1, by grind, by grind⟩
/-- exact integral of a model with its error: 2^(s+20)·∫f lies in [lo - 2^22 e, hi + 2^22 e] -/
theorem int_model {t : T} {f : α → α → α} (hf : Sf f) (h : ∀ u v, Bd u 1 → Bd v 1 → Enc u v t (f u v)) :
    P (t.s + 20) * (((polyInt t.c).1 - t.e * 2 ^ 22 : Int) : α) ≤ I f ∧
    I f ≤ P (t.s + 20) * (((polyInt t.c).1 + (polyInt t.c).2 + t.e * 2 ^ 22 : Int) : α) := by
  obtain ⟨s1, l1, u1⟩ := polyInt_sound hI t.c
  obtain ⟨o1, o2⟩ := int_one hI
  obtain ⟨a1, a2⟩ := hI.smul (P t.s) _ s1
  obtain ⟨b1, b2⟩ := hI.smul (P t.s * (t.e : α)) _ o1
  obtain ⟨b3, b4⟩ := hI.smul (-(P t.s * (t.e : α))) _ o1
  obtain ⟨c1, c2⟩ := hI.add _ _ a1 b1
  obtain ⟨d1, d2⟩ := hI.add _ _ a1 b3
  have h1 := hI.mono _ _ hf c1 (by intro u v hu hv; have := (h u v hu hv).2; grind)
  have h2 := hI.mono _ _ d1 hf (by intro u v hu hv; have := (h u v hu hv).1; grind)
  rw [c2, a2, b2, o2] at h1; rw [d2, a2, b4, o2] at h2
  have hp := lle (P_pos (α := α) (t.s + 20))
  have k1 := OrderedRing.mul_le_mul_of_nonneg_left l1 hp
  have k2 := OrderedRing.mul_le_mul_of_nonneg_left u1 hp
  have h20 := P_mul_pow (α := α) 20
  have e20 : (P (((20:Nat)):Int) : α) = P 20 := rfl
  rw [e20] at h20
  have e22 := two20 (α := α) hI
  simp only [Ring.intCast_add, Ring.intCast_sub, Ring.intCast_mul, cast_two_pow] at *
  rw [P_add] at *; rw [e22]
  generalize I (fun u v => ev u v t.c) = J at *
  generalize (P t.s : α) = p at *; generalize (P 20 : α) = p2 at *; generalize (2:α) ^ 20 = N at *
  have e1 : p * p2 * (J * N) = p * J := by have : p * p2 * (J * N) = p * J * (p2 * N) := by grind
                                           rw [this, h20, Semiring.mul_one]
  have e2 : ∀ e : α, p * p2 * (e * (4 * N)) = p * e * 4 := by
    intro e; have : p * p2 * (e * (4 * N)) = p * e * 4 * (p2 * N) := by grind
    rw [this, h20, Semiring.mul_one]
  rw [e1] at k1 k2
  constructor
  · rw [rmul_sub, e2]; grind
  · rw [Semiring.left_distrib, Semiring.left_distrib, e2]; rw [Semiring.left_distrib] at k2; grind

theorem shiftDn_upper {x k y : Int} (h : shiftDn x k = some y) : (x : α) * P (-k) ≤ (y : α) + 1 := by
  unfold shiftDn at h
  split at h
  · split at h
    · cases h
    · rename_i hk _; cases h
      have : (-k) = -((k.toNat : Nat) : Int) := by omega
      rw [this, P_neg_nat, Ring.intCast_mul, cast_two_pow]; grind
  · rename_i hk; cases h
    obtain ⟨_, f2⟩ := floor_cast (α := α) x (-k).toNat
    have h0 := P_nat_pos (α := α) (-k).toNat
    have h1 := P_mul_pow (α := α) (-k).toNat
    have : ((-k).toNat : Int) = -k := by omega
    rw [this] at h0 h1
    have h3 := OrderedRing.mul_le_mul_of_nonneg_right f2 (lle h0)
    generalize (P (-k) : α) = p at *
    generalize (2:α) ^ (-k).toNat = N at *
    have e1 : ∀ x y : α, (x - N * y) * p = x * p - (p * N) * y := by intros; grind
    have e2 : N * p = 1 := by grind
    rw [e1, h1, e2] at h3; grind

/-- METHOD B7 for one cell. f0 models F0 = (M p²)² p, |1-g p²| ≤ th/2^40, p > 0, G = g^(5/2), 4 F G = M².
    Then the cell integral 2^-kx 2^-ky ∫∫F lies in 2^-60 [lo, hi]. -/
theorem nodeTail_sound {f0 : T} {th kx ky lo hi : Int} {F g p M G : α → α → α} (hSF : Sf F)
    (hS0 : Sf fun u v => (M u v * (p u v * p u v)) * (M u v * (p u v * p u v)) * p u v)
    (h0 : ∀ u v, Bd u 1 → Bd v 1 → Enc u v f0 ((M u v * (p u v * p u v)) * (M u v * (p u v * p u v)) * p u v))
    (hp : ∀ u v, Bd u 1 → Bd v 1 → 0 < p u v)
    (ht : ∀ u v, Bd u 1 → Bd v 1 → Bd (1 - g u v * (p u v * p u v)) (P 40 * (th : α)))
    (hG : ∀ u v, Bd u 1 → Bd v 1 → 0 < G u v ∧ G u v * G u v = g u v ^ 5 ∧ 4 * F u v * G u v = M u v * M u v)
    (hr : nodeTail f0 th kx ky = some (lo, hi)) :
    P 60 * (lo : α) ≤ P (kx + ky) * I F ∧ P (kx + ky) * I F ≤ P 60 * (hi : α) := by
  unfold nodeTail at hr
  split at hr
  · cases hr
  · rename_i hth
    simp only at hr
    split at hr
    · rename_i lo1 hi1 hl hh
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have pp := P_pos (α := α) 40
      have p1 := p40 (α := α)
      have hd : P 40 * (th : α) < 1 := by
        have h1 : (th : α) < ((2 ^ 40 : Int) : α) := cast_lt (by omega)
        have := OrderedRing.mul_lt_mul_of_pos_left h1 pp; rwa [p1] at this
      have hd0 : (0:α) ≤ P 40 * (th : α) := mul_nn (lle pp) (castnn (by omega))
      have hc := recip (α := α) (m := 2 ^ 40 - th) (by omega)
      generalize hiv : (2 ^ 80 / (2 ^ 40 - th) + 1 : Int) = iv at *
      have hiv0 : 0 ≤ iv := by
        have := Int.ediv_nonneg (show (0:Int) ≤ 2 ^ 80 by decide) (show 0 ≤ 2 ^ 40 - th by omega); omega
      have hc' : 1 ≤ P 40 * (iv : α) * (1 - P 40 * (th : α)) := by
        have : P 40 * ((2 ^ 40 - th : Int) : α) = 1 - P 40 * (th : α) := by rw [Ring.intCast_sub, rmul_sub, p1]
        rwa [this] at hc
      have hivp : (0:α) ≤ P 40 * (iv : α) := mul_nn (lle pp) (castnn hiv0)
      -- kap ≥ c³ - 1
      have kk := upI_mul (mul_nn hivp hivp) hiv0 (upI_mul hivp hiv0 (Std.le_refl _) (Std.le_refl _)) (Std.le_refl (P 40 * (iv : α)))
      have hkap : P 40 * (iv : α) * (P 40 * (iv : α)) * (P 40 * (iv : α)) - 1 ≤ P 40 * ((upI (upI iv iv) iv - 2 ^ 40 : Int) : α) := by
        rw [Ring.intCast_sub, rmul_sub, p1]; grind
      have hkap0 : 0 ≤ upI (upI iv iv) iv - 2 ^ 40 := by
        -- c ≥ 1
        have c1 : 1 ≤ P 40 * (iv : α) := by
          have := OrderedRing.mul_le_mul_of_nonneg_left (show 1 - P 40 * (th : α) ≤ 1 by grind) hivp
          rw [Semiring.mul_one] at this; exact Std.le_trans hc' this
        have c2 := mle c1 c1 (by grind) hivp
        have c3 := mle c2 c1 (by grind) hivp
        have c4 : 0 ≤ P 40 * ((upI (upI iv iv) iv - 2 ^ 40 : Int) : α) := by grind
        by_cases q : 0 ≤ upI (upI iv iv) iv - 2 ^ 40
        · exact q
        · have q1 : ((upI (upI iv iv) iv - 2 ^ 40 : Int) : α) < ((0:Int) : α) := cast_lt (by omega)
          rw [Ring.intCast_zero] at q1
          have := OrderedRing.mul_pos pp (show 0 < -((upI (upI iv iv) iv - 2 ^ 40 : Int) : α) by grind); grind
      generalize (upI (upI iv iv) iv - 2 ^ 40 : Int) = kap at *
      have kp : (0:α) ≤ P 40 * (kap : α) := mul_nn (lle pp) (castnn hkap0)
      -- pointwise relative error, integrated
      let F0 : α → α → α := fun u v => (M u v * (p u v * p u v)) * (M u v * (p u v * p u v)) * p u v
      have rel : ∀ u v, Bd u 1 → Bd v 1 → 0 ≤ F0 u v ∧ Bd (4 * F u v - F0 u v) (P 40 * (kap : α) * F0 u v) := by
        intro u v hu hv
        obtain ⟨g1, g2, g3⟩ := hG u v hu hv
        obtain ⟨r1, r2⟩ := integrand_rel (hp u v hu hv) (ht u v hu hv) hd hc' g1 g2 g3
        exact ⟨r1, r2.mono (OrderedRing.mul_le_mul_of_nonneg_right hkap r1)⟩
      obtain ⟨z1, z2⟩ := int_zero hI
      have I0 : 0 ≤ I F0 := by have := hI.mono _ _ z1 hS0 (fun u v hu hv => (rel u v hu hv).1); rwa [z2] at this
      obtain ⟨a1, a2⟩ := hI.smul 4 _ hSF
      obtain ⟨b1, b2⟩ := hI.smul (1 + P 40 * (kap : α)) _ hS0
      obtain ⟨b3, b4⟩ := hI.smul (1 - P 40 * (kap : α)) _ hS0
      have u1 := hI.mono _ _ a1 b1 (by intro u v hu hv; have := (rel u v hu hv).2.2; show _ ≤ (1 + P 40 * (kap : α)) * F0 u v; grind)
      have u2 := hI.mono _ _ b3 a1 (by intro u v hu hv; have := (rel u v hu hv).2.1; show (1 - P 40 * (kap : α)) * F0 u v ≤ _; grind)
      rw [a2, b2] at u1; rw [a2, b4] at u2
      obtain ⟨m1, m2⟩ := int_model hI hS0 h0
      have d1 := shiftDn_sound (α := α) hl
      have d2 := shiftDn_upper (α := α) hI hh
      -- scales: Z = P(kx+ky) P 2 I F0
      have hZ := lle (OrderedRing.mul_pos (P_pos (α := α) (kx + ky)) (P_pos (α := α) 2))
      have n1 := OrderedRing.mul_le_mul_of_nonneg_left m1 hZ
      have n2 := OrderedRing.mul_le_mul_of_nonneg_left m2 hZ
      have p60 := P_pos (α := α) 60
      have es : (P (kx + ky) * P 2 * P (f0.s + 20) : α) = P 60 * P (-(60 - (f0.s + 20 + 2 + kx + ky))) := by
        rw [← P_add, ← P_add, ← P_add]; congr 1; omega
      have ass : ∀ a b c : α, a * (b * c) = a * b * c := by intros; grind
      rw [ass, es] at n1 n2
      have d1' := OrderedRing.mul_le_mul_of_nonneg_left d1 (lle p60)
      have d2' := OrderedRing.mul_le_mul_of_nonneg_left d2 (lle p60)
      have hP2 : (P 2 : α) * 4 = 1 := by
        have := P_mul_pow (α := α) 2
        have e : (P ((2:Nat):Int) : α) = P 2 := rfl
        rw [e] at this; have e4 : (2:α) ^ 2 = 4 := by grind
        rwa [e4] at this
      let Z : α := P (kx + ky) * P 2 * I F0
      have hZ0 : 0 ≤ Z := mul_nn hZ I0
      have hZhi : Z ≤ P 60 * ((hi1 + 1 : Int) : α) := by
        rw [Ring.intCast_add, Ring.intCast_one]; show P (kx + ky) * P 2 * I _ ≤ _; grind
      have hZlo : P 60 * (lo1 : α) ≤ Z := by show _ ≤ P (kx + ky) * P 2 * I _; grind
      have hZlo' : P 60 * ((max lo1 0 : Int) : α) ≤ Z := by
        by_cases q : 0 ≤ lo1
        · rw [show max lo1 0 = lo1 by omega]; exact hZlo
        · rw [show max lo1 0 = 0 by omega, Ring.intCast_zero]; grind
      -- ex
      have hex : P 40 * (kap : α) * Z ≤ P 60 * (upI (hi1 + 1) kap : α) := by
        have t1 := OrderedRing.mul_le_mul_of_nonneg_left hZhi kp
        have t2 := OrderedRing.mul_le_mul_of_nonneg_left (upI_le (α := α) (hi1 + 1) kap) (lle p60)
        -- cancel P 40
        have : P 40 * (kap : α) * (P 60 * ((hi1 + 1 : Int) : α)) ≤ P 60 * (upI (hi1 + 1) kap : α) := by
          apply le_of_mul_le _ pp; grind
        exact Std.le_trans t1 this
      have hA : P (kx + ky) * I F = P (kx + ky) * P 2 * (4 * I F) := by
        have : P (kx + ky) * P 2 * (4 * I F) = P (kx + ky) * I F * (P 2 * 4) := by grind
        rw [this, hP2, Semiring.mul_one]
      have v1 := OrderedRing.mul_le_mul_of_nonneg_left u1 hZ
      have v2 := OrderedRing.mul_le_mul_of_nonneg_left u2 hZ
      have w1 : P (kx + ky) * I F ≤ Z + P 40 * (kap : α) * Z := by
        rw [hA]; refine Std.le_trans v1 ?_; show _ ≤ P (kx + ky) * P 2 * I F0 + _ * (P (kx + ky) * P 2 * I F0); grind
      have w2 : Z - P 40 * (kap : α) * Z ≤ P (kx + ky) * I F := by
        rw [hA]; refine Std.le_trans ?_ v2; show P (kx + ky) * P 2 * I F0 - _ * (P (kx + ky) * P 2 * I F0) ≤ _; grind
      rw [Ring.intCast_sub, Ring.intCast_add, rmul_sub, Semiring.left_distrib]
      constructor <;> grind
    · cases hr
end

/-! ### disc -/
theorem sumUp_nn {rr : Int} (hr : 0 ≤ rr) : ∀ (gs : List Int) (rk : Int), 0 ≤ rk → (∀ g ∈ gs, 0 ≤ g) → 0 ≤ sumUp rr rk gs
  | [], _, _, _ => by simp [sumUp]
  | g :: gs, rk, h, H => by
    have := upI_nn (H g (.head _)) h
    have := sumUp_nn hr gs (upI rk rr) (upI_nn h hr) (fun g hg => H g (.tail _ hg))
    simp only [sumUp]; omega
theorem sumUp_sound {rr : Int} {r : α} (hr0 : 0 ≤ r) (hrr : 0 ≤ rr) (hr : r ≤ P 40 * (rr : α)) :
    ∀ (gs : List Int) (rk : Int) (ρ : α), 0 ≤ rk → 0 ≤ ρ → ρ ≤ P 40 * (rk : α) → (∀ g ∈ gs, 0 ≤ g) →
      rsum r (gs.map fun g : Int => P 40 * (g : α)) * ρ ≤ P 40 * (sumUp rr rk gs : α)
  | [], _, _, _, _, _, _ => by simp only [List.map_nil, rsum, sumUp, Ring.intCast_zero]; grind
  | g :: gs, rk, ρ, hk, h0, h, H => by
    have hg : (0:α) ≤ P 40 * (g : α) := mul_nn (lle (P_pos _)) (castnn (H g (.head _)))
    have h1 := upI_mul hg hk (Std.le_refl _) h
    have h2 := sumUp_sound hr0 hrr hr gs (upI rk rr) (ρ * r) (upI_nn hk hrr) (mul_nn h0 hr0) (upI_mul h0 hrr h hr) (fun g hg => H g (.tail _ hg))
    simp only [List.map_cons, rsum, sumUp, Ring.intCast_add]; grind
open Cx in
/-- METHOD B8 for one point of a cell and one complex x with |x| ≤ r. gc, mc are the real coefficients g_k, M_k at that
    point; the integers bound g_k p², M_k p³, p g_0. If `discTail` returns X, then g(x) ≠ 0 and every F with
    4F·S = M², S² = g⁵ satisfies |4F| ≤ X 2^-40. -/
theorem discTail_sound {d0 a rr sl X : Int} {gs ms : List Int} {p r g0 : α} {gc mc : List α} {x S F4 : Cx α}
    (hp : 0 < p) (hx : x.Le r) (hr : r ≤ P 40 * (rr : α)) (gn : ∀ g ∈ gs, 0 ≤ g) (mn : ∀ g ∈ ms, 0 ≤ g) (ha0 : 0 ≤ a)
    (h0 : Bd (1 - g0 * (p * p)) (P 40 * (d0 : α)))
    (hg : All2 (gc.map (· * (p * p))) (gs.map fun g : Int => P 40 * (g : α)))
    (hm : All2 (mc.map (· * (p * p * p))) (ms.map fun g : Int => P 40 * (g : α)))
    (ha : p * g0 ≤ P 40 * (a : α))
    (hS : S.mul S = (cev (g0 :: gc) x).mul ((cev (g0 :: gc) x).mul ((cev (g0 :: gc) x).mul ((cev (g0 :: gc) x).mul (cev (g0 :: gc) x)))))
    (hF : F4.mul S = (cev mc x).mul (cev mc x))
    (hX : discTail d0 gs ms a rr sl = some X) :
    (cev (g0 :: gc) x).N ≠ 0 ∧ F4.Le (P 40 * (X : α)) := by
  unfold discTail at hX
  simp only at hX
  split at hX
  · cases hX
  · rename_i hc
    simp only [_root_.not_or, Int.not_lt, Int.not_le, ge_iff_le, gt_iff_lt] at hc
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
    cases hX
    have pp := P_pos (α := α) 40
    have p1 := p40 (α := α)
    have hr0 := hx.1
    -- scaling a real-coefficient polynomial by a real constant
    have scal : ∀ (k : α) (l : List α), cev (l.map (· * k)) x = (ofR k).mul (cev l x) := by
      intro k l
      induction l with
      | nil => simp only [List.map_nil, cev, ofR, Cx.mul]; congr 1 <;> grind
      | cons b l ih => simp only [List.map_cons, cev]; rw [ih]; simp only [ofR, Cx.mul, Cx.add]; congr 1 <;> grind
    have rk0 : 0 ≤ upI (2 ^ 40) rr := upI_nn (by decide) c3
    have rk1 : r ≤ P 40 * (upI (2 ^ 40) rr : α) := by
      have := upI_mul (x := 1) (y := r) (a := 2 ^ 40) (b := rr) (lle OrderedRing.zero_lt_one) c3 (by rw [p1]; exact Std.le_refl _) hr
      rwa [Semiring.one_mul] at this
    have gsum := sumUp_sound hr0 c3 hr gs _ r rk0 hr0 rk1 gn
    have msum := sumUp_sound hr0 c3 hr ms (2 ^ 40) 1 (by decide) (lle OrderedRing.zero_lt_one) (by rw [p1]; exact Std.le_refl _) mn
    rw [Semiring.mul_one] at msum
    generalize hl : (2 ^ 40 - (d0 + sumUp rr (upI (2 ^ 40) rr) gs) : Int) = l at *
    have al : P 40 * (l : α) = 1 - (P 40 * (d0 : α) + P 40 * (sumUp rr (upI (2 ^ 40) rr) gs : α)) := by
      rw [← hl, Ring.intCast_sub, Ring.intCast_add, rmul_sub, p1]; grind
    have hlp : (0:α) < P 40 * (l : α) := OrderedRing.mul_pos pp (OrderedRing.pos_intCast_of_pos _ c4)
    have hGG : P 40 * (d0 : α) + r * rsum r (gs.map fun g : Int => P 40 * (g : α)) < 1 := by grind
    have hw0 : Bd (g0 * (p * p) - 1) (P 40 * (d0 : α)) := by
      have := h0.neg; have e : -(1 - g0 * (p * p)) = g0 * (p * p) - 1 := by grind
      rwa [e] at this
    obtain ⟨l1, l2, l3⟩ := disc_nonzero hx hw0 hg hGG
    have ew : cev (g0 * (p * p) :: gc.map (· * (p * p))) x = (ofR (p * p)).mul (cev (g0 :: gc) x) := scal (p * p) (g0 :: gc)
    rw [ew] at l3
    have hll : P 40 * (l : α) ≤ 1 - (P 40 * (d0 : α) + r * rsum r (gs.map fun g : Int => P 40 * (g : α))) := by rw [al]; grind
    have l4 : P 40 * (l : α) * (P 40 * (l : α)) ≤ ((ofR (p * p)).mul (cev (g0 :: gc) x)).N :=
      Std.le_trans (mle hll hll (lle hlp) (lle l1)) l3
    refine ⟨disc_g_ne rfl hlp l4, ?_⟩
    have hM : ((ofR (p * p * p)).mul (cev mc x)).Le (P 40 * (sumUp rr (2 ^ 40) ms : α)) := by
      have := cev_bd hx hm; rw [scal] at this
      exact ⟨Std.le_trans this.1 msum, Std.le_trans this.2 (mle msum msum this.1 (Std.le_trans this.1 msum))⟩
    -- ip
    have hd1 : P 40 * (d0 : α) < 1 := by
      have h1 : (d0 : α) < ((2 ^ 40 : Int) : α) := cast_lt (by omega)
      have := OrderedRing.mul_lt_mul_of_pos_left h1 pp; rwa [p1] at this
    have rd := recip (α := α) (m := 2 ^ 40 - d0) (by omega)
    have e1 : P 40 * ((2 ^ 40 - d0 : Int) : α) = 1 - P 40 * (d0 : α) := by rw [Ring.intCast_sub, rmul_sub, p1]
    rw [e1] at rd
    have dvn : ∀ m : Int, 0 < m → 0 ≤ (2 ^ 80 / m + 1 : Int) := by
      intro m hm; have := Int.ediv_nonneg (show (0:Int) ≤ 2 ^ 80 by decide) (Int.le_of_lt hm); omega
    have aa : (0:α) ≤ P 40 * (a : α) := mul_nn (lle pp) (castnn ha0)
    have hip : P 40 * (a : α) ≤ P 40 * (upI a (2 ^ 80 / (2 ^ 40 - d0) + 1) : α) * (1 - P 40 * (d0 : α)) := by
      have t1 := OrderedRing.mul_le_mul_of_nonneg_right (upI_le (α := α) a (2 ^ 80 / (2 ^ 40 - d0) + 1)) (show 0 ≤ 1 - P 40 * (d0 : α) by grind)
      have t2 := OrderedRing.mul_le_mul_of_nonneg_left rd aa
      grind
    have ip0 := upI_nn ha0 (dvn (2 ^ 40 - d0) (by omega))
    -- i
    have rl := recip (α := α) c4
    have rs := recip (α := α) c5
    have i10 := dvn l c4; have i20 := dvn sl c5
    generalize (2 ^ 80 / l + 1 : Int) = L at *
    generalize (2 ^ 80 / sl + 1 : Int) = K at *
    generalize (upI a (2 ^ 80 / (2 ^ 40 - d0) + 1) : Int) = ip at *
    have aL : (0:α) ≤ P 40 * (L : α) := mul_nn (lle pp) (castnn i10)
    have aK : (0:α) ≤ P 40 * (K : α) := mul_nn (lle pp) (castnn i20)
    have hsl : (0:α) < P 40 * (sl : α) := OrderedRing.mul_pos pp (OrderedRing.pos_intCast_of_pos _ c5)
    have hsl2 : P 40 * (sl : α) * (P 40 * (sl : α)) ≤ P 40 * (l : α) := by
      have h1 := cast_le (α := α) c6
      rw [Ring.intCast_mul, Ring.intCast_mul] at h1
      have h2 := OrderedRing.mul_le_mul_of_nonneg_left h1 (lle (OrderedRing.mul_pos pp pp))
      generalize ((2 ^ 40 : Int) : α) = N at *
      have e : ∀ q : α, P 40 * P 40 * (q * N) = P 40 * q * (P 40 * N) := by intros; grind
      rw [e, p1] at h2; grind
    have hii := upI_mul (mul_nn aL aL) i20 (upI_mul aL i10 (Std.le_refl _) (Std.le_refl _)) (Std.le_refl (P 40 * (K : α)))
    have i0 := upI_nn (upI_nn i10 i10) i20
    have hi1 : 1 ≤ P 40 * (upI (upI L L) K : α) * (P 40 * (l : α) * (P 40 * (l : α))) * (P 40 * (sl : α)) := by
      have a1 := mle rl rl (by grind) (mul_nn aL (lle hlp))
      have a2 := mle a1 rs (by grind) (mul_nn aK (lle hsl))
      have a3 := OrderedRing.mul_le_mul_of_nonneg_right hii (lle (OrderedRing.mul_pos (OrderedRing.mul_pos hlp hlp) hsl))
      grind
    have b := disc_bound hp hlp hS hF l4 hM hd1 (show 1 - P 40 * (d0 : α) ≤ g0 * (p * p) by have := h0.2; grind)
      ha hip hsl hsl2 (mul_nn (lle pp) (castnn i0)) hi1
    have m0 : 0 ≤ sumUp rr (2 ^ 40) ms := sumUp_nn c3 ms _ (by decide) mn
    generalize (upI (upI L L) K : Int) = i at *
    generalize (sumUp rr (2 ^ 40) ms : Int) = m at *
    have am : (0:α) ≤ P 40 * (m : α) := mul_nn (lle pp) (castnn m0)
    have aip : (0:α) ≤ P 40 * (ip : α) := mul_nn (lle pp) (castnn ip0)
    have f1 := upI_mul am m0 (Std.le_refl _) (Std.le_refl (P 40 * (m : α)))
    have f2 := upI_mul (mul_nn am am) ip0 f1 (Std.le_refl (P 40 * (ip : α)))
    have f3 := upI_mul (mul_nn (mul_nn am am) aip) i0 f2 (Std.le_refl (P 40 * (i : α)))
    exact ⟨Std.le_trans b.1 f3, Std.le_trans b.2 (mle f3 f3 b.1 (Std.le_trans b.1 f3))⟩
end Cert
