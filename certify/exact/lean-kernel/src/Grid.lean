/- Part P: what sections 4-6 of FOUR-SHEETS.md use from the geometry, on a finite grid. (AI-written, not read by a person.)
   `Grid`: the facts (P1)-(P7); `grid`: a `Data` gives a `Grid`. After that only `Grid` is used.
   No range conditions: outside of 0 ≤ k ≤ 2K, 0 ≤ t ≤ T, 0 ≤ b ≤ B, 0 ≤ l ≤ m everything is cut off, so all facts hold for all integers and `Slow` in all cubes.
   (P1)-(P7) are the fields of `Grid`. Do not unfold U or F.
   COORDINATES: x = X u = (u 0, u 2), y = Y u = (u 1, u 3), z = Z u = (u 4, u 6), w = W u = (u 5, u 7), t = u 8, b = u 9, b' = u 10, l = u 11.   PS = [X, Y, Z, W].
   LENGTHS: G.len l; l is the length of coordinate 11 (1 in 4.4 and 5.3, G.m in 5.5). Base point: zb b.
   FUNCTIONS: G.f i : V → Int is the sign of the real function G.gf i:  0-2 al, 3-5 be, 6-8 ka, 9 e, 10 ψ, 11 e', 12 ψ'. The lists of FOUR-SHEETS.md are lists of numbers, `I.map G.f`.
   MASKS: mu (d ≥ ρ/2), nr (d < ρ/8), mm = μ(x,y) μ(z,w); values 0, 1.

   For 4 and 5.1-5.3 :
     inv1, inv2, invt   the exchanges as `Inv`, for any list of directions; the rest by `decide`; zb_1, zb_2, zb_t.
     rel1, rel2, relt   the table as `Rel`, signs e1, e2, et; under tau i becomes ti i. relt joins `sl 9 0` and `sl 9 G.B`. mm_ne: where mm ≠ 0 the points are different in the whole cube.
     f_same1, f_same2, mm_s1, mm_s2, mm_tau; nr goes over by `rfl`. flip: `Flip`. sym2: `Sym2`.
     faces, face_b      `Face` for i < 9 and for b (9).   const_mm, const_ka: `Const`.
     S1m, S2            the support facts. S2 gives a `Cross`: near masks constant (nzx ...), no point near two others (`one`, for the six cases of 5.2), b not at an end.
     sl_box, box_dead   the ends of a homotopy.
   For 5.4-5.6:
     hal, hbe, hka, hde the functions of 5.5 (hbe uses hal); hg_sl: they are a-slow, also in l; hg_0, hg_1: their values at l = 0 and l = m; hg_c with Fam.sign: `Fam`.
     Take any signs with `IsSign G.a`; then `support h (G.hg_sl c).1 ..` gives |g| ≤ 2a. al_far, nf, up, d_a, cc_eq, ze_bd, bt_mono, sm for the estimates. jump: a mask is constant.
   For 5.7, 5.8, 6:
     Pf, Tf, F_sl, U_sl, d_sl   slowness for any moving points and times (Pf.co, Pf.cst, Pf.mk; two steps in p are allowed), with Sl.add, Sl.sub, Sl.mul ...
     Fam, Fam.per, Fam.pole     faces for any list of points; can_p, can_k, can_add, op_op, rf_c.   nf, pair: (P4) and S1 at one point.   face07: x, y, z, w.
     xpos, xneg, xn, x3n, yn, y3n, pos, U_mid, U_low, ref, anti, F0, F1: (P1)-(P3). G.rf, G.op: reflected and opposite point.   O, Ot: order and ties.
   NAMES: inside `namespace Sheets.Grid` write Coch.up and Coch.set for the steps (G.up is (P5)), and open `Coch hiding d`. -/
import Push
import OddEnd
open Lean Lean.Grind Std Spec Energy
open Cert hiding dot lin
open Plane
universe w
namespace Sheets
open Coch hiding d
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-! ## Fractions of a length -/
/-- i cut off to 0 ≤ i ≤ N, and divided by N -/
def ci (N : Nat) (i : Int) : Int := if i ≤ 0 then 0 else if N ≤ i then N else i
def fr (N : Nat) (i : Int) : α := (ci N i : α) * ((N : Int) : α)⁻¹
section
variable {N : Nat} (h : 1 ≤ N)
include h
theorem Npos : (0:α) < ((N : Int) : α) := OrderedRing.pos_intCast_of_pos _ (by omega)
theorem Ninv : (0:α) < ((N : Int) : α)⁻¹ := inv_pos (Npos h)
theorem fr_0 {i : Int} (k : i ≤ 0) : (fr N i : α) = 0 := by unfold fr ci; rw [ite_eq_left k, Ring.intCast_zero]; grind
theorem fr_1 {i : Int} (k : (N : Int) ≤ i) : (fr N i : α) = 1 := by unfold fr ci; rw [ite_eq_right (by omega), ite_eq_left k]; exact inv1 (Npos h)
theorem fr_01 (i) : 0 ≤ (fr N i : α) ∧ (fr N i : α) ≤ 1 := by
  have a : (0:α) ≤ ci N i := castnn (by unfold ci; grind); have b : (ci N i : α) ≤ ((N : Int) : α) := cast_le (by unfold ci; grind)
  have := mul_nn a (lle (Ninv (α := α) h)); have := mul_nn (show (0:α) ≤ ((N : Int) : α) - ci N i by grind) (lle (Ninv (α := α) h)); have := inv1 (Npos (α := α) h)
  unfold fr; constructor <;> grind
theorem fr_mono {i j : Int} (k : i ≤ j) : (fr N i : α) ≤ fr N j := by
  have a : (ci N i : α) ≤ ci N j := cast_le (by unfold ci; grind)
  have := mul_nn (show (0:α) ≤ (ci N j : α) - ci N i by grind) (lle (Ninv (α := α) h)); unfold fr; grind
theorem fr_step {i j : Int} (a : i ≤ j + 1) (b : j ≤ i + 1) : Bd (fr N i - fr N j : α) ((N : Int) : α)⁻¹ := by
  have : ∀ {i j : Int}, i ≤ j + 1 → (ci N i : α) ≤ ci N j + 1 := fun {i j} k => by
    have : ((ci N i : Int) : α) ≤ ((ci N j + 1 : Int) : α) := cast_le (by unfold ci; grind)
    rwa [Ring.intCast_add, Ring.intCast_one] at this
  have p := mul_nn (show (0:α) ≤ (ci N j : α) + 1 - ci N i by have := this a; grind) (lle (Ninv (α := α) h))
  have q := mul_nn (show (0:α) ≤ (ci N i : α) + 1 - ci N j by have := this b; grind) (lle (Ninv (α := α) h))
  unfold fr; constructor <;> grind
theorem fr_ref (i : Int) : (fr N (N - i) : α) = 1 - fr N i := by
  have := inv1 (Npos (α := α) h)
  unfold fr; rw [show ci N (N - i) = N - ci N i by unfold ci; grind, Ring.intCast_sub]; grind
theorem fr_in {i : Int} (a : 0 ≤ i) (b : i ≤ N) : (fr N i : α) = (i : α) * ((N : Int) : α)⁻¹ := by unfold fr; rw [show ci N i = i by unfold ci; grind]
end
theorem fr_half {K : Nat} (h : 1 ≤ K) (k : Int) : (fr (2 * K) k : α) < 1/2 ↔ k < K := by
  have o := OrderedRing.zero_lt_one (R := α); have h2 : 1 ≤ 2 * K := by omega
  have i := inv1 (Npos (α := α) h2); have p := Ninv (α := α) h2
  have e : (((2 * K : Nat) : Int) : α) = 2 * ((K : Int) : α) := by rw [show ((2 * K : Nat) : Int) = 2 * (K : Int) by omega, Ring.intCast_mul]; grind
  rw [e] at i p
  have m : (fr (2 * K) (K : Int) : α) = 1/2 := by rw [fr_in h2 (by omega) (by omega), e]; grind
  constructor
  · intro a; refine Classical.byContradiction fun n => ?_; have := fr_mono (α := α) h2 (show (K : Int) ≤ k by omega); grind
  · intro a; by_cases c : k ≤ 0
    · rw [fr_0 h2 c]; grind
    rw [fr_in h2 (by omega) (by omega), e]; have := OrderedRing.mul_pos (show (0:α) < ((K : Int) : α) - (k : α) by have := cast_lt (α := α) a; grind) p; grind
theorem arch (H : Complete α) {x : α} (hx : 0 < x) : ∃ N : Nat, 1 ≤ N ∧ 2 * ((N : Int) : α)⁻¹ ≤ x := by
  have o := OrderedRing.zero_lt_one (R := α)
  obtain ⟨n, a, b⟩ := floor H (4 * x⁻¹); have ip := inv_pos hx; have i := inv1 hx
  have : (0:α) < ((n + 1 : Int) : α) := by rw [Ring.intCast_add, Ring.intCast_one]; grind
  have : 0 < n + 1 := OrderedRing.lt_of_intCast_lt_intCast (R := α) _ _ (by rw [Ring.intCast_zero]; exact this)
  refine ⟨(n + 1).toNat, by omega, ?_⟩
  rw [show (((n + 1).toNat : Nat) : Int) = n + 1 by omega, Ring.intCast_add, Ring.intCast_one]
  have j := inv1 (show (0:α) < (n:α) + 1 by grind); have jp := inv_pos (show (0:α) < (n:α) + 1 by grind)
  have := mul_nn (mul_nn (show 0 ≤ (n : α) + 1 - 2 * x⁻¹ by grind) (lle jp)) (lle hx)
  generalize ((n:α) + 1)⁻¹ = J at *; rw [show ((n:α) + 1 - 2 * x⁻¹) * J * x = (n + 1) * J * x - 2 * (x * x⁻¹) * J by grind, i, j] at this; grind

/-! ## The structure -/
/-- grid points (k, p) of the sphere: 0 ≤ k ≤ 2K, p has period 4n. Outside of 0 ≤ k ≤ 2K everything is cut off, so that nothing below needs a range. -/
abbrev Gp := Int × Int
/-- the canonical index -/
def can (K n : Nat) (x : Gp) : Gp := if x.1 ≤ 0 then (0, 0) else if 2 * K ≤ x.1 then (2 * K, 0) else (x.1, x.2 % (4 * n))
/-- neighbours. (Two steps in p, because of the point (2K - j, p + s) of 6.1.) -/
def nb (x y : Gp) : Prop := (x.1 ≤ y.1 + 1 ∧ y.1 ≤ x.1 + 1) ∧ x.2 ≤ y.2 + 2 ∧ y.2 ≤ x.2 + 2
/-- (P1)-(P7). U x is the point x of the unit sphere, F t b x the pushed surface. K, n, T, B, m: mesh. e: change in one step; a: bound of the changes of all real functions. -/
structure Grid (α : Type w) [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] where
  (K n T B m : Nat)
  (ρ ε C a e M : α)
  (U : Gp → Vec α)
  (F : Int → α → Gp → Vec α)
  K1 : 1 ≤ K
  n1 : 1 ≤ n
  T1 : 1 ≤ T
  B1 : 1 ≤ B
  m1 : 1 ≤ m
  ρ0 : 0 < ρ
  ρ1 : ρ ≤ 1/10
  ε0 : 0 < ε
  ε1 : ε ≤ ρ / 10
  C1 : 1 ≤ C
  a0 : 0 < a
  tiny : 1000000 * C ^ 3 * a ≤ ε * ρ ^ 2
  e0 : 0 < e
  ea : 400 * C * e ≤ a
  /-- (P1) -/
  Uc : ∀ {x y}, can K n x = can K n y → U x = U y
  Fc : ∀ {x y}, can K n x = can K n y → ∀ t b, F t b x = F t b y
  ref : ∀ k p, U (2 * K - k, p) = (fun | 0 => U (k, p) 0 | 1 => U (k, p) 1 | 2 => -U (k, p) 2)
  anti : ∀ k p i, U (2 * K - k, p + 2 * n) i = -U (k, p) i
  unit : ∀ x, dot (U x) (U x) = 1
  pos : ∀ k p, 0 < U (k, p) 2 ↔ k < K
  /-- (P2) -/
  xpos : ∀ k p : Int, 0 < k → k < 2 * K → (0 ≤ p ∧ p < n) ∨ (3 * n < p ∧ p ≤ 4 * n) → 0 < U (k, p) 0
  xneg : ∀ k p : Int, 0 < k → k < 2 * K → n < p → p < 3 * n → U (k, p) 0 < 0
  xn : ∀ k, U (k, n) 0 = 0
  x3n : ∀ k, U (k, 3 * n) 0 = 0
  yn : U (K, n) 1 = 1
  y3n : U (K, 3 * n) 1 = -1
  /-- (P3) -/
  F1 : ∀ b x c, F T b x c = (1 + b) * U x c
  F0 : ∀ b x c, F 0 b x c = -((1 - b) * U x c)
  /-- (P4) -/
  low : ∀ t b b' x y r, Bd b (4 * ε) → Bd b' (4 * ε) → ds (U x) (U y) ≤ ρ → ds (F t b x) (F t b' y) ≤ r → ds (U x) (U y) ≤ C * r ∧ Bd (b - b') (C * r)
  /-- (P5) -/
  up : ∀ t b b' x y r, Bd b 1 → Bd b' 1 → Bd (b - b') r → ds (F t b x) (F t b' y) ≤ C * (ds (U x) (U y) + r)
  /-- (P6) -/
  quad : ∀ t b1 b2 b3 b4 x1 x2 x3 x4, Bd b1 (4 * ε) → Bd b2 (4 * ε) → Bd b3 (4 * ε) → Bd b4 (4 * ε) →
    ρ / 4 ≤ ds (U x1) (U x2) → ρ / 4 ≤ ds (U x1) (U x3) → ρ / 4 ≤ ds (U x1) (U x4) → ρ / 4 ≤ ds (U x2) (U x3) → ρ / 4 ≤ ds (U x2) (U x4) → ρ / 4 ≤ ds (U x3) (U x4) →
    ¬(ds (F t b1 x1) (F t b2 x2) ≤ 100 * a ∧ ds (F t b1 x1) (F t b3 x3) ≤ 100 * a ∧ ds (F t b1 x1) (F t b4 x4) ≤ 100 * a)
  /-- (P7), the mesh; for the other functions see `gf_sl`, `hg_sl` -/
  Us : ∀ {x y}, nb x y → ds (U x) (U y) ≤ e
  Fs : ∀ {t t' : Int} {b x y}, t ≤ t' + 1 → t' ≤ t + 1 → Bd b 1 → nb x y → ds (F t b x) (F t' b y) ≤ e
  Be : 2 * ((B : Int) : α)⁻¹ ≤ e
  Fm : ∀ t b x c, Bd b 1 → Bd (F t b x c) M
  me : (M + 1) * ((m : Int) : α)⁻¹ ≤ e

section
variable (H : Complete α)
include H
theorem U_per' (k p : α) (z : Int) : U (k, p + 4 * (z : α)) = U (k, p) := by
  have s : ∀ z : Int, U (k, p + 4 * ((z + 1 : Int) : α)) = U (k, p + 4 * (z : α)) := fun z => by
    rw [Ring.intCast_add, Ring.intCast_one, show p + 4 * ((z:α) + 1) = p + 4 * z + 4 by grind, U_per H]
  have t : ∀ n : Nat, U (k, p + 4 * (((n : Int) : Int) : α)) = U (k, p) ∧ U (k, p + 4 * ((-(n : Int) : Int) : α)) = U (k, p) := fun n => by
    have z : p + 4 * ((0 : Int) : α) = p := by rw [Ring.intCast_zero]; grind
    induction n with
    | zero => exact ⟨by rw [show ((0 : Nat) : Int) = 0 from rfl, z], by rw [show -((0 : Nat) : Int) = 0 from rfl, z]⟩
    | succ n i => exact ⟨by rw [show ((n + 1 : Nat) : Int) = n + 1 by omega, s, i.1], by rw [← s, show -((n + 1 : Nat) : Int) + 1 = -n by omega, i.2]⟩
  rcases (show z = (z.natAbs : Int) ∨ z = -(z.natAbs : Int) by omega) with e | e
  · rw [e]; exact (t _).1
  · rw [e]; exact (t _).2
/-- p/n -/
theorem U_can {K n : Nat} (hK : 1 ≤ K) (hn : 1 ≤ n) {x y : Gp} (h : can K n x = can K n y) :
    U ((fr (2 * K) x.1 : α), (x.2 : α) * ((n : Int) : α)⁻¹) = U (fr (2 * K) y.1, (y.2 : α) * ((n : Int) : α)⁻¹) := by
  have h2 : 1 ≤ 2 * K := by omega
  have P : ∀ p p' : α, U (0, p) = U (0, p') ∧ U (1, p) = U (1, p') := fun p p' => ⟨by rw [(U_pole H p).1, (U_pole H p').1], by rw [(U_pole H p).2, (U_pole H p').2]⟩
  unfold can at h
  by_cases a : x.1 ≤ 0
  · have b : y.1 ≤ 0 := by grind
    rw [fr_0 h2 a, fr_0 h2 b]; exact (P _ _).1
  by_cases a' : 2 * (K : Int) ≤ x.1
  · have b : 2 * (K : Int) ≤ y.1 := by grind
    rw [fr_1 h2 (by omega), fr_1 h2 (by omega)]; exact (P _ _).2
  have b : x.1 = y.1 ∧ x.2 % (4 * n) = y.2 % (4 * n) := by grind
  have c := Int.emod_add_mul_ediv x.2 (4 * n); have d := Int.emod_add_mul_ediv y.2 (4 * n)
  have q : x.2 = y.2 + 4 * n * (x.2 / (4 * n) - y.2 / (4 * n)) := by rw [Int.mul_sub]; omega
  generalize x.2 / (4 * n) - y.2 / (4 * n) = z at q
  have i := inv1 (Npos (α := α) hn)
  rw [b.1, q, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_mul, ← U_per' H _ ((y.2 : α) * _) z, show ((4 : Int) : α) = 4 from Ring.intCast_ofNat 4]; congr 2; clear H h c d; generalize ((n : Int) : α) = N at *; generalize (z : α) = Z; generalize (y.2 : α) = Y; grind
omit H in
theorem q_x {p : α} (a : 0 ≤ p) (b : p ≤ 2) : ∃ I, 0 < I ∧ (q p).1 = 2 * (1 - p) * I ∧ (p = 1 → (q p).2 = 1) := by
  have o := OrderedRing.zero_lt_one (R := α); have := OrderedRing.sq_nonneg (a := 1 - p)
  rw [q_01 a b]; refine ⟨_, inv_pos (show 0 < 1 + (1 - p) ^ 2 by grind), rfl, ?_⟩
  rintro rfl; have := inv1 (show (0:α) < 1 + (1 - 1) ^ 2 by grind); unfold half; dsimp only; grind
/-- the sign of the first coordinate -/
theorem U_x {k p : α} (k0 : 0 < k) (k1 : k < 1) (p0 : 0 ≤ p) (p4 : p ≤ 4) :
    ∃ I, 0 < I ∧ ((p ≤ 2 ∧ U (k, p) 0 = (1 - p) * I) ∨ (2 ≤ p ∧ U (k, p) 0 = (p - 3) * I)) := by
  have g := OrderedRing.mul_pos (OrderedRing.mul_pos k0 (show 0 < 1 - k by grind)) (den k).2.2; have e := (U_eq H k p).1; rw [e]
  generalize (k * k + (1 - k) * (1 - k))⁻¹ = D at *; clear e
  by_cases h : p ≤ 2
  · obtain ⟨I, i, e, _⟩ := q_x p0 h; have := OrderedRing.mul_pos g i; exact ⟨4 * (k * (1 - k) * D * I), by grind, .inl ⟨h, by rw [e]; grind⟩⟩
  · obtain ⟨I, i, e, _⟩ := q_x (p := p - 2) (by grind) (by grind); have := OrderedRing.mul_pos g i
    have f := q_2 H (p - 2); rw [show p - 2 + 2 = p by grind] at f
    exact ⟨4 * (k * (1 - k) * D * I), by grind, .inr ⟨by grind, by rw [f]; dsimp only; rw [e]; grind⟩⟩
theorem U_y : U ((1/2 : α), 1) 1 = 1 := by
  obtain ⟨_, _, _, e⟩ := q_x (p := (1:α)) (by grind) (by grind); have f := (U_eq H (1/2) 1).2.1; have d := (den (1/2 : α)).1
  rw [f, e rfl]; grind

/-! ## `Data` gives a `Grid` -/
theorem grid (D : Data α) : Nonempty (Grid α) := by
  have o := OrderedRing.zero_lt_one (R := α); have r0 := D.ρ0; have r1 := D.ρ1; have e0 := D.ε0; have e1 := D.ε1; have c1 := D.C1; have h0 := D.η0
  have rr := OrderedRing.mul_pos e0 (pow_ps r0 2)
  obtain ⟨a1, a10, a2⟩ := small (show 0 ≤ 1000000 * D.C ^ 3 by have := pow_ps (show 0 < D.C by grind) 3; grind) rr
  obtain ⟨a, a0, l1, l2⟩ := min2 a10 h0
  have tiny : 1000000 * D.C ^ 3 * a ≤ D.ε * D.ρ ^ 2 :=
    Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left l1 (show 0 ≤ 1000000 * D.C ^ 3 by have := pow_ps (show 0 < D.C by grind) 3; grind)) a2
  obtain ⟨e, e0', ea⟩ := small (show 0 ≤ 400 * D.C by grind) a0
  obtain ⟨δ, d0, sl⟩ := D.slow e e0'
  obtain ⟨δ', d0', m1, m2⟩ := min2 d0 e0'
  obtain ⟨n, n1, hn⟩ := arch H d0'
  have T0 := Ninv (α := α) n1
  let M : α := 2 + ((n : Int) : α) * e
  have M0 : 2 ≤ M := by have := mul_nn (lle (Npos (α := α) n1)) (lle e0'); grind
  obtain ⟨x, x0, hx⟩ := small (show 0 ≤ M + 1 by grind) e0'
  obtain ⟨m, k1, hm⟩ := arch H x0
  have i1 := inv1 (Npos (α := α) n1)
  have n2 : 1 ≤ 2 * n := by omega
  have n2i : (((2 * n : Nat) : Int) : α)⁻¹ ≤ ((n : Int) : α)⁻¹ := (inv_le (Npos (α := α) n1) (cast_le (by omega))).2
  let pt : Gp → α × α := fun x => (fr (2 * n) x.1, (x.2 : α) * ((n : Int) : α)⁻¹)
  let tm : Int → α := fun t => 2 * fr n t - 1
  have tb : ∀ t, Bd (tm t) 1 := fun t => by have := fr_01 (α := α) n1 t; constructor <;> grind
  have ks : ∀ k : Int, (fr (2 * n) (2 * n - k) : α) = 1 - fr (2 * n) k := fun k => by have := fr_ref (α := α) n2 k; rw [← this]; congr 1
  have pr : ∀ z : Int, ((z * n : Int) : α) * ((n : Int) : α)⁻¹ = z := fun z => by rw [Ring.intCast_mul]; grind
  have c0 := fun {x y} => U_can H (α := α) n1 n1 (x := x) (y := y)
  have step : ∀ x y, nb x y → Bd ((pt x).1 - (pt y).1) δ ∧ Bd ((pt x).2 - (pt y).2) δ := fun x y h => by
    refine ⟨(fr_step n2 h.1.1 h.1.2).mono (by grind), ?_⟩
    have p : (x.2 : α) ≤ y.2 + 2 := by have := cast_le (α := α) h.2.1; rwa [Ring.intCast_add, show ((2 : Int) : α) = 2 from Ring.intCast_ofNat 2] at this
    have q : (y.2 : α) ≤ x.2 + 2 := by have := cast_le (α := α) h.2.2; rwa [Ring.intCast_add, show ((2 : Int) : α) = 2 from Ring.intCast_ofNat 2] at this
    have := mul_nn (show 0 ≤ (y.2 : α) + 2 - x.2 by grind) (lle T0); have := mul_nn (show 0 ≤ (x.2 : α) + 2 - y.2 by grind) (lle T0)
    dsimp only [pt]; constructor <;> grind
  have FF : ∀ {t t' : Int} {b x y}, t ≤ t' + 1 → t' ≤ t + 1 → Bd b 1 → nb x y → ds (D.F (tm t) b (pt x)) (D.F (tm t') b (pt y)) ≤ e := fun {t t' b x y} h k hb g => by
    have s := step x y g; have := fr_step (α := α) n1 h k
    exact (sl _ _ _ _ _ _ (tb t) (tb t') hb hb (fr_01 n2 _) (fr_01 n2 _) (by dsimp only [tm]; constructor <;> grind [Bd]) (.z (lle d0)) s.1 s.2).1
  have t0 : ∀ t : Int, t ≤ 0 → tm t = -1 := fun t h => by dsimp only [tm]; rw [fr_0 n1 h]; grind
  have t1 : tm n = 1 := by dsimp only [tm]; rw [fr_1 n1 (by omega)]; grind
  have range : ∀ p : Int, 0 ≤ p → p ≤ 4 * n → (0:α) ≤ (p : α) * ((n : Int) : α)⁻¹ ∧ (p : α) * ((n : Int) : α)⁻¹ ≤ 4 := fun p a b => by
    have := mul_nn (castnn (α := α) a) (lle T0); have := mul_nn (castnn (α := α) (show 0 ≤ 4 * n - p by omega)) (lle T0)
    rw [Ring.intCast_sub, Ring.intCast_mul, show ((4 : Int) : α) = 4 from Ring.intCast_ofNat 4] at this; constructor <;> grind
  have ltm : ∀ p q : Int, p < q → (p : α) * ((n : Int) : α)⁻¹ < (q : α) * ((n : Int) : α)⁻¹ := fun p q h => by
    have := OrderedRing.mul_pos (show (0:α) < (q : α) - p by have := cast_lt (α := α) h; grind) T0; grind
  have lt : ∀ p z : Int, p < z * n → (p : α) * ((n : Int) : α)⁻¹ < z := fun p z h => pr z ▸ ltm _ _ h
  have gt : ∀ p z : Int, z * n < p → (z : α) < (p : α) * ((n : Int) : α)⁻¹ := fun p z h => pr z ▸ ltm _ _ h
  have i3 : ((3 : Int) : α) = 3 := Ring.intCast_ofNat 3
  have i2 : ((2 : Int) : α) = 2 := Ring.intCast_ofNat 2
  have i1' : ((1 : Int) : α) = 1 := Ring.intCast_one
  have ki : ∀ k : Int, 0 < k → k < 2 * n → (0:α) < fr (2 * n) k ∧ (fr (2 * n) k : α) < 1 := fun k a b => by
    have P := Npos (α := α) n2; have Q := Ninv (α := α) n2; have i := inv1 P
    rw [fr_in n2 (by omega) (by omega)]; have := OrderedRing.mul_pos (OrderedRing.pos_intCast_of_pos (R := α) k a) Q
    have := OrderedRing.mul_pos (show (0:α) < (((2 * n : Nat) : Int) : α) - k by have := cast_lt (α := α) (show k < ((2 * n : Nat) : Int) by omega); grind) Q
    constructor <;> grind
  have half : (fr (2 * n) (n : Int) : α) = 1/2 := by
    have := ks n; rw [show 2 * (n : Int) - n = n by omega] at this; grind
  have xz : ∀ (k p : α), (q p).1 = 0 → U (k, p) 0 = 0 := fun k p h => by rw [(U_eq H k p).1, h]; grind
  have q1 : (q (1:α)).1 = 0 := by obtain ⟨_, _, e, _⟩ := q_x (p := (1:α)) (by grind) (by grind); rw [e]; grind
  have q3 : (q (3:α)).1 = 0 := by have := q_2 H (1:α); rw [show (1:α) + 2 = 3 by grind] at this; rw [this]; dsimp only; rw [q1]; grind
  have p1 : ((n : Int) : α) * ((n : Int) : α)⁻¹ = 1 := i1
  have p3 : ((3 * n : Int) : α) * ((n : Int) : α)⁻¹ = 3 := by rw [pr, i3]
  have an : ∀ (k p : Int) i, U (pt (2 * n - k, p + 2 * n)) i = -U (pt (k, p)) i := fun k p i => by
    have : (((p + 2 * n : Int) : Int) : α) * ((n : Int) : α)⁻¹ = (p : α) * ((n : Int) : α)⁻¹ + 2 := by
      rw [Ring.intCast_add, show ∀ a b c : α, (a + b) * c = a * c + b * c by intros; grind, pr, i2]
    dsimp only [pt]; rw [ks, this]; exact U_anti H _ _ i
  have big : ∀ b : α, Bd b (4 * D.ε) → Bd b (4 * D.ε) := fun _ h => h
  have Fb : ∀ (t : Nat), t ≤ n → ∀ b x c, Bd b 1 → Bd (D.F (tm t) b (pt x) c) (2 + (((t : Nat) : Int) : α) * e) := fun t => by
    induction t with
    | zero =>
      intro _ b x c hb; rw [t0 _ (by omega), Data.F_0, show (((0 : Nat) : Int) : α) = 0 from Ring.intCast_zero]
      exact (((show Bd (1 - b) 2 by constructor <;> grind [Bd]).mul (U_bd H (pt x) c)).neg).mono (by grind)
    | succ t ih =>
      intro h b x c hb
      have a := ih (by omega) b x c hb
      have b' := ds_le.1 (FF (t := ((t + 1 : Nat) : Int)) (t' := t) (b := b) (x := x) (y := x) (by omega) (by omega) hb (by unfold nb; omega)) c
      rw [show (((t + 1 : Nat) : Int) : α) = (((t : Nat) : Int) : α) + 1 by rw [show ((t + 1 : Nat) : Int) = (t : Int) + 1 by omega, Ring.intCast_add, i1']]
      constructor <;> grind [Bd]
  refine ⟨{
    K := n, n := n, T := n, B := n, m := m, ρ := D.ρ, ε := D.ε, C := D.C, a := a, e := e, M := M, U := fun x => U (pt x), F := fun t b x => D.F (tm t) b (pt x)
    K1 := n1, n1 := n1, T1 := n1, B1 := n1, m1 := k1, ρ0 := r0, ρ1 := r1, ε0 := e0, ε1 := e1, C1 := c1, a0 := a0, tiny := tiny, e0 := e0', ea := ea
    Uc := c0, Fc := fun h t b => by funext c; have := D.per (tm t) _ _ (tb t) (c0 h); unfold Data.F pF; rw [this.1, this.2]
    ref := fun k p => by dsimp only [pt]; rw [ks]; exact U_ref H _ _
    anti := an, unit := fun x => U_1 H _, pos := fun k p => (U_pos H _ _).trans (fr_half n1 k)
    xpos := fun k p a b h => ?_, xneg := fun k p a b h h' => ?_
    xn := fun k => xz _ _ (by dsimp only; rw [p1, q1]), x3n := fun k => xz _ _ (by dsimp only; rw [p3, q3])
    yn := by dsimp only [pt]; rw [p1, half]; exact U_y H
    y3n := by have := an n n 1; rw [show 2 * (n : Int) - n = n by omega, show (n : Int) + 2 * n = 3 * n by omega] at this; rw [this]; dsimp only [pt]; rw [p1, half, U_y H]
    F1 := fun b x c => by rw [t1, Data.F_1]
    F0 := fun b x c => by rw [t0 0 (by omega), Data.F_0]
    low := fun t b b' x y r hb hb' h k => D.low _ _ _ _ _ _ (tb t) hb hb' h k
    up := fun t b b' x y r hb hb' h => D.up _ _ _ _ _ _ (tb t) hb hb' h
    quad := fun t b1 b2 b3 b4 x1 x2 x3 x4 h1 h2 h3 h4 g1 g2 g3 g4 g5 g6 ⟨k1, k2, k3⟩ => D.quad (tm t) b1 b2 b3 b4 _ _ _ _ (tb t) h1 h2 h3 h4 g1 g2 g3 g4 g5 g6
      ⟨Std.le_trans k1 (by grind), Std.le_trans k2 (by grind), Std.le_trans k3 (by grind)⟩
    Us := fun {x y} h => by
      have s := step x y h; have z := Bd.z (x := (1:α)) (lle d0); have o := Bd.self (lle o)
      exact (sl 1 1 1 1 _ _ o o o o (fr_01 n2 _) (fr_01 n2 _) z z s.1 s.2).2
    Fs := FF, Be := by grind
    Fm := fun t b x c hb => ?_
    me := ?_ }⟩
  · obtain ⟨u, v⟩ := ki k a b
    rcases h with h | h
    · have r := range p h.1 (by omega); have l := lt p 1 (by omega); rw [i1'] at l
      obtain ⟨I, i, h | h⟩ := U_x H u v r.1 r.2
      · rw [h.2]; exact OrderedRing.mul_pos (by grind) i
      · grind
    · have r := range p (by omega) h.2; have l := gt p 3 (by omega); rw [i3] at l
      obtain ⟨I, i, h | h⟩ := U_x H u v r.1 r.2
      · grind
      · rw [h.2]; exact OrderedRing.mul_pos (by grind) i
  · obtain ⟨u, v⟩ := ki k a b
    have r := range p (by omega) (by omega); have l := gt p 1 (by omega); have l' := lt p 3 (by omega); rw [i3] at l'; rw [i1'] at l
    obtain ⟨I, i, h | h⟩ := U_x H u v r.1 r.2 <;> rw [h.2]
    · have := OrderedRing.mul_pos (show (0:α) < (p : α) * ((n : Int) : α)⁻¹ - 1 by grind) i; grind
    · have := OrderedRing.mul_pos (show (0:α) < 3 - (p : α) * ((n : Int) : α)⁻¹ by grind) i; grind
  · have q : tm t = tm ((ci n t).toNat : Int) := by
      dsimp only [tm]; unfold fr; congr 4; unfold ci; grind
    have l : (ci n t).toNat ≤ n := by unfold ci; grind
    rw [q]; refine (Fb _ l b x c hb).mono ?_
    have := mul_nn (show (0:α) ≤ ((n : Int) : α) - (((ci n t).toNat : Int) : α) by have := cast_le (α := α) (show (((ci n t).toNat : Nat) : Int) ≤ n by omega); grind) (lle e0')
    dsimp only [M]; grind
  · have := mul_nn (show 0 ≤ x - ((m : Int) : α)⁻¹ by have := Ninv (α := α) k1; grind) (show 0 ≤ M + 1 by grind); grind
end
/-! ## Slow functions -/
/-- g changes by at most r in every cube -/
def Sl (r : α) (g : V → α) : Prop := ∀ D v, Slow r g D v
/-- the point X u moves to a neighbour in every cube; the same for a time -/
def Pf (X : V → Gp) : Prop := ∀ D v x y, Cube D v x → Cube D v y → nb (X x) (X y)
def Tf (t : V → Int) : Prop := ∀ D v x y, Cube D v x → Cube D v y → t x ≤ t y + 1
theorem Sl.bd {r : α} {g} (h : Sl r g) {D v x y} (a : Cube D v x) (b : Cube D v y) : Bd (g x - g y) r := by
  have := h D v x y a b; have := h D v y x b a; constructor <;> grind
theorem Sl.of {r : α} {g : V → α} (h : ∀ D v x y, Cube D v x → Cube D v y → Bd (g x - g y) r) : Sl r g := fun D v x y a b => by have := h D v x y a b; grind [Bd]
theorem Sl.mono {r s : α} {g} (h : Sl r g) (k : r ≤ s) : Sl s g := .of fun _ _ _ _ a b => (h.bd a b).mono k
theorem Sl.add {r s : α} {g h} (a : Sl r g) (b : Sl s h) : Sl (r + s) fun u => g u + h u := .of fun _ _ _ _ x y => bdt ((a.bd x y).add (b.bd x y)) (by grind) (Std.le_refl _)
theorem Sl.neg {r : α} {g} (a : Sl r g) : Sl r fun u => -g u := .of fun _ _ _ _ x y => bdt (a.bd x y).neg (by grind) (Std.le_refl _)
theorem Sl.sub {r s : α} {g h} (a : Sl r g) (b : Sl s h) : Sl (r + s) fun u => g u - h u := .of fun _ _ _ _ x y => bdt ((a.bd x y).add (b.bd x y).neg) (by grind) (Std.le_refl _)
theorem Sl.cst (c : α) : Sl 0 fun _ => c := .of fun _ _ _ _ _ _ => .z (Std.le_refl 0)
/-- a product; A and B bound the factors -/
theorem Sl.mul {r s A B : α} {g h} (a : Sl r g) (b : Sl s h) (ha : ∀ u, Bd (g u) A) (hb : ∀ u, Bd (h u) B) : Sl (r * B + A * s) fun u => g u * h u :=
  .of fun _ _ x y p q => bdt (((a.bd p q).mul (hb x)).add ((ha y).mul (b.bd p q))) (by grind) (Std.le_refl _)
theorem cube_1 {D : List Nat} {v x y : V} (a : Cube D v x) (b : Cube D v y) (i : Nat) : x i ≤ y i + 1 := by have := a i; have := b i; omega
theorem Tf.co (i : Nat) : Tf fun u => u i := fun _ _ _ _ a b => cube_1 a b i
theorem Pf.co (i j : Nat) : Pf fun u => (u i, u j) := fun _ _ _ _ a b => by
  have := cube_1 a b i; have := cube_1 b a i; have := cube_1 a b j; have := cube_1 b a j; unfold nb; dsimp only; omega
theorem Tf.cst (c : Int) : Tf fun _ => c := fun _ _ _ _ _ _ => by dsimp only; omega
/-- any point whose coordinates change by at most 1 and 2 -/
theorem Pf.mk {a b : V → Int} (ha : Tf a) (hb : ∀ D v x y, Cube D v x → Cube D v y → b x ≤ b y + 2) : Pf fun u => (a u, b u) := fun _ _ _ _ p q =>
  ⟨⟨ha _ _ _ _ p q, ha _ _ _ _ q p⟩, hb _ _ _ _ p q, hb _ _ _ _ q p⟩
theorem Pf.cst (x : Gp) : Pf fun _ => x := fun _ _ _ _ _ _ => by unfold nb; dsimp only; omega

/-! ## The points -/
/-- the four points x, y, z, w, and their list -/
def X (u : V) : Gp := (u 0, u 2)
def Y (u : V) : Gp := (u 1, u 3)
def Z (u : V) : Gp := (u 4, u 6)
def W (u : V) : Gp := (u 5, u 7)
abbrev PS : List (V → Gp) := [X, Y, Z, W]
theorem X_pf : Pf X := .co 0 2
theorem Y_pf : Pf Y := .co 1 3
theorem Z_pf : Pf Z := .co 4 6
theorem W_pf : Pf W := .co 5 7
namespace Grid
variable (G : Grid α)
/-- the reflected and the opposite point -/
def rf (x : Gp) : Gp := (2 * G.K - x.1, x.2)
def op (x : Gp) : Gp := (2 * G.K - x.1, x.2 + 2 * G.n)
abbrev cn (x : Gp) : Gp := can G.K G.n x
noncomputable def d (x y : Gp) : α := ds (G.U x) (G.U y)
theorem rf_pf {P} (h : Pf P) : Pf fun u => G.rf (P u) := fun _ _ _ _ a b => by have := h _ _ _ _ a b; unfold nb at *; unfold Grid.rf; dsimp only; omega
theorem op_pf {P} (h : Pf P) : Pf fun u => G.op (P u) := fun _ _ _ _ a b => by have := h _ _ _ _ a b; unfold nb at *; unfold Grid.op; dsimp only; omega
/-- the constants in the form in which they are used; S = C a -/
theorem sm : G.a ≤ G.C * G.a ∧ 100000000 * (G.C * G.a) ≤ G.ε ∧ 1000000000 * (G.C * G.a) ≤ G.ρ ∧ G.e ≤ G.C * G.e ∧ 400 * (G.C * G.e) ≤ G.a := by
  have c1 := G.C1; have r0 := G.ρ0; have r1 := G.ρ1; have e0 := G.ε0; have e1 := G.ε1; have a0 := G.a0; have t := G.tiny; have e0' := G.e0; have := G.ea
  have ca := mul_nn (show 0 ≤ G.C - 1 by grind) (lle a0); have ce := mul_nn (show 0 ≤ G.C - 1 by grind) (lle e0')
  have c3 := mul_nn (mul_nn (show 0 ≤ G.C - 1 by grind) (show 0 ≤ G.C + 1 by grind)) (mul_nn (show 0 ≤ G.C by grind) (lle a0))
  have r2 := mul_nn (show 0 ≤ 1/10 - G.ρ by grind) (show 0 ≤ 1/10 + G.ρ by grind)
  have er := mul_nn (lle e0) r2
  exact ⟨by grind, by grind, by grind, by grind, by grind⟩
theorem d_comm (x y) : G.d x y = G.d y x := ds_comm ..
theorem d_nn (x y) : 0 ≤ G.d x y := ds_nn ..
theorem d_tri (x y z) : G.d x z ≤ G.d x y + G.d y z := ds_tri ..
theorem d_0 {x y} (h : G.cn x = G.cn y) : G.d x y = 0 := by unfold d; rw [G.Uc h]; exact ds_self _

theorem U_mid (p) : G.U (G.K, p) 2 = 0 := by have := congrFun (G.ref G.K p) 2; rw [show 2 * (G.K : Int) - G.K = G.K by omega] at this; dsimp only at this; grind
theorem U_low {k : Int} (h : G.K < k) (p) : G.U (k, p) 2 < 0 := by have := congrFun (G.ref k p) 2; have := (G.pos (2 * G.K - k) p).2 (by omega); dsimp only at *; grind

/-! ## The real functions -/
section
variable {P Q : V → Gp} (hP : Pf P) (hQ : Pf Q)
include hP
theorem U_sl (c) : Sl G.e fun u => G.U (P u) c := .of fun _ _ _ _ a b => ds_le.1 (G.Us (hP _ _ _ _ a b)) c
/-- slowness of F at moving points, with moving push β and time t -/
theorem F_sl {β : V → α} {t : V → Int} {r : α} (ht : Tf t) (h : Sl r β) (hb : ∀ u, Bd (β u) 1) (c) : Sl (G.e + G.C * r) fun u => G.F (t u) (β u) (P u) c := .of fun _ _ x y a b => by
  have p := ds_le.1 (G.Fs (ht _ _ _ _ a b) (ht _ _ _ _ b a) (hb x) (hP _ _ _ _ a b)) c
  have q := ds_le.1 (G.up (t y) (β x) (β y) (P y) (P y) r (hb x) (hb y) (h.bd a b)) c
  rw [ds_self] at q; exact bdt (p.add q) (by grind) (by grind)
include hQ
theorem d_sl : Sl (2 * G.e) fun u => G.d (P u) (Q u) := fun D v x y a b => by
  have p := G.Us (hP _ _ _ _ a b); have q := G.Us (hQ _ _ _ _ b a)
  have s := G.d_tri (P x) (P y) (Q x); have t := G.d_tri (P y) (Q y) (Q x); unfold d at *; grind
theorem d_a {D v x y} (a : Cube D v x) (b : Cube D v y) : Bd (G.d (P x) (Q x) - G.d (P y) (Q y)) G.a :=
  ((G.d_sl hP hQ).bd a b).mono (by have := G.sm; have := G.e0; grind)
end
theorem εe : G.ε * G.e ≤ 2 * G.e := by have := mul_nn (show 0 ≤ 1 - G.ε by have := G.ε1; have := G.ρ1; grind) (lle G.e0); have := G.e0; grind
/-- the push of b, exactly -ε, ε at b = 0, B; the tent; ζ -/
def bt (b : Int) : α := G.ε * (2 * fr G.B b - 1)
open Classical in
noncomputable def cc (b : Int) : α := if (fr G.B b : α) ≤ 1/2 then 2 * fr G.B b else 2 - 2 * fr G.B b
def ze (x y : Gp) : α := G.ε / 8 * (G.U x 1 - G.U y 1)
theorem bt_0 {b} (h : b ≤ 0) : G.bt b = -G.ε := by unfold bt; rw [fr_0 G.B1 h]; grind
theorem bt_B {b} (h : (G.B : Int) ≤ b) : G.bt b = G.ε := by unfold bt; rw [fr_1 G.B1 h]; grind
theorem cc_0 {b} (h : b ≤ 0) : G.cc b = 0 := by unfold cc; rw [fr_0 G.B1 h]; have := OrderedRing.zero_lt_one (R := α); split <;> grind
theorem cc_B {b} (h : (G.B : Int) ≤ b) : G.cc b = 0 := by unfold cc; rw [fr_1 G.B1 h]; have := OrderedRing.zero_lt_one (R := α); split <;> grind
theorem bt_mono {b b'} (h : b ≤ b') : G.bt b ≤ G.bt b' := by have := mul_nn (lle G.ε0) (show (0:α) ≤ fr G.B b' - fr G.B b by have := fr_mono (α := α) G.B1 h; grind); unfold bt; grind
theorem bt_bd (b) : Bd (G.bt b) G.ε := by
  have := fr_01 (α := α) G.B1 b; have := mul_nn (lle G.ε0) this.1; have := mul_nn (lle G.ε0) (show (0:α) ≤ 1 - fr G.B b by grind); unfold bt; constructor <;> grind
theorem cc_01 (b) : 0 ≤ G.cc b ∧ G.cc b ≤ 1 := by have := fr_01 (α := α) G.B1 b; unfold cc; split <;> constructor <;> grind
theorem cc_bd (b) : Bd (G.cc b) 1 := by have := G.cc_01 b; constructor <;> grind
/-- c = 1 - |β|/ε -/
theorem cc_eq (b) {r} (h : Bd (G.bt b) r) : G.ε * (1 - G.cc b) ≤ r := by unfold cc; unfold bt at h; split <;> grind [Bd]
theorem ze_neg (x y) : G.ze y x = -G.ze x y := by unfold ze; grind
theorem ze_bd (x y) : Bd (G.ze x y) (G.ε / 4) := by
  have := (Bd.self (show 0 ≤ G.ε / 8 by have := G.ε0; grind)).mul ((unit_bd (G.unit x) 1).add (unit_bd (G.unit y) 1).neg); exact bdt this (by unfold ze; grind) (by grind)
theorem ze_c {x x' y y'} (h : G.cn x = G.cn x') (k : G.cn y = G.cn y') : G.ze x y = G.ze x' y' := by unfold ze; rw [G.Uc h, G.Uc k]
theorem bt_sl {t} (h : Tf t) : Sl (G.ε * G.e) fun u => G.bt (t u) := .of fun _ _ _ _ a b => by
  have := (Bd.self (lle G.ε0)).mul ((Bd.self (show (0:α) ≤ 2 by grind)).mul (fr_step (α := α) G.B1 (h _ _ _ _ a b) (h _ _ _ _ b a)))
  exact bdt this (by unfold bt; grind) (OrderedRing.mul_le_mul_of_nonneg_left G.Be (lle G.ε0))
theorem cc_sl {t} (h : Tf t) : Sl G.e fun u => G.cc (t u) := .of fun _ _ x y a b => by
  have f := fr_step (α := α) G.B1 (h _ _ _ _ a b) (h _ _ _ _ b a); have := G.Be
  unfold cc; clear a b; generalize (fr G.B (t x) : α) = p at *; generalize (fr G.B (t y) : α) = q at *; split <;> split <;> constructor <;> grind [Bd]
/-- The surface at x with the tent push; for y exchange x and y, for z, w use β, -s. -/
def Fp (β s : α) (t : Int) (x y : Gp) : Vec α := G.F t (β - s * G.ze x y) x
theorem Fp_bd {β s : α} (hb : Bd β G.ε) (hs : Bd s 1) (x y) : Bd (β - s * G.ze x y) (2 * G.ε) :=
  bdt (hb.add (hs.mul (G.ze_bd x y)).neg) (by grind) (by have := G.ε0; grind)
/-- s is a tent: change ≤ 2e -/
theorem Fp_sl {P Q : V → Gp} (hP : Pf P) (hQ : Pf Q) {β s : V → α} {t} (ht : Tf t) (h : Sl (2 * G.e) β) (hb : ∀ u, Bd (β u) G.ε) (k : Sl (2 * G.e) s) (hs : ∀ u, Bd (s u) 1) (c) :
    Sl (4 * (G.C * G.e)) fun u => G.Fp (β u) (s u) (t u) (P u) (Q u) c := by
  have e1 := G.ε1; have r1 := G.ρ1; have e0 := G.ε0; have := G.sm; have e0' := G.e0
  have ze : Sl (0 * 2 + G.ε / 8 * (G.e + G.e)) fun u => G.ze (P u) (Q u) := (Sl.cst (G.ε / 8)).mul ((G.U_sl hP 1).sub (G.U_sl hQ 1)) (fun _ => .self (by grind))
    fun u => show Bd (G.U (P u) 1 - G.U (Q u) 1) 2 from bdt ((unit_bd (G.unit (P u)) 1).add (unit_bd (G.unit (Q u)) 1).neg) (by grind) (by grind)
  have T := G.F_sl hP ht (h.sub (k.mul ze hs fun u => G.ze_bd _ _)) (fun u => (G.Fp_bd (hb u) (hs u) (P u) (Q u)).mono (by grind)) c
  refine T.mono ?_
  have m := mul_nn (show 0 ≤ 1/100 - G.ε by grind) (lle e0'); have := OrderedRing.mul_le_mul_of_nonneg_left (show 2 * G.e + (2 * G.e * (G.ε / 4) + 1 * (0 * 2 + G.ε / 8 * (G.e + G.e))) ≤ 3 * G.e by grind) (show 0 ≤ G.C by have := G.C1; grind)
  grind
/-- the four pushed points, as vectors -/
noncomputable def Fx (u : V) : Vec α := G.Fp (-G.bt (u 9)) (G.cc (u 9)) (u 8) (X u) (Y u)
noncomputable def Fy (u : V) : Vec α := G.Fp (-G.bt (u 9)) (G.cc (u 9)) (u 8) (Y u) (X u)
noncomputable def Fz (u : V) : Vec α := G.Fp (G.bt (u 9)) (-G.cc (u 9)) (u 8) (Z u) (W u)
noncomputable def Fw (u : V) : Vec α := G.Fp (G.bt (u 9)) (-G.cc (u 9)) (u 8) (W u) (Z u)
/-- The real functions: 0-2 al, 3-5 be, 6-8 ka, 9 φ1(x,y) (for e), 10 φ3(x,y) (for ψ), 11, 12 the same of (z,w) (for e', ψ'). -/
noncomputable def gf : Nat → V → α
  | 0 => fun u => G.Fx u 0 - G.Fy u 0 | 1 => fun u => G.Fx u 1 - G.Fy u 1 | 2 => fun u => G.Fx u 2 - G.Fy u 2
  | 3 => fun u => G.Fz u 0 - G.Fw u 0 | 4 => fun u => G.Fz u 1 - G.Fw u 1 | 5 => fun u => G.Fz u 2 - G.Fw u 2
  | 6 => fun u => G.Fx u 0 + G.Fy u 0 - (G.Fz u 0 + G.Fw u 0) | 7 => fun u => G.Fx u 1 + G.Fy u 1 - (G.Fz u 1 + G.Fw u 1)
  | 8 => fun u => G.Fx u 2 + G.Fy u 2 - (G.Fz u 2 + G.Fw u 2)
  | 9 => fun u => G.U (X u) 0 - G.U (Y u) 0 | 10 => fun u => G.U (X u) 2 - G.U (Y u) 2
  | 11 => fun u => G.U (Z u) 0 - G.U (W u) 0 | _ => fun u => G.U (Z u) 2 - G.U (W u) 2
theorem gf_sl (i) : Sl G.a (G.gf i) := by
  have t := Tf.co 8; have b := (G.bt_sl (.co 9)).mono G.εe; have c := (G.cc_sl (.co 9)).mono (show G.e ≤ 2 * G.e by have := G.e0; grind)
  have bb := fun u : V => G.bt_bd (u 9); have cb := fun u : V => G.cc_bd (u 9)
  have x := G.Fp_sl X_pf Y_pf t b.neg (fun u => (bb u).neg) c cb; have y := G.Fp_sl Y_pf X_pf t b.neg (fun u => (bb u).neg) c cb
  have z := G.Fp_sl Z_pf W_pf t b bb c.neg fun u => (cb u).neg; have w := G.Fp_sl W_pf Z_pf t b bb c.neg fun u => (cb u).neg
  have U := fun {P} (h : Pf P) c => G.U_sl h c
  have := G.sm; have := G.e0
  match i with
  | 0 => exact ((x 0).sub (y 0)).mono (by grind) | 1 => exact ((x 1).sub (y 1)).mono (by grind) | 2 => exact ((x 2).sub (y 2)).mono (by grind)
  | 3 => exact ((z 0).sub (w 0)).mono (by grind) | 4 => exact ((z 1).sub (w 1)).mono (by grind) | 5 => exact ((z 2).sub (w 2)).mono (by grind)
  | 6 => exact (((x 0).add (y 0)).sub ((z 0).add (w 0))).mono (by grind) | 7 => exact (((x 1).add (y 1)).sub ((z 1).add (w 1))).mono (by grind)
  | 8 => exact (((x 2).add (y 2)).sub ((z 2).add (w 2))).mono (by grind)
  | 9 => exact ((U X_pf 0).sub (U Y_pf 0)).mono (by grind) | 10 => exact ((U X_pf 2).sub (U Y_pf 2)).mono (by grind)
  | 11 => exact ((U Z_pf 0).sub (U W_pf 0)).mono (by grind) | _ + 12 => exact ((U Z_pf 2).sub (U W_pf 2)).mono (by grind)
/-! ## The functions of the homotopy 5.5, with b' = 10 and l = 11 -/
theorem z01 : Bd (0:α) 1 := Bd.zero.mono (by have := OrderedRing.zero_lt_one (R := α); grind)
def ll (u : V) : α := fr G.m (u 11)
noncomputable def ts (u : V) : α := (1 - G.ll u) * G.cc (u 9)
def tE (u : V) : α := (1 - G.ll u) * G.bt (u 9) + G.ll u * G.bt (u 10)
noncomputable def Hx (u : V) : Vec α := G.Fp (-G.bt (u 9)) (G.ts u) (u 8) (X u) (Y u)
noncomputable def Hy (u : V) : Vec α := G.Fp (-G.tE u) (G.ts u) (u 8) (Y u) (X u)
noncomputable def Hz (u : V) : Vec α := G.Fp (G.bt (u 9)) (-G.ts u) (u 8) (Z u) (W u)
noncomputable def Hw (u : V) : Vec α := G.Fp (G.tE u) (-G.ts u) (u 8) (W u) (Z u)
noncomputable def hal (c : Fin 3) (u : V) : α := (1 - G.ll u) * (G.Hx u c - G.Hy u c) + G.ll u * (G.F (u 8) 0 (X u) c - G.F (u 8) 0 (G.rf (X u)) c)
noncomputable def hbe (c : Fin 3) (u : V) : α := (G.Hz u c - G.Hx u c) - (1 - G.ll u) * (G.Hw u c - G.Hy u c) + (1 - G.ll u) * G.hal c u
noncomputable def hka (c : Fin 3) (u : V) : α := -((1 - G.ll u) * (G.Hz u c - G.Hx u c) + (G.Hw u c - G.Hy u c))
def hde (u : V) : α := (1 - G.ll u) * (G.bt (u 10) - G.bt (u 9)) + G.ll u * G.ze (X u) (Y u)
theorem ll_01 (u : V) : 0 ≤ G.ll u ∧ G.ll u ≤ 1 := fr_01 G.m1 _
theorem ll_bd (u : V) : Bd (G.ll u) 1 ∧ Bd (1 - G.ll u) 1 := by have := G.ll_01 u; constructor <;> constructor <;> grind
theorem tE_bd (u : V) : Bd (G.tE u) G.ε := by
  have l := G.ll_01 u; have a := G.bt_bd (u 9); have b := G.bt_bd (u 10); have l' : 0 ≤ 1 - G.ll u := by grind
  exact bdt (((Bd.self l').mul a).add ((Bd.self l.1).mul b)) rfl (by grind)
theorem ts_bd (u : V) : Bd (G.ts u) 1 := bdt ((G.ll_bd u).2.mul (G.cc_bd _)) rfl (by grind)
/-- (P7) for the homotopy -/
theorem hg_sl (c) : Sl G.a (G.hal c) ∧ Sl G.a (G.hbe c) ∧ Sl G.a (G.hka c) ∧ Sl G.a G.hde := by
  have t := Tf.co 8; have e0 := G.e0; have s := G.sm; have M0 := (G.Fm 0 0 (0, 0) 0 z01).nonneg; have me := G.me; have mi := Ninv (α := α) G.m1
  have ε0 := G.ε0; have ε1 := G.ε1; have r1 := G.ρ1
  let i : α := ((G.m : Int) : α)⁻¹
  have mM := mul_nn M0 (lle mi)
  have i0 : 0 ≤ i ∧ i ≤ G.e ∧ G.M * i ≤ G.e := ⟨lle mi, by dsimp only [i]; grind, by dsimp only [i]; grind⟩
  have L : Sl i G.ll := .of fun _ _ _ _ a b => fr_step G.m1 (cube_1 a b 11) (cube_1 b a 11)
  have L' : Sl i fun u => 1 - G.ll u := ((Sl.cst 1).sub L).mono (by grind)
  have lb := fun u => (G.ll_bd u).1; have lb' := fun u => (G.ll_bd u).2
  have b := G.bt_sl (.co 9); have b' := G.bt_sl (.co 10); have bb := fun u : V => G.bt_bd (u 9); have bb' := fun u : V => G.bt_bd (u 10)
  have εe := mul_nn (show 0 ≤ 1/100 - G.ε by grind) (lle e0); have εi := mul_nn (show 0 ≤ 1/100 - G.ε by grind) i0.1
  have S : Sl (2 * G.e) G.ts := (L'.mul (G.cc_sl (.co 9)) lb' fun u => G.cc_bd _).mono (by grind)
  have E : Sl (2 * G.e) G.tE := ((L'.mul b lb' bb).add (L.mul b' lb bb')).mono (by grind)
  have B := b.mono G.εe
  have x := G.Fp_sl X_pf Y_pf t B.neg (fun u => (bb u).neg) S G.ts_bd c; have y := G.Fp_sl Y_pf X_pf t E.neg (fun u => (G.tE_bd u).neg) S G.ts_bd c
  have z := G.Fp_sl Z_pf W_pf t B bb S.neg (fun u => (G.ts_bd u).neg) c; have w := G.Fp_sl W_pf Z_pf t E G.tE_bd S.neg (fun u => (G.ts_bd u).neg) c
  have F0 : ∀ {P : V → Gp}, Pf P → Sl G.e fun u => G.F (u 8) 0 (P u) c := fun h => (G.F_sl h t (.cst 0) (fun _ => z01) c).mono (by grind)
  have R := (F0 X_pf).sub (F0 (G.rf_pf X_pf))
  have m : ∀ {β s : α} {t x y}, Bd β G.ε → Bd s 1 → Bd (G.Fp β s t x y c) G.M := fun hb hs => G.Fm _ _ _ _ ((G.Fp_bd hb hs _ _).mono (by grind))
  have mx := fun u => m (bb u).neg (G.ts_bd u) (t := u 8) (x := X u) (y := Y u); have my := fun u => m (G.tE_bd u).neg (G.ts_bd u) (t := u 8) (x := Y u) (y := X u)
  have mz := fun u => m (bb u) (G.ts_bd u).neg (t := u 8) (x := Z u) (y := W u); have mw := fun u => m (G.tE_bd u) (G.ts_bd u).neg (t := u 8) (x := W u) (y := Z u)
  have sb : ∀ {p q : α}, Bd p G.M → Bd q G.M → Bd (p - q) (2 * G.M) := fun h k => bdt (h.add k.neg) (by grind) (by grind)
  have mr := fun u : V => sb (G.Fm (u 8) 0 (X u) c z01) (G.Fm (u 8) 0 (G.rf (X u)) c z01)
  have A : Sl (14 * (G.C * G.e)) (G.hal c) := ((L'.mul (x.sub y) lb' fun u => sb (mx u) (my u)).add (L.mul R lb mr)).mono (by grind)
  have ma : ∀ u, Bd (G.hal c u) (4 * G.M) := fun u => bdt (((lb' u).mul (sb (mx u) (my u))).add ((lb u).mul (mr u))) rfl (by grind)
  refine ⟨A.mono (by grind), Sl.mono (((z.sub x).sub (L'.mul (w.sub y) lb' fun u => sb (mw u) (my u))).add (L'.mul A lb' ma)) (by grind),
    Sl.mono (((L'.mul (z.sub x) lb' fun u => sb (mz u) (mx u)).add (w.sub y)).neg) (by grind), ?_⟩
  have ζ : Sl (G.ε / 8 * (G.e + G.e)) fun u => G.ze (X u) (Y u) := ((Sl.cst (G.ε / 8)).mul ((G.U_sl X_pf 1).sub (G.U_sl Y_pf 1)) (fun _ => .self (by grind))
    fun u => show Bd (G.U (X u) 1 - G.U (Y u) 1) 2 from bdt ((unit_bd (G.unit (X u)) 1).add (unit_bd (G.unit (Y u)) 1).neg) (by grind) (by grind)).mono (by grind)
  exact Sl.mono ((L'.mul (b'.sub b) lb' fun u => show Bd (G.bt (u 10) - G.bt (u 9)) (2 * G.ε) from bdt ((bb' u).add (bb u).neg) (by grind) (by grind)).add
    (L.mul ζ lb fun u => G.ze_bd _ _)) (by grind)
/-- the ends -/
theorem hg_0 {u : V} (h : u 11 ≤ 0) (c) : G.hal c u = G.Fx u c - G.Fy u c ∧ G.hbe c u = G.Fz u c - G.Fw u c ∧ G.hka c u = G.Fx u c + G.Fy u c - (G.Fz u c + G.Fw u c) ∧
    G.hde u = G.bt (u 10) - G.bt (u 9) := by
  have l : G.ll u = 0 := fr_0 G.m1 h
  have s : G.ts u = G.cc (u 9) := by unfold ts; rw [l]; grind
  have e : G.tE u = G.bt (u 9) := by unfold tE; rw [l]; grind
  have x : G.Hx u = G.Fx u := by unfold Hx; rw [s]; rfl
  have y : G.Hy u = G.Fy u := by unfold Hy; rw [s, e]; rfl
  have z : G.Hz u = G.Fz u := by unfold Hz; rw [s]; rfl
  have w : G.Hw u = G.Fw u := by unfold Hw; rw [s, e]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hbe, hka, hal, hde, l, x, y, z, w] <;> grind
theorem hg_1 {u : V} (h : G.m ≤ u 11) (c) : G.hal c u = G.F (u 8) 0 (X u) c - G.F (u 8) 0 (G.rf (X u)) c ∧
    G.hbe c u = G.F (u 8) (G.bt (u 9)) (Z u) c - G.F (u 8) (-G.bt (u 9)) (X u) c ∧
    G.hka c u = -(G.F (u 8) (G.bt (u 10)) (W u) c - G.F (u 8) (-G.bt (u 10)) (Y u) c) ∧ G.hde u = G.ze (X u) (Y u) := by
  have l : G.ll u = 1 := fr_1 G.m1 h
  have s : G.ts u = 0 := by unfold ts; rw [l]; grind
  have e : G.tE u = G.bt (u 10) := by unfold tE; rw [l]; grind
  have p : ∀ (β : α) t x y, G.Fp β 0 t x y = G.F t β x ∧ G.Fp β (-0) t x y = G.F t β x := fun β t x y => by unfold Fp; constructor <;> congr 1 <;> grind
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hbe, hka, hal, hde, l, Hx, Hy, Hz, Hw, s, e, p] <;> grind

/-! ## Order, ties, signs -/
open Classical in
/-- 1 if can x > can y. For different can x, can y: O y x = 1 - O x y -/
noncomputable def O (x y : Gp) : Int := if (G.cn y).1 < (G.cn x).1 ∨ (G.cn y).1 = (G.cn x).1 ∧ (G.cn y).2 < (G.cn x).2 then 1 else 0
theorem O_01 (x y) : G.O x y = 0 ∨ G.O x y = 1 := by unfold O; split <;> simp
theorem O_neg {x y} (h : G.cn x ≠ G.cn y) : G.O y x = 1 - G.O x y := by
  have : ¬((G.cn x).1 = (G.cn y).1 ∧ (G.cn x).2 = (G.cn y).2) := fun k => h (Prod.ext k.1 k.2)
  unfold O; generalize G.cn x = p at *; generalize G.cn y = q at *; split <;> split <;> omega
theorem O_c {x x' y y'} (h : G.cn x = G.cn x') (k : G.cn y = G.cn y') : G.O x y = G.O x' y' := by unfold O; rw [h, k]
/-- the tie of al and be: O xor [t ≥ 1] -/
noncomputable def Ot (t : Int) (x y : Gp) : Int := if 1 ≤ t then 1 - G.O x y else G.O x y
theorem Ot_neg {t x y} (h : G.cn x ≠ G.cn y) : G.Ot t y x = 1 - G.Ot t x y := by unfold Ot; rw [G.O_neg h]; split <;> omega
theorem Ot_c {t x x' y y'} (h : G.cn x = G.cn x') (k : G.cn y = G.cn y') : G.Ot t x y = G.Ot t x' y' := by unfold Ot; rw [G.O_c h k]
noncomputable def tie : Nat → V → Int
  | 0 | 1 | 2 => fun u => G.Ot (u 8) (X u) (Y u) | 3 | 4 | 5 => fun u => G.Ot (u 8) (Z u) (W u) | 6 | 7 | 8 => fun u => if u 9 = G.B then 1 else 0
  | 9 | 10 => fun u => G.O (X u) (Y u) | _ => fun u => G.O (Z u) (W u)
/-- THE FUNCTIONS: 0-2 al, 3-5 be, 6-8 ka, 9 e, 10 ψ, 11 e', 12 ψ' -/
noncomputable def f (i : Nat) : V → Int := sign (G.gf i) (G.tie i)
theorem f_01 (i u) : G.f i u = 0 ∨ G.f i u = 1 := sign_01 _ (by
  have := G.O_01 (X u) (Y u); have := G.O_01 (Z u) (W u)
  match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | _ + 12 => simp only [tie, Ot]; grind)
theorem f_ok (i) : IsSign G.a (G.gf i) (G.f i) := sign_ok (lle G.a0) _ _
/-- where f i changes, its real function is ≤ 2a in the whole cube -/
theorem f_small {i D v} (h : Hit D v (dif (G.f i))) {x} (hx : Cube D v x) : Bd (G.gf i x) (2 * G.a) := support (G.f_ok i) (G.gf_sl i D v) h x hx
/-! ## Masks -/
open Classical in
/-- far: d(x, y) ≥ ρ/2 -/
noncomputable def mu (x y : Gp) : Int := if G.ρ / 2 ≤ G.d x y then 1 else 0
open Classical in
/-- near: d(x, y) < ρ/8 -/
noncomputable def nr (x y : Gp) : Int := if G.d x y < G.ρ / 8 then 1 else 0
noncomputable def mm (u : V) : Int := G.mu (X u) (Y u) * G.mu (Z u) (W u)
theorem mu_01 (x y) : G.mu x y = 0 ∨ G.mu x y = 1 := by unfold mu; split <;> simp
theorem nr_01 (x y) : G.nr x y = 0 ∨ G.nr x y = 1 := by unfold nr; split <;> simp
theorem mu_comm (x y) : G.mu x y = G.mu y x := by unfold mu; rw [G.d_comm]
theorem nr_comm (x y) : G.nr x y = G.nr y x := by unfold nr; rw [G.d_comm]
theorem mu_1 {x y} (h : G.mu x y ≠ 0) : G.ρ / 2 ≤ G.d x y := Classical.byContradiction fun k => h (ite_eq_right k)
theorem nr_1 {x y} (h : G.nr x y ≠ 0) : G.d x y < G.ρ / 8 := Classical.byContradiction fun k => h (ite_eq_right k)
theorem mm_1 {u} (h : G.mm u ≠ 0) : G.mu (X u) (Y u) ≠ 0 ∧ G.mu (Z u) (W u) ≠ 0 := by unfold mm at h; constructor <;> intro e <;> rw [e] at h <;> simp at h
theorem mm_1' {u} (h : G.mm u ≠ 0) : G.mm u = 1 := by
  have a := G.mm_1 h; unfold mm; rw [(G.mu_01 _ _).resolve_left a.1, (G.mu_01 _ _).resolve_left a.2]; rfl
/-- far points are different in the whole cube -/
theorem far_ne {P Q : V → Gp} (hP : Pf P) (hQ : Pf Q) {D u x} (h : G.mu (P u) (Q u) ≠ 0) (hx : Cube D u x) : G.cn (P x) ≠ G.cn (Q x) := fun e => by
  have a := G.d_a hP hQ hx (.refl D u); have b := G.mu_1 h; have := G.sm; have := G.ρ0; rw [G.d_0 e] at a; grind [Bd]
theorem mm_ne {D u x} (h : G.mm u ≠ 0) (hx : Cube D u x) : G.cn (X x) ≠ G.cn (Y x) ∧ G.cn (Z x) ≠ G.cn (W x) :=
  ⟨G.far_ne X_pf Y_pf (G.mm_1 h).1 hx, G.far_ne Z_pf W_pf (G.mm_1 h).2 hx⟩

/-! ## The table. The points at act exy u, act ezw u, act tau u are those at u, exchanged, by `rfl`. -/
def e1 (i : Nat) : Int := if i < 3 ∨ i = 9 ∨ i = 10 then -1 else 1
def e2 (i : Nat) : Int := if (3 ≤ i ∧ i < 6) ∨ 11 ≤ i then -1 else 1
/-- under tau the function i at b = B becomes the function ti i at b = 0; ka changes to 1 - ka -/
def ti : Nat → Nat | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2 | 9 => 11 | 10 => 12 | 11 => 9 | 12 => 10 | i => i
def et (i : Nat) : Int := if 6 ≤ i ∧ i < 9 then -1 else 1
theorem relN {x y : Int} (h : y = 1 - x) : Rel (-1) x y := by unfold Rel; omega
theorem relS {x y : Int} (h : y = x) : Rel 1 x y := by unfold Rel; omega
theorem rel1 {i u} (h : e1 i = 1 ∨ G.cn (X u) ≠ G.cn (Y u)) : Rel (e1 i) (G.f i u) (G.f i (act exy u)) := by
  have p : X (act exy u) = Y u ∧ Y (act exy u) = X u ∧ Z (act exy u) = Z u ∧ W (act exy u) = W u ∧ act exy u 8 = u 8 ∧ act exy u 9 = u 9 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have q : G.Fx (act exy u) = G.Fy u ∧ G.Fy (act exy u) = G.Fx u ∧ G.Fz (act exy u) = G.Fz u ∧ G.Fw (act exy u) = G.Fw u := ⟨rfl, rfl, rfl, rfl⟩
  match i with
  | 0 | 1 | 2 | 9 | 10 =>
    have h := h.resolve_left (by decide)
    exact relN (sign_neg (by simp only [gf, p, q] <;> grind) fun _ => by simp only [tie, p]; first | exact G.Ot_neg h | exact G.O_neg h)
  | 3 | 4 | 5 | 6 | 7 | 8 | 11 => exact relS (sign_same (by simp only [gf, p, q] <;> grind) fun _ => by simp only [tie, p])
  | i + 12 => rw [show e1 (i + 12) = 1 by unfold e1; rw [ite_eq_right (by omega)]]; exact relS (sign_same (by simp only [gf, p, q]) fun _ => by simp only [tie, p])
theorem rel2 {i u} (h : e2 i = 1 ∨ G.cn (Z u) ≠ G.cn (W u)) : Rel (e2 i) (G.f i u) (G.f i (act ezw u)) := by
  have p : X (act ezw u) = X u ∧ Y (act ezw u) = Y u ∧ Z (act ezw u) = W u ∧ W (act ezw u) = Z u ∧ act ezw u 8 = u 8 ∧ act ezw u 9 = u 9 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have q : G.Fx (act ezw u) = G.Fx u ∧ G.Fy (act ezw u) = G.Fy u ∧ G.Fz (act ezw u) = G.Fw u ∧ G.Fw (act ezw u) = G.Fz u := ⟨rfl, rfl, rfl, rfl⟩
  match i with
  | 3 | 4 | 5 | 11 =>
    have h := h.resolve_left (by decide)
    exact relN (sign_neg (by simp only [gf, p, q] <;> grind) fun _ => by simp only [tie, p]; first | exact G.Ot_neg h | exact G.O_neg h)
  | 0 | 1 | 2 | 6 | 7 | 8 | 9 | 10 => exact relS (sign_same (by simp only [gf, p, q] <;> grind) fun _ => by simp only [tie, p])
  | i + 12 =>
    have l : e2 (i + 12) = -1 := by unfold e2; rw [ite_eq_left (by omega)]
    rw [l] at h ⊢; have h := h.resolve_left (by decide)
    exact relN (sign_neg (by simp only [gf, p, q] <;> grind) fun _ => by simp only [tie, p]; exact G.O_neg h)
theorem fg {i j a b} (h : G.gf i a = G.gf j b) (k : G.tie i a = G.tie j b) : G.f i a = G.f j b := by unfold f sign; rw [h, k]
/-- tau exchanges b = B and b = 0 -/
theorem relt {i} (hi : i < 13) (u) : Rel (et i) (sl 9 0 (G.f (ti i)) u) (sl 9 G.B (G.f i) (act tau u)) := by
  let a := set 9 G.B (act tau u); let b := set 9 0 u
  have p : X a = Z b ∧ Y a = W b ∧ Z a = X b ∧ W a = Y b ∧ a 8 = b 8 ∧ a 9 = G.B ∧ b 9 = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have B := G.B1
  have k : ∀ x y : Gp, ∀ t, G.Fp (-G.bt G.B) (G.cc G.B) t x y = G.Fp (G.bt 0) (-G.cc 0) t x y ∧ G.Fp (G.bt G.B) (-G.cc G.B) t x y = G.Fp (-G.bt 0) (G.cc 0) t x y := fun x y t => by
    rw [G.bt_B (Int.le_refl _), G.bt_0 (Int.le_refl _), G.cc_B (Int.le_refl _), G.cc_0 (Int.le_refl _)]; constructor <;> congr 1 <;> grind
  have q : G.Fx a = G.Fz b ∧ G.Fy a = G.Fw b ∧ G.Fz a = G.Fx b ∧ G.Fw a = G.Fy b := by unfold Fx Fy Fz Fw; simp only [p, k, and_self]
  show Rel _ (G.f _ b) (G.f i a)
  match i with
  | 6 | 7 | 8 => exact relN (sign_neg (by simp only [ti, gf, p, q]; grind) fun _ => by simp only [ti, tie, p]; have : ¬(0 : Int) = G.B := (by omega); simp [this])
  | 0 | 1 | 2 | 3 | 4 | 5 | 9 | 10 | 11 | 12 => exact relS (G.fg (by simp only [ti, gf, p, q]) (by simp only [ti, tie, p]))
/-- e, ψ, e', ψ' as wanted by `even_two` and `Sym2` -/
theorem flip {u} (h : G.cn (X u) ≠ G.cn (Y u)) (k : G.cn (Z u) ≠ G.cn (W u)) : Flip exy ezw (G.f 9) (G.f 10) (G.f 11) (G.f 12) u := by
  have a := fun i => G.rel1 (i := i) (.inr h); have b := fun i => G.rel2 (i := i) (.inr k)
  have a9 := a 9; have a10 := a 10; have a11 := a 11; have b9 := b 9; have b10 := b 10; have b11 := b 11; have b12 := b 12
  simp only [e1, e2, Rel] at *; constructor <;> grind
/-- ka, and the masks -/
theorem f_same1 {i u} (h : e1 i = 1) : G.f i (act exy u) = G.f i u := by have := G.rel1 (u := u) (.inl h); rw [h] at this; unfold Rel at this; omega
theorem f_same2 {i u} (h : e2 i = 1) : G.f i (act ezw u) = G.f i u := by have := G.rel2 (u := u) (.inl h); rw [h] at this; unfold Rel at this; omega
theorem mm_s1 (u) : G.mm (act exy u) = G.mm u := by unfold mm; rw [show G.mu (X (act exy u)) (Y (act exy u)) = _ from G.mu_comm (Y u) (X u)]; rfl
theorem mm_s2 (u) : G.mm (act ezw u) = G.mm u := by unfold mm; rw [show G.mu (Z (act ezw u)) (W (act ezw u)) = _ from G.mu_comm (W u) (Z u)]; rfl
theorem mm_tau (x y u) : sl 9 x G.mm (act tau u) = sl 9 y G.mm u := Int.mul_comm ..

/-! ## Functions of the canonical points -/
/-- a depends only on the canonical points of the list and on the coordinates ≥ 8 -/
def Fam (L : List (V → Gp)) (a : V → Int) : Prop := ∀ u z, (∀ P ∈ L, G.cn (P u) = G.cn (P z)) → (∀ i, 8 ≤ i → u i = z i) → a u = a z
theorem Fam.mul {L} {a b : V → Int} (h : G.Fam L a) (k : G.Fam L b) : G.Fam L fun u => a u * b u := fun u z p q => by dsimp only; rw [h u z p q, k u z p q]
theorem Fam.cst {L} (c : Int) : G.Fam L fun _ => c := fun _ _ _ _ => rfl
theorem Fam.sign {L} {g : V → α} {o : V → Int} (h : ∀ u z, (∀ P ∈ L, G.cn (P u) = G.cn (P z)) → (∀ i, 8 ≤ i → u i = z i) → g u = g z) (k : G.Fam L o) : G.Fam L (sign g o) :=
  fun u z p q => by unfold Coch.sign; rw [h u z p q, k u z p q]
theorem Fam.mu {L P Q} (h : P ∈ L) (k : Q ∈ L) : G.Fam L fun u => G.mu (P u) (Q u) := fun u z p _ => by dsimp only; unfold Grid.mu d; rw [G.Uc (p P h), G.Uc (p Q k)]
theorem Fam.nr {L P Q} (h : P ∈ L) (k : Q ∈ L) : G.Fam L fun u => G.nr (P u) (Q u) := fun u z p _ => by dsimp only; unfold Grid.nr d; rw [G.Uc (p P h), G.Uc (p Q k)]
theorem fam_mm : G.Fam PS G.mm := .mul G (.mu G (by simp) (by simp)) (.mu G (by simp) (by simp))
theorem Fp_c {β s : α} {t x x' y y'} (h : G.cn x = G.cn x') (k : G.cn y = G.cn y') : G.Fp β s t x y = G.Fp β s t x' y' := by unfold Fp; rw [G.ze_c h k, G.Fc h]
theorem fam_f (i) : G.Fam PS (G.f i) := by
  have k : ∀ u z : V, (∀ P ∈ PS, G.cn (P u) = G.cn (P z)) → (∀ i, 8 ≤ i → u i = z i) → (G.gf i u = G.gf i z ∧ G.tie i u = G.tie i z) := fun u z p q => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at p
    obtain ⟨x, y, z', w⟩ := p; have t := q 8 (by omega); have b := q 9 (by omega)
    have e : G.Fx u = G.Fx z ∧ G.Fy u = G.Fy z ∧ G.Fz u = G.Fz z ∧ G.Fw u = G.Fw z := by
      unfold Fx Fy Fz Fw; rw [t, b, G.Fp_c x y, G.Fp_c y x, G.Fp_c z' w, G.Fp_c w z']; simp
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | _ + 12 => simp only [gf, tie, e, G.Uc x, G.Uc y, G.Uc z', G.Uc w, G.Ot_c x y, G.Ot_c z' w, G.O_c x y, G.O_c z' w, t, b, and_self]
  exact .sign G (fun u z p q => (k u z p q).1) fun u z p q => (k u z p q).2
theorem rf_c {x y} (h : G.cn x = G.cn y) : G.cn (G.rf x) = G.cn (G.rf y) := by unfold cn can at h; unfold cn can rf; dsimp only; have := G.K1; grind
/-- the functions of 5.5 (then use `Fam.sign`) -/
theorem hg_c (u z : V) (p : ∀ P ∈ PS, G.cn (P u) = G.cn (P z)) (q : ∀ i, 8 ≤ i → u i = z i) (c) :
    G.hal c u = G.hal c z ∧ G.hbe c u = G.hbe c z ∧ G.hka c u = G.hka c z ∧ G.hde u = G.hde z := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at p
  obtain ⟨x, y, z', w⟩ := p; have t := q 8 (by omega); have b := q 9 (by omega); have b' := q 10 (by omega); have l := q 11 (by omega)
  simp only [hal, hbe, hka, hde, Hx, Hy, Hz, Hw, ts, tE, ll, t, b, b', l, G.Fp_c x y, G.Fp_c y x, G.Fp_c z' w, G.Fp_c w z', G.ze_c x y, G.Fc x, G.Fc (G.rf_c x), and_self]
theorem can_p {K n : Nat} (k : Int) : can K n (k, ((4 * n : Nat) : Int)) = can K n (k, 0) := by unfold can; simp
theorem can_k {K n : Nat} {k : Int} (h : k = 0 ∨ k = ((2 * K : Nat) : Int)) (p q : Int) : can K n (k, p) = can K n (k, q) := by unfold can; dsimp only; rcases h with rfl | rfl <;> grind
/-- the lengths of the coordinates; that of l = 11 is free -/
def len (l : Nat) : Nat → Nat | 0 | 1 | 4 | 5 => 2 * G.K | 2 | 3 | 6 | 7 => 4 * G.n | 8 => G.T | 9 | 10 => G.B | 11 => l | _ => 0
/-- the period, and the double opposite -/
theorem can_add {K n : Nat} (k p : Int) : can K n (k, p + 4 * n) = can K n (k, p) := by unfold can; simp
theorem op_op (x) : G.cn (G.op (G.op x)) = G.cn x := by
  unfold op; dsimp only; rw [show 2 * (G.K : Int) - (2 * G.K - x.1) = x.1 by omega, show x.2 + 2 * (G.n : Int) + 2 * G.n = x.2 + 4 * G.n by omega]; exact can_add ..
theorem Fam.per {N : Nat → Nat} {L a i} (h : G.Fam L a) (hi : i < 8) (k : ∀ P ∈ L, ∀ u, G.cn (P (Coch.set i (N i) u)) = G.cn (P (Coch.set i 0 u))) : Per N i a := fun u =>
  h _ _ (fun P hP => k P hP u) fun j hj => by simp only [Coch.set]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
theorem Fam.pole {N : Nat → Nat} {L a i j} (h : G.Fam L a) (hj : j < 8) (k : ∀ P ∈ L, ∀ y, y = 0 ∨ y = (N i : Int) → ∀ x u, G.cn (P (Coch.set j x (Coch.set i y u))) = G.cn (P (Coch.set i y u))) :
    Pole N i j a := fun y hy x u => h _ _ (fun P hP => k P hP y hy x u) fun t ht => by simp only [Coch.set]; rw [ite_eq_right (by omega)]
/-- the faces of the first 8 directions, for all functions of the canonical points of x, y, z, w -/
theorem face07 {N : Nat → Nat} {D v c L i} (hi : i < 8) (hN : N i = G.len 0 i) (hD : i ∈ [0, 1, 4, 5] → i + 2 ∈ D) (hc : G.Fam PS c) (hL : ∀ a ∈ L, G.Fam PS a) :
    Face N D v c L i := by
  have per : i ∈ [2, 3, 6, 7] → ∀ a, G.Fam PS a → Per N i a := fun h a k => k.per G hi (by
    rw [hN]; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] <;>
      refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩ <;> first | exact can_p _ | rfl)
  have pole : i ∈ [0, 1, 4, 5] → ∀ a, G.Fam PS a → Pole N i (i + 2) a := fun h a k => k.pole G (by simp at h; omega) (by
    rw [hN]; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] <;>
      refine ⟨fun y hy x u => ?_, fun y hy x u => ?_, fun y hy x u => ?_, fun y hy x u => ?_⟩ <;> first | exact can_k hy _ _ | rfl)
  match i with
  | 2 | 3 | 6 | 7 => exact .inl ⟨per (by simp) _ hc, fun a ha => per (by simp) _ (hL a ha)⟩
  | 0 | 1 | 4 | 5 => exact .inr (.inl ⟨_, hD (by simp), by decide, fun a ha => pole (by simp) _ (hL a ha)⟩)
/-! ## Support -/
/-- (P4), near or far -/
theorem nf {t b b' x y r} (hb : Bd b (4 * G.ε)) (hb' : Bd b' (4 * G.ε)) (h : ∀ c, Bd (G.F t b x c - G.F t b' y c) r) :
    (G.d x y ≤ G.C * r ∧ Bd (b - b') (G.C * r)) ∨ G.ρ < G.d x y := by
  by_cases l : G.d x y ≤ G.ρ
  · exact .inl (G.low t b b' x y r hb hb' l (ds_le.2 h))
  · exact .inr (by grind)
/-- S1 at one point -/
theorem pair {t b b' x y} (hb : Bd b (2 * G.ε)) (hb' : Bd b' (2 * G.ε)) (h : ∀ c, Bd (G.F t b x c - G.F t b' y c) (2 * G.a)) :
    (G.d x y ≤ 4 * (G.C * G.a) ∨ G.ρ < G.d x y) ∧ (t = 0 ∨ t = G.T → G.d x y < G.ρ / 2) := by
  have s := G.sm; have a0 := G.a0; have e0 := G.ε0; have e1 := G.ε1; have r0 := G.ρ0
  refine ⟨(G.nf (hb.mono (by grind)) (hb'.mono (by grind)) h).imp (fun h => by grind) id, fun ht => ?_⟩
  have : G.d x y ≤ 2 * G.a + 4 * G.ε := ds_le.2 fun c => by
    have k := h c; have p := hb.mul (unit_bd (G.unit x) c); have q := hb'.mul (unit_bd (G.unit y) c)
    rcases ht with rfl | rfl
    · rw [G.F0, G.F0] at k; exact bdt ((k.neg.add p).add q.neg) (by grind) (by grind)
    · rw [G.F1, G.F1] at k; exact bdt ((k.add p.neg).add q) (by grind) (by grind)
  grind
/-- a distance that is very small or > ρ, at two points of a cube: the masks agree -/
theorem jump {P Q : V → Gp} (hP : Pf P) (hQ : Pf Q) {D u x} (hx : Cube D u x) (h : G.d (P x) (Q x) ≤ 4 * (G.C * G.a) ∨ G.ρ < G.d (P x) (Q x))
    (k : G.d (P u) (Q u) ≤ 4 * (G.C * G.a) ∨ G.ρ < G.d (P u) (Q u)) : G.mu (P x) (Q x) = G.mu (P u) (Q u) ∧ G.nr (P x) (Q x) = G.nr (P u) (Q u) := by
  have a := G.d_a hP hQ hx (.refl D u); have s := G.sm; have a0 := G.a0; have r0 := G.ρ0
  unfold mu nr; rw [show (G.ρ / 2 ≤ G.d (P x) (Q x)) = (G.ρ / 2 ≤ G.d (P u) (Q u)) from propext (by constructor <;> intro <;> grind [Bd]),
    show (G.d (P x) (Q x) < G.ρ / 8) = (G.d (P u) (Q u) < G.ρ / 8) from propext (by constructor <;> intro <;> grind [Bd])]; exact ⟨rfl, rfl⟩
section
variable {D : List Nat} {u x : V}
/-- S1 for x, y and al -/
theorem al_far (h : ∀ i, i < 3 → Hit D u (dif (G.f i))) (hx : Cube D u x) :
    (G.d (X x) (Y x) ≤ 4 * (G.C * G.a) ∨ G.ρ < G.d (X x) (Y x)) ∧ (x 8 = 0 ∨ x 8 = G.T → G.d (X x) (Y x) < G.ρ / 2) :=
  G.pair (G.Fp_bd (G.bt_bd (x 9)).neg (G.cc_bd _) _ _) (G.Fp_bd (G.bt_bd (x 9)).neg (G.cc_bd _) _ _)
    fun c => match c with | 0 => G.f_small (h 0 (by omega)) hx | 1 => G.f_small (h 1 (by omega)) hx | 2 => G.f_small (h 2 (by omega)) hx
/-- S1 for z, w and be -/
theorem be_far (h : ∀ i, 3 ≤ i → i < 6 → Hit D u (dif (G.f i))) (hx : Cube D u x) :
    (G.d (Z x) (W x) ≤ 4 * (G.C * G.a) ∨ G.ρ < G.d (Z x) (W x)) ∧ (x 8 = 0 ∨ x 8 = G.T → G.d (Z x) (W x) < G.ρ / 2) :=
  G.pair (G.Fp_bd (G.bt_bd (x 9)) (G.cc_bd _).neg _ _) (G.Fp_bd (G.bt_bd (x 9)) (G.cc_bd _).neg _ _)
    fun c => match c with | 0 => G.f_small (h 3 (by omega) (by omega)) hx | 1 => G.f_small (h 4 (by omega) (by omega)) hx | 2 => G.f_small (h 5 (by omega) (by omega)) hx
/-- S1: where al1-3 change, μ(x, y) is constant, and if it is not 0 then the cube has no point at the times 0, T -/
theorem S1 (h : ∀ i, i < 3 → Hit D u (dif (G.f i))) (hx : Cube D u x) :
    G.mu (X x) (Y x) = G.mu (X u) (Y u) ∧ (G.mu (X u) (Y u) ≠ 0 → x 8 ≠ 0 ∧ x 8 ≠ G.T) := by
  have a := G.al_far h hx; have j := (G.jump X_pf Y_pf hx a.1 (G.al_far h (.refl D u)).1).1
  exact ⟨j, fun m => by have := G.mu_1 (j ▸ m); constructor <;> intro e <;> have := a.2 (by simp [e]) <;> grind⟩
theorem S1' (h : ∀ i, 3 ≤ i → i < 6 → Hit D u (dif (G.f i))) (hx : Cube D u x) :
    G.mu (Z x) (W x) = G.mu (Z u) (W u) ∧ (G.mu (Z u) (W u) ≠ 0 → x 8 ≠ 0 ∧ x 8 ≠ G.T) := by
  have a := G.be_far h hx; have j := (G.jump Z_pf W_pf hx a.1 (G.be_far h (.refl D u)).1).1
  exact ⟨j, fun m => by have := G.mu_1 (j ▸ m); constructor <;> intro e <;> have := a.2 (by simp [e]) <;> grind⟩
theorem S1m (h : ∀ i, i < 6 → Hit D u (dif (G.f i))) (hx : Cube D u x) : G.mm x = G.mm u ∧ (G.mm u ≠ 0 → x 8 ≠ 0 ∧ x 8 ≠ G.T) := by
  have a := G.S1 (fun i hi => h i (by omega)) hx; have b := G.S1' (fun i _ hi => h i hi) hx
  exact ⟨by unfold mm; rw [a.1, b.1], fun m => a.2 (G.mm_1 m).1⟩
/-- S2: where al, be, ka all change and mm ≠ 0, at each point x of the cube: the cross distances are very small or > ρ, b is not an end, the masks near are those at u -/
structure Cross (u x : V) : Prop where
  zx : G.d (Z x) (X x) ≤ 4 * (G.C * G.a) ∨ G.ρ < G.d (Z x) (X x)
  zy : G.d (Z x) (Y x) ≤ 4 * (G.C * G.a) ∨ G.ρ < G.d (Z x) (Y x)
  wx : G.d (W x) (X x) ≤ 4 * (G.C * G.a) ∨ G.ρ < G.d (W x) (X x)
  wy : G.d (W x) (Y x) ≤ 4 * (G.C * G.a) ∨ G.ρ < G.d (W x) (Y x)
  b : x 9 ≠ 0 ∧ x 9 ≠ G.B
  nzx : G.nr (Z x) (X x) = G.nr (Z u) (X u)
  nzy : G.nr (Z x) (Y x) = G.nr (Z u) (Y u)
  nwx : G.nr (W x) (X x) = G.nr (W u) (X u)
  nwy : G.nr (W x) (Y x) = G.nr (W u) (Y u)
  /-- no point is near two others, and some pair is near -/
  one : G.nr (Z x) (X x) + G.nr (Z x) (Y x) ≤ 1 ∧ G.nr (W x) (X x) + G.nr (W x) (Y x) ≤ 1 ∧ G.nr (Z x) (X x) + G.nr (W x) (X x) ≤ 1 ∧
    G.nr (Z x) (Y x) + G.nr (W x) (Y x) ≤ 1 ∧ 1 ≤ G.nr (Z x) (X x) + G.nr (Z x) (Y x) + G.nr (W x) (X x) + G.nr (W x) (Y x)
/-- one near pair, from its difference of values; at b = 0, B the pushes differ by 2ε -/
theorem cross1 {t x y z w} {b : Int} (h : ∀ c, Bd (G.Fp (G.bt b) (-G.cc b) t z w c - G.Fp (-G.bt b) (G.cc b) t x y c) (4 * G.a)) :
    (G.d z x ≤ 4 * (G.C * G.a) ∧ b ≠ 0 ∧ b ≠ G.B) ∨ G.ρ < G.d z x := by
  have e0 := G.ε0; have s := G.sm
  refine (G.nf ((G.Fp_bd (G.bt_bd b) (G.cc_bd b).neg _ _).mono (by grind)) ((G.Fp_bd (G.bt_bd b).neg (G.cc_bd b) _ _).mono (by grind)) h).imp (fun ⟨p, q⟩ => ⟨by grind, ?_, ?_⟩) id <;> rintro rfl
  · rw [G.bt_0 (Int.le_refl _), G.cc_0 (Int.le_refl _)] at q; grind [Bd]
  · rw [G.bt_B (Int.le_refl _), G.cc_B (Int.le_refl _)] at q; grind [Bd]
theorem S2 (h : ∀ i, i < 9 → Hit D u (dif (G.f i))) (m : G.mm u ≠ 0) (hx : Cube D u x) : G.Cross u x := by
  have key : ∀ x, Cube D u x → ((G.d (Z x) (X x) ≤ 4 * (G.C * G.a) ∧ x 9 ≠ 0 ∧ x 9 ≠ G.B) ∨ G.ρ < G.d (Z x) (X x)) ∧ ((G.d (Z x) (Y x) ≤ 4 * (G.C * G.a) ∧ x 9 ≠ 0 ∧ x 9 ≠ G.B) ∨ G.ρ < G.d (Z x) (Y x)) ∧
      ((G.d (W x) (X x) ≤ 4 * (G.C * G.a) ∧ x 9 ≠ 0 ∧ x 9 ≠ G.B) ∨ G.ρ < G.d (W x) (X x)) ∧ ((G.d (W x) (Y x) ≤ 4 * (G.C * G.a) ∧ x 9 ≠ 0 ∧ x 9 ≠ G.B) ∨ G.ρ < G.d (W x) (Y x)) ∧
      (G.d (Z x) (X x) ≤ 4 * (G.C * G.a) ∨ G.d (Z x) (Y x) ≤ 4 * (G.C * G.a) ∨ G.d (W x) (X x) ≤ 4 * (G.C * G.a) ∨ G.d (W x) (Y x) ≤ 4 * (G.C * G.a)) := fun x hx => by
    have s : ∀ i, i < 9 → Bd (G.gf i x) (2 * G.a) := fun i hi => G.f_small (h i hi) hx
    have a0 := G.a0; have sm := G.sm; have e0 := G.ε0; have r0 := G.ρ0
    have v : ∀ c, Bd (G.Fx x c - G.Fy x c) (2 * G.a) ∧ Bd (G.Fz x c - G.Fw x c) (2 * G.a) ∧ Bd (G.Fx x c + G.Fy x c - (G.Fz x c + G.Fw x c)) (2 * G.a) := fun c =>
      match c with | 0 => ⟨s 0 (by omega), s 3 (by omega), s 6 (by omega)⟩ | 1 => ⟨s 1 (by omega), s 4 (by omega), s 7 (by omega)⟩ | 2 => ⟨s 2 (by omega), s 5 (by omega), s 8 (by omega)⟩
    have zx : ∀ c, Bd (G.Fz x c - G.Fx x c) (4 * G.a) := fun c => by have := v c; grind [Bd]
    have zy : ∀ c, Bd (G.Fz x c - G.Fy x c) (4 * G.a) := fun c => by have := v c; grind [Bd]
    have wx : ∀ c, Bd (G.Fw x c - G.Fx x c) (4 * G.a) := fun c => by have := v c; grind [Bd]
    have wy : ∀ c, Bd (G.Fw x c - G.Fy x c) (4 * G.a) := fun c => by have := v c; grind [Bd]
    have A := G.cross1 zx; have B := G.cross1 zy; have C := G.cross1 wx; have E := G.cross1 wy
    refine ⟨A, B, C, E, Classical.byContradiction fun n => ?_⟩
    have m' := G.mm_1 m; have m1 := G.mu_1 ((G.S1 (fun i hi => h i (by omega)) hx).1 ▸ m'.1); have m2 := G.mu_1 ((G.S1' (fun i _ hi => h i (by omega)) hx).1 ▸ m'.2)
    have bx := G.Fp_bd (G.bt_bd (x 9)).neg (G.cc_bd (x 9)) (X x) (Y x); have by' := G.Fp_bd (G.bt_bd (x 9)).neg (G.cc_bd (x 9)) (Y x) (X x)
    have bz := G.Fp_bd (G.bt_bd (x 9)) (G.cc_bd (x 9)).neg (Z x) (W x); have bw := G.Fp_bd (G.bt_bd (x 9)) (G.cc_bd (x 9)).neg (W x) (Z x)
    exact G.quad (x 8) _ _ _ _ (X x) (Y x) (Z x) (W x) (bx.mono (by grind)) (by'.mono (by grind)) (bz.mono (by grind)) (bw.mono (by grind))
      (show _ ≤ G.d _ _ by grind) (show _ ≤ G.d _ _ by rw [G.d_comm]; grind) (show _ ≤ G.d _ _ by rw [G.d_comm]; grind) (show _ ≤ G.d _ _ by rw [G.d_comm]; grind)
      (show _ ≤ G.d _ _ by rw [G.d_comm]; grind) (show _ ≤ G.d _ _ by grind)
      ⟨ds_le.2 fun c => (v c).1.mono (by grind), ds_le.2 fun c => bdt (zx c).neg (by dsimp only [Fz, Fx, Fp]; grind) (by grind), ds_le.2 fun c => bdt (wx c).neg (by dsimp only [Fw, Fx, Fp]; grind) (by grind)⟩
  have ⟨A, B, C, E, o⟩ := key x hx; have ⟨A', B', C', E', _⟩ := key u (.refl D u)
  have w : ∀ {p q : α} {R}, (p ≤ q ∧ R) ∨ G.ρ < p → p ≤ q ∨ G.ρ < p := fun h => h.imp And.left id
  have m' := G.mm_1 m; have m1 := G.mu_1 ((G.S1 (fun i hi => h i (by omega)) hx).1 ▸ m'.1); have m2 := G.mu_1 ((G.S1' (fun i _ hi => h i (by omega)) hx).1 ▸ m'.2)
  have r0 := G.ρ0; have sm := G.sm
  have two : ∀ p q r : Gp, G.ρ / 2 ≤ G.d p q → G.nr r p + G.nr r q ≤ 1 := fun p q r h => by
    have := G.d_tri p r q; rw [G.d_comm p r] at this
    rcases G.nr_01 r p with e | e <;> rcases G.nr_01 r q with e' | e' <;> rw [e, e'] <;> try omega
    have := G.nr_1 (x := r) (y := p) (by omega); have := G.nr_1 (x := r) (y := q) (by omega); grind
  have near : ∀ {p q}, G.d p q ≤ 4 * (G.C * G.a) → G.nr p q = 1 := fun h => ite_eq_left (by grind)
  have t1 := two _ _ (Z x) m1; have t2 := two _ _ (W x) m1; have t3 := two _ _ (X x) m2; have t4 := two _ _ (Y x) m2
  rw [G.nr_comm (X x), G.nr_comm (X x)] at t3; rw [G.nr_comm (Y x), G.nr_comm (Y x)] at t4
  exact ⟨w A, w B, w C, w E, by grind, (G.jump Z_pf X_pf hx (w A) (w A')).2, (G.jump Z_pf Y_pf hx (w B) (w B')).2, (G.jump W_pf X_pf hx (w C) (w C')).2, (G.jump W_pf Y_pf hx (w E) (w E')).2,
    t1, t2, t3, t4, by
      have := G.nr_01 (Z x) (X x); have := G.nr_01 (Z x) (Y x); have := G.nr_01 (W x) (X x); have := G.nr_01 (W x) (Y x)
      rcases o with o | o | o | o <;> have := near o <;> omega⟩
end
/-! ## `Face`, `Const`, `Inv`, `Sym2` for lists that contain the functions f i -/
section
variable {N : Nat → Nat} {D : List Nat} {v : V} {c : V → Int} {L : List (V → Int)}
/-- the faces of t, by S1 (al and be) -/
theorem face_t (hN : N 8 = G.T) (hc : ∀ u, c u ≠ 0 → G.mm u ≠ 0) (hL : ∀ i, i < 6 → G.f i ∈ L) : Face N D v c L 8 :=
  .inr (.inr fun E u _ _ e H => Classical.byContradiction fun n => by
    have := (G.S1m (fun i hi => H _ (hL i hi)) (.refl E u)).2 (hc u n); rw [hN] at e; omega)
/-- the faces of b, by S2 (al, be and ka) -/
theorem face_b (hN : N 9 = G.B) (hc : ∀ u, c u ≠ 0 → G.mm u ≠ 0) (hL : ∀ i, i < 9 → G.f i ∈ L) : Face N D v c L 9 :=
  .inr (.inr fun E u _ _ e H => Classical.byContradiction fun n => by
    have := (G.S2 (fun i hi => H _ (hL i hi)) (hc u n) (.refl E u)).b; rw [hN] at e; omega)
/-- all faces but those of b, b', l -/
theorem faces {i} (hi : i < 9) (hN : N i = G.len 0 i) (hD : i ∈ [0, 1, 4, 5] → i + 2 ∈ D) (hF : G.Fam PS c) (hA : ∀ a ∈ L, G.Fam PS a) (hc : ∀ u, c u ≠ 0 → G.mm u ≠ 0)
    (hL : ∀ i, i < 6 → G.f i ∈ L) : Face N D v c L i := by
  by_cases e : i = 8
  · subst e; exact G.face_t hN hc hL
  · exact G.face07 (by omega) hN hD hF hA
theorem const_mm (hL : ∀ i, i < 6 → G.f i ∈ L) : Const N D v G.mm L := fun _ _ H _ hi =>
  (G.S1m (fun i h => H _ (hL i h)) (Edge.up ⟨hi, rfl, .refl D _⟩)).1
/-- at b = 0, B, by S2, ka3 is constant where the other functions change -/
theorem const_ka (h9 : 9 ∉ D) (hv : v 9 = 0 ∨ v 9 = G.B) (hL : ∀ i, i < 8 → G.f i ∈ L) : Const N D v (fun u => G.mm u * G.f 8 u) L := fun u hu H i hi => by
  dsimp only; rw [G.const_mm (fun i h => hL i (by omega)) u hu H i hi]; by_cases m : G.mm u = 0
  · rw [m]; simp
  by_cases k : dif (G.f 8) i u = 0
  · unfold dif at k; congr 1; omega
  have := (G.S2 (D := D) (fun j hj => by
    by_cases e : j = 8
    · subst e; exact ⟨i, u, ⟨hi, rfl, .refl D u⟩, k⟩
    · exact H _ (hL j (by omega))) m (.refl D u)).b
  rw [(hu 9).2 h9] at this; omega
end
/-! ## The ends of a homotopy -/
/-- the ends in the conclusions of `homotopy_...` are integrals at another base point -/
theorem sl_box {n D l v c L} (nd : D.Nodup) (h : l ∉ D) (x : Int) :
    box n D (fun u => sl l x c u * wd (L.map (sl l x)) D u) v = box n D (fun u => c u * wd L D u) (Coch.set l x v) := by
  rw [box_set h]; congr 1; funext u; rw [wd_set nd h]; rfl
/-- a function that is constant over the box gives 0 -/
theorem box_dead {n D v L} {c : V → Int} {a : V → Int} (nd : D.Nodup) (ha : a ∈ L) (h : ∀ x y : V, (∀ i, i ∉ D → x i = v i ∧ y i = v i) → a x = a y) :
    box n D (fun u => c u * wd L D u) v = 0 := box_zero nd fun u hu => by
  by_cases k : wd L D u = 0
  · rw [k, Int.mul_zero]
  obtain ⟨i, x, ⟨hi, _, hx⟩, ne⟩ := wd_ne (.top nd u) k a ha
  refine absurd ?_ ne; unfold dif; rw [h (Coch.up i x) x fun j hj => ?_, Int.sub_self]
  have := (hx j).resolve_right (fun k => hj k.1); have := (hu j).2 hj; have : j ≠ i := by rintro rfl; exact hj hi
  simp only [Coch.up]; rw [ite_eq_right this]; omega
/-- the base point 0 with b := x -/
def zb (x : Int) : V := Coch.set 9 x fun _ => 0
section
variable {l : Nat} {D : List Nat} {v : V} (nd : D.Nodup)
include nd
/-- the exchanges. For a given D the hypotheses except hv are proved by `decide`; for v = zb x see `zb_1`, `zb_2`, `zb_t`. -/
theorem inv1 (p : (D.map exy).Perm D) (s : sgn (D.map exy) = sgn D) (hv : ∀ i, v (exy i) = v i) : Inv (G.len l) D v exy :=
  .of exy_inv (fun i => by match i with | 0 | 1 | 2 | 3 | _ + 4 => rfl) hv nd p s
theorem inv2 (p : (D.map ezw).Perm D) (s : sgn (D.map ezw) = sgn D) (hv : ∀ i, v (ezw i) = v i) : Inv (G.len l) D v ezw :=
  .of ezw_inv (fun i => by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl) hv nd p s
theorem invt (p : (D.map tau).Perm D) (s : sgn (D.map tau) = sgn D) (hv : ∀ i, v (tau i) = v i) : Inv (G.len l) D v tau :=
  .of tau_inv (fun i => by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl) hv nd p s
end
theorem zb_1 (x) : ∀ i, zb x (exy i) = zb x i := fun i => by match i with | 0 | 1 | 2 | 3 | _ + 4 => rfl
theorem zb_2 (x) : ∀ i, zb x (ezw i) = zb x i := fun i => by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl
theorem zb_t (x) : ∀ i, zb x (tau i) = zb x i := fun i => by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl
/-- `Sym2` for the functions g i, i in I, that are f i or are not changed by the exchanges -/
theorem sym2 {n : Nat → Nat} {D v c I} {g : Nat → V → Int} (h1 : Inv n D v exy) (h2 : Inv n D v ezw) (s1 : (I.map e1).prod = -1) (s2 : (I.map e2).prod = -1)
    (hg : ∀ i ∈ I, g i = G.f i ∨ (e1 i = 1 ∧ e2 i = 1 ∧ ∀ u, g i (act exy u) = g i u ∧ g i (act ezw u) = g i u))
    (hc : Const n D v c (G.f 9 :: I.map g)) (hs : ∀ u, c (act exy u) = c u ∧ c (act ezw u) = c u) (m : ∀ u, c u ≠ 0 → G.mm u ≠ 0) :
    Sym2 n D v exy ezw c (G.f 9) (G.f 10) (G.f 11) (G.f 12) I g e1 e2 where
  inv1 := h1
  inv2 := h2
  sign1 := s1
  sign2 := s2
  const := hc
  mask := fun u _ => hs u
  flip := fun u _ n x hx => by
    have ⟨a, b⟩ := G.mm_ne (m u n) hx
    refine ⟨G.flip a b, fun i hi => ?_⟩
    rcases hg i hi with e | ⟨p, q, k⟩
    · rw [e]; exact ⟨G.rel1 (.inr a), G.rel2 (.inr b)⟩
    · rw [p, q]; exact ⟨relS (k x).1, relS (k x).2⟩
end Grid
end Sheets
