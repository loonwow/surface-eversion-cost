/- Part P: what sections 4-6 of FOUR-SHEETS.md use from the geometry, on a finite grid. (AI-written, not read by a person.)
   `Grid`: the facts (P1)-(P7); `grid`: a `Data` gives a `Grid`. After that only `Grid` is used.
   No range conditions: outside of 0 ≤ k ≤ 2K, 0 ≤ t ≤ T, 0 ≤ b ≤ B, 0 ≤ l ≤ m everything is cut off, so all facts hold for all integers and `Slow` in all cubes.
   (P1)-(P7) are the fields of `Grid`. Do not unfold U or F.
   COORDINATES: x = X u = (u 0, u 2), y = Y u = (u 1, u 3), z = Z u = (u 4, u 6), w = W u = (u 5, u 7), t = u 8, b = u 9, b' = u 10, l = u 11.   PS = [X, Y, Z, W].
   LENGTHS: G.len l; l is the length of coordinate 11 (G.m in 5.5). Base point: zb b.
   FUNCTIONS: G.f i : V → Int is the sign of the real function G.gf i:  0-2 al, 3-5 be, 6-8 ka, 9 e, 10 ψ, 11 e', 12 ψ'. The lists of FOUR-SHEETS.md are lists of numbers, `I.map G.f`.
   MASKS: mu (d ≥ ρ/2), nr (d < ρ/8), mm = μ(x,y) μ(z,w); values 0, 1.

   For 4 and 5.1-5.3 :
     inv1, inv2, invt   the exchanges as `Inv`, for any list of directions; the rest by `decide`; zb_1, zb_2, zb_t.
     rel1, rel2, relt   the table as `Rel`, signs e1, e2, et; under tau i becomes ti i. relt joins `sl 9 0` and `sl 9 G.B`. mm_ne: where mm ≠ 0 the points are different in the whole cube.
     f_same1, f_same2, mm_s1, mm_s2, mm_tau; nr goes over by `rfl`.
     faces, face_b      `Face` for i < 9 and for b (9).   const_mm, const_ka: `Const`.
     S1m, S2            the support facts. S2 gives a `Cross`: near(z, x) is constant, no point near two others (`one`, for the six cases of 5.2), b not at an end.
     sl_box             the ends of a homotopy.
   For 5.4-5.6:
     hr, h              the real functions of 5.5 (hal, hbe, hka, hde; hbe uses hal) and their signs; hr_sl: they are a-slow, also in l; hg_0, hg_1: their values at l = 0 and l = m.
                        gf i is hr i at l = 0 (hr_0, gf_hr), so gf_sl and fam_f follow from hr_sl and hr_fam.
     small              where a sign changes, its real function is at most 2a in the cube. nf: then two points are very near or > ρ apart; jump: a near or far mask is constant.
   For 5.6-6:
     al2 P Q            the signs of the difference of the surface at two moving points, without push; al2_sep with sep: the mask is constant, and 0 at the ends of t.
     Pf, Sl             slowness for any moving points and functions (Pf.co, Pf.mk; two steps in p are allowed), with Sl.add, Sl.sub, Sl.mul ...
     Fam                `Fam.per`, `Fam.pole`: faces for any list of points; can_p, can_k, can_add, op_op, rf_c. face07: for x, y, z, w.
     xpos, xneg, xn, x3n, yn, y3n, pos, U_mid, ref, anti, F0, F1: (P1)-(P3). G.rf, G.op: reflected and opposite point. O, Ot: order and ties.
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
theorem fr_ref (i : Int) : (fr N (N - i) : α) = 1 - fr N i := by
  have := inv1 (Npos (α := α) h)
  unfold fr; rw [show ci N (N - i) = N - ci N i by unfold ci; grind, Ring.intCast_sub]; grind
theorem fr_01 (i) : 0 ≤ (fr N i : α) ∧ (fr N i : α) ≤ 1 := by
  have a : ∀ i, 0 ≤ (fr N i : α) := fun i => mul_nn (castnn (by unfold ci; grind)) (lle (Ninv h))
  have := a (N - i); rw [fr_ref h] at this; exact ⟨a i, by grind⟩
theorem fr_pos {i : Int} (k : 0 < i) : (0 : α) < fr N i := OrderedRing.mul_pos (OrderedRing.pos_intCast_of_pos _ (by unfold ci; grind)) (Ninv h)
theorem fr_step {i j : Int} (a : i ≤ j + 1) (b : j ≤ i + 1) : Bd (fr N i - fr N j : α) ((N : Int) : α)⁻¹ := by
  have : ∀ {i j : Int}, i ≤ j + 1 → (ci N i : α) ≤ ci N j + 1 := fun {i j} k => by
    have : ((ci N i : Int) : α) ≤ ((ci N j + 1 : Int) : α) := cast_le (by unfold ci; grind)
    rwa [Ring.intCast_add, Ring.intCast_one] at this
  have p := mul_nn (show (0:α) ≤ (ci N j : α) + 1 - ci N i by have := this a; grind) (lle (Ninv (α := α) h))
  have q := mul_nn (show (0:α) ≤ (ci N i : α) + 1 - ci N j by have := this b; grind) (lle (Ninv (α := α) h))
  unfold fr; constructor <;> grind
end
theorem fr_half {K : Nat} (h : 1 ≤ K) (k : Int) : (fr (2 * K) k : α) < 1/2 ↔ k < K := by
  have o := OrderedRing.zero_lt_one (R := α); have h2 : 1 ≤ 2 * K := by omega
  have i := inv1 (Npos (α := α) h2); have p := Ninv (α := α) h2
  have e : (((2 * K : Nat) : Int) : α) = 2 * ((K : Int) : α) := by rw [show ((2 * K : Nat) : Int) = 2 * (K : Int) by omega, Ring.intCast_mul]; grind
  rw [e] at i p
  rw [show k < K ↔ ci (2 * K) k < K by unfold ci; grind]; unfold fr; rw [e]; constructor <;> intro a
  · refine OrderedRing.lt_of_intCast_lt_intCast (R := α) _ _ (Classical.byContradiction fun n => ?_)
    have := mul_nn (show (0:α) ≤ (ci (2 * K) k : α) - ((K : Int) : α) by grind) (lle p); grind
  · have := OrderedRing.mul_pos (show (0:α) < ((K : Int) : α) - (ci (2 * K) k : α) by have := cast_lt (α := α) a; grind) p; grind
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
  (ρ ε C κ a e : α)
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
  κ0 : 0 < κ
  κ1 : 1000 * C ^ 2 * κ ≤ ρ
  a0 : 0 < a
  tiny : 1000000000 * C * a ≤ ε * ρ ^ 2 * κ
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
  /-- (P7), the mesh; for the real functions see `hr_sl` -/
  Us : ∀ {x y}, nb x y → ds (U x) (U y) ≤ e
  Fs : ∀ {t t' : Int} {b x y}, t ≤ t' + 1 → t' ≤ t + 1 → Bd b 1 → nb x y → ds (F t b x) (F t' b y) ≤ e
  Be : 2 * ((B : Int) : α)⁻¹ ≤ e
  me : 4 * C * ((m : Int) : α)⁻¹ ≤ e

section
variable (H : Complete α)
include H
theorem U_per' (k p : α) (z : Int) : U (k, p + 4 * (z : α)) = U (k, p) := by
  have t : ∀ (n : Nat) p, U (k, p + 4 * (((n : Int) : Int) : α)) = U (k, p) := fun n => by
    induction n with
    | zero => intro p; rw [show ((0 : Nat) : Int) = 0 from rfl, Ring.intCast_zero, show p + 4 * 0 = p by grind]
    | succ n i =>
      intro p; rw [show ((n + 1 : Nat) : Int) = n + 1 by omega, Ring.intCast_add, Ring.intCast_one,
        show p + 4 * ((((n : Int) : Int) : α) + 1) = p + 4 * ((n : Int) : α) + 4 by grind, U_per H, i]
  rcases (show z = (z.natAbs : Int) ∨ z = -(z.natAbs : Int) by omega) with e | e <;> rw [e]
  · exact t _ p
  · rw [← t z.natAbs, Ring.intCast_neg]; congr 2; grind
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
  rw [b.1, q, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_mul, ← U_per' H _ ((y.2 : α) * _) z, show ((4 : Int) : α) = 4 from Ring.intCast_ofNat 4]; congr 2
  clear H h c d; generalize ((n : Int) : α) = N at *; generalize (z : α) = Z; generalize (y.2 : α) = Y; grind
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
  have c2 := pow_ps (show 0 < D.C by grind) 2
  obtain ⟨κ, k0, k1⟩ := small (show 0 ≤ 1000 * D.C ^ 2 by grind) r0
  obtain ⟨a1, a10, a2⟩ := small (show 0 ≤ 1000000000 * D.C by grind) (OrderedRing.mul_pos (OrderedRing.mul_pos e0 (pow_ps r0 2)) k0)
  obtain ⟨a, a0, l1, l2⟩ := min2 a10 h0
  have tiny := Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left l1 (show 0 ≤ 1000000000 * D.C by grind)) a2
  obtain ⟨e, e0', ea⟩ := small (show 0 ≤ 400 * D.C by grind) a0
  obtain ⟨δ, d0, sl⟩ := D.slow e e0'
  obtain ⟨δ', d0', _, _⟩ := min2 d0 e0'
  obtain ⟨x, x0, hx⟩ := small (show 0 ≤ 4 * D.C by grind) e0'
  obtain ⟨y, y0, _, _⟩ := min2 d0' x0
  obtain ⟨n, n1, hn⟩ := arch H y0
  have T0 := Ninv (α := α) n1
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
  have ki : ∀ k : Int, 0 < k → k < 2 * n → (0:α) < fr (2 * n) k ∧ (fr (2 * n) k : α) < 1 := fun k a b =>
    ⟨fr_pos n2 a, by have := fr_pos (α := α) n2 (show 0 < 2 * (n : Int) - k by omega); rw [ks] at this; grind⟩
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
  refine ⟨{
    K := n, n := n, T := n, B := n, m := n, ρ := D.ρ, ε := D.ε, C := D.C, a := a, κ := κ, e := e, U := fun x => U (pt x), F := fun t b x => D.F (tm t) b (pt x)
    K1 := n1, n1 := n1, T1 := n1, B1 := n1, m1 := n1, κ0 := k0, κ1 := k1, ρ0 := r0, ρ1 := r1, ε0 := e0, ε1 := e1, C1 := c1, a0 := a0, tiny := tiny, e0 := e0', ea := ea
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
    me := by have := mul_nn (show 0 ≤ x - ((n : Int) : α)⁻¹ by grind) (show 0 ≤ 4 * D.C by grind); grind }⟩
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
/-- a coordinate may be fixed -/
theorem Sl.set {r : α} {g} (h : Sl r g) (l y) : Sl r fun u => g (Coch.set l y u) := fun D v p q a b => by
  have k : ∀ x, Cube D v x → Cube D (Coch.set l y v) (Coch.set l y x) := fun x h i => by have := h i; simp only [Coch.set]; split <;> simp_all
  exact h D _ _ _ (k p a) (k q b)
theorem cube_1 {D : List Nat} {v x y : V} (a : Cube D v x) (b : Cube D v y) (i : Nat) : x i ≤ y i + 1 := by have := a i; have := b i; omega
theorem Tf.co (i : Nat) : Tf fun u => u i := fun _ _ _ _ a b => cube_1 a b i
/-- any point whose coordinates change by at most 1 and 2 -/
theorem Pf.mk {a b : V → Int} (ha : Tf a) (hb : ∀ D v x y, Cube D v x → Cube D v y → b x ≤ b y + 2) : Pf fun u => (a u, b u) := fun _ _ _ _ p q =>
  ⟨⟨ha _ _ _ _ p q, ha _ _ _ _ q p⟩, hb _ _ _ _ p q, hb _ _ _ _ q p⟩
theorem Pf.co (i j : Nat) : Pf fun u => (u i, u j) := .mk (.co i) fun _ _ _ _ a b => by have := cube_1 a b j; omega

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
/-- a statement about all elements of an explicit list -/
macro "all_mem" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] $[$l]?)
namespace Grid
variable (G : Grid α)
/-- the reflected and the opposite point -/
def rf (x : Gp) : Gp := (2 * G.K - x.1, x.2)
def op (x : Gp) : Gp := (2 * G.K - x.1, x.2 + 2 * G.n)
abbrev cn (x : Gp) : Gp := can G.K G.n x
noncomputable def d (x y : Gp) : α := ds (G.U x) (G.U y)
theorem rf_pf {P} (h : Pf P) : Pf fun u => G.rf (P u) := fun _ _ _ _ a b => by have := h _ _ _ _ a b; unfold nb at *; unfold Grid.rf; dsimp only; omega
/-- the numbers in the form in which they are used -/
theorem sm : (0 < G.a ∧ 0 < G.e ∧ 0 < G.ε ∧ G.ε ≤ G.ρ / 10 ∧ 0 < G.ρ ∧ G.ρ ≤ 1/10 ∧ 1 ≤ G.C) ∧
    G.a ≤ G.C * G.a ∧ 100000000 * (G.C * G.a) ≤ G.ε ∧ 1000000000 * (G.C * G.a) ≤ G.ρ ∧ G.e ≤ G.C * G.e ∧ 400 * (G.C * G.e) ≤ G.a ∧
    1000000 * G.a ≤ G.ρ * G.ρ := by
  have c1 := G.C1; have r0 := G.ρ0; have r1 := G.ρ1; have e0 := G.ε0; have e1 := G.ε1; have a0 := G.a0; have t := G.tiny; have e0' := G.e0; have := G.ea; have k0 := G.κ0
  have ca := mul_nn (show 0 ≤ G.C - 1 by grind) (lle a0); have ce := mul_nn (show 0 ≤ G.C - 1 by grind) (lle e0')
  have c2 := mul_nn (mul_nn (show 0 ≤ G.C - 1 by grind) (show 0 ≤ G.C + 1 by grind)) (lle k0)
  have r2 := mul_nn (show 0 ≤ 1/10 - G.ρ by grind) (show 0 ≤ 1/10 + G.ρ by grind)
  have er := mul_nn (mul_nn (lle e0) r2) (lle k0); have ek := mul_nn (lle e0) (show 0 ≤ 1/100 - G.κ by have := G.κ1; grind)
  have q := mul_nn (show 0 ≤ 1 - G.ε * G.κ by grind) (mul_nn (lle r0) (lle r0))
  exact ⟨⟨a0, e0', e0, e1, r0, r1, c1⟩, by grind, by grind, by grind, by grind, by grind, by grind⟩
theorem d_comm (x y) : G.d x y = G.d y x := ds_comm ..
theorem d_tri (x y z) : G.d x z ≤ G.d x y + G.d y z := ds_tri ..
theorem d_0 {x y} (h : G.cn x = G.cn y) : G.d x y = 0 := by unfold d; rw [G.Uc h]; exact ds_self _
theorem U_2 (x y c) : Bd (G.U x c - G.U y c) 2 := bdt ((unit_bd (G.unit x) c).add (unit_bd (G.unit y) c).neg) (by grind) (by grind)
theorem U_mid (p) : G.U (G.K, p) 2 = 0 := by have := congrFun (G.ref G.K p) 2; rw [show 2 * (G.K : Int) - G.K = G.K by omega] at this; dsimp only at this; grind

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
/-- distances change by at most a -/
theorem d_a {D v x y} (a : Cube D v x) (b : Cube D v y) : Bd (G.d (P x) (Q x) - G.d (P y) (Q y)) G.a := by
  have := G.Us (hP _ _ _ _ a b); have := G.Us (hP _ _ _ _ b a); have := G.Us (hQ _ _ _ _ a b); have := G.Us (hQ _ _ _ _ b a); have := G.sm
  have := G.d_tri (P x) (P y) (Q x); have := G.d_tri (P y) (Q y) (Q x); have := G.d_tri (P y) (P x) (Q y); have := G.d_tri (P x) (Q x) (Q y); unfold d at *; constructor <;> grind
theorem dU_sl (c) : Sl G.a fun u => G.U (P u) c - G.U (Q u) c := ((G.U_sl hP c).sub (G.U_sl hQ c)).mono (by have := G.sm; grind)
/-- the difference of two moving points of the surface -/
theorem dF_sl {β β' : V → α} (h : Sl (2 * G.e) β) (h' : Sl (2 * G.e) β') (hb : ∀ u, Bd (β u) 1) (hb' : ∀ u, Bd (β' u) 1) (c) :
    Sl G.a fun u => G.F (u 8) (β u) (P u) c - G.F (u 8) (β' u) (Q u) c :=
  ((G.F_sl hP (.co 8) h hb c).sub (G.F_sl hQ (.co 8) h' hb' c)).mono (by have := G.sm; grind)
end
theorem εe : G.ε * G.e ≤ 1/100 * G.e := by have := mul_nn (show 0 ≤ 1/100 - G.ε by have := G.sm; grind) (lle G.e0); grind
/-- the push of b, exactly -ε, ε at b = 0, B; the tent; ζ -/
def bt (b : Int) : α := G.ε * (2 * fr G.B b - 1)
open Classical in
noncomputable def cc (b : Int) : α := if (fr G.B b : α) ≤ 1/2 then 2 * fr G.B b else 2 - 2 * fr G.B b
def ze (x y : Gp) : α := G.ε / 8 * (G.U x 1 - G.U y 1)
theorem bt_0 {b} (h : b ≤ 0) : G.bt b = -G.ε := by unfold bt; rw [fr_0 G.B1 h]; grind
theorem bt_B {b} (h : (G.B : Int) ≤ b) : G.bt b = G.ε := by unfold bt; rw [fr_1 G.B1 h]; grind
theorem cc_0 {b} (h : b ≤ 0) : G.cc b = 0 := by unfold cc; rw [fr_0 G.B1 h]; have := OrderedRing.zero_lt_one (R := α); split <;> grind
theorem cc_B {b} (h : (G.B : Int) ≤ b) : G.cc b = 0 := by unfold cc; rw [fr_1 G.B1 h]; have := OrderedRing.zero_lt_one (R := α); split <;> grind
theorem bt_bd (b) : Bd (G.bt b) G.ε := by
  have := fr_01 (α := α) G.B1 b; have := mul_nn (lle G.ε0) this.1; have := mul_nn (lle G.ε0) (show (0:α) ≤ 1 - fr G.B b by grind); unfold bt; constructor <;> grind
theorem bt_off {b r} (h : Bd (G.bt b) r) (k : r < G.ε) : b ≠ 0 ∧ b ≠ G.B := by
  constructor <;> rintro rfl
  · rw [G.bt_0 (Int.le_refl _)] at h; grind [Bd]
  · rw [G.bt_B (Int.le_refl _)] at h; grind [Bd]
theorem cc_01 (b) : 0 ≤ G.cc b ∧ G.cc b ≤ 1 := by have := fr_01 (α := α) G.B1 b; unfold cc; split <;> constructor <;> grind
theorem cc_bd (b) : Bd (G.cc b) 1 := by have := G.cc_01 b; constructor <;> grind
/-- c = 1 - |β|/ε -/
theorem cc_eq (b) {r} (h : Bd (G.bt b) r) : G.ε * (1 - G.cc b) ≤ r := by unfold cc; unfold bt at h; split <;> grind [Bd]
theorem ze_neg (x y) : G.ze y x = -G.ze x y := by unfold ze; grind
theorem ze_bd (x y) : Bd (G.ze x y) (G.ε / 4) := bdt ((Bd.self (show 0 ≤ G.ε / 8 by have := G.sm; grind)).mul (G.U_2 x y 1)) rfl (by grind)
theorem ze_sl {P Q} (hP : Pf P) (hQ : Pf Q) : Sl G.e fun u => G.ze (P u) (Q u) :=
  ((Sl.cst (G.ε / 8)).mul ((G.U_sl hP 1).sub (G.U_sl hQ 1)) (fun _ => .self (by have := G.sm; grind)) fun _ => G.U_2 _ _ 1).mono (by have := G.εe; have := G.sm; grind)
theorem bt_sl {t} (h : Tf t) : Sl (1/2 * G.e) fun u => G.bt (t u) := .of fun _ _ _ _ a b => by
  have := (Bd.self (lle G.ε0)).mul ((Bd.self (show (0:α) ≤ 2 by grind)).mul (fr_step (α := α) G.B1 (h _ _ _ _ a b) (h _ _ _ _ b a)))
  exact bdt this (by unfold bt; grind) (Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left G.Be (lle G.ε0)) (by have := G.εe; have := G.sm; grind))
theorem cc_sl {t} (h : Tf t) : Sl G.e fun u => G.cc (t u) := .of fun _ _ x y a b => by
  have f := fr_step (α := α) G.B1 (h _ _ _ _ a b) (h _ _ _ _ b a); have := G.Be
  unfold cc; clear a b; generalize (fr G.B (t x) : α) = p at *; generalize (fr G.B (t y) : α) = q at *; split <;> split <;> constructor <;> grind [Bd]
/-- The surface at x with the tent push; for y exchange x and y, for z, w use β, -s. -/
def Fp (β s : α) (t : Int) (x y : Gp) : Vec α := G.F t (β - s * G.ze x y) x
theorem Fp_bd {β s : α} (hb : Bd β G.ε) (hs : Bd s 1) (x y) : Bd (β - s * G.ze x y) (2 * G.ε) :=
  bdt (hb.add (hs.mul (G.ze_bd x y)).neg) (by grind) (by have := G.sm; grind)
theorem Fp_sl {P Q : V → Gp} (hP : Pf P) (hQ : Pf Q) {β s : V → α} {t} (ht : Tf t) (h : Sl (2 * G.e) β) (hb : ∀ u, Bd (β u) G.ε) (k : Sl (2 * G.e) s) (hs : ∀ u, Bd (s u) 1) (c) :
    Sl (5 * (G.C * G.e)) fun u => G.Fp (β u) (s u) (t u) (P u) (Q u) c := by
  have := G.sm; have := G.εe
  refine (G.F_sl hP ht (h.sub (k.mul (G.ze_sl hP hQ) hs fun u => G.ze_bd _ _)) (fun u => (G.Fp_bd (hb u) (hs u) (P u) (Q u)).mono (by grind)) c).mono ?_
  have := OrderedRing.mul_le_mul_of_nonneg_left (show 2 * G.e + (2 * G.e * (G.ε / 4) + 1 * G.e) ≤ 4 * G.e by grind) (show 0 ≤ G.C by have := G.sm; grind); grind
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
/-! ## The functions of the homotopy 5.5, with b' = 10 and l = 11. At l = 0 they are the functions above. -/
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
/-- 0-2 al, 3-5 be, 6-8 ka, 13 δ; the others do not move -/
noncomputable def hr : Nat → V → α
  | 0 => G.hal 0 | 1 => G.hal 1 | 2 => G.hal 2 | 3 => G.hbe 0 | 4 => G.hbe 1 | 5 => G.hbe 2 | 6 => G.hka 0 | 7 => G.hka 1 | 8 => G.hka 2 | 13 => G.hde | i => G.gf i
theorem hr_c (c : Fin 3) : G.hr c = G.hal c ∧ G.hr (3 + c) = G.hbe c ∧ G.hr (6 + c) = G.hka c := match c with | 0 | 1 | 2 => ⟨rfl, rfl, rfl⟩
theorem ll_01 (u : V) : 0 ≤ G.ll u ∧ G.ll u ≤ 1 := fr_01 G.m1 _
theorem ll_bd (u : V) : Bd (G.ll u) 1 ∧ Bd (1 - G.ll u) 1 := by have := G.ll_01 u; constructor <;> constructor <;> grind
theorem tE_bd (u : V) : Bd (G.tE u) G.ε := by
  have l := G.ll_01 u
  exact bdt (((Bd.self (show 0 ≤ 1 - G.ll u by grind)).mul (G.bt_bd (u 9))).add ((Bd.self l.1).mul (G.bt_bd (u 10)))) rfl (by grind)
theorem ts_bd (u : V) : Bd (G.ts u) 1 := bdt ((G.ll_bd u).2.mul (G.cc_bd _)) rfl (by grind)
/-- (P7) for the homotopy -/
theorem hg_sl (c) : Sl G.a (G.hal c) ∧ Sl G.a (G.hbe c) ∧ Sl G.a (G.hka c) ∧ Sl G.a G.hde := by
  have t := Tf.co 8; have s := G.sm; have me := G.me; have mi := lle (Ninv (α := α) G.m1)
  have i0 := mul_nn (show 0 ≤ G.C - 1 by grind) mi
  have L : Sl ((G.m : Int) : α)⁻¹ G.ll := .of fun _ _ _ _ a b => fr_step G.m1 (cube_1 a b 11) (cube_1 b a 11)
  have L' : Sl ((G.m : Int) : α)⁻¹ fun u => 1 - G.ll u := ((Sl.cst 1).sub L).mono (by grind)
  have lb := fun u => (G.ll_bd u).1; have lb' := fun u => (G.ll_bd u).2
  generalize ((G.m : Int) : α)⁻¹ = i at *
  have b := G.bt_sl (.co 9); have b' := G.bt_sl (.co 10); have bb := fun u : V => G.bt_bd (u 9); have bb' := fun u : V => G.bt_bd (u 10)
  have εi := mul_nn (show 0 ≤ 1/100 - G.ε by grind) mi
  have S : Sl (2 * G.e) G.ts := (L'.mul (G.cc_sl (.co 9)) lb' fun u => G.cc_bd _).mono (by grind)
  have E : Sl (2 * G.e) G.tE := ((L'.mul b lb' bb).add (L.mul b' lb bb')).mono (by grind)
  have B := b.mono (show 1/2 * G.e ≤ 2 * G.e by grind)
  have x := G.Fp_sl X_pf Y_pf t B.neg (fun u => (bb u).neg) S G.ts_bd c; have y := G.Fp_sl Y_pf X_pf t E.neg (fun u => (G.tE_bd u).neg) S G.ts_bd c
  have z := G.Fp_sl Z_pf W_pf t B bb S.neg (fun u => (G.ts_bd u).neg) c; have w := G.Fp_sl W_pf Z_pf t E G.tE_bd S.neg (fun u => (G.ts_bd u).neg) c
  have F0 : ∀ {P : V → Gp}, Pf P → Sl G.e fun u => G.F (u 8) 0 (P u) c := fun h => (G.F_sl h t (.cst 0) (fun _ => z01) c).mono (by grind)
  -- differences of values of F are at most 3C
  have F3 : ∀ {t β β' x y}, Bd β (2 * G.ε) → Bd β' (2 * G.ε) → Bd (G.F t β x c - G.F t β' y c) (3 * G.C) := fun {t β β' x y} h k => by
    have := mul_nn (show 0 ≤ G.C by grind) (show 0 ≤ 2 - ds (G.U x) (G.U y) by have := ds_le.2 (G.U_2 x y); grind)
    exact (ds_le.1 (G.up t β β' x y 1 (h.mono (by grind)) (k.mono (by grind)) (bdt (h.add k.neg) (by grind) (by grind))) c).mono (by grind)
  have z0 : Bd (0 : α) (2 * G.ε) := Bd.zero.mono (by grind)
  have dx := fun u => F3 (t := u 8) (G.Fp_bd (bb u).neg (G.ts_bd u) (X u) (Y u)) (G.Fp_bd (G.tE_bd u).neg (G.ts_bd u) (Y u) (X u)) (x := X u) (y := Y u)
  have dz := fun u => F3 (t := u 8) (G.Fp_bd (bb u) (G.ts_bd u).neg (Z u) (W u)) (G.Fp_bd (bb u).neg (G.ts_bd u) (X u) (Y u)) (x := Z u) (y := X u)
  have dw := fun u => F3 (t := u 8) (G.Fp_bd (G.tE_bd u) (G.ts_bd u).neg (W u) (Z u)) (G.Fp_bd (G.tE_bd u).neg (G.ts_bd u) (Y u) (X u)) (x := W u) (y := Y u)
  have dr := fun u : V => F3 (t := u 8) z0 z0 (x := X u) (y := G.rf (X u))
  have A : Sl (14 * (G.C * G.e)) (G.hal c) := ((L'.mul (x.sub y) lb' dx).add (L.mul ((F0 X_pf).sub (F0 (G.rf_pf X_pf))) lb dr)).mono (by grind)
  have ma : ∀ u, Bd (G.hal c u) (6 * G.C) := fun u => bdt (((lb' u).mul (dx u)).add ((lb u).mul (dr u))) rfl (by grind)
  refine ⟨A.mono (by grind), Sl.mono (((z.sub x).sub (L'.mul (w.sub y) lb' dw)).add (L'.mul A lb' ma)) (by grind),
    Sl.mono (((L'.mul (z.sub x) lb' dz).add (w.sub y)).neg) (by grind), ?_⟩
  exact Sl.mono ((L'.mul (b'.sub b) lb' fun u => bdt ((bb' u).add (bb u).neg) (by grind) (Std.le_refl _)).add (L.mul (G.ze_sl X_pf Y_pf) lb fun u => G.ze_bd _ _)) (by grind)
/-- the ends -/
theorem hg_0 {u : V} (h : u 11 = 0) (c) : G.hal c u = G.Fx u c - G.Fy u c ∧ G.hbe c u = G.Fz u c - G.Fw u c ∧ G.hka c u = G.Fx u c + G.Fy u c - (G.Fz u c + G.Fw u c) ∧
    G.hde u = G.bt (u 10) - G.bt (u 9) := by
  have l : G.ll u = 0 := fr_0 G.m1 (Int.le_of_eq h)
  have s : G.ts u = G.cc (u 9) := by unfold ts; rw [l]; grind
  have e : G.tE u = G.bt (u 9) := by unfold tE; rw [l]; grind
  have x : G.Hx u = G.Fx u := by unfold Hx; rw [s]; rfl
  have y : G.Hy u = G.Fy u := by unfold Hy; rw [s, e]; rfl
  have z : G.Hz u = G.Fz u := by unfold Hz; rw [s]; rfl
  have w : G.Hw u = G.Fw u := by unfold Hw; rw [s, e]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hbe, hka, hal, hde, l, x, y, z, w] <;> grind
theorem hg_1 {u : V} (h : u 11 = G.m) (c) : G.hal c u = G.F (u 8) 0 (X u) c - G.F (u 8) 0 (G.rf (X u)) c ∧
    G.hbe c u = G.F (u 8) (G.bt (u 9)) (Z u) c - G.F (u 8) (-G.bt (u 9)) (X u) c ∧
    G.hka c u = -(G.F (u 8) (G.bt (u 10)) (W u) c - G.F (u 8) (-G.bt (u 10)) (Y u) c) ∧ G.hde u = G.ze (X u) (Y u) := by
  have l : G.ll u = 1 := fr_1 G.m1 (Int.le_of_eq h.symm)
  have s : G.ts u = 0 := by unfold ts; rw [l]; grind
  have e : G.tE u = G.bt (u 10) := by unfold tE; rw [l]; grind
  have p : ∀ (β : α) t x y, G.Fp β 0 t x y = G.F t β x ∧ G.Fp β (-0) t x y = G.F t β x := fun β t x y => by unfold Fp; constructor <;> congr 1 <;> grind
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hbe, hka, hal, hde, l, Hx, Hy, Hz, Hw, s, e, p] <;> grind

theorem hr_0 {u : V} (h : u 11 = 0) {i} (hi : i < 13) : G.hr i u = G.gf i u := by
  have k := G.hg_0 h
  match i with
  | 0 => exact (k 0).1 | 1 => exact (k 1).1 | 2 => exact (k 2).1 | 3 => exact (k 0).2.1 | 4 => exact (k 1).2.1 | 5 => exact (k 2).2.1
  | 6 => exact (k 0).2.2.1 | 7 => exact (k 1).2.2.1 | 8 => exact (k 2).2.2.1 | 9 | 10 | 11 | 12 => rfl
theorem gf_hr (i) : ∃ j, G.gf i = fun u => G.hr j (Coch.set 11 0 u) := by
  by_cases h : i < 13
  · exact ⟨i, funext fun u => .trans (by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl) (G.hr_0 (u := Coch.set 11 0 u) rfl h).symm⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 13 := ⟨i - 13, by omega⟩; exact ⟨12, rfl⟩
theorem hr_sl (i) : Sl G.a (G.hr i) := by
  have k := G.hg_sl
  match i with
  | 0 => exact (k 0).1 | 1 => exact (k 1).1 | 2 => exact (k 2).1 | 3 => exact (k 0).2.1 | 4 => exact (k 1).2.1 | 5 => exact (k 2).2.1
  | 6 => exact (k 0).2.2.1 | 7 => exact (k 1).2.2.1 | 8 => exact (k 2).2.2.1 | 13 => exact (k 0).2.2.2
  | 9 => exact G.dU_sl X_pf Y_pf 0 | 10 => exact G.dU_sl X_pf Y_pf 2 | 11 => exact G.dU_sl Z_pf W_pf 0 | 12 | _ + 14 => exact G.dU_sl Z_pf W_pf 2
theorem gf_sl (i) : Sl G.a (G.gf i) := by obtain ⟨j, e⟩ := G.gf_hr i; rw [e]; exact (G.hr_sl j).set 11 0

/-! ## Order, ties, signs -/
open Classical in
/-- 1 if can x > can y. For different can x, can y: O y x = 1 - O x y -/
noncomputable def O (x y : Gp) : Int := if (G.cn y).1 < (G.cn x).1 ∨ (G.cn y).1 = (G.cn x).1 ∧ (G.cn y).2 < (G.cn x).2 then 1 else 0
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
/-- the ties of the homotopy: at l = 0 the old ones, at l > 0 those that are wanted at l = m -/
noncomputable def ht (i : Nat) (u : V) : Int := if u 11 ≤ 0 then (if i = 13 then 1 else G.tie i u) else match i with
  | 0 | 1 | 2 => G.Ot (u 8) (X u) (G.rf (X u)) | 3 | 4 | 5 => 0 | 6 | 7 | 8 => 1 | _ => G.O (X u) (Y u)
noncomputable def h (i : Nat) : V → Int := sign (G.hr i) (G.ht i)
/-- the signs of the difference of the surface at two moving points -/
noncomputable def al2 (P Q : V → Gp) (c : Fin 3) : V → Int := sign (fun u => G.F (u 8) 0 (P u) c - G.F (u 8) 0 (Q u) c) fun u => G.Ot (u 8) (P u) (Q u)
/-- where a sign changes, its real function is ≤ 2a in the whole cube -/
theorem small {g : V → α} {o D v} (k : Sl G.a g) (h : Hit D v (dif (sign g o))) {x} (hx : Cube D v x) : Bd (g x) (2 * G.a) := support (sign_ok (lle G.a0) _ _) (k D v) h x hx
theorem f_small {i D v} (h : Hit D v (dif (G.f i))) {x} (hx : Cube D v x) : Bd (G.gf i x) (2 * G.a) := G.small (G.gf_sl i) h hx
/-! ## Masks -/
open Classical in
/-- far: d(x, y) ≥ ρ/2 -/
noncomputable def mu (x y : Gp) : Int := if G.ρ / 2 ≤ G.d x y then 1 else 0
open Classical in
/-- near: d(x, y) < ρ/8 -/
noncomputable def nr (x y : Gp) : Int := if G.d x y < G.ρ / 8 then 1 else 0
noncomputable def mm (u : V) : Int := G.mu (X u) (Y u) * G.mu (Z u) (W u)
theorem nr_01 (x y) : G.nr x y = 0 ∨ G.nr x y = 1 := by unfold nr; split <;> simp
theorem mu_comm (x y) : G.mu x y = G.mu y x := by unfold mu; rw [G.d_comm]
theorem nr_comm (x y) : G.nr x y = G.nr y x := by unfold nr; rw [G.d_comm]
theorem mu_1 {x y} (h : G.mu x y ≠ 0) : G.ρ / 2 ≤ G.d x y := Classical.byContradiction fun k => h (ite_eq_right k)
theorem nr_1 {x y} (h : G.nr x y ≠ 0) : G.d x y < G.ρ / 8 := Classical.byContradiction fun k => h (ite_eq_right k)
theorem mm_1 {u} (h : G.mm u ≠ 0) : G.mu (X u) (Y u) ≠ 0 ∧ G.mu (Z u) (W u) ≠ 0 := by unfold mm at h; constructor <;> intro e <;> rw [e] at h <;> simp at h
/-- far points are different in the whole cube -/
theorem far_ne {P Q : V → Gp} (hP : Pf P) (hQ : Pf Q) {D u x} (h : G.mu (P u) (Q u) ≠ 0) (hx : Cube D u x) : G.cn (P x) ≠ G.cn (Q x) := fun e => by
  have a := G.d_a hP hQ hx (.refl D u); have b := G.mu_1 h; have := G.sm; rw [G.d_0 e] at a; grind [Bd]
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
theorem Fam.sign {L} {g : V → α} {o : V → Int} (h : ∀ u z, (∀ P ∈ L, G.cn (P u) = G.cn (P z)) → (∀ i, 8 ≤ i → u i = z i) → g u = g z ∧ o u = o z) : G.Fam L (sign g o) :=
  fun u z p q => by unfold Coch.sign; rw [(h u z p q).1, (h u z p q).2]
theorem Fam.mu {L P Q} (h : P ∈ L) (k : Q ∈ L) : G.Fam L fun u => G.mu (P u) (Q u) := fun u z p _ => by dsimp only; unfold Grid.mu d; rw [G.Uc (p P h), G.Uc (p Q k)]
theorem Fam.nr {L P Q} (h : P ∈ L) (k : Q ∈ L) : G.Fam L fun u => G.nr (P u) (Q u) := fun u z p _ => by dsimp only; unfold Grid.nr d; rw [G.Uc (p P h), G.Uc (p Q k)]
theorem fam_mm : G.Fam PS G.mm := .mul G (.mu G (by simp) (by simp)) (.mu G (by simp) (by simp))
theorem Fp_c {β s : α} {t x x' y y'} (h : G.cn x = G.cn x') (k : G.cn y = G.cn y') : G.Fp β s t x y = G.Fp β s t x' y' := by unfold Fp ze; rw [G.Uc h, G.Uc k, G.Fc h]
theorem rf_c {x y} (h : G.cn x = G.cn y) : G.cn (G.rf x) = G.cn (G.rf y) := by unfold cn can at h; unfold cn can rf; dsimp only; have := G.K1; grind
theorem hr_fam (i) {u z : V} (p : ∀ P ∈ PS, G.cn (P u) = G.cn (P z)) (q : ∀ i, 8 ≤ i → u i = z i) : G.hr i u = G.hr i z := by
  all_mem at p; obtain ⟨x, y, z', w⟩ := p
  have k : ∀ c, G.hal c u = G.hal c z ∧ G.hbe c u = G.hbe c z ∧ G.hka c u = G.hka c z ∧ G.hde u = G.hde z := fun c => by
    simp only [hal, hbe, hka, hde, Hx, Hy, Hz, Hw, ts, tE, ll, ze, q 8 (by omega), q 9 (by omega), q 10 (by omega), q 11 (by omega), G.Fp_c x y, G.Fp_c y x, G.Fp_c z' w, G.Fp_c w z',
      G.Uc x, G.Uc y, G.Fc x, G.Fc (G.rf_c x), and_self]
  match i with
  | 0 | 1 | 2 => exact (k _).1 | 3 | 4 | 5 => exact (k _).2.1 | 6 | 7 | 8 => exact (k _).2.2.1 | 13 => exact (k 0).2.2.2
  | 9 | 10 | 11 | 12 | _ + 14 => simp only [hr, gf, G.Uc x, G.Uc y, G.Uc z', G.Uc w]
theorem tie_fam (i) {u z : V} (p : ∀ P ∈ PS, G.cn (P u) = G.cn (P z)) (q : ∀ i, 8 ≤ i → u i = z i) : G.tie i u = G.tie i z ∧ G.ht i u = G.ht i z := by
  all_mem at p; obtain ⟨x, y, z', w⟩ := p
  have k : G.tie i u = G.tie i z := by
    match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _ + 11 => simp only [tie, G.Ot_c x y, G.Ot_c z' w, G.O_c x y, G.O_c z' w, q 8 (by omega), q 9 (by omega)]
  exact ⟨k, by unfold ht; rw [k, q 11 (by omega), q 8 (by omega), G.Ot_c x (G.rf_c x), G.O_c x y]⟩
theorem fam_h (i) : G.Fam PS (G.h i) := .sign G fun _ _ p q => ⟨G.hr_fam i p q, (G.tie_fam i p q).2⟩
theorem fam_f (i) : G.Fam PS (G.f i) := .sign G fun u z p q => ⟨by
  obtain ⟨j, e⟩ := G.gf_hr i; rw [e]; exact G.hr_fam j (u := Coch.set 11 0 u) (z := Coch.set 11 0 z) (by all_mem at p ⊢; exact p) fun i hi => by simp only [Coch.set]; rw [q i hi], (G.tie_fam i p q).1⟩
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
  match i with
  | 2 | 3 | 6 | 7 =>
    have k := fun a (h : G.Fam PS a) => h.per G (N := N) hi (by rw [hN]; all_mem; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro u <;> first | exact can_p _ | rfl)
    exact .inl ⟨k _ hc, fun a ha => k _ (hL a ha)⟩
  | 0 | 1 | 4 | 5 => exact .inr (.inl ⟨_, hD (by simp), by decide, fun a ha => (hL a ha).pole G (by omega) (by
      rw [hN]; all_mem; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro y hy x u <;> first | exact can_k hy _ _ | rfl)⟩)
/-! ## Support -/
/-- (P4), near or far -/
theorem nf {t b b' x y r s} (hb : Bd b (4 * G.ε)) (hb' : Bd b' (4 * G.ε)) (h : ∀ c, Bd (G.F t b x c - G.F t b' y c) r) (hs : G.C * r ≤ s) :
    (G.d x y ≤ s ∧ Bd (b - b') s) ∨ G.ρ < G.d x y := by
  by_cases l : G.d x y ≤ G.ρ
  · have k := G.low t b b' x y r hb hb' l (ds_le.2 h); exact .inl ⟨Std.le_trans k.1 hs, k.2.mono hs⟩
  · exact .inr (by grind)
/-- the distance is very small or > ρ -/
def Nf (x y : Gp) : Prop := G.d x y ≤ 6 * (G.C * G.a) ∨ G.ρ < G.d x y
/-- at two points of a cube: the masks agree -/
theorem jump {P Q : V → Gp} (hP : Pf P) (hQ : Pf Q) {D u x} (hx : Cube D u x) (h : G.Nf (P x) (Q x)) (k : G.Nf (P u) (Q u)) :
    G.mu (P x) (Q x) = G.mu (P u) (Q u) ∧ G.nr (P x) (Q x) = G.nr (P u) (Q u) := by
  have a := G.d_a hP hQ hx (.refl D u); have s := G.sm; unfold Nf at h k
  unfold mu nr; constructor <;> split <;> split <;> grind [Bd]
/-- S1 at one point -/
def Sep (t : Int) (x y : Gp) : Prop := G.Nf x y ∧ (t = 0 ∨ t = G.T → G.d x y < G.ρ / 2)
theorem pair {t b b' x y} (hb : Bd b (2 * G.ε)) (hb' : Bd b' (2 * G.ε)) (h : ∀ c, Bd (G.F t b x c - G.F t b' y c) (2 * G.a)) : G.Sep t x y := by
  have s := G.sm
  refine ⟨(G.nf (hb.mono (by grind)) (hb'.mono (by grind)) h (by grind)).imp And.left id, fun ht => ?_⟩
  have : G.d x y ≤ 2 * G.a + 4 * G.ε := ds_le.2 fun c => by
    have k := h c; have p := hb.mul (unit_bd (G.unit x) c); have q := hb'.mul (unit_bd (G.unit y) c)
    rcases ht with rfl | rfl
    · rw [G.F0, G.F0] at k; exact bdt ((k.neg.add p).add q.neg) (by grind) (by grind)
    · rw [G.F1, G.F1] at k; exact bdt ((k.add p.neg).add q) (by grind) (by grind)
  grind
/-- S1 in a cube: the mask μ is constant, and if it is not 0 then the cube has no point at the times 0, T -/
theorem sep {P Q : V → Gp} (hP : Pf P) (hQ : Pf Q) {D u} (h : ∀ x, Cube D u x → G.Sep (x 8) (P x) (Q x)) {x} (hx : Cube D u x) :
    G.mu (P x) (Q x) = G.mu (P u) (Q u) ∧ (G.mu (P u) (Q u) ≠ 0 → x 8 ≠ 0 ∧ x 8 ≠ G.T) := by
  have j := (G.jump hP hQ hx (h x hx).1 (h u (.refl D u)).1).1
  exact ⟨j, fun m => by have := G.mu_1 (j ▸ m); constructor <;> intro e <;> have := (h x hx).2 (by simp [e]) <;> grind⟩
section
variable {D : List Nat} {u x : V}
/-- for x, y and al -/
theorem al_far (h : ∀ i, i < 3 → Hit D u (dif (G.f i))) (hx : Cube D u x) : G.Sep (x 8) (X x) (Y x) :=
  G.pair (G.Fp_bd (G.bt_bd (x 9)).neg (G.cc_bd _) _ _) (G.Fp_bd (G.bt_bd (x 9)).neg (G.cc_bd _) _ _)
    fun c => match c with | 0 => G.f_small (h 0 (by omega)) hx | 1 => G.f_small (h 1 (by omega)) hx | 2 => G.f_small (h 2 (by omega)) hx
/-- for z, w and be -/
theorem be_far (h : ∀ i, 3 ≤ i → i < 6 → Hit D u (dif (G.f i))) (hx : Cube D u x) : G.Sep (x 8) (Z x) (W x) :=
  G.pair (G.Fp_bd (G.bt_bd (x 9)) (G.cc_bd _).neg _ _) (G.Fp_bd (G.bt_bd (x 9)) (G.cc_bd _).neg _ _)
    fun c => match c with | 0 => G.f_small (h 3 (by omega) (by omega)) hx | 1 => G.f_small (h 4 (by omega) (by omega)) hx | 2 => G.f_small (h 5 (by omega) (by omega)) hx
/-- for two moving points that are not pushed -/
theorem al2_sep {P Q : V → Gp} (hP : Pf P) (hQ : Pf Q) (h : ∀ c, Hit D u (dif (G.al2 P Q c))) (hx : Cube D u x) :
    (∀ c, Bd (G.F (x 8) 0 (P x) c - G.F (x 8) 0 (Q x) c) (2 * G.a)) ∧ G.Sep (x 8) (P x) (Q x) := by
  have z : Sl (2 * G.e) fun _ : V => (0 : α) := (Sl.cst 0).mono (by have := G.sm; grind)
  have b : Bd (0 : α) (2 * G.ε) := Bd.zero.mono (by have := G.sm; grind)
  have s := fun c => G.small (G.dF_sl hP hQ z z (fun _ => z01) (fun _ => z01) c) (h c) hx
  exact ⟨s, G.pair b b s⟩
theorem S1m (h : ∀ i, i < 6 → Hit D u (dif (G.f i))) (hx : Cube D u x) : G.mm x = G.mm u ∧ (G.mm u ≠ 0 → x 8 ≠ 0 ∧ x 8 ≠ G.T) := by
  have a := G.sep X_pf Y_pf (fun _ => G.al_far fun i hi => h i (by omega)) hx; have b := G.sep Z_pf W_pf (fun _ => G.be_far fun i _ hi => h i hi) hx
  exact ⟨by unfold mm; rw [a.1, b.1], fun m => a.2 (G.mm_1 m).1⟩
/-- S2: where al, be, ka all change and mm ≠ 0, at each point x of the cube: b is not an end, near(z, x) is as at u, no point is near two others, and some pair is near -/
structure Cross (u x : V) : Prop where
  b : x 9 ≠ 0 ∧ x 9 ≠ G.B
  nzx : G.nr (Z x) (X x) = G.nr (Z u) (X u)
  one : G.nr (Z x) (X x) + G.nr (Z x) (Y x) ≤ 1 ∧ G.nr (W x) (X x) + G.nr (W x) (Y x) ≤ 1 ∧ G.nr (Z x) (X x) + G.nr (W x) (X x) ≤ 1 ∧
    G.nr (Z x) (Y x) + G.nr (W x) (Y x) ≤ 1 ∧ 1 ≤ G.nr (Z x) (X x) + G.nr (Z x) (Y x) + G.nr (W x) (X x) + G.nr (W x) (Y x)
/-- one near pair, from its difference of values; at b = 0, B the pushes differ by 2ε -/
theorem cross1 {t x y z w} {b : Int} (h : ∀ c, Bd (G.Fp (G.bt b) (-G.cc b) t z w c - G.Fp (-G.bt b) (G.cc b) t x y c) (4 * G.a)) :
    (G.d z x ≤ 6 * (G.C * G.a) ∧ b ≠ 0 ∧ b ≠ G.B) ∨ G.ρ < G.d z x := by
  have s := G.sm
  refine (G.nf ((G.Fp_bd (G.bt_bd b) (G.cc_bd b).neg _ _).mono (by grind)) ((G.Fp_bd (G.bt_bd b).neg (G.cc_bd b) _ _).mono (by grind)) h (by grind)).imp (fun ⟨p, q⟩ => ⟨p, ?_, ?_⟩) id <;> rintro rfl
  · rw [G.bt_0 (Int.le_refl _), G.cc_0 (Int.le_refl _)] at q; grind [Bd]
  · rw [G.bt_B (Int.le_refl _), G.cc_B (Int.le_refl _)] at q; grind [Bd]
theorem S2 (h : ∀ i, i < 9 → Hit D u (dif (G.f i))) (m : G.mm u ≠ 0) (hx : Cube D u x) : G.Cross u x := by
  have sm := G.sm
  have v : ∀ x, Cube D u x → ∀ c, Bd (G.Fx x c - G.Fy x c) (2 * G.a) ∧ Bd (G.Fz x c - G.Fw x c) (2 * G.a) ∧ Bd (G.Fx x c + G.Fy x c - (G.Fz x c + G.Fw x c)) (2 * G.a) := fun x hx c => by
    have s := fun i hi => G.f_small (h i hi) hx
    exact match c with | 0 => ⟨s 0 (by omega), s 3 (by omega), s 6 (by omega)⟩ | 1 => ⟨s 1 (by omega), s 4 (by omega), s 7 (by omega)⟩ | 2 => ⟨s 2 (by omega), s 5 (by omega), s 8 (by omega)⟩
  have zx := fun x hx => G.cross1 (show ∀ c, Bd (G.Fz x c - G.Fx x c) (4 * G.a) from fun c => by have := v x hx c; grind [Bd])
  have zy := G.cross1 (show ∀ c, Bd (G.Fz x c - G.Fy x c) (4 * G.a) from fun c => by have := v x hx c; grind [Bd])
  have wx := G.cross1 (show ∀ c, Bd (G.Fw x c - G.Fx x c) (4 * G.a) from fun c => by have := v x hx c; grind [Bd])
  have wy := G.cross1 (show ∀ c, Bd (G.Fw x c - G.Fy x c) (4 * G.a) from fun c => by have := v x hx c; grind [Bd])
  have ⟨m1, m2⟩ := G.mm_1 ((G.S1m (fun i hi => h i (by omega)) hx).1 ▸ m); replace m1 := G.mu_1 m1; replace m2 := G.mu_1 m2
  have two : ∀ p q r : Gp, G.ρ / 2 ≤ G.d p q → G.nr r p + G.nr r q ≤ 1 := fun p q r h => by
    have := G.d_tri p r q; rw [G.d_comm p r] at this; unfold nr; split <;> split <;> first | omega | grind
  have near : ∀ {p q R}, (G.d p q ≤ 6 * (G.C * G.a) ∧ R) ∨ G.ρ < G.d p q → G.nr p q = 1 ∧ R ∨ G.nr p q = 0 ∧ G.ρ < G.d p q := fun h =>
    h.imp (fun h => ⟨ite_eq_left (by grind), h.2⟩) fun h => ⟨ite_eq_right (by grind), h⟩
  have A := near (zx x hx); have B := near zy; have C := near wx; have E := near wy
  have some : ¬(G.ρ < G.d (Z x) (X x) ∧ G.ρ < G.d (Z x) (Y x) ∧ G.ρ < G.d (W x) (X x) ∧ G.ρ < G.d (W x) (Y x)) := fun n => by
    have b : ∀ {β : α} {p q}, Bd β G.ε → ∀ {s}, Bd s 1 → Bd (β - s * G.ze p q) (4 * G.ε) := fun h _ k => (G.Fp_bd h k _ _).mono (by grind)
    have bb := G.bt_bd (x 9); have cb := G.cc_bd (x 9); have V := v x hx; rw [G.d_comm (Z x), G.d_comm (Z x), G.d_comm (W x), G.d_comm (W x)] at n
    exact G.quad (x 8) _ _ _ _ (X x) (Y x) (Z x) (W x) (b bb.neg cb) (b bb.neg cb) (b bb cb.neg) (b bb cb.neg) (show _ ≤ G.d _ _ by grind) (show _ ≤ G.d _ _ by grind) (show _ ≤ G.d _ _ by grind)
      (show _ ≤ G.d _ _ by grind) (show _ ≤ G.d _ _ by grind) (show _ ≤ G.d _ _ by grind) ⟨ds_le.2 fun c => (V c).1.mono (by grind),
        ds_le.2 fun c => show Bd (G.Fx x c - G.Fz x c) _ by have := V c; grind [Bd], ds_le.2 fun c => show Bd (G.Fx x c - G.Fw x c) _ by have := V c; grind [Bd]⟩
  have t3 := two _ _ (X x) m2; have t4 := two _ _ (Y x) m2; rw [G.nr_comm (X x), G.nr_comm (X x)] at t3; rw [G.nr_comm (Y x), G.nr_comm (Y x)] at t4
  exact ⟨by grind, (G.jump Z_pf X_pf hx ((zx x hx).imp And.left id) ((zx u (.refl D u)).imp And.left id)).2, two _ _ _ m1, two _ _ _ m1, t3, t4, by grind⟩
end
/-! ## `Face`, `Const`, `Inv` for lists that contain the functions f i -/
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
end Grid
end Sheets
