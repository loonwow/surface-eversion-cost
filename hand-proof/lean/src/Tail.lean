/- Lemma 2.3 of the proof by hand, second half: an end w log ρ + d + (odd part) + (small part), its energy, and what capping it saves. -/
import Dens
import Log
import Pi
open Lean Lean.Grind Std Spec Cert
open Cert hiding dot
universe w
namespace Hand
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- a height function with its first and second partial derivatives at a point -/
structure Jt (α : Type w) where
  (v x y xx xy yy : α)
def Jt.slopes (j : Jt α) : J2 α := ⟨j.x, j.y, j.xx, j.xy, j.yy⟩
def Jt.add (j k : Jt α) : Jt α := ⟨j.v + k.v, j.x + k.x, j.y + k.y, j.xx + k.xx, j.xy + k.xy, j.yy + k.yy⟩
def Jt.mul (j k : Jt α) : Jt α := ⟨j.v * k.v, j.x * k.v + j.v * k.x, j.y * k.v + j.v * k.y, j.xx * k.v + 2 * (j.x * k.x) + j.v * k.xx,
  j.xy * k.v + j.x * k.y + j.y * k.x + j.v * k.xy, j.yy * k.v + 2 * (j.y * k.y) + j.v * k.yy⟩
/-- |derivatives| ≤ B₀, B₁, B₂ -/
structure Jt.Le (j : Jt α) (B0 B1 B2 : α) : Prop where
  v : Bd j.v B0
  x : Bd j.x B1
  y : Bd j.y B1
  xx : Bd j.xx B2
  xy : Bd j.xy B2
  yy : Bd j.yy B2
/-- w log ρ + d, ρ² = x² + y² -/
noncomputable def jlog (w d x y : α) : Jt α := let n := x ^ 2 + y ^ 2
  ⟨w * lg n / 2 + d, w * x / n, w * y / n, w * (y ^ 2 - x ^ 2) / n ^ 2, -(2 * w * x * y / n ^ 2), w * (x ^ 2 - y ^ 2) / n ^ 2⟩
/-- an end: w log ρ + d + o + r, where o is odd under (x, y) → (-x, -y), and the derivatives of order i of o and r are at most C/ρ^(1+i) and C/ρ^(2+i) -/
def Tail (C w d a b : α) (j : α → α → Jt α) : Prop := ∃ o r : α → α → Jt α, ∀ x y ρ, 0 < ρ → ρ ^ 2 = x ^ 2 + y ^ 2 → a ≤ ρ → ρ ≤ b →
  j x y = ((jlog w d x y).add (o x y)).add (r x y) ∧
  (o x y).Le (C * ρ⁻¹) (C * ρ⁻¹ ^ 2) (C * ρ⁻¹ ^ 3) ∧ (r x y).Le (C * ρ⁻¹ ^ 2) (C * ρ⁻¹ ^ 3) (C * ρ⁻¹ ^ 4) ∧
  o (-x) (-y) = ⟨-(o x y).v, (o x y).x, (o x y).y, -(o x y).xx, -(o x y).xy, -(o x y).yy⟩
/-- the density (H² - K)dA of the graph with the jets j -/
noncomputable def den (j : α → α → Jt α) (x y : α) : α := dens (graph (j x y).slopes)
/-- a bound for the constants of `dens_pair` -/
def C1 (C : α) : α := C * C + C * C * C + C * C * C * C + C
def K1 (C : α) : α := 8 * C1 C + 16 * C1 C * C1 C + 304 * C1 C * C1 C * ((1 + 2 * C1 C) * (1 + 2 * C1 C))
/-- at two opposite points the densities add up to 2w²/ρ⁴, up to K₁/ρ⁶ -/
theorem tail_pair (H : Complete α) {C w d a b : α} {j : α → α → Jt α} (h : Tail C w d a b j) (w0 : 0 < w) (wC : w ≤ C) {x y ρ : α} (r0 : 0 < ρ) (e : ρ ^ 2 = x ^ 2 + y ^ 2)
    (ha : a ≤ ρ) (hb : ρ ≤ b) (hM : 2 * C1 C * C1 C + 1 ≤ w * ρ) : Bd (den j x y + den j (-x) (-y) - 2 * w ^ 2 * ρ⁻¹ ^ 4) (K1 C * ρ⁻¹ ^ 6) := by
  obtain ⟨o, r, h⟩ := h
  obtain ⟨E, ho, hr, ev⟩ := h x y ρ r0 e ha hb
  obtain ⟨E', _, hr', _⟩ := h (-x) (-y) ρ r0 (by rw [e]; grind) ha hb
  clear h
  have C0 : 0 < C := by grind
  have CC := OrderedRing.mul_pos C0 C0; have CCC := OrderedRing.mul_pos CC C0; have C4 := OrderedRing.mul_pos CCC C0
  have i := inv1 r0; have wi := inv1 w0; have p := inv_pos r0; have wp := inv_pos w0
  have ni : (x ^ 2 + y ^ 2)⁻¹ = ρ⁻¹ ^ 2 := by rw [← e]; exact inv_eq (by grind)
  have ni2 : ((x ^ 2 + y ^ 2) ^ 2)⁻¹ = ρ⁻¹ ^ 4 := by rw [← e]; exact inv_eq (by grind)
  generalize ρ⁻¹ = R at *; generalize w⁻¹ = W at *
  have m0 := OrderedRing.mul_pos wp p
  have K0 : 0 < C1 C := by unfold C1; grind
  have KK := OrderedRing.mul_pos K0 K0
  have m1 : W * R * (2 * C1 C * C1 C + 1) ≤ 1 := by have := OrderedRing.mul_le_mul_of_nonneg_left hM (lle m0); grind
  have m2 : W * R ≤ 1 := by have := OrderedRing.mul_pos m0 KK; grind
  have RC : R ≤ C := by have := OrderedRing.mul_le_mul_of_nonneg_left m2 (lle w0); rw [show w * (W * R) = R by grind] at this; grind
  have bR : Bd R C := ⟨by grind, RC⟩
  have bw : Bd w C := ⟨by grind, wC⟩
  have bwr := Bd.self (lle (OrderedRing.mul_pos w0 r0))
  have xy : Bd (x * R) 1 ∧ Bd (y * R) 1 := by
    have f : ∀ x y : α, ρ ^ 2 = x ^ 2 + y ^ 2 → Bd (x * R) 1 := fun x y e => by
      have a : Bd x ρ := by
        have := sqs y
        constructor <;> refine Classical.byContradiction fun n => ?_
        · have := OrderedRing.mul_pos (show 0 < -ρ - x by grind) (show 0 < ρ - x by grind); grind
        · have := OrderedRing.mul_pos (show 0 < x - ρ by grind) (show 0 < x + ρ by grind); grind
      have := a.mul (Bd.self (lle p)); rw [i] at this; exact this
    exact ⟨f x y e, f y x (by grind)⟩
  -- the slopes, divided by μ
  have sl : ∀ {t u v : α}, Bd (t * R) 1 → Bd u (C * R ^ 2) → Bd v (C * R ^ 3) → Bd (w * ρ * (w * t * R ^ 2 + u + v)) (C1 C) := fun {t u v} ht hu hv => by
    have A := ((bw.mul bw).mul ht).add ((bwr.mul hu).add (bwr.mul hv))
    have e1 : w * ρ * (C * R ^ 2) = w * (C * R) := by grind
    have e2 : w * ρ * (C * R ^ 3) = w * (C * (R * R)) := by grind
    have B := (bw.mul ((Bd.self (lle C0)).mul bR)).2; have D := (bw.mul ((Bd.self (lle C0)).mul (bR.mul bR))).2
    rw [e1, e2] at A; refine cast (by congr 1; grind) (A.mono (show _ ≤ C1 C by unfold C1; grind))
  -- the second derivatives of o and r, divided by qμ and qμ²
  have od : ∀ {t : α}, Bd t (C * R ^ 3) → Bd (ρ ^ 3 * t) (C1 C) := fun {t} ht => by
    have A := (Bd.self (lle (pow_ps r0 3))).mul ht; exact A.mono (by unfold C1; rw [show ρ ^ 3 * (C * R ^ 3) = C by grind]; grind)
  have ev2 : ∀ {t : α}, Bd t (C * R ^ 4) → Bd (w * ρ ^ 4 * t) (C1 C) := fun {t} ht => by
    have A := (Bd.self (lle (OrderedRing.mul_pos w0 (pow_ps r0 4)))).mul ht
    have B := OrderedRing.mul_le_mul_of_nonneg_right wC (lle C0)
    exact A.mono (by unfold C1; rw [show w * ρ ^ 4 * (C * R ^ 4) = w * C by grind]; grind)
  have P := dens_pair H (lle K0) (lle m0) m1 (q := w * R ^ 2) (a := (y ^ 2 - x ^ 2) * R ^ 2) (b := -(2 * x * y * R ^ 2)) (by grind) (od ho.xx) (od ho.xy) (od ho.yy) (ev2 hr.xx) (ev2 hr.xy) (ev2 hr.yy)
    (ev2 hr'.xx) (ev2 hr'.xy) (ev2 hr'.yy) (sl xy.1 ho.x hr.x) (sl xy.2 ho.y hr.y) (sl (t := -x) (by rw [show -x * R = -(x * R) by grind]; exact xy.1.neg) ho.x hr'.x)
    (sl (t := -y) (by rw [show -y * R = -(y * R) by grind]; exact xy.2.neg) ho.y hr'.y)
  clear sl od ev2 xy bwr bw bR RC m2 m1 KK K0 m0 hM ho hr hr' CC CCC C4 C0 w0 wC p wp r0 ha hb
  have e1 : (j x y).slopes = ⟨W * R * (w * ρ * (w * x * R ^ 2 + (o x y).x + (r x y).x)), W * R * (w * ρ * (w * y * R ^ 2 + (o x y).y + (r x y).y)),
      w * R ^ 2 * ((y ^ 2 - x ^ 2) * R ^ 2 + W * R * (ρ ^ 3 * (o x y).xx) + (W * R) ^ 2 * (w * ρ ^ 4 * (r x y).xx)),
      w * R ^ 2 * (-(2 * x * y * R ^ 2) + W * R * (ρ ^ 3 * (o x y).xy) + (W * R) ^ 2 * (w * ρ ^ 4 * (r x y).xy)),
      w * R ^ 2 * (-((y ^ 2 - x ^ 2) * R ^ 2) + W * R * (ρ ^ 3 * (o x y).yy) + (W * R) ^ 2 * (w * ρ ^ 4 * (r x y).yy))⟩ := by
    rw [E]; simp only [Jt.slopes, Jt.add, jlog, Field.div_eq_mul_inv, ni, ni2, J2.mk.injEq]; clear P E E' ni ni2 ev e; and_intros <;> grind
  have e2 : (j (-x) (-y)).slopes = ⟨W * R * (w * ρ * (w * -x * R ^ 2 + (o x y).x + (r (-x) (-y)).x)), W * R * (w * ρ * (w * -y * R ^ 2 + (o x y).y + (r (-x) (-y)).y)),
      w * R ^ 2 * ((y ^ 2 - x ^ 2) * R ^ 2 - W * R * (ρ ^ 3 * (o x y).xx) + (W * R) ^ 2 * (w * ρ ^ 4 * (r (-x) (-y)).xx)),
      w * R ^ 2 * (-(2 * x * y * R ^ 2) - W * R * (ρ ^ 3 * (o x y).xy) + (W * R) ^ 2 * (w * ρ ^ 4 * (r (-x) (-y)).xy)),
      w * R ^ 2 * (-((y ^ 2 - x ^ 2) * R ^ 2) - W * R * (ρ ^ 3 * (o x y).yy) + (W * R) ^ 2 * (w * ρ ^ 4 * (r (-x) (-y)).yy))⟩ := by
    rw [E', ev]; simp only [Jt.slopes, Jt.add, jlog, Field.div_eq_mul_inv, show (-x) ^ 2 = x ^ 2 by grind, show (-y) ^ 2 = y ^ 2 by grind, ni, ni2, J2.mk.injEq]
    clear P E E' ni ni2 ev e1 e; and_intros <;> grind
  unfold den; rw [e1, e2]; refine cast ?_ P
  rw [show 2 * (w * R ^ 2) ^ 2 = 2 * w ^ 2 * R ^ 4 by grind, show (W * R) ^ 2 * (w * R ^ 2) ^ 2 = R ^ 6 by grind]; rfl
/-! ## Integrals over rings a ≤ ρ ≤ b
The half circle is (1 - v², 2v)/(1 + v²), -1 ≤ v ≤ 1, with dθ = 2dv/(1 + v²); the other half is its opposite. -/
def cs (v : α) : α := (1 - v ^ 2) / (1 + v ^ 2)
def sn (v : α) : α := 2 * v / (1 + v ^ 2)
/-- f dθ at the points ρ(cos θ, sin θ) and the opposite one -/
def opp (f : α → α → α) (ρ v : α) : α := (f (ρ * cs v) (ρ * sn v) + f (-(ρ * cs v)) (-(ρ * sn v))) * (2 / (1 + v ^ 2))
/-- ∫ f dx dy over the ring a ≤ ρ ≤ b -/
noncomputable def ring (f : α → α → α) (a b : α) : α := integral a b fun ρ => ρ * integral (-1) 1 (opp f ρ)
/-- these integrals exist (so they are for continuous f) -/
def RingOk (f : α → α → α) (a b : α) : Prop := (∀ ρ, a ≤ ρ → ρ ≤ b → Prm (-1) 1 (opp f ρ)) ∧ Prm a b fun ρ => ρ * integral (-1) 1 (opp f ρ)
theorem cs_sn (v : α) : cs v ^ 2 + sn v ^ 2 = 1 := by have := inv_u v; unfold cs sn; rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
/-- if the values at opposite points add up to 2A/ρ⁴ up to B/ρ⁶, the integral is πA(1/a² - 1/b²) up to (πB/4)(1/a⁴ - 1/b⁴) -/
theorem ring_bd (H : Complete α) {f : α → α → α} {a b A B : α} (a0 : 0 < a) (ab : a ≤ b) (ok : RingOk f a b)
    (h : ∀ x y ρ, 0 < ρ → ρ ^ 2 = x ^ 2 + y ^ 2 → a ≤ ρ → ρ ≤ b → Bd (f x y + f (-x) (-y) - 2 * A * ρ⁻¹ ^ 4) (B * ρ⁻¹ ^ 6)) :
    Bd (ring f a b - pi * A * (a⁻¹ ^ 2 - b⁻¹ ^ 2)) (pi * B / 4 * (a⁻¹ ^ 4 - b⁻¹ ^ 4)) := by
  have p2 := pi_prm H; have ab1 : (-1 : α) ≤ 1 := by grind
  have pc : ∀ c : α, integral (-1) 1 (fun v => c * (2 / (1 + v ^ 2))) = c * pi := fun c => by
    rw [int_lin H ab1 p2 p2 c 0 (k := fun v => c * (2 / (1 + v ^ 2))) fun x _ _ => by grind]; unfold pi; grind
  have pp : ∀ c : α, Prm (-1) 1 fun v => c * (2 / (1 + v ^ 2)) := fun c => by
    obtain ⟨F, hF⟩ := p2; exact ⟨_, fun x a b => (hF x a b).smul c⟩
  -- the circles
  have I : ∀ ρ, a ≤ ρ → ρ ≤ b → Bd (integral (-1) 1 (opp f ρ) - 2 * A * ρ⁻¹ ^ 4 * pi) (B * ρ⁻¹ ^ 6 * pi) := fun ρ h1 h2 => by
    have r0 : 0 < ρ := by grind
    have E : ∀ v, Bd (f (ρ * cs v) (ρ * sn v) + f (-(ρ * cs v)) (-(ρ * sn v)) - 2 * A * ρ⁻¹ ^ 4) (B * ρ⁻¹ ^ 6) := fun v =>
      h _ _ ρ r0 (by have := cs_sn v; grind) h1 h2
    have W : ∀ v : α, 0 ≤ 2 / (1 + v ^ 2) := fun v => by rw [Field.div_eq_mul_inv]; exact mul_nn (by grind) (by have := inv_u v; grind)
    have lo := int_mono H ab1 (pp (2 * A * ρ⁻¹ ^ 4 - B * ρ⁻¹ ^ 6)) (ok.1 ρ h1 h2) fun v _ _ => OrderedRing.mul_le_mul_of_nonneg_right (by have := (E v).1; grind) (W v)
    have hi := int_mono H ab1 (ok.1 ρ h1 h2) (pp (2 * A * ρ⁻¹ ^ 4 + B * ρ⁻¹ ^ 6)) fun v _ _ => OrderedRing.mul_le_mul_of_nonneg_right (by have := (E v).2; grind) (W v)
    rw [pc] at lo hi; constructor <;> grind
  -- the radii
  have D : ∀ c ρ, a ≤ ρ → ρ ≤ b → HasD (fun t => pi * (-A * t⁻¹ ^ 2 + c / 4 * t⁻¹ ^ 4)) (ρ * ((2 * A * ρ⁻¹ ^ 4 - c * ρ⁻¹ ^ 6) * pi)) ρ := fun c ρ h1 h2 => by
    have r0 : 0 < ρ := by grind
    have V := (HasD.id ρ).invP r0; have V2 := V.mul V; have i := inv1 r0
    exact (((V2.smul (-A)).add ((V2.mul V2).smul (c / 4))).smul pi).congr (fun t => by grind) (by generalize ρ⁻¹ = R at *; clear V V2 I pc; grind)
  have lo := int_mono H ab ⟨_, D B⟩ ok.2 fun ρ h1 h2 => OrderedRing.mul_le_mul_of_nonneg_left (by have := (I ρ h1 h2).1; grind) (show 0 ≤ ρ by grind)
  have hi := int_mono H ab ok.2 ⟨_, D (-B)⟩ fun ρ h1 h2 => OrderedRing.mul_le_mul_of_nonneg_left (by have := (I ρ h1 h2).2; grind) (show 0 ≤ ρ by grind)
  rw [integral_eq H ab (D B)] at lo; rw [integral_eq H ab (D (-B))] at hi
  clear D I pc pp h ok; unfold ring; constructor <;> grind
theorem K1_nn {C : α} (h : 0 ≤ C) : 0 ≤ C1 C ∧ 0 ≤ K1 C := by
  have a := mul_nn h h; have b := mul_nn a h; have c := mul_nn b h
  have d : 0 ≤ C1 C := by unfold C1; grind
  have e := mul_nn d d; have f := mul_nn e (sqs (1 + 2 * C1 C)); exact ⟨d, by unfold K1; grind⟩
/-! ## Lemma 2.3
U is the height of the end of X in its original form, V the new height on the ring ρ₁/2 ≤ ρ ≤ ρ₁. The part ρ > ρ₁ is replaced by a spherical cap, which has the density 0. -/
/-- E(new) - E(X) = -(πw²/ρ₁²)(1 - ρ₁²/R² + error), |error| ≤ 8K₁/(wρ₁)², where E(X) is taken up to a radius R ≥ ρ₁ only. All constants depend on C alone, also for w → 0. -/
theorem cap_loss (H : Complete α) {C w d ρ1 R : α} {U V : α → α → Jt α} (hU : Tail C w d (ρ1 / 2) R U) (hV : Tail C w d (ρ1 / 2) ρ1 V) (w0 : 0 < w) (wC : w ≤ C) (r0 : 0 < ρ1)
    (hR : ρ1 ≤ R) (hM : 2 * C1 C * C1 C + 1 ≤ w * (ρ1 / 2)) (okU : RingOk (den U) (ρ1 / 2) R) (okV : RingOk (den V) (ρ1 / 2) ρ1) :
    Bd (ring (den V) (ρ1 / 2) ρ1 - ring (den U) (ρ1 / 2) R + pi * w ^ 2 * (ρ1⁻¹ ^ 2 - R⁻¹ ^ 2)) (pi * w ^ 2 * ρ1⁻¹ ^ 2 * (8 * K1 C * (w * ρ1)⁻¹ ^ 2)) := by
  have M : ∀ ρ, ρ1 / 2 ≤ ρ → 2 * C1 C * C1 C + 1 ≤ w * ρ := fun ρ h => by have := OrderedRing.mul_le_mul_of_nonneg_left h (lle w0); grind
  have A := ring_bd H (a := ρ1 / 2) (b := R) (A := w ^ 2) (B := K1 C) (by grind) (by grind) okU fun x y ρ p e a b => tail_pair H hU w0 wC p e a b (M ρ a)
  have B := ring_bd H (a := ρ1 / 2) (b := ρ1) (A := w ^ 2) (B := K1 C) (by grind) (by grind) okV fun x y ρ p e a b => tail_pair H hV w0 wC p e a b (M ρ a)
  have h : (ρ1 / 2)⁻¹ = 2 * ρ1⁻¹ := inv_eq (by have := inv1 r0; grind)
  have k : (w * ρ1)⁻¹ = w⁻¹ * ρ1⁻¹ := Field.inv_mul ..
  have i := inv1 w0; have KP := mul_nn (lle (pi_pos H)) (K1_nn (show 0 ≤ C by grind)).2
  have P := mul_nn KP (show 0 ≤ ρ1⁻¹ ^ 4 by have := sqs (ρ1⁻¹ ^ 2); grind); have Q := mul_nn KP (show 0 ≤ R⁻¹ ^ 4 by have := sqs (R⁻¹ ^ 2); grind)
  rw [h] at A B; rw [k]
  have S := B.add A.neg; clear hU hV okU okV hM M A B h k KP wC w0
  have e : pi * w ^ 2 * ρ1⁻¹ ^ 2 * (8 * K1 C * (w⁻¹ * ρ1⁻¹) ^ 2) = 8 * (pi * K1 C * ρ1⁻¹ ^ 4) := by generalize w⁻¹ = W at *; grind
  rw [e]; clear e i; generalize ρ1⁻¹ = r at *; generalize R⁻¹ = s at *; constructor <;> grind [Bd]
/-- so capping lowers the energy as soon as wρ₁ is large, with a bound that depends on C alone -/
theorem cap_falls (H : Complete α) {C w d ρ1 R : α} {U V : α → α → Jt α} (hU : Tail C w d (ρ1 / 2) R U) (hV : Tail C w d (ρ1 / 2) ρ1 V) (w0 : 0 < w) (wC : w ≤ C) (r0 : 0 < ρ1)
    (hR : 2 * ρ1 ≤ R) (hM : 2 * C1 C * C1 C + 16 * K1 C + 1 ≤ w * (ρ1 / 2)) (okU : RingOk (den U) (ρ1 / 2) R) (okV : RingOk (den V) (ρ1 / 2) ρ1) :
    ring (den V) (ρ1 / 2) ρ1 < ring (den U) (ρ1 / 2) R := by
  have K := K1_nn (show 0 ≤ C by grind); have KK := mul_nn K.1 K.1
  have h := (cap_loss H hU hV w0 wC r0 (by grind) (by grind) okU okV).2
  have i := inv1 r0; have j := inv1 (show 0 < R by grind); have p := inv_pos r0; have q := inv_pos (show 0 < R by grind)
  have wr := OrderedRing.mul_pos w0 r0; have k := inv1 wr; have kp := inv_pos wr
  have s : R⁻¹ ≤ ρ1⁻¹ / 2 := by
    have := (inv_le (show 0 < 2 * ρ1 by grind) hR).2; rw [show (2 * ρ1)⁻¹ = ρ1⁻¹ / 2 from inv_eq (by grind)] at this; exact this
  have s2 := mul_nn (show 0 ≤ ρ1⁻¹ / 2 - R⁻¹ by grind) (show 0 ≤ ρ1⁻¹ / 2 + R⁻¹ by grind)
  have t : K1 C * (w * ρ1)⁻¹ ^ 2 ≤ 1 / 32 := by
    have a : 32 * K1 C * (w * ρ1)⁻¹ ≤ 1 := by have := OrderedRing.mul_le_mul_of_nonneg_right (show 32 * K1 C ≤ w * ρ1 by grind) (lle kp); grind
    have b : (w * ρ1)⁻¹ ≤ 1 := by have := mul_nn (show 0 ≤ w * ρ1 - 1 by grind) (lle kp); grind
    have := mul_nn (mul_nn K.2 (lle kp)) (show 0 ≤ 1 - (w * ρ1)⁻¹ by grind); grind
  have Z := OrderedRing.mul_pos (OrderedRing.mul_pos (pi_pos H) (pow_ps w0 2)) (pow_ps p 2)
  have a := mul_nn (lle Z) (show 0 ≤ 1 / 32 - K1 C * (w * ρ1)⁻¹ ^ 2 by grind)
  have b := mul_nn (lle (OrderedRing.mul_pos (pi_pos H) (pow_ps w0 2))) s2
  clear hU hV okU okV i j k s s2 t hM; grind
end Hand
