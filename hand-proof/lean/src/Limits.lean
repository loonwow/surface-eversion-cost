/- Section 5 of the proof by hand: as β → 1 the surfaces of Stage 3, scaled by positive numbers, tend to three catenoids. -/
import Stage3
open Lean Lean.Grind Std Spec Cert
universe w
namespace Hand
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
open Co
/-- f(i) → l as the positive number D(i) tends to 0 -/
def To {ι : Type w} (D : ι → α) (f : ι → Co α) (l : Co α) : Prop := ∀ ε, 0 < ε → ∃ d, 0 < d ∧ ∀ i, D i < d → nsq (f i - l) ≤ ε
namespace To
variable {ι : Type w} {D : ι → α} {f g : ι → Co α} {l m : Co α}
theorem cst (l : Co α) : To D (fun _ => l) l := fun ε e => ⟨1, OrderedRing.zero_lt_one, fun i _ => by rw [show l - l = 0 by grind]; simp [nsq]; grind⟩
theorem add (h : To D f l) (k : To D g m) : To D (fun i => f i + g i) (l + m) := fun ε e => by
  obtain ⟨a, a0, h⟩ := h (ε / 4) (by grind); obtain ⟨b, b0, k⟩ := k (ε / 4) (by grind); obtain ⟨d, d0, d1, d2⟩ := min2 a0 b0
  refine ⟨d, d0, fun i l' => ?_⟩
  have := h i (by grind); have := k i (by grind); have := nsq_add (f i - l) (g i - m)
  rw [show f i - l + (g i - m) = f i + g i - (l + m) by grind] at this; grind
theorem mul (h : To D f l) (k : To D g m) : To D (fun i => f i * g i) (l * m) := fun ε e => by
  have L := nsq_nn l; have M := nsq_nn m; have o := OrderedRing.zero_lt_one (R := α)
  have i := inv1 (show 0 < 2 + 4 * nsq l + 4 * nsq m by grind); have j := inv_pos (show 0 < 2 + 4 * nsq l + 4 * nsq m by grind)
  obtain ⟨r, r0, r1, r2⟩ := min2 o (OrderedRing.mul_pos e j)
  obtain ⟨a, a0, h⟩ := h r r0; obtain ⟨b, b0, k⟩ := k r r0; obtain ⟨d, d0, d1, d2⟩ := min2 a0 b0
  refine ⟨d, d0, fun i l' => ?_⟩
  have h := h i (by grind); have k := k i (by grind)
  have A := nsq_add ((f i - l) * (g i - m)) ((f i - l) * m + l * (g i - m)); have B := nsq_add ((f i - l) * m) (l * (g i - m))
  rw [show (f i - l) * (g i - m) + ((f i - l) * m + l * (g i - m)) = f i * g i - l * m by grind] at A
  rw [nsq_mul] at A; rw [nsq_mul, nsq_mul] at B
  have C := mle h k (nsq_nn _) (lle r0); have E := OrderedRing.mul_le_mul_of_nonneg_right h M; have F := OrderedRing.mul_le_mul_of_nonneg_left k L
  have G := OrderedRing.mul_le_mul_of_nonneg_left r1 (lle r0)
  have K := OrderedRing.mul_le_mul_of_nonneg_right r2 (show 0 ≤ 2 + 4 * nsq l + 4 * nsq m by grind)
  rw [show ε * (2 + 4 * nsq l + 4 * nsq m)⁻¹ * (2 + 4 * nsq l + 4 * nsq m) = ε by grind] at K
  clear j h k; grind
theorem inv (h : To D f l) (n : l ≠ 0) : To D (fun i => (f i)⁻¹) l⁻¹ := fun ε e => by
  have N := nsq_pos n; have N2 := OrderedRing.mul_pos N N; have N4 := OrderedRing.mul_pos N2 (show 0 < ε / 4 by grind)
  obtain ⟨r, r0, r1, r2⟩ := min2 (show 0 < nsq l / 4 by grind) N4
  obtain ⟨d, d0, h⟩ := h r r0
  refine ⟨d, d0, fun i k => ?_⟩
  have h := h i k
  have A := nsq_add (f i) (-1 * (f i - l)); rw [show f i + -1 * (f i - l) = l by grind, nsq_mul, show nsq (-1 : Co α) = 1 by simp [nsq]; grind] at A
  have P : nsq l / 4 ≤ nsq (f i) := by grind
  have P0 : 0 < nsq (f i) := by grind
  have i1 := Field.mul_inv_cancel n; have i2 := Field.mul_inv_cancel (ne_of P0)
  rw [show (f i)⁻¹ - l⁻¹ = -1 * ((f i - l) * ((f i)⁻¹ * l⁻¹)) by grind, nsq_mul, nsq_mul, nsq_mul, show nsq (-1 : Co α) = 1 by simp [nsq]; grind, nsq_inv N, nsq_inv P0]
  have B := (inv_le (show 0 < nsq l / 4 by grind) P).2
  have C : (nsq l / 4)⁻¹ = 4 * (nsq l)⁻¹ := inv_eq (by have := inv1 N; grind)
  rw [C] at B
  have E := OrderedRing.mul_le_mul_of_nonneg_right B (lle (inv_pos N))
  have F := mle h E (nsq_nn _) (by have := inv_pos N; have := OrderedRing.mul_pos this this; grind)
  have G := OrderedRing.mul_le_mul_of_nonneg_right r2 (show 0 ≤ 4 * (nsq l)⁻¹ * (nsq l)⁻¹ by have := inv_pos N; have := OrderedRing.mul_pos this this; grind)
  have j := inv1 N
  have K : nsq l * nsq l * (ε / 4) * (4 * (nsq l)⁻¹ * (nsq l)⁻¹) = ε := by clear A B C E F G i1 i2 h P; grind
  grind
theorem congr (h : To D f l) (e : ∀ i, g i = f i) (e' : m = l) : To D g m := by obtain rfl : g = f := funext e; exact e' ▸ h
theorem neg (h : To D f l) : To D (fun i => -f i) (-l) := ((cst (-1)).mul h).congr (fun _ => by grind) (by grind)
theorem sub (h : To D f l) (k : To D g m) : To D (fun i => f i - g i) (l - m) := (h.add k.neg).congr (fun _ => by grind) (by grind)
/-- a real function with |f - l| ≤ C D for small D -/
theorem of_bd {f : ι → α} {l C r : α} (r0 : 0 < r) (h : ∀ i, D i < r → 0 < D i ∧ Bd (f i - l) (C * D i)) : To D (fun i => real (f i)) (real l) := fun ε e => by
  obtain ⟨c, c0, k⟩ := small (sqs C) e
  obtain ⟨d, x0, x1, x2⟩ := min2 c0 r0
  obtain ⟨d, y0, y1, y2⟩ := min2 x0 (OrderedRing.zero_lt_one (R := α))
  refine ⟨d, y0, fun i l' => ?_⟩
  obtain ⟨p, q⟩ := h i (by grind)
  have s := mul_nn (show 0 ≤ C * D i - (f i - l) by grind [Bd]) (show 0 ≤ C * D i + (f i - l) by grind [Bd])
  have t := OrderedRing.mul_le_mul_of_nonneg_left (OrderedRing.mul_le_mul_of_nonneg_left (show D i ≤ 1 by grind) (lle p)) (sqs C)
  have u := OrderedRing.mul_le_mul_of_nonneg_left (show D i ≤ c by grind) (sqs C)
  dsimp only; rw [← real_sub]; simp [nsq]; grind
end To
/-! ## The family of Stage 3 with η = η₀(1 - β²)² -/
open Stage3
/-- the parameters η, β, σ of Stage 3 on the path η = η₀(1 - β²)² -/
def Par (η0 : α) := {t : α × α × α // Ok t.1 t.2.1 t.2.2 ∧ t.1 = η0 * (1 - t.2.1 ^ 2) ^ 2}
namespace Par
variable {η0 : α}
def η (i : Par η0) : α := i.1.1
def β (i : Par η0) : α := i.1.2.1
def σ (i : Par η0) : α := i.1.2.2
/-- δ = 1 - β² -/
def δ (i : Par η0) : α := 1 - i.β ^ 2
theorem facts (h0 : 0 < η0) : ∃ r, 0 < r ∧ ∀ i : Par η0, i.δ < r → 0 < i.δ ∧ i.η = η0 * i.δ ^ 2 ∧ Bd (i.η - 0) (η0 * i.δ) ∧ Bd (i.σ - 1) (32 * η0 * i.δ) ∧
    Bd (i.β - 1) (1 * i.δ) := by
  have o := OrderedRing.zero_lt_one (R := α); have j := inv1 h0
  obtain ⟨r, r0, r1, r2⟩ := min2 o (show 0 < η0⁻¹ / 2 by have := inv_pos h0; grind)
  refine ⟨r, r0, fun ⟨⟨η, β, σ⟩, h, e⟩ l => ?_⟩
  obtain ⟨a, c, d, _, _, _⟩ := pos h
  have E := eq' h; have h1 := h.η0; have h2 := h.β0; have h3 := h.β1; have h4 := h.σ1
  dsimp only [δ, Par.η, Par.β, Par.σ] at *
  have b := mul_nn (show 0 ≤ 1 - β by grind) h2
  generalize hD : 1 - β ^ 2 = D at *
  have m := OrderedRing.mul_le_mul_of_nonneg_left (show D ≤ 1 by grind) (lle (OrderedRing.mul_pos h0 c))
  have n := OrderedRing.mul_le_mul_of_nonneg_left (show D ≤ η0⁻¹ / 2 by grind) (lle h0)
  have hη : η ≤ 1/2 := by grind
  have q := mul_nn (show 0 ≤ 1/2 - η by grind) (show 0 ≤ 1/2 + η by grind)
  have s : 1/2 ≤ S η := by unfold S; grind
  refine ⟨c, e, by constructor <;> grind, ?_, by constructor <;> grind⟩
  have p := mul_nn (show 0 ≤ σ - 1 by grind) (show 0 ≤ σ + 1 by grind)
  -- (σ² - 1) S δ ≤ 16 σ η₀ δ²
  have t := mul_nn (mul_nn p (lle h1)) (lle h1)
  have u := mul_nn (mul_nn (mul_nn (show 0 ≤ 1 - β by grind) (lle d)) (lle a)) (lle h1)
  have v : S η * D * (16 * σ * η0 * D - (σ ^ 2 - 1) * S η) ≥ 0 := by rw [show η = η0 * D ^ 2 from e] at *; grind
  have w : 0 ≤ 16 * σ * η0 * D - (σ ^ 2 - 1) * S η := Classical.byContradiction fun n => by
    have := OrderedRing.mul_pos (OrderedRing.mul_pos a c) (show 0 < -(16 * σ * η0 * D - (σ ^ 2 - 1) * S η) by grind); grind
  have x := mul_nn p (show 0 ≤ S η - 1/2 by grind)
  have y := OrderedRing.mul_pos h0 c
  have z : 0 ≤ (σ + 1) * (32 * η0 * D - (σ - 1)) := by clear E u v t e m n hD; grind
  refine ⟨by grind, Classical.byContradiction fun n => ?_⟩
  have := OrderedRing.mul_pos (show 0 < σ + 1 by grind) (show 0 < -(32 * η0 * D - (σ - 1)) by grind); grind
variable (h0 : 0 < η0)
include h0
theorem lim_η : To δ (fun i : Par η0 => real i.η) 0 := real_0 (α := α) ▸ (facts h0).elim fun _ ⟨r0, h⟩ => .of_bd r0 fun i l => ⟨(h i l).1, (h i l).2.2.1⟩
theorem lim_σ : To δ (fun i : Par η0 => real i.σ) 1 := real_1 (α := α) ▸ (facts h0).elim fun _ ⟨r0, h⟩ => .of_bd r0 fun i l => ⟨(h i l).1, (h i l).2.2.2.1⟩
theorem lim_β : To δ (fun i : Par η0 => real i.β) 1 := real_1 (α := α) ▸ (facts h0).elim fun _ ⟨r0, h⟩ => .of_bd r0 fun i l => ⟨(h i l).1, (h i l).2.2.2.2⟩
theorem lim_δ : To δ (fun i : Par η0 => real i.δ) 0 := real_0 (α := α) ▸ (facts h0).elim fun _ ⟨r0, h⟩ => .of_bd (C := 1) r0 fun i l => ⟨(h i l).1, by have := (h i l).1; constructor <;> grind⟩
omit h0 in
theorem ne (i : Par η0) : (real i.δ : Co α) ≠ 0 ∧ (real i.η : Co α) ≠ 0 ∧ (real (S i.η) : Co α) ≠ 0 ∧ real i.η = real η0 * real i.δ ^ 2 := by
  obtain ⟨a, c, _⟩ := pos i.2.1; have := i.2.1.η0
  exact ⟨real_ne (show i.δ ≠ 0 by unfold δ; grind [β]), real_ne (by grind [η]), real_ne (by grind [η]), by rw [← real_pow2, ← real_mul]; exact congrArg real i.2.2⟩
omit h0 in
theorem be (i : Par η0) : i.δ * b i.η i.β i.σ = 4 * (i.η + i.β * i.σ) * (S i.η)⁻¹ ∧ i.δ * e i.η i.β i.σ = 4 * (i.σ + i.β * i.η) * (S i.η)⁻¹ := by
  obtain ⟨a, c, _⟩ := pos i.2.1
  have n : (S i.η * (1 - i.β ^ 2))⁻¹ = (S i.η)⁻¹ * (i.δ)⁻¹ := inv_eq (by have := inv1 a; have := inv1 c; unfold δ; grind [η, β])
  have j : i.δ * i.δ⁻¹ = 1 := inv1 c
  unfold b e; rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, n]; generalize i.δ⁻¹ = J at *; generalize i.δ = D at *; clear n; constructor <;> grind
/-- S → 1, δb → 4, δe → 4 -/
theorem lim_S : To δ (fun i : Par η0 => real (S i.η)) 1 :=
  ((To.cst 1).sub ((lim_η h0).mul (lim_η h0))).congr (fun i => by unfold S; rw [real_sub, real_pow2, real_1]; grind) (by grind)
theorem lim_b : To δ (fun i : Par η0 => real i.δ * real (b i.η i.β i.σ)) 4 :=
  (((To.cst 4).mul ((lim_η h0).add ((lim_β h0).mul (lim_σ h0)))).mul ((lim_S h0).inv (fun e => zero_ne e.symm))).congr (fun i => by
    rw [← real_mul, i.be.1, real_mul, real_mul, real_add, real_mul, real_inv, show (real 4 : Co α) = 4 by apply ext <;> simp]) (by have := Field.mul_inv_cancel (show (1 : Co α) ≠ 0 from fun e => zero_ne e.symm); grind)
theorem lim_e : To δ (fun i : Par η0 => real i.δ * real (e i.η i.β i.σ)) 4 :=
  (((To.cst 4).mul ((lim_σ h0).add ((lim_β h0).mul (lim_η h0)))).mul ((lim_S h0).inv (fun e => zero_ne e.symm))).congr (fun i => by
    rw [← real_mul, i.be.2, real_mul, real_mul, real_add, real_mul, real_inv, show (real 4 : Co α) = 4 by apply ext <;> simp]) (by have := Field.mul_inv_cancel (show (1 : Co α) ≠ 0 from fun e => zero_ne e.symm); grind)
omit h0 in
theorem inv_eq' {a b : Co α} (h : a * b = 1) : a⁻¹ = b := by
  have := Field.mul_inv_cancel (show a ≠ 0 by intro e; rw [e] at h; have := zero_ne (α := α); grind); grind
omit h0 in
theorem one0 : (1 : Co α) ≠ 0 := fun e => zero_ne e.symm
/-- τ = δ/4, r = 4η₀δ: then η = τr -/
theorem lim_τ : To δ (fun i : Par η0 => real (i.δ / 4)) 0 := ((To.cst (1/4)).mul (lim_δ h0)).congr (fun i => by
  rw [show i.δ / 4 = 1/4 * i.δ by grind, real_mul, real_div, real_1, show (real 4 : Co α) = 4 by apply ext <;> simp]) (by grind)
theorem lim_r : To δ (fun i : Par η0 => 4 * (real η0 * real i.δ)) 0 := ((To.cst 4).mul ((To.cst (real η0)).mul (lim_δ h0))).congr (fun i => rfl) (by grind)
omit h0 in
theorem τη (i : Par η0) : real i.η = real (i.δ / 4) * (4 * (real η0 * real i.δ)) ∧ (real (i.δ / 4) : Co α) ≠ 0 ∧ real i.δ = 4 * real (i.δ / 4) := by
  obtain ⟨a, _, _, e⟩ := i.ne
  have h : (real (i.δ / 4) : Co α) = 1/4 * real i.δ := by rw [show i.δ / 4 = 1/4 * i.δ by grind, real_mul, real_div, real_1, show (real 4 : Co α) = 4 by apply ext <;> simp]
  rw [h, e]; exact ⟨by grind, by grind, by grind⟩
/-- ζ = ηx: the scaled data tend to those of the catenoid K -/
theorem lim_K {x : Co α} (hx : x ^ 2 - 1 ≠ 0) : To δ (fun i : Par η0 => real i.η * p i.η i.β i.σ (real i.η * x)) (1 / (x ^ 2 - 1)) ∧
    To δ (fun i : Par η0 => real i.η * q i.η i.β i.σ (real i.η * x)) (-x / (x ^ 2 - 1)) := by
  have N : To δ (fun i : Par η0 => (real i.η * real i.η * (x * x) - 1)⁻¹) (-1) :=
    ((((lim_η h0).mul (lim_η h0)).mul (.cst (x * x))).sub (.cst 1)).inv (by have := one0 (α := α); grind) |>.congr (fun i => rfl) (inv_eq' (by grind)).symm
  have E := (To.cst (D := δ) (real η0)).mul (lim_δ h0)
  have A := fun i : Par η0 => Field.inv_mul (real i.η * real i.η) (x ^ 2 - 1)
  have I := fun i : Par η0 => Field.mul_inv_cancel i.ne.2.1
  constructor
  · refine ((To.cst (x ^ 2 - 1)⁻¹).add ((E.mul (lim_b h0)).mul N)).congr (fun i => ?_) (by grind)
    have A := A i; have I := I i; have e := i.ne.2.2.2
    simp only [p, Field.div_eq_mul_inv]
    rw [show (real i.η * x) ^ 2 - real i.η ^ 2 = real i.η * real i.η * (x ^ 2 - 1) by grind, A, Field.inv_mul, show (real i.η * x) ^ 2 - 1 = real i.η * real i.η * (x * x) - 1 by grind]
    generalize (real i.η * real i.η * (x * x) - 1)⁻¹ = J at *; generalize (real i.η)⁻¹ = K at *; generalize (x ^ 2 - 1)⁻¹ = L at *; clear A N; grind
  · refine (((lim_σ h0).mul (.cst (-x * (x ^ 2 - 1)⁻¹))).add ((((lim_η h0).mul (E.mul (lim_e h0))).mul (.cst x)).mul N)).congr (fun i => ?_) (by grind)
    have A := A i; have I := I i; have e := i.ne.2.2.2
    simp only [q, Field.div_eq_mul_inv]
    rw [show (real i.η * x) ^ 2 - real i.η ^ 2 = real i.η * real i.η * (x ^ 2 - 1) by grind, A, Field.inv_mul, show (real i.η * x) ^ 2 - 1 = real i.η * real i.η * (x * x) - 1 by grind]
    generalize (real i.η * real i.η * (x * x) - 1)⁻¹ = J at *; generalize (real i.η)⁻¹ = K at *; generalize (x ^ 2 - 1)⁻¹ = L at *; clear A N; grind
/-- ζ = δs/4: the scaled data tend to those of the catenoid L -/
theorem lim_L {s : Co α} (hs : s ≠ 0) : To δ (fun i : Par η0 => real (i.δ / 4) * p i.η i.β i.σ (real (i.δ / 4) * s)) (-1) ∧
    To δ (fun i : Par η0 => real (i.δ / 4) * q i.η i.β i.σ (real (i.δ / 4) * s)) (-1 / s) := by
  have ss : s * s ≠ 0 := fun e => (Field.of_mul_eq_zero e).elim hs hs
  have N : To δ (fun i : Par η0 => (real (i.δ / 4) * real (i.δ / 4) * (s * s) - 1)⁻¹) (-1) :=
    ((((lim_τ h0).mul (lim_τ h0)).mul (.cst (s * s))).sub (.cst 1)).inv (by have := one0 (α := α); grind) |>.congr (fun i => rfl) (inv_eq' (by grind)).symm
  have R := lim_r h0
  have M := (((To.cst (s * s)).sub (R.mul R)).inv (by grind)).congr (fun _ => rfl) (show (s * s)⁻¹ = _ by congr 1; grind)
  constructor
  · refine ((R.mul M).add (((lim_b h0).mul (.cst (1/4))).mul N)).congr (fun i => ?_) (by grind)
    obtain ⟨e, t0, d⟩ := i.τη; have I := Field.mul_inv_cancel t0
    rw [d] at e; rw [d]; generalize real (i.δ / 4) = t at *; generalize 4 * (real η0 * (4 * t)) = r at *
    simp only [p, Field.div_eq_mul_inv]; rw [e]
    rw [show (t * s) ^ 2 - (t * r) ^ 2 = t * t * (s * s - r * r) by grind, show (t * s) ^ 2 - 1 = t * t * (s * s) - 1 by grind, Field.inv_mul, Field.inv_mul]
    generalize (s * s - r * r)⁻¹ = J at *; generalize (t * t * (s * s) - 1)⁻¹ = K at *; generalize t⁻¹ = L at *; clear M N R; grind
  · refine (((lim_σ h0).mul ((To.cst (-s)).mul M)).add ((((lim_τ h0).mul ((lim_e h0).mul (.cst (1/4)))).mul (.cst s)).mul N)).congr (fun i => ?_) (by
      have := Field.mul_inv_cancel hs; rw [Field.inv_mul]; generalize s⁻¹ = t at *; grind)
    obtain ⟨e, t0, d⟩ := i.τη; have I := Field.mul_inv_cancel t0
    rw [d] at e; rw [d]; generalize real (i.δ / 4) = t at *; generalize 4 * (real η0 * (4 * t)) = r at *
    simp only [q, Field.div_eq_mul_inv]; rw [e]
    rw [show (t * s) ^ 2 - (t * r) ^ 2 = t * t * (s * s - r * r) by grind, show (t * s) ^ 2 - 1 = t * t * (s * s) - 1 by grind, Field.inv_mul, Field.inv_mul]
    generalize (s * s - r * r)⁻¹ = J at *; generalize (t * t * (s * s) - 1)⁻¹ = K at *; generalize t⁻¹ = L at *; clear M N R; grind
/-- ζ fixed: the scaled data tend to those of the catenoid K' -/
theorem lim_K' {z : Co α} (z0 : z ≠ 0) (hz : z ^ 2 - 1 ≠ 0) : To δ (fun i : Par η0 => real (i.δ / 4) * p i.η i.β i.σ z) (1 / (z ^ 2 - 1)) ∧
    To δ (fun i : Par η0 => real (i.δ / 4) * q i.η i.β i.σ z) (z / (z ^ 2 - 1)) := by
  have zz : z * z ≠ 0 := fun e => (Field.of_mul_eq_zero e).elim z0 z0
  have M := (((To.cst (z ^ 2)).sub ((lim_η h0).mul (lim_η h0))).inv (by grind)).congr (fun _ => rfl) (show (z * z)⁻¹ = _ by congr 1; grind)
  constructor
  · refine ((((lim_τ h0).mul (lim_η h0)).mul M).add (((lim_b h0).mul (.cst (1/4))).mul (.cst (z ^ 2 - 1)⁻¹))).congr (fun i => ?_) (by grind)
    have e := i.τη.2.2; simp only [p, Field.div_eq_mul_inv]; rw [e, show real i.η ^ 2 = real i.η * real i.η by grind]; grind
  · refine ((((lim_τ h0).mul (.cst (-z))).mul ((lim_σ h0).mul M)).add (((lim_e h0).mul (.cst (1/4))).mul (.cst (z * (z ^ 2 - 1)⁻¹)))).congr (fun i => ?_) (by grind)
    have e := i.τη.2.2; simp only [q, Field.div_eq_mul_inv]; rw [e, show real i.η ^ 2 = real i.η * real i.η by grind]; grind
end Par
end Hand
