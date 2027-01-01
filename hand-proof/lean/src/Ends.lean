/- Lemma 2.1 of the proof by hand: an end grows towards N for k > 0 and towards -N for k < 0. -/
import Log
open Lean Lean.Grind Std Spec Cert
universe w
namespace Hand
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
open Co
theorem nsq_mul (a b : Co α) : nsq (a * b) = nsq a * nsq b := by simp [nsq]; grind
theorem nsq_add (a b : Co α) : nsq (a + b) ≤ 2 * nsq a + 2 * nsq b := by
  have := nsq_nn (a - b); simp [nsq] at *; grind
theorem nsq_conj (a : Co α) : nsq (conj a) = nsq a := by simp [nsq]; grind
theorem of_sq {x B : α} (h : x * x ≤ B) : Bd x (B + 1) := by
  have := sqs (x - 1); have := sqs (x + 1); have := sqs x; constructor <;> grind
/-- f = u/(z - a) + v + (z - a) g with a bounded g, near a -/
def Pole (f : Co α → Co α) (u v a : Co α) : Prop :=
  ∃ (g : Co α → Co α) (B d : α), 0 < d ∧ ∀ z, 0 < nsq (z - a) → nsq (z - a) < d → f z = u * (z - a)⁻¹ + v + (z - a) * g z ∧ nsq (g z) ≤ B
/-- the height X·n tends to +∞ at a -/
def Up (X : Co α → Vec α) (n : Vec α) (a : Co α) : Prop := ∀ K, ∃ d, 0 < d ∧ ∀ z, 0 < nsq (z - a) → nsq (z - a) < d → K ≤ dot (X z) n
/-- a function on a square without its centre, with bounded partial derivatives, is bounded -/
theorem round_0 (H : Complete α) {y fx fy : α → α → α} {r e : α} (h : ∀ s t, Bd s r → Bd t r → ¬(s = 0 ∧ t = 0) →
    HasD (fun x => y x t) (fx s t) s ∧ HasD (y s) (fy s t) t ∧ Bd (fx s t) e ∧ Bd (fy s t) e) (r0 : 0 < r) (e0 : 0 ≤ e) :
    ∀ s t, Bd s r → Bd t r → ¬(s = 0 ∧ t = 0) → Bd (y s t - y r r) (e * (4 * r)) := fun s t hs ht n => by
  have A := OrderedRing.mul_le_mul_of_nonneg_left (show r - s ≤ 2 * r by grind [Bd]) e0
  have B := OrderedRing.mul_le_mul_of_nonneg_left (show r - t ≤ 2 * r by grind [Bd]) e0
  by_cases c : t = 0
  · have a := mean H hs.2 fun x p q => ⟨(h x r ⟨by grind [Bd], q⟩ ⟨by grind, by grind⟩ (by grind)).1, (h x r ⟨by grind [Bd], q⟩ ⟨by grind, by grind⟩ (by grind)).2.2.1⟩
    have b := mean H ht.2 fun x p q => ⟨(h s x hs ⟨by grind [Bd], q⟩ (by grind)).2.1, (h s x hs ⟨by grind [Bd], q⟩ (by grind)).2.2.2⟩
    grind [Bd]
  · have a := mean H hs.2 fun x p q => ⟨(h x t ⟨by grind [Bd], q⟩ ht (by grind)).1, (h x t ⟨by grind [Bd], q⟩ ht (by grind)).2.2.1⟩
    have b := mean H ht.2 fun x p q => ⟨(h r x ⟨by grind, by grind⟩ ⟨by grind [Bd], q⟩ (by grind)).2.1, (h r x ⟨by grind, by grind⟩ ⟨by grind [Bd], q⟩ (by grind)).2.2.2⟩
    grind [Bd]
/-- |z|² ≤ B -/
def Bo (z : Co α) (B : α) : Prop := nsq z ≤ B
theorem Bo.mul {a b : Co α} {A B : α} (h : Bo a A) (k : Bo b B) : Bo (a * b) (A * B) := by
  unfold Bo at *; rw [nsq_mul]; exact mle h k (nsq_nn a) (by have := nsq_nn b; grind)
theorem Bo.add {a b : Co α} {A B : α} (h : Bo a A) (k : Bo b B) : Bo (a + b) (2 * A + 2 * B) := by have := nsq_add a b; unfold Bo at *; grind
theorem ii : (i * i : Co α) = -1 := by apply ext <;> simp <;> grind
theorem nor_cx (u1 u2 : Co α) : real (nor u1 u2 0) = u2 * conj u1 + conj u2 * u1 ∧ real (nor u1 u2 1) = i * (conj u2 * u1 - u2 * conj u1) ∧
    real (nor u1 u2 2) = u2 * conj u2 - u1 * conj u1 := by and_intros <;> apply ext <;> simp [nor, nsq] <;> grind
/-- in the direction n the double pole of Φ drops out, and the simple one has the coefficient -2k|u|⁴ -/
theorem nor_Phi (u1 u2 g j t s : Co α) (k : α) (h : t * s = 1) : let U := real (nsq u1 + nsq u2); let G := u2 * g + -1 * (u1 * j); let K := conj u1 * g + conj u2 * j
    let P := Phi (u1 * s + real (-k) * conj u2 + t * g) (u2 * s + real k * conj u1 + t * j)
    P 0 * real (nor u1 u2 0) + P 1 * real (nor u1 u2 1) + P 2 * real (nor u1 u2 2) =
      real (-2 * k * (nsq u1 + nsq u2) ^ 2) * s + (2 * (U * G) + (-2 * (real k * U * (t * K)) + 2 * (t * t * (G * K)))) := by
  obtain ⟨a, b, c⟩ := nor_cx u1 u2
  have e : real (nsq u1 + nsq u2) = u1 * conj u1 + u2 * conj u2 := by apply ext <;> simp [nsq] <;> grind
  have f : real (-2 * k * (nsq u1 + nsq u2) ^ 2) = -2 * real k * (u1 * conj u1 + u2 * conj u2) ^ 2 := by
    rw [← e]; rw [show ∀ x : Co α, x ^ 2 = x * x by grind, show ∀ x : α, x ^ 2 = x * x by grind]; apply ext <;> simp <;> grind
  have m : real (-k) = -real k := by apply ext <;> simp <;> grind
  have := ii (α := α)
  simp only [Phi]; rw [a, b, c, e, f, m]; clear a b c e f m
  generalize conj u1 = x at *; generalize conj u2 = y at *; generalize real k = k at *; generalize (i : Co α) = i at *; grind
theorem height_D (H : Complete α) {X : Co α → Vec α} {p q : Co α → Co α} {u1 u2 a : Co α} {k d : α} (hp : Pole p u1 (real (-k) * conj u2) a)
    (hq : Pole q u2 (real k * conj u1) a) (d0 : 0 < d) (hX : ∀ z, 0 < nsq (z - a) → nsq (z - a) < d → Wei X p q z) :
    ∃ (E r : α) (R : Co α → Co α), 0 < r ∧ ∀ (Z : α → Co α) w s, 0 < nsq (Z s - a) → nsq (Z s - a) < r → nsq (Z s - a) ≤ 1 → nsq (R (Z s)) ≤ E ∧ (Vel Z w s →
      HasD (fun t => dot (X (Z t)) (nor u1 u2) + k * (nsq u1 + nsq u2) ^ 2 * lg (nsq (Z t - a))) (R (Z s) * w).re s) := by
  obtain ⟨g, B, b, b0, hp⟩ := hp; obtain ⟨j, C, c, c0, hq⟩ := hq
  have o := OrderedRing.zero_lt_one (R := α)
  obtain ⟨r1, r10, r11, r12⟩ := min2 b0 c0
  obtain ⟨r2, r20, r21, r22⟩ := min2 r10 d0
  obtain ⟨E, R, hR⟩ : ∃ E, ∃ R : Co α → Co α, ∀ z, 0 < nsq (z - a) → nsq (z - a) < r2 → nsq (z - a) ≤ 1 → nsq (R z) ≤ E ∧
      let P := Phi (p z) (q z); P 0 * real (nor u1 u2 0) + P 1 * real (nor u1 u2 1) + P 2 * real (nor u1 u2 2) =
        real (-2 * k * (nsq u1 + nsq u2) ^ 2) * (z - a)⁻¹ + R z := by
    refine ⟨let U := nsq (real (nsq u1 + nsq u2) : Co α); let G := 2 * (nsq u2 * B) + 2 * (nsq (-1 : Co α) * (nsq u1 * C)); let K := 2 * (nsq (conj u1) * B) + 2 * (nsq (conj u2) * C)
      2 * (nsq (2 : Co α) * (U * G)) + 2 * (2 * (nsq (-2 : Co α) * (nsq (real k : Co α) * U * (1 * K))) + 2 * (nsq (2 : Co α) * (1 * 1 * (G * K)))),
      fun z => let U := real (nsq u1 + nsq u2); let G := u2 * g z + -1 * (u1 * j z); let K := conj u1 * g z + conj u2 * j z
      2 * (U * G) + (-2 * (real k * U * ((z - a) * K)) + 2 * ((z - a) * (z - a) * (G * K))), fun z h1 h2 h3 => ?_⟩
    obtain ⟨e, l⟩ := hp z h1 (by grind); obtain ⟨f, m⟩ := hq z h1 (by grind)
    have n : z - a ≠ 0 := fun e => by rw [e] at h1; simp [nsq] at h1; grind
    have s : ∀ x : Co α, Bo x (nsq x) := fun x => by unfold Bo; grind
    have hG := ((s u2).mul l).add ((s (-1)).mul ((s u1).mul m)); have hK := ((s (conj u1)).mul l).add ((s (conj u2)).mul m)
    have T : Bo (z - a) 1 := h3
    refine ⟨((s 2).mul ((s (real (nsq u1 + nsq u2))).mul hG)).add (((s (-2)).mul (((s (real k)).mul (s (real (nsq u1 + nsq u2)))).mul (T.mul hK))).add
      ((s 2).mul ((T.mul T).mul (hG.mul hK)))), ?_⟩
    dsimp only; rw [e, f]; exact nor_Phi u1 u2 (g z) (j z) (z - a) _ k (Field.mul_inv_cancel n)
  exact ⟨E, r2, R, r20, fun Z w s h1 h2 h3 => ⟨(hR _ h1 h2 h3).1, fun v => by
    have V := hX _ h1 (by grind) Z w s rfl v
    have x := v.1.sub (.cst a.re s); have y := v.2.sub (.cst a.im s)
    have L := ((lg_D H h1).comp (φ := fun t => nsq (Z t - a)) ((x.mul x).add (y.mul y))).smul (k * (nsq u1 + nsq u2) ^ 2)
    refine ((((V 0).mul (.cst (nor u1 u2 0) s)).add ((V 1).mul (.cst (nor u1 u2 1) s))).add ((V 2).mul (.cst (nor u1 u2 2) s)) |>.add L).congr (fun _ => rfl) ?_
    have e := (hR _ h1 h2 h3).2
    have e := congrArg (fun x : Co α => (x * w).re) e
    simp at e; simp; generalize (nsq (Z s - a))⁻¹ = I at *; clear L x y V hR; grind⟩⟩
/-- Lemma 2.1: with v = k(-conj u₂, conj u₁) the height X·n, n = |u|² N(a), is -k |u|⁴ log|z - a|² up to a bounded term -/
theorem height (H : Complete α) {X : Co α → Vec α} {p q : Co α → Co α} {u1 u2 a : Co α} {k d : α} (hp : Pole p u1 (real (-k) * conj u2) a)
    (hq : Pole q u2 (real k * conj u1) a) (d0 : 0 < d) (hX : ∀ z, 0 < nsq (z - a) → nsq (z - a) < d → Wei X p q z) :
    ∃ B d, 0 < d ∧ ∀ z, 0 < nsq (z - a) → nsq (z - a) < d → Bd (dot (X z) (nor u1 u2) + k * (nsq u1 + nsq u2) ^ 2 * lg (nsq (z - a))) B := by
  obtain ⟨E, r2, R, r20, hR⟩ := height_D H hp hq d0 hX
  obtain ⟨r, r0, r3, r4⟩ := min2 (show 0 < r2 / 4 by grind) (show (0 : α) < 1/2 by grind)
  have near : ∀ z : Co α, Bd (z - a).re r → Bd (z - a).im r → nsq (z - a) < r2 ∧ nsq (z - a) ≤ 1 := fun z h k => by
    have h := h.mul h; have k := k.mul k; have := OrderedRing.mul_le_mul_of_nonneg_left r4 (lle r0); unfold nsq; grind [Bd]
  obtain ⟨y, hy⟩ : ∃ y : α → α → α, y = fun s t => dot (X (a + (Co.mk s t))) (nor u1 u2) + k * (nsq u1 + nsq u2) ^ 2 * lg (nsq (a + (Co.mk s t) - a)) := ⟨_, rfl⟩
  have sh : ∀ s t, a + (Co.mk s t) - a = (Co.mk s t) := fun s t => by grind
  have e0 : 0 ≤ E + 1 := by
    have n := near (a + Co.mk (r/2) 0) (by rw [sh]; show Bd (r/2) r; constructor <;> grind) (by rw [sh]; show Bd 0 r; constructor <;> grind)
    have := (hR (fun _ => a + Co.mk (r/2) 0) 0 0 (by rw [sh]; have := OrderedRing.mul_pos r0 r0; simp [nsq]; grind) n.1 n.2).1
    have := nsq_nn (R (a + Co.mk (r/2) 0)); grind
  have bd := round_0 H (y := y) (fx := fun s t => (R (a + (Co.mk s t)) * 1).re) (fy := fun s t => (R (a + (Co.mk s t)) * i).re) (r := r) (e := E + 1) (fun s t hs ht n => by
    have N : 0 < nsq (a + (Co.mk s t) - a) := by rw [sh]; exact nsq_pos fun e => n ⟨(congrArg Co.re e).trans re_0, (congrArg Co.im e).trans im_0⟩
    obtain ⟨n1, n2⟩ := near (a + (Co.mk s t)) (by rw [sh]; exact hs) (by rw [sh]; exact ht)
    have e := (hR (fun _ => a + (Co.mk s t)) 0 s N n1 n2).1
    rw [hy]; refine ⟨(hR (fun s => a + (Co.mk s t)) 1 s N n1 n2).2 ?_, (hR (fun t => a + (Co.mk s t)) i t N n1 n2).2 ?_, of_sq ?_, of_sq ?_⟩
    · exact ⟨((HasD.cst a.re s).add (.id s)).congr (fun _ => rfl) (by simp; grind), ((HasD.cst a.im s).add (.cst t s)).congr (fun _ => rfl) (by simp; grind)⟩
    · exact ⟨((HasD.cst a.re t).add (.cst s t)).congr (fun _ => rfl) (by simp; grind), ((HasD.cst a.im t).add (.id t)).congr (fun _ => rfl) (by simp; grind)⟩
    · have := sqs (R (a + (Co.mk s t))).im; simp [nsq] at *; grind
    · have := sqs (R (a + (Co.mk s t))).re; simp [nsq] at *; grind) r0 e0
  obtain ⟨A, hA, _⟩ := abs_ex (y r r)
  refine ⟨(E + 1) * (4 * r) + A, r * r, OrderedRing.mul_pos r0 r0, fun z h1 h2 => ?_⟩
  have e : z = a + ⟨(z - a).re, (z - a).im⟩ := by apply ext <;> simp <;> grind
  have sq : ∀ x, x * x < r * r → Bd x r := fun x h => Classical.byContradiction fun n => by
    have : r < x ∨ x < -r := by grind [Bd]
    rcases this with c | c
    · have := OrderedRing.mul_pos (show 0 < x - r by grind) (show 0 < x + r by grind); grind
    · have := OrderedRing.mul_pos (show 0 < -x - r by grind) (show 0 < r - x by grind); grind
  have q1 := sqs (z - a).re; have q2 := sqs (z - a).im
  have := bd _ _ (sq (z - a).re (by unfold nsq at h2; grind)) (sq (z - a).im (by unfold nsq at h2; grind)) (fun e => by unfold nsq at h1; rw [e.1, e.2] at h1; grind)
  have := this.add hA; rw [hy] at this; dsimp only at this; rw [← e] at this; exact cast (by congr 1; grind) this
/-- for k > 0 the end grows towards N, for k < 0 towards -N -/
theorem grows (H : Complete α) {X : Co α → Vec α} {p q : Co α → Co α} {u1 u2 a : Co α} {k d : α} (hp : Pole p u1 (real (-k) * conj u2) a)
    (hq : Pole q u2 (real k * conj u1) a) (d0 : 0 < d) (hX : ∀ z, 0 < nsq (z - a) → nsq (z - a) < d → Wei X p q z) (u0 : 0 < nsq u1 + nsq u2) :
    (0 < k → Up X (nor u1 u2) a) ∧ (k < 0 → Up X (fun c => -nor u1 u2 c) a) := by
  obtain ⟨B, r, r0, h⟩ := height H hp hq d0 hX
  have P := pow_ps u0 2; generalize (nsq u1 + nsq u2) ^ 2 = W at *
  have key : ∀ K c, 0 < c → ∃ d, 0 < d ∧ d ≤ r ∧ ∀ x, 0 < x → x ≤ d → K ≤ -(c * lg x) := fun K c c0 => by
    obtain ⟨d, d0, e⟩ := lg_bot H (-(K * c⁻¹))
    obtain ⟨d', h0, h1, h2⟩ := min2 d0 r0
    refine ⟨d', h0, h2, fun x x0 l => ?_⟩
    have := OrderedRing.mul_le_mul_of_nonneg_left (e x x0 (by grind)) (lle c0); have := inv1 c0; have : c * -(K * c⁻¹) = -K := (by grind); grind
  constructor <;> intro hk K
  · obtain ⟨d, d0, d1, e⟩ := key (K + B) _ (OrderedRing.mul_pos hk P)
    exact ⟨d, d0, fun z a b => by have := h z a (by grind); have := e _ a (lle b); grind [Bd]⟩
  · obtain ⟨d, d0, d1, e⟩ := key (K + B) _ (OrderedRing.mul_pos (show 0 < -k by grind) P)
    refine ⟨d, d0, fun z a b => ?_⟩
    have := h z a (by grind); have := e _ a (lle b)
    have m : dot (X z) (fun c => -nor u1 u2 c) = -dot (X z) (nor u1 u2) := by simp only [Spec.dot]; grind
    rw [m]; grind [Bd]
/-! ## Sums of simple poles -/
theorem Pole.simple (a : Co α) : Pole (fun z => (z - a)⁻¹) 1 0 a :=
  ⟨fun _ => 0, 0, 1, OrderedRing.zero_lt_one, fun z _ _ => ⟨by grind, by simp [nsq]; grind⟩⟩
theorem ne_of {a : Co α} (h : 0 < nsq a) : a ≠ 0 := fun e => by rw [e] at h; simp [nsq] at h; grind
theorem nsq_inv {a : Co α} (h : 0 < nsq a) : nsq a⁻¹ = (nsq a)⁻¹ := by
  have e := nsq_mul a a⁻¹; rw [Field.mul_inv_cancel (ne_of h)] at e; have := inv1 h
  have : nsq (1 : Co α) = 1 := (by simp [nsq]; grind); generalize nsq a⁻¹ = x at *; generalize (nsq a)⁻¹ = y at *; grind
theorem Pole.reg {a c : Co α} (n : a - c ≠ 0) : Pole (fun z => (z - c)⁻¹) 0 (a - c)⁻¹ a := by
  have N := nsq_pos n
  refine ⟨fun z => -((a - c)⁻¹ * (z - c)⁻¹), (nsq (a - c))⁻¹ * (nsq (a - c) / 4)⁻¹, nsq (a - c) / 4, by grind, fun z h1 h2 => ?_⟩
  have t := nsq_add (z - c) (-1 * (z - a)); rw [show z - c + -1 * (z - a) = a - c by grind, nsq_mul, show nsq (-1 : Co α) = 1 by simp [nsq]; grind] at t
  have M : nsq (a - c) / 4 < nsq (z - c) := by grind
  have p : 0 < nsq (z - c) := by grind
  have i := Field.mul_inv_cancel n; have j := Field.mul_inv_cancel (ne_of p)
  refine ⟨by grind, ?_⟩
  dsimp only; rw [show -((a - c)⁻¹ * (z - c)⁻¹) = -1 * ((a - c)⁻¹ * (z - c)⁻¹) by grind, nsq_mul, nsq_mul, show nsq (-1 : Co α) = 1 by simp [nsq]; grind, nsq_inv N, nsq_inv p]
  have := OrderedRing.mul_le_mul_of_nonneg_left (inv_le (show 0 < nsq (a - c) / 4 by grind) (lle M)).2 (lle (inv_pos N)); grind
theorem Pole.smul {f : Co α → Co α} {u v a : Co α} (c : Co α) (h : Pole f u v a) : Pole (fun z => c * f z) (c * u) (c * v) a := by
  obtain ⟨g, B, d, d0, h⟩ := h
  refine ⟨fun z => c * g z, nsq c * B, d, d0, fun z a b => ⟨by dsimp only; rw [(h z a b).1]; grind, ?_⟩⟩
  dsimp only; rw [nsq_mul]; exact OrderedRing.mul_le_mul_of_nonneg_left (h z a b).2 (nsq_nn c)
theorem Pole.add {f g : Co α → Co α} {u v u' v' a : Co α} (h : Pole f u v a) (k : Pole g u' v' a) : Pole (fun z => f z + g z) (u + u') (v + v') a := by
  obtain ⟨g, B, d, d0, h⟩ := h; obtain ⟨g', B', d', d0', k⟩ := k; obtain ⟨r, r0, r1, r2⟩ := min2 d0 d0'
  exact ⟨fun z => g z + g' z, 2 * B + 2 * B', r, r0, fun z a b => ⟨by dsimp only; rw [(h z a (by grind)).1, (k z a (by grind)).1]; grind, Bo.add (h z a (by grind)).2 (k z a (by grind)).2⟩⟩
end Hand
