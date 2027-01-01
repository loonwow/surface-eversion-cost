/- Lemma 2.3 of the proof by hand: the integrals over the rings exist, for heights whose derivatives up to order two are Lipschitz continuous. -/
import Cap
open Lean Lean.Grind Std Spec Cert
open Cert hiding dot
universe w
namespace Hand
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- (X, Y) stays in the ring a ≤ ρ ≤ b -/
def InRing (a b : α) (X Y : X3 α → α) : Prop := ∀ p, Bd p.2.1 1 → Bd p.2.2 1 → ∃ ρ, 0 < ρ ∧ a ≤ ρ ∧ ρ ≤ b ∧ ρ ^ 2 = X p ^ 2 + Y p ^ 2
/-- f is bounded and Lipschitz continuous on the ring, in any bounded Lipschitz coordinates (X, Y); `reg_lip` -/
def Reg (f : α → α → α) (a b : α) : Prop := ∀ X Y : X3 α → α, Near 0 X → Near 0 Y → InRing a b X Y → Near 0 fun p => f (X p) (Y p)
theorem Reg.add {f g : α → α → α} {a b : α} (h : Reg f a b) (k : Reg g a b) : Reg (fun x y => f x y + g x y) a b := fun X Y i j r => (h X Y i j r).add (k X Y i j r)
theorem Reg.mul {f g : α → α → α} {a b : α} (h : Reg f a b) (k : Reg g a b) : Reg (fun x y => f x y * g x y) a b := fun X Y i j r => (h X Y i j r).mul (k X Y i j r)
theorem Reg.sub {a' b' : α} {f : α → α → α} {a b : α} (h : Reg f a b) (l : a ≤ a') (m : b' ≤ b) : Reg f a' b' := fun X Y i j r => h X Y i j fun p u v => by
  obtain ⟨ρ, p, q, s, t⟩ := r p u v; exact ⟨ρ, p, by grind, by grind, t⟩
/-- a function that is Lipschitz continuous on the ring in the usual sense is of this kind -/
theorem reg_lip {f : α → α → α} {a b L B : α} (L0 : 0 ≤ L) (B0 : 0 ≤ B) (bd : ∀ x y ρ, 0 < ρ → a ≤ ρ → ρ ≤ b → ρ ^ 2 = x ^ 2 + y ^ 2 → Bd (f x y) B)
    (h : ∀ x y ρ x' y' ρ' r, 0 < ρ → a ≤ ρ → ρ ≤ b → ρ ^ 2 = x ^ 2 + y ^ 2 → 0 < ρ' → a ≤ ρ' → ρ' ≤ b → ρ' ^ 2 = x' ^ 2 + y' ^ 2 → Bd (x' - x) r → Bd (y' - y) r → Bd (f x' y' - f x y) (L * r)) : Reg f a b := fun X Y i j R => by
  refine i.both (P := fun _ => _) j fun δ K K' d0 ⟨k, i⟩ ⟨k', j⟩ => ⟨δ, B + L * (K + K'), d0, ?_, fun p q r t => ?_⟩
  · have := mul_nn L0 (show 0 ≤ K + K' by grind); grind
  obtain ⟨ρ, a1, a2, a3, a4⟩ := R p t.p2 t.p3; obtain ⟨ρ', b1, b2, b3, b4⟩ := R q t.q2 t.q3
  have r0 := t.d1.nonneg; have l := mul_nn L0 (show 0 ≤ K + K' by grind)
  have u := mul_nn k r0; have v := mul_nn k' r0; have z := mul_nn B0 r0
  exact ⟨(bd _ _ ρ a1 a2 a3 a4).mono (by grind), (bd _ _ ρ' b1 b2 b3 b4).mono (by grind),
    (h _ _ ρ _ _ ρ' (K * r + K' * r) a1 a2 a3 a4 b1 b2 b3 b4 ((i p q r t).2.2.mono (by grind)) ((j p q r t).2.2.mono (by grind))).mono (by grind)⟩
/-- the same for all derivatives up to order two -/
structure RegJ (j : α → α → Jt α) (a b : α) : Prop where
  v : Reg (fun x y => (j x y).v) a b
  x : Reg (fun x y => (j x y).x) a b
  y : Reg (fun x y => (j x y).y) a b
  xx : Reg (fun x y => (j x y).xx) a b
  xy : Reg (fun x y => (j x y).xy) a b
  yy : Reg (fun x y => (j x y).yy) a b
theorem RegJ.sub {j : α → α → Jt α} {a b a' b' : α} (h : RegJ j a b) (l : a ≤ a') (m : b' ≤ b) : RegJ j a' b' :=
  ⟨h.v.sub l m, h.x.sub l m, h.y.sub l m, h.xx.sub l m, h.xy.sub l m, h.yy.sub l m⟩
theorem RegJ.den (H : Complete α) {j : α → α → Jt α} {a b : α} (h : RegJ j a b) : Reg (den j) a b := fun X Y i k r => by
  have x := h.x X Y i k r; have y := h.y X Y i k r; have xx := h.xx X Y i k r; have xy := h.xy X Y i k r; have yy := h.yy X Y i k r
  have G : Near 0 fun p => g (graph (j (X p) (Y p)).slopes) := by simp only [g, E1, F1, G1, Spec.dot, graph, Jt.slopes]; near
  have P := G.rt H (pow52_ok H) fun u v _ _ => by
    have := sqs (j (X (0, u, v)) (Y (0, u, v))).x; have := sqs (j (X (0, u, v)) (Y (0, u, v))).y
    simp only [g, E1, F1, G1, Spec.dot, graph, Jt.slopes]; grind
  have M' : Near 0 fun p => M (graph (j (X p) (Y p)).slopes) := by simp only [M, E1, F1, G1, normal, cross, Spec.dot, graph, Jt.slopes]; near
  have K' : Near 0 fun p => Spec.dot (graph (j (X p) (Y p)).slopes).xx (normal (graph (j (X p) (Y p)).slopes)) * Spec.dot (graph (j (X p) (Y p)).slopes).yy (normal (graph (j (X p) (Y p)).slopes)) -
      Spec.dot (graph (j (X p) (Y p)).slopes).xy (normal (graph (j (X p) (Y p)).slopes)) ^ 2 := by simp only [normal, cross, Spec.dot, graph, Jt.slopes]; near
  simp only [Hand.den, dens, KdA, Spec.h, Field.div_eq_mul_inv]; exact (((M'.pow 2).mul P).mul (.cst _)).sub (K'.mul (G.mul P))
theorem reg_ring (H : Complete α) {f : α → α → α} {a b : α} (a0 : 0 < a) (ab : a < b) (h : Reg f a b) : RingOk f a b := by
  have I := (Near.cst (s0 := (0 : α)) 1).add (Near.v.pow 2) |>.inv H fun u v _ _ => by have := sqs v; have := OrderedRing.zero_lt_one (R := α); grind
  have R : Near (0 : α) fun p => (a + b) / 2 + (b - a) / 2 * p.2.1 := by near
  have C : Near (0 : α) fun p => cs p.2.2 := by unfold cs; simp only [Field.div_eq_mul_inv]; near
  have S : Near (0 : α) fun p => sn p.2.2 := by unfold sn; simp only [Field.div_eq_mul_inv]; near
  have r : ∀ u : α, Bd u 1 → a ≤ (a + b) / 2 + (b - a) / 2 * u ∧ (a + b) / 2 + (b - a) / 2 * u ≤ b := fun u hu => by
    have := mul_nn (show 0 ≤ (b - a) / 2 by grind) (show 0 ≤ 1 + u by grind [Bd]); have := mul_nn (show 0 ≤ (b - a) / 2 by grind) (show 0 ≤ 1 - u by grind [Bd]); constructor <;> grind
  have F := h _ _ (R.mul C) (R.mul S) fun p hu hv => ⟨_, by have := r _ hu; grind, (r _ hu).1, (r _ hu).2, by have := cs_sn p.2.2; grind⟩
  have F' := h _ _ (R.mul C).neg (R.mul S).neg fun p hu hv => ⟨_, by have := r _ hu; grind, (r _ hu).1, (r _ hu).2, by have := cs_sn p.2.2; grind⟩
  have Q : Sq fun u v => opp f ((a + b) / 2 + (b - a) / 2 * u) v := by
    have W : Near (0 : α) fun p => 2 / (1 + p.2.2 ^ 2) := by simp only [Field.div_eq_mul_inv]; exact (Near.cst 2).mul I
    show Near 0 _; unfold opp; exact (F.add F').mul W
  have P1 := (Q.prm H).1
  have P2 : Prm (-1) 1 fun u => ((a + b) / 2 + (b - a) / 2 * u) * integral (-1) 1 (opp f ((a + b) / 2 + (b - a) / 2 * u)) := by
    obtain ⟨δ, K, d0, q⟩ := Q
    exact ((R.mul ⟨δ, _, d0, q.int H⟩).map (ψ := fun p => (p.1, p.2.2, p.2.1)) fun t => { t with p2 := t.p3, p3 := t.p2, q2 := t.q3, q3 := t.q2, d2 := t.d3, d3 := t.d2 }).prm H
  obtain ⟨z, zi⟩ : ∃ z, (b - a) / 2 * z = 1 := ⟨((b - a) / 2)⁻¹, inv1 (by grind)⟩
  have z0 : 0 < z := Classical.byContradiction fun n => by have := mul_nn (show 0 ≤ (b - a) / 2 by grind) (show 0 ≤ -z by grind); grind
  have inb : ∀ ρ, a ≤ ρ → ρ ≤ b → Bd (z * (ρ - (a + b) / 2)) 1 ∧ (a + b) / 2 + (b - a) / 2 * (z * (ρ - (a + b) / 2)) = ρ := fun ρ h1 h2 => by
    have := mul_nn (lle z0) (show 0 ≤ ρ - a by grind); have := mul_nn (lle z0) (show 0 ≤ b - ρ by grind); exact ⟨by constructor <;> grind, by grind⟩
  refine ⟨fun ρ h1 h2 => ?_, ?_⟩
  · obtain ⟨u, e⟩ := inb ρ h1 h2; have := P1 _ u; rw [e] at this; exact this
  obtain ⟨G, hG⟩ := P2
  refine ⟨fun ρ => (b - a) / 2 * G (z * (ρ - (a + b) / 2)), fun ρ h1 h2 => ?_⟩
  obtain ⟨u, e⟩ := inb ρ h1 h2; have D := hG _ u.1 u.2; dsimp only at D; rw [e] at D
  exact ((D.comp (φ := fun ρ => z * (ρ - (a + b) / 2)) (((HasD.id ρ).sub (.cst _ ρ)).smul z)).smul ((b - a) / 2)).congr (fun _ => rfl) (by clear D e u inb P1 R C S F F' Q I r; grind)
/-- log f is such a function for f > 0 -/
theorem Near.lg (H : Complete α) {s0 : α} {f : X3 α → α} (h : Near s0 f) (n : ∀ u v, Bd u 1 → Bd v 1 → 0 < f (s0, u, v)) : Near s0 fun p => Hand.lg (f p) := by
  obtain ⟨d, K, m, d0, m0, ⟨k0, h⟩, M⟩ := h.low H n
  have mi := lle (inv_pos m0)
  have L : ∀ x y, m ≤ x → x ≤ y → Bd (Hand.lg y - Hand.lg x) (m⁻¹ * (y - x)) := fun x y a b => mean H b fun s c e => ⟨lg_D H (by grind), inv_le m0 (by grind)⟩
  have L' : ∀ x y r, m ≤ x → m ≤ y → Bd (y - x) r → Bd (Hand.lg y - Hand.lg x) (m⁻¹ * r) := fun x y r a b c => by
    by_cases e : x ≤ y
    · exact (L x y a e).mono (OrderedRing.mul_le_mul_of_nonneg_left c.2 mi)
    · exact cast (by congr 1; grind) ((L y x b (by grind)).neg.mono (OrderedRing.mul_le_mul_of_nonneg_left (show x - y ≤ r by grind [Bd]) mi))
  obtain ⟨c, hc, _⟩ := abs_ex (Hand.lg m)
  have mk := mul_nn mi k0; have c0 := hc.nonneg
  have up : ∀ q, m ≤ f q → Bd (f q) K → Bd (Hand.lg (f q)) (c + m⁻¹ * K) := fun q a b =>
    cast (by congr 1; grind) (hc.add (L' m (f q) K (Std.le_refl _) a (by constructor <;> grind [Bd])))
  refine ⟨d, c + m⁻¹ * K, d0, by grind, fun p q r t => ?_⟩
  have a := M p t.p1 t.p2 t.p3; have b := M q t.q1 t.q2 t.q3; obtain ⟨A, B, D⟩ := h p q r t
  have := mul_nn c0 t.d1.nonneg
  exact ⟨up p (by grind) A, up q (by grind) B, (L' _ _ _ (by grind) (by grind) D).mono (by grind)⟩
theorem RegJ.mul {j k : α → α → Jt α} {a b : α} (h : RegJ j a b) (h' : RegJ k a b) : RegJ (fun x y => (j x y).mul (k x y)) a b := by
  constructor <;> intro X Y i l r <;> have a0 := h.v X Y i l r <;> have a1 := h.x X Y i l r <;> have a2 := h.y X Y i l r <;> have a3 := h.xx X Y i l r <;> have a4 := h.xy X Y i l r <;> have a5 := h.yy X Y i l r <;>
    have b0 := h'.v X Y i l r <;> have b1 := h'.x X Y i l r <;> have b2 := h'.y X Y i l r <;> have b3 := h'.xx X Y i l r <;> have b4 := h'.xy X Y i l r <;> have b5 := h'.yy X Y i l r <;>
    simp only [Jt.mul] <;> near
theorem RegJ.add {j k : α → α → Jt α} {a b : α} (h : RegJ j a b) (h' : RegJ k a b) : RegJ (fun x y => (j x y).add (k x y)) a b :=
  ⟨h.v.add h'.v, h.x.add h'.x, h.y.add h'.y, h.xx.add h'.xx, h.xy.add h'.xy, h.yy.add h'.yy⟩
theorem RegJ.co {j : α → α → Jt α} {a b : α} (h : RegJ j a b) : RegJ (fun x y => (j x y).co) a b := by
  constructor <;> intro X Y i l r
  · exact (Near.cst 1).sub (h.v X Y i l r)
  · exact (h.x X Y i l r).neg
  · exact (h.y X Y i l r).neg
  · exact (h.xx X Y i l r).neg
  · exact (h.xy X Y i l r).neg
  · exact (h.yy X Y i l r).neg
theorem cut_reg (K a b : α) : RegJ (cut K) a b := by
  constructor <;> intro X Y i l r <;> simp only [cut, Field.div_eq_mul_inv] <;> near
theorem jcat_reg (H : Complete α) {w d a b : α} (w0 : 0 < w) (h : 2 * w ≤ a) : RegJ (jcat w d) a b := by
  have key : ∀ X Y : X3 α → α, Near 0 X → Near 0 Y → InRing a b X Y → Near 0 (fun p => (X p ^ 2 + Y p ^ 2)⁻¹) ∧ Near 0 (fun p => Hand.lg (X p ^ 2 + Y p ^ 2)) ∧
      Near 0 (fun p => q2 (1 - w ^ 2 * (X p ^ 2 + Y p ^ 2)⁻¹)) ∧ Near 0 (fun p => Hand.lg ((1 + q1 (1 - w ^ 2 * (X p ^ 2 + Y p ^ 2)⁻¹)) / 2)) := fun X Y i l r => by
    have N : Near 0 fun p => X p ^ 2 + Y p ^ 2 := by near
    have pos : ∀ u v, Bd u 1 → Bd v 1 → 0 < X (0, u, v) ^ 2 + Y (0, u, v) ^ 2 ∧ 0 < 1 - w ^ 2 * (X (0, u, v) ^ 2 + Y (0, u, v) ^ 2)⁻¹ := fun u v hu hv => by
      obtain ⟨ρ, p, a1, _, e⟩ := r (0, u, v) hu hv
      rw [← e]; have i := inv1 p; have ip := inv_pos p
      have t : w * ρ⁻¹ ≤ 1 / 2 := by have := OrderedRing.mul_le_mul_of_nonneg_right (show 2 * w ≤ ρ by grind) (lle ip); grind
      have t0 := OrderedRing.mul_pos w0 ip
      rw [show (ρ ^ 2)⁻¹ = ρ⁻¹ ^ 2 from inv_eq (by grind)]
      have := mul_nn (show 0 ≤ 1 / 2 - w * ρ⁻¹ by grind) (show 0 ≤ 1 / 2 + w * ρ⁻¹ by grind); exact ⟨pow_ps p 2, by grind⟩
    have I := N.inv H fun u v a b => (pos u v a b).1
    have S : Near 0 fun p => 1 - w ^ 2 * (X p ^ 2 + Y p ^ 2)⁻¹ := by near
    have P := S.rt H (pow52_ok H) fun u v a b => (pos u v a b).2
    have L : Near 0 fun p => (1 + q1 (1 - w ^ 2 * (X p ^ 2 + Y p ^ 2)⁻¹)) / 2 := by simp only [q1, Field.div_eq_mul_inv]; near
    exact ⟨I, Near.lg H N fun u v a b => (pos u v a b).1, by simp only [q2]; near, Near.lg H L fun u v a b => by have := (q_ok H (pos u v a b).2).1; grind⟩
  constructor <;> intro X Y i l r <;> obtain ⟨I, L, Q, L'⟩ := key X Y i l r <;> simp only [jcat, Field.div_eq_mul_inv (w * Hand.lg _)] <;> near
/-! ## Lemma 2.3 -/
/-- a bound for M₀(C) -/
def M0 (C : α) : α := 2 * (2 * C1 (C2 C) * C1 (C2 C) + 16 * K1 (C2 C) + 1) + 4 * C * C
/-- **Lemma 2.3**, for one end. Near the end the surface is the graph of a height U = w log ρ + d + (odd part) + (small part) as in `Tail`, with derivatives up to order two that are
Lipschitz continuous. If wρ₁ ≥ M₀(C), then the new height V on the ring ρ₁/2 ≤ ρ ≤ ρ₁ has less energy there than U on ρ₁/2 ≤ ρ ≤ 2ρ₁ (so less than all of X beyond ρ₁/2).
V continues U at ρ₁/2 and the catenoid at ρ₁ with the first derivatives (`newh_ends`). Beyond ρ₁ the new surface is part of a round sphere (`cap_touch`, `cap_sphere`), without energy (`sphere_0`). -/
theorem capping (H : Complete α) {C w d ρ1 : α} {U : α → α → Jt α} (hU : Tail C w d (ρ1 / 2) (2 * ρ1) U) (rU : RegJ U (ρ1 / 2) (2 * ρ1)) (w0 : 0 < w) (wC : w ≤ C)
    (r0 : 0 < ρ1) (h : M0 C ≤ w * ρ1) : ring (den (newh w d ρ1 U)) (ρ1 / 2) ρ1 < ring (den U) (ρ1 / 2) (2 * ρ1) := by
  have C0 : 0 < C := by grind
  have c3 := pow_ps C0 3; have cc := OrderedRing.mul_pos C0 C0
  have CC : C ≤ C2 C := by unfold C2; grind
  have K := K1_nn (show 0 ≤ C2 C by grind); have KK := mul_nn K.1 K.1
  have h4 : 4 * w ≤ ρ1 := Classical.byContradiction fun n => by
    have a := OrderedRing.mul_pos w0 (show 0 < 4 * w - ρ1 by grind)
    have b := mul_nn (show 0 ≤ C - w by grind) (show 0 ≤ C + w by grind); unfold M0 at h; grind
  have V := newh_tail H hU w0 wC h4 (by grind)
  have rc := cut_reg (ρ1⁻¹ ^ 2) (ρ1 / 2) ρ1
  have rV : RegJ (newh w d ρ1 U) (ρ1 / 2) ρ1 := (rc.mul (rU.sub (Std.le_refl _) (by grind))).add (rc.co.mul (jcat_reg H w0 (by grind)))
  exact cap_falls H (hU.mono CC) V w0 (by grind) r0 (Std.le_refl _) (by unfold M0 at h; grind) (reg_ring H (by grind) (by grind) (rU.den H)) (reg_ring H (by grind) (by grind) (rV.den H))
end Hand
