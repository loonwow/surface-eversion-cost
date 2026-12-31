/- Exact meaning of the formulas of Tail.lean: values and s-derivatives of g and M; the change of the energy density and its error. -/
import TL1
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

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
/-- 4 d^i/dσ^i (M² y/4) in terms of M, g, y and derivatives; I = 1/g -/
def Wi (i : Nat) (M M1 M2 g1 g2 y I : α) : α :=
  if i = 0 then M * M * y
  else if i = 1 then 2 * M * M1 * y - 5 / 2 * (M * M) * y * g1 * I
  else 2 * (M1 * M1 + M * M2) * y - 10 * M * M1 * y * g1 * I - 5 / 2 * (M * M) * y * g2 * I + 35 / 4 * (M * M) * y * (g1 * g1) * (I * I)
theorem W_d1 {rt : α → α} (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1) {M g : α → α} {M1 g1 σ : α}
    (hM : HasD M M1 σ) (hg : HasD g g1 σ) (h0 : 0 < g σ) :
    HasD (fun t => M t * M t * rt (g t)) (Wi 1 (M σ) M1 0 g1 0 (rt (g σ)) (g σ)⁻¹) σ :=
  ((hM.mul hM).mul (hg.rt hrt h0)).congr (fun _ => rfl) (by unfold Wi; rw [ite_eq_right (by decide), ite_eq_left (by decide)]; grind)
theorem rel_mul {a b A B : α} (h : Bd (a - 1) (A - 1)) (k : Bd (b - 1) (B - 1)) : Bd (a * b - 1) (A * B - 1) := by
  have := ((h.mul k).add h).add k
  rw [show (a - 1) * (b - 1) + (a - 1) + (b - 1) = a * b - 1 by grind, show (A - 1) * (B - 1) + (A - 1) + (B - 1) = A * B - 1 by grind] at this
  exact this
/-- products of θ and powers of w = 1/(1-t) -/
def wp (θ w : α) : Nat → α
  | 0 => θ
  | n + 1 => wp θ w n * w
def cp (c : α) : Nat → α
  | 0 => c
  | n + 1 => cp c n * c
theorem wp_bd {θ w c : α} (h : Bd (θ - 1) (c * c * c - 1)) (k : Bd (w - 1) (c - 1)) : ∀ j, Bd (wp θ w j - 1) (cp c (2 + j) - 1)
  | 0 => h
  | j + 1 => rel_mul (wp_bd h k j) k
/-- the root of g⁵ in terms of the guess p -/
theorem root_rel {g p y d c : α} (hp : 0 < p) (h : Bd (1 - g * (p * p)) d) (hd : d < 1) (hc : 1 ≤ c * (1 - d)) (hy : 0 < y) (hy2 : y ^ 2 * g ^ 5 = 1) :
    0 < g ∧ ∃ θ w, y = p * p * (p * p) * p * θ ∧ g⁻¹ = p * p * w ∧ Bd (θ - 1) (c * c * c - 1) ∧ Bd (w - 1) (c - 1) := by
  obtain ⟨hg, _⟩ := g_pos h hd
  refine ⟨hg, ?_⟩
  have ip : p * p⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have ig : g * g⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have p5 : 0 < p * p * (p * p) * p := OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos hp hp) (OrderedRing.mul_pos hp hp)) hp
  have i5 := inv_pos hp
  have q5 : 0 < p⁻¹ * p⁻¹ * (p⁻¹ * p⁻¹) * p⁻¹ := OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos i5 i5) (OrderedRing.mul_pos i5 i5)) i5
  refine ⟨y * (p⁻¹ * p⁻¹ * (p⁻¹ * p⁻¹) * p⁻¹), g⁻¹ * (p⁻¹ * p⁻¹), ?_, ?_, ?_, ?_⟩
  · generalize p⁻¹ = P at *; grind
  · generalize p⁻¹ = P at *; grind
  · refine rel_bound (t := 1 - g * (p * p)) h hd hc (OrderedRing.mul_pos hy q5) ?_
    generalize p⁻¹ = Q at *
    have e : (1 - (1 - g * (p * p))) = g * (p * p) := by grind
    rw [e]
    have : y * (Q * Q * (Q * Q) * Q) * (y * (Q * Q * (Q * Q) * Q)) * (g * (p * p)) ^ 5 = (y ^ 2 * g ^ 5) * (p * Q) ^ 10 := by grind
    rw [this, hy2, ip]; grind
  · -- w (1-t) = 1
    have hw : g⁻¹ * (p⁻¹ * p⁻¹) * (1 - (1 - g * (p * p))) = 1 := by
      have : g⁻¹ * (p⁻¹ * p⁻¹) * (1 - (1 - g * (p * p))) = (g * g⁻¹) * ((p * p⁻¹) * (p * p⁻¹)) := by grind
      rw [this, ip, ig]; grind
    have wpos : 0 < g⁻¹ * (p⁻¹ * p⁻¹) := OrderedRing.mul_pos (inv_pos hg) (OrderedRing.mul_pos i5 i5)
    generalize g⁻¹ * (p⁻¹ * p⁻¹) = W at *
    generalize 1 - g * (p * p) = t at *
    have hd0 := h.nonneg
    obtain ⟨t1, t2⟩ := h
    have c0 : 1 + d ≤ c := by
      have h1 : (1 + d) * (1 - d) ≤ c * (1 - d) := by have := mul_nn hd0 hd0; grind
      exact le_of_mul_le h1 (by grind)
    constructor
    · -- W ≥ 1 - d ≥ 2 - c
      have : (1 - d) * (1 - t) ≤ W * (1 - t) := by
        have a1 := mul_nn (show 0 ≤ 1 - d by grind) (show 0 ≤ (1 + d) - (1 - t) by grind)
        have := mul_nn hd0 hd0; grind
      have := le_of_mul_le this (by grind); grind
    · have a1 := OrderedRing.mul_le_mul_of_nonneg_left (show 1 - d ≤ 1 - t by grind) (show 0 ≤ c by grind)
      have : W * (1 - t) ≤ c * (1 - t) := by grind
      have := le_of_mul_le this (by grind); grind
theorem lag (a b : Vec α) : Spec.dot (Spec.cross a b) (Spec.cross a b) = Spec.dot a a * Spec.dot b b - Spec.dot a b ^ 2 := by
  simp only [Spec.dot, Spec.cross]; grind
theorem p40i (x : Int) (h : 0 ≤ x) : (0:α) ≤ P 40 * (x : α) := mul_nn (Pn _) (castnn h)
theorem cp_nn {c : α} (hc : 0 ≤ c) : ∀ n, 0 ≤ cp c n
  | 0 => hc
  | n + 1 => mul_nn (cp_nn hc n) hc
theorem powI_nn {iv : Int} (h : 0 ≤ iv) : ∀ n, 0 ≤ powI iv n
  | 0 => h
  | n + 1 => upI_nn (powI_nn h n) h
theorem powI_sound {iv : Int} (h : 0 ≤ iv) : ∀ n, cp (P 40 * (iv : α)) n ≤ P 40 * (powI iv n : α)
  | 0 => by unfold cp powI; grind
  | n + 1 => by unfold cp powI; exact upI_mul (cp_nn (p40i _ h) n) h (powI_sound h n) (by grind)
theorem kapp_sound {d : Int} (h : 0 ≤ 2 ^ 80 / (2 ^ 40 - d) + 1) (n : Nat) :
    cp (P 40 * ((2 ^ 80 / (2 ^ 40 - d) + 1 : Int) : α)) n - 1 ≤ P 40 * (kapp d n : α) := by
  have := powI_sound (α := α) h n
  have p := p40 (α := α)
  unfold kapp; rw [Ring.intCast_sub]; grind
theorem Wi1 (M M1 M2 g1 g2 y I : α) : Wi 1 M M1 M2 g1 g2 y I = 2 * M * M1 * y - 5 / 2 * (M * M) * y * g1 * I := by
  unfold Wi; rw [ite_eq_right (by decide), ite_eq_left (by decide)]
/-! ## vectors depending on s -/
def vV (a : V3 α) : Vec α
  | 0 => a.x
  | 1 => a.y
  | 2 => a.z
attribute [local instance] arA
theorem dot_v (a b : V3 α) : Cert.dot a b = Spec.dot (vV a) (vV b) := rfl
theorem crs_v (a b : V3 α) : vV (Cert.crs a b) = Spec.cross (vV a) (vV b) := by
  funext c
  have k : ∀ p q r s : α, p * q + -r * s = p * q - r * s := by intros; grind
  match c with | 0 | 1 | 2 => exact k _ _ _ _
structure VD (a : α → V3 α) (a' : V3 α) (s : α) : Prop where
  h1 : HasD (fun t => (a t).x) a'.x s
  h2 : HasD (fun t => (a t).y) a'.y s
  h3 : HasD (fun t => (a t).z) a'.z s
section
attribute [-instance] arA
theorem e6 (s a b c d e g : α) : a * (((1:Int):α) * P 0) + b * s + c * (s * s) + d * (s * s * s) + e * (s * s * (s * s)) + g * (s * s * (s * s) * s) =
    a + s * (b + s * (c + s * (d + s * (e + s * (g + s * 0))))) := by rw [c1', P_zero]; grind
theorem e6D (s a b c d e g : α) : HasD (fun s => a + s * (b + s * (c + s * (d + s * (e + s * (g + s * 0))))))
    (b * (((1:Int):α) * P 0) + c * (s * ((2:Int):α) * P 0) + d * (s * s * ((3:Int):α) * P 0) + e * (s * s * s * ((4:Int):α) * P 0) + g * (s * s * (s * s) * ((5:Int):α) * P 0)) s := by
  have st : ∀ (x : α) {f : α → α} {f' : α}, HasD f f' s → HasD (fun t => x + t * f t) (0 + (1 * f s + s * f')) s := fun x f f' h => (HasD.cst x s).add ((HasD.id s).mul h)
  have := st a (st b (st c (st d (st e (st g (HasD.cst 0 s))))))
  refine this.congr (fun _ => rfl) ?_
  rw [c1', c2, P_zero, show ((3:Int):α) = 3 from Ring.intCast_ofNat 3, show ((4:Int):α) = 4 from Ring.intCast_ofNat 4, show ((5:Int):α) = 5 from Ring.intCast_ofNat 5]; grind
theorem dbl2 (x : α) : x * ((2:Int):α) * P 0 = 2 * x := by rw [c2, P_zero]; grind
theorem m52 (x : α) : x * ((-5:Int):α) * P 1 = -(5 / 2) * x := by rw [Ring.intCast_neg, show ((5:Int):α) = 5 from Ring.intCast_ofNat 5, P1]; grind
end
def Six (l : List (D5 α)) : Prop := ∃ a b c d e g, l = [a, b, c, d, e, g]
structure Six3 (q : T3 α) : Prop where
  h1 : Six q.1
  h2 : Six q.2.1
  h3 : Six q.2.2
theorem cubO_six (r : α) (k : Nat) (x y : α) : Six3 (cubO r k x y) := ⟨⟨_, _, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, _, rfl⟩⟩
theorem ev6_v (s : α) (f : D5 α → α) {l : List (D5 α)} (h : Six l) : ev6 (pws s) f l = evD s f l := by
  obtain ⟨a, b, c, d, e, g, rfl⟩ := h; exact e6 s (f a) (f b) (f c) (f d) (f e) (f g)
theorem ev6_D (s : α) (f : D5 α → α) {l : List (D5 α)} (h : Six l) : HasD (fun s => ev6 (pws s) f l) (ev6' (pws s) f l) s := by
  obtain ⟨a, b, c, d, e, g, rfl⟩ := h
  exact (e6D s (f a) (f b) (f c) (f d) (f e) (f g)).congr (fun t => e6 t (f a) (f b) (f c) (f d) (f e) (f g)) rfl
theorem vec_v (s : α) (f : D5 α → α) {q : T3 α} (h : Six3 q) : vV (vec (pws s) f q) = dvecO f q s := by
  funext c; match c with
  | 0 => exact ev6_v s f h.h1
  | 1 => exact ev6_v s f h.h2
  | 2 => exact ev6_v s f h.h3
theorem vec_D (s : α) (f : D5 α → α) {q : T3 α} (h : Six3 q) : VD (fun s => vec (pws s) f q) (vec' (pws s) f q) s :=
  ⟨ev6_D s f h.h1, ev6_D s f h.h2, ev6_D s f h.h3⟩
theorem VD.dot {a b : α → V3 α} {a' b' : V3 α} {s : α} (h : VD a a' s) (k : VD b b' s) : HasD (fun t => Cert.dot (a t) (b t)) (Cert.dot' (a s) (b s) a' b') s := by
  obtain ⟨h1, h2, h3⟩ := h; obtain ⟨k1, k2, k3⟩ := k
  refine (((h1.mul k1).add (h2.mul k2)).add (h3.mul k3)).congr (fun _ => rfl) ?_
  show (a s).x * b'.x + (a s).y * b'.y + (a s).z * b'.z + a'.x * (b s).x + a'.y * (b s).y + a'.z * (b s).z = _
  grind
theorem VD.crs {a b : α → V3 α} {a' b' : V3 α} {s : α} (h : VD a a' s) (k : VD b b' s) : VD (fun t => Cert.crs (a t) (b t)) (Cert.crs' (a s) (b s) a' b') s := by
  obtain ⟨h1, h2, h3⟩ := h; obtain ⟨k1, k2, k3⟩ := k
  have K : ∀ {p q r t : α → α} {p' q' r' t' : α}, HasD p p' s → HasD q q' s → HasD r r' s → HasD t t' s →
      HasD (fun x => p x * q x + -r x * t x) (p s * q' + -r s * t' + p' * q s + -r' * t s) s := fun a b c d =>
    ((a.mul b).add (c.neg.mul d)).congr (fun _ => rfl) (by grind)
  exact ⟨K h2 k3 h3 k2, K h3 k1 h1 k3, K h1 k2 h2 k1⟩
theorem dot_self' (a a' : V3 α) : Cert.dot' a a a' a' = Ar.sc (Cert.dot a a') 2 0 := by
  refine Eq.trans ?_ (dbl2 _).symm
  show a.x * a'.x + a.y * a'.y + a.z * a'.z + a'.x * a.x + a'.y * a.y + a'.z * a.z = 2 * (a.x * a'.x + a.y * a'.y + a.z * a'.z)
  grind
/-- values and derivatives -/
theorem gm_g (s : α) {q : T3 α} (h : Six3 q) : (gm s q).g = gSO q s := by
  show Cert.dot (Cert.crs _ _) (Cert.crs _ _) = _
  rw [dot_v, crs_v, vec_v s _ h, vec_v s _ h, lag]; rfl
theorem gm_g' (s : α) {q : T3 α} (h : Six3 q) : HasD (gSO q) (gm s q).g' s := by
  have n := (vec_D s D5.x h).crs (vec_D s D5.y h)
  exact (n.dot n).congr (fun t => (gm_g t h).symm) (dot_self' _ _).symm
theorem gm_Mv (s : α) {q : T3 α} (h : Six3 q) : (gm s q).M = MSO q s := by
  have E := dot_v (vec (pws s) D5.x q) (vec (pws s) D5.x q); have F := dot_v (vec (pws s) D5.x q) (vec (pws s) D5.y q); have G := dot_v (vec (pws s) D5.y q) (vec (pws s) D5.y q)
  have l := dot_v (vec (pws s) D5.yy q) (Cert.crs (vec (pws s) D5.x q) (vec (pws s) D5.y q))
  have m := dot_v (vec (pws s) D5.xy q) (Cert.crs (vec (pws s) D5.x q) (vec (pws s) D5.y q))
  have k := dot_v (vec (pws s) D5.xx q) (Cert.crs (vec (pws s) D5.x q) (vec (pws s) D5.y q))
  rw [crs_v] at l m k; simp only [vec_v s _ h] at E F G l m k
  have K : ∀ e l f m g k : α, e * l + -(f * ((2:Int):α) * P 0) * m + g * k = e * l - 2 * f * m + g * k := by intros; rw [dbl2]; grind
  refine (K _ _ _ _ _ _).trans ?_
  rw [E, F, G, l, m, k]; rfl
theorem gm_M' (s : α) {q : T3 α} (h : Six3 q) : HasD (MSO q) (gm s q).M' s := by
  have a := vec_D s D5.x h; have b := vec_D s D5.y h
  have n := a.crs b
  have E := (a.dot a).congr (fun _ => rfl) (dot_self' _ _).symm; have G := (b.dot b).congr (fun _ => rfl) (dot_self' _ _).symm
  have F := a.dot b
  have l := (vec_D s D5.yy h).dot n; have m := (vec_D s D5.xy h).dot n; have k := (vec_D s D5.xx h).dot n
  have K : ∀ {e l f m g k : α → α} {e' l' f' m' g' k' : α}, HasD e e' s → HasD l l' s → HasD f f' s → HasD m m' s → HasD g g' s → HasD k k' s →
      HasD (fun t => e t * l t + -(f t * ((2:Int):α) * P 0) * m t + g t * k t)
        (e' * l s + e s * l' + -(f' * ((2:Int):α) * P 0) * m s + -(f s * ((2:Int):α) * P 0) * m' + g' * k s + g s * k') s := fun e l f m g k =>
    (((e.mul l).add ((mulr _ (mulr _ f)).neg.mul m)).add (g.mul k)).congr (fun _ => rfl) (by grind)
  exact (K E l F m G k).congr (fun t => (gm_Mv t h).symm) rfl
end Cert
