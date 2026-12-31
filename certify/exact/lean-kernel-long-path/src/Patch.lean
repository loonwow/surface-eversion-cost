/- One patch: the answer of the program encloses the integral, and the surface has no crease there. -/
import Calculus
section
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v σ : α}
attribute [local instance] arA
attribute [local irreducible] F.add F.sub F.neg F.sc G.sc F.cst E3 t1 t2 t3 t4 t5 t6
theorem Tcst (n j : Int) : E3 u v σ (@Ar.cst G _ n j) (Ar.cst n j : α) := E3.cst n j
theorem Tzr : E3 u v σ (@zr G _) (zr : α) := Tcst 0 0
macro "relG" : tactic => `(tactic| repeat (first | assumption | exact Tzr | apply Tcst | apply Tadd | apply Tsub | apply Tmul | apply Tneg | apply Tsc | apply Td2 | apply Td3 | apply Td4 | apply Td5 | apply Td6 | apply Ts1 | apply Ts2 | apply Ts3))
structure WR (u v σ : α) (a : V3 G) (b : V3 α) : Prop where
  h1 : E3 u v σ a.x b.x
  h2 : E3 u v σ a.y b.y
  h3 : E3 u v σ a.z b.z
structure PWR (u v σ : α) (a : Pw G) (b : Pw α) : Prop where
  h1 : E3 u v σ a.s1 b.s1
  h2 : E3 u v σ a.s2 b.s2
  h3 : E3 u v σ a.s3 b.s3
  h4 : E3 u v σ a.s4 b.s4
  h5 : E3 u v σ a.s5 b.s5
structure GMR (u v σ : α) (a : GM G) (b : GM α) : Prop where
  h1 : E3 u v σ a.g b.g
  h2 : E3 u v σ a.g' b.g'
  h3 : E3 u v σ a.M b.M
  h4 : E3 u v σ a.M' b.M'
section
variable (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1)
include hu hv hs
theorem WR.dot {a b : V3 G} {x y : V3 α} (h : WR u v σ a x) (k : WR u v σ b y) : E3 u v σ (Cert.dot (A := G) a b) (Cert.dot x y) := by
  obtain ⟨a1, a2, a3⟩ := h; obtain ⟨b1, b2, b3⟩ := k; exact Td3 hu hv hs a1 b1 a2 b2 a3 b3
theorem WR.dot' {a b a' b' : V3 G} {x y x' y' : V3 α} (h : WR u v σ a x) (k : WR u v σ b y) (h' : WR u v σ a' x') (k' : WR u v σ b' y') :
    E3 u v σ (Cert.dot' (A := G) a b a' b') (Cert.dot' x y x' y') := by
  obtain ⟨a1, a2, a3⟩ := h; obtain ⟨b1, b2, b3⟩ := k; obtain ⟨c1, c2, c3⟩ := h'; obtain ⟨d1, d2, d3⟩ := k'; exact Td6 hu hv hs a1 d1 a2 d2 a3 d3 c1 b1 c2 b2 c3 b3
theorem WR.crs {a b : V3 G} {x y : V3 α} (h : WR u v σ a x) (k : WR u v σ b y) : WR u v σ (Cert.crs (A := G) a b) (Cert.crs x y) := by
  obtain ⟨a1, a2, a3⟩ := h; obtain ⟨b1, b2, b3⟩ := k; refine ⟨?_, ?_, ?_⟩ <;> unfold Cert.crs <;> relG
theorem WR.crs' {a b a' b' : V3 G} {x y x' y' : V3 α} (h : WR u v σ a x) (k : WR u v σ b y) (h' : WR u v σ a' x') (k' : WR u v σ b' y') :
    WR u v σ (Cert.crs' (A := G) a b a' b') (Cert.crs' x y x' y') := by
  obtain ⟨a1, a2, a3⟩ := h; obtain ⟨b1, b2, b3⟩ := k; obtain ⟨c1, c2, c3⟩ := h'; obtain ⟨d1, d2, d3⟩ := k'; refine ⟨?_, ?_, ?_⟩ <;> unfold Cert.crs' <;> relG
theorem pwR {s : G} {t : α} (h : E3 u v σ s t) : PWR u v σ (pws (A := G) s) (pws t) := by
  have h2 := Tmul hu hv hs h h; have h4 := Tmul hu hv hs h2 h2
  exact ⟨h, h2, Tmul hu hv hs h2 h, h4, Tmul hu hv hs h4 h⟩
omit hu hv hs in
theorem Sel3 {fF : D5 F → F} {fα : D5 α → α} (hf : Sel fF fα) {a b} (h : DR u v a b) : E3 u v σ (fF a) (fα b) := (hf u v a b h).to3 σ
theorem ev6R {p : Pw G} {q : Pw α} (hp : PWR u v σ p q) {fF : D5 F → F} {fα : D5 α → α} (hf : Sel fF fα) {l : List (D5 F)} {m : List (D5 α)}
    (h : LL (DR u v) l m) : E3 u v σ (ev6 (A := G) p fF l) (ev6 q fα m) ∧ E3 u v σ (ev6' (A := G) p fF l) (ev6' q fα m) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := hp
  cases h with
  | nil => exact ⟨Tzr, Tzr⟩
  | cons a h => cases h with
  | nil => exact ⟨Tzr, Tzr⟩
  | cons b h => cases h with
  | nil => exact ⟨Tzr, Tzr⟩
  | cons c h => cases h with
  | nil => exact ⟨Tzr, Tzr⟩
  | cons d h => cases h with
  | nil => exact ⟨Tzr, Tzr⟩
  | cons e h => cases h with
  | nil => exact ⟨Tzr, Tzr⟩
  | cons g h => cases h with
  | cons _ _ => exact ⟨Tzr, Tzr⟩
  | nil =>
    have a := Sel3 (σ := σ) hf a; have b := Sel3 (σ := σ) hf b; have c := Sel3 (σ := σ) hf c; have d := Sel3 (σ := σ) hf d; have e := Sel3 (σ := σ) hf e; have g := Sel3 (σ := σ) hf g
    exact ⟨Td6 hu hv hs a (Tcst 1 0) b p1 c p2 d p3 e p4 g p5,
      Td5 hu hv hs b (Tcst 1 0) c (Tsc hu hv hs p1 2 0) d (Tsc hu hv hs p2 3 0) e (Tsc hu hv hs p3 4 0) g (Tsc hu hv hs p4 5 0)⟩
theorem vecR {p : Pw G} {q : Pw α} (hp : PWR u v σ p q) {fF : D5 F → F} {fα : D5 α → α} (hf : Sel fF fα) {c : T3 F} {d : T3 α} (h : TR u v c d) :
    WR u v σ (vec (A := G) p fF c) (vec q fα d) ∧ WR u v σ (vec' (A := G) p fF c) (vec' q fα d) := by
  have a := ev6R hu hv hs hp hf h.h1; have b := ev6R hu hv hs hp hf h.h2; have c := ev6R hu hv hs hp hf h.h3
  exact ⟨⟨a.1, b.1, c.1⟩, ⟨a.2, b.2, c.2⟩⟩
theorem gmR {s : G} {t : α} (hs' : E3 u v σ s t) {c : T3 F} {d : T3 α} (h : TR u v c d) : GMR u v σ (gm (A := G) s c) (gm t d) := by
  have p := pwR hu hv hs hs'
  obtain ⟨a, a'⟩ := vecR hu hv hs p sx h; obtain ⟨b, b'⟩ := vecR hu hv hs p sy h
  obtain ⟨U, U'⟩ := vecR hu hv hs p sxx h; obtain ⟨V, V'⟩ := vecR hu hv hs p sxy h; obtain ⟨X, X'⟩ := vecR hu hv hs p syy h
  have n := a.crs hu hv hs b; have n' := a.crs' hu hv hs b a' b'
  have E := a.dot hu hv hs a; have E' := Tsc hu hv hs (a.dot hu hv hs a') 2 0
  have F2 := Tsc hu hv hs (a.dot hu hv hs b) 2 0; have F2' := Tsc hu hv hs (a.dot' hu hv hs b a' b') 2 0
  have G' := b.dot hu hv hs b; have G2 := Tsc hu hv hs (b.dot hu hv hs b') 2 0
  have l := X.dot hu hv hs n; have m := V.dot hu hv hs n; have k := U.dot hu hv hs n
  have l' := X.dot' hu hv hs n X' n'; have m' := V.dot' hu hv hs n V' n'; have k' := U.dot' hu hv hs n U' n'
  exact ⟨n.dot hu hv hs n, Tsc hu hv hs (n.dot hu hv hs n') 2 0, Td3 hu hv hs E l (Tneg hu hv hs F2) m G' k,
    Td6 hu hv hs E' l E l' (Tneg hu hv hs F2') m (Tneg hu hv hs F2) m' G2 k G' k'⟩
theorem partsR {t : GM G} {t' : GM α} (h : GMR u v σ t t') {p : G} {q : α} (hp : E3 u v σ p q) :
    E3 u v σ (parts t p).1 (parts t' q).1 ∧ E3 u v σ (parts t p).2 (parts t' q).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have p2 := Tmul hu hv hs hp hp; have n0 := Tmul hu hv hs h3 p2; have n1 := Tmul hu hv hs h4 p2; have g1 := Tmul hu hv hs h2 p2
  exact ⟨Tmul hu hv hs hp (Tsc hu hv hs (Tmul hu hv hs n0 n1) 2 0), Tmul hu hv hs hp (Tsc hu hv hs (Tmul hu hv hs (Tmul hu hv hs n0 n0) g1) (-5) 1)⟩
theorem dfcR {g p : G} {x q : α} (h : E3 u v σ g x) (hp : E3 u v σ p q) : E3 u v σ (dfc (A := G) g p) (dfc x q) :=
  Ts1 hu hv hs (Tcst 1 0) h (Tmul hu hv hs hp hp)
end
end Cert
end
section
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
end
section
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v σ : α}
/-! ## reading off coefficients -/
theorem gd_z {z : List Int} (h : ∀ x ∈ z, x = 0) : ∀ (l : List Int) (i : Nat), (l ++ z).getD i 0 = l.getD i 0
  | [], i => by
    show z.getD i 0 = 0
    rw [List.getD_eq_getElem?_getD]
    cases e : z[i]? with
    | none => rfl
    | some x => exact h x (List.mem_of_getElem? e)
  | x :: l, 0 => rfl
  | x :: l, i + 1 => gd_z h l i
theorem gd_map : ∀ (n : Nat) (a : List Int) (i : Nat), i < a.length → ((ixl n a).map dg).getD i 0 = (a.getD i 0 + 20769187434139310514121985316880384).toNat
  | _, [], i, h => absurd h (Nat.not_lt_zero _)
  | _, x :: a, 0, _ => rfl
  | n, x :: a, i + 1, h => gd_map (n + 1) a i (Nat.lt_of_succ_lt_succ h)
theorem gd_ab : ∀ (a : List Int) (i : Nat), (a.getD i 0).natAbs ≤ abL a
  | [], i => Nat.zero_le _
  | x :: a, 0 => Nat.le_add_right _ _
  | x :: a, i + 1 => Nat.le_trans (gd_ab a i) (Nat.le_add_left _ _)
theorem dgt_ok {t : F} {a : List Int} (r : Rp kp3 755 t a) (hm : t.m < 2 ^ 114) {i : Nat} (hi : i < 1521) :
    dgt (t.c + (L3.H : Nat)).toNat i = a.getD i 0 := by
  have Z := zs_all (1521 - a.length)
  have ln : (a ++ zs (1521 - a.length)).length = L3.n := by unfold zs; have := r.l; simp; show _ = 1521; omega
  have hs : abL (a ++ zs (1521 - a.length)) < 20769187434139310514121985316880384 := by rw [ab_z Z]; have := r.m; omega
  have T := T_eq ok3 ln hs
  rw [pk_z Z, r.c] at T
  have D := pn_digit ((ixl 0 (a ++ zs (1521 - a.length))).map dg) i (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := (dg_lt hs y hy).1; omega)
  rw [gd_map 0 _ i (by rw [ln]; exact hi), gd_z Z] at D
  unfold dgt
  rw [T]
  have e : Nat.mod (Nat.shiftRight (pn ((ixl 0 (a ++ zs (1521 - a.length))).map dg)) (Nat.mul 128 i)) (2 ^ 128) = (a.getD i 0 + 20769187434139310514121985316880384).toNat := by
    rw [← D]
    show pn _ >>> (128 * i) % 2 ^ 128 = _
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul, show (2:Nat) ^ 128 = 340282366920938463463374607431768211456 by decide]
  rw [e]
  have b := gd_ab a i; have := r.m
  show ((a.getD i 0 + 20769187434139310514121985316880384).toNat : Int) - 2 ^ 114 = a.getD i 0
  rw [show (2:Int) ^ 114 = 20769187434139310514121985316880384 by decide]; omega
theorem c0_eq (p : F) : F.c0 L3 p = dgt (p.c + (L3.H : Nat)).toNat 0 := by
  unfold F.c0 dgt; show _ = ((Nat.mod (Nat.shiftRight _ (128 * 0)) (2 ^ 128) : Nat) : Int) - 2 ^ 114
  rfl
/-! ## the guess is a model -/
section
variable (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1)
include hu hv hs
theorem nwP_ex {g p : F} (hg : ∃ y, E3 u v σ g y) (hp : ∃ y, E3 u v σ p y) : ∃ y, E3 u v σ (nwP g p) y := by
  obtain ⟨x, hg⟩ := hg; obtain ⟨y, hp⟩ := hp
  exact Enc.strip (Td2 hu hv hs hp (Tcst (α := α) 3 1) (Tneg hu hv hs (Tmul hu hv hs (Tmul hu hv hs hg hp) hp)) hp)
theorem guess_ex {g : F} {x : α} (h : E3 u v σ g x) : ∃ y, E3 u v σ (guessP g) y := by
  obtain ⟨z, hz⟩ := Enc.strip h
  have g2 : ∃ y, E3 u v σ (t1 g.strip (F.cst 1 1)) y := ⟨_, Tmul hu hv hs hz (Tcst (α := α) 1 1)⟩
  exact nwP_ex hu hv hs g2 (nwP_ex hu hv hs g2 (nwP_ex hu hv hs g2 ⟨_, E3.cst (α := α) _ 40⟩))
theorem pos_ok {p : F} {y : α} (h : E3 u v σ p y) (he : p.e = 0) (hm : p.m < 2 ^ 114) (hc : (p.m : Int) < 2 * F.c0 L3 p) : 0 < y := by
  obtain ⟨a, r, b⟩ := h hm
  rw [c0_eq, dgt_ok r hm (by decide)] at hc
  rw [he, nc_zero] at b
  have q0 := QQ_pos (α := α)
  have m := r.m
  cases a with
  | nil => have : (p.m : Int) < 2 * 0 := hc; omega
  | cons z a =>
    have hc : (p.m : Int) < 2 * z := hc
    have m : z.natAbs + abL a ≤ p.m := m
    have R := ev_bd (mo u v σ) (wt3 hu hv hs).b 1 a
    have e : evl (mo u v σ) 0 (z :: a) = (z : α) * mo u v σ 0 + evl (mo u v σ) 1 a := rfl
    rw [e, mo_0] at b
    have c : ((abL a : Int) : α) < (z : α) := cast_lt (by omega)
    change Bd _ ((abL a : Int) : α) at R
    have : 0 < QQ * y := by obtain ⟨b1, b2⟩ := b; obtain ⟨r1, r2⟩ := R; grind
    by_cases c : 0 < y
    · exact c
    · have := OrderedRing.mul_le_mul_of_nonneg_left (show y ≤ 0 by grind) (lle q0); grind
end
theorem q40 : (P 40 : α) * QQ = 1 := p40
/-- at every point: g > 0; 4 dh/ds = X1 θ + X2 θ w with θ, w near 1 -/
theorem cell_pt3 (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1) {t : GM G} {t' : GM α} (R : GMR u v σ t t') {p : F} {q : α} (hp : E3 u v σ p q) (he : p.e = 0)
    (h0 : p.m < 2 ^ 114) (h1 : F.sup (dfc (A := G) t.g p) < 2 ^ 38) (h2 : (p.m : Int) < 2 * F.c0 L3 p)
    (h3 : (parts (A := G) t p).1.m + (parts (A := G) t p).2.m < 2 ^ 114) :
    0 < t'.g ∧ ∀ y, 0 < y → y ^ 2 * t'.g ^ 5 = 1 →
      Bd (Wi 1 t'.M t'.M' 0 t'.g' 0 y t'.g⁻¹ - (@Ar.toAdd α arA).add (@parts α arA t' q).1 (@parts α arA t' q).2)
        (P 40 * ((upI (F.sup (parts (A := G) t p).1) (kapp (F.sup (dfc (A := G) t.g p)) 2) + upI (F.sup (parts (A := G) t p).2) (kapp (F.sup (dfc (A := G) t.g p)) 3) : Int) : α)) := by
  have W3 := (wt3 hu hv hs).b
  have pq := q40 (α := α)
  have up : ∀ {f : F} {x : α}, E3 u v σ f x → f.m < 2 ^ 114 → Bd x (P 40 * ((F.sup f : Int) : α)) := fun {f x} h hm => by
    have := (Enc.sup W3 h hm).scale (Pn (α := α) 40)
    rw [show P 40 * (QQ * x) = (P 40 * QQ) * x by grind, pq, show 1 * x = x by grind] at this; exact this
  have q0 := pos_ok hu hv hs hp he h0 h2
  have D0 := dfcR hu hv hs R.h1 hp
  have PR := partsR hu hv hs R hp
  generalize dfc (A := G) t.g p = df at *
  generalize parts (A := G) t p = X at *
  have D := up D0 (by have : df.m + df.e < 2 ^ 38 := h1; omega)
  have B1 := up PR.1 (by omega); have B2 := up PR.2 (by omega)
  have De : @dfc α arA t'.g q = 1 - t'.g * (q * q) := by
    show ((1:Int):α) * P 0 - _ = _; rw [c1', P_zero]; show (1:α) * 1 - t'.g * (q * q) = _; grind
  rw [De] at D
  generalize F.sup df = d at *
  have hlt : P 40 * (((d : Nat) : Int) : α) < 1 := by
    have := cast_lt (α := α) (show ((d:Nat):Int) < ((2 ^ 40 : Nat) : Int) by omega)
    have := OrderedRing.mul_lt_mul_of_pos_left this (P_pos (α := α) 40)
    change _ < P 40 * QQ at this; rwa [pq] at this
  have hc : 1 ≤ P 40 * ((2 ^ 80 / (2 ^ 40 - (d:Int)) + 1 : Int) : α) * (1 - P 40 * (((d:Nat):Int) : α)) := by
    have := recip (α := α) (m := 2 ^ 40 - (d:Int)) (by omega)
    rw [Ring.intCast_sub _ (d:Int)] at this
    have p40' := p40 (α := α)
    rw [show P 40 * (((2 ^ 40 : Int) : α) - (((d:Nat):Int) : α)) = 1 - P 40 * (((d:Nat):Int) : α) by grind] at this; exact this
  have hnn : 0 ≤ 2 ^ 80 / (2 ^ 40 - (d:Int)) + 1 := by have := Int.ediv_nonneg (a := 2 ^ 80) (b := 2 ^ 40 - (d:Int)) (by decide) (by omega); omega
  refine ⟨(g_pos D hlt).1, fun y y0 y5 => ?_⟩
  obtain ⟨_, θ, W, e1, e2, b1, b2⟩ := root_rel q0 D hlt hc y0 y5
  have w := wp_bd b1 b2
  have a1 := (B1.mul ((w 0).mono (kapp_sound hnn 2))).mono (upI_le _ _)
  have a2 := (B2.mul ((w 1).mono (kapp_sound hnn 3))).mono (upI_le _ _)
  have A := a1.add a2
  have v1 : (@parts α arA t' q).1 = 2 * t'.M * t'.M' * (q * q * (q * q) * q) := by
    show q * (t'.M * (q * q) * (t'.M' * (q * q)) * ((2:Int):α) * P 0) = _; rw [dbl2]; grind
  have v2 : (@parts α arA t' q).2 = -(5 / 2) * (t'.M * t'.M) * t'.g' * (q * q * (q * q) * q) * (q * q) := by
    show q * (t'.M * (q * q) * (t'.M * (q * q)) * (t'.g' * (q * q)) * ((-5:Int):α) * P 1) = _; rw [m52]; grind
  have key : Wi 1 t'.M t'.M' 0 t'.g' 0 y t'.g⁻¹ - ((@parts α arA t' q).1 + (@parts α arA t' q).2) =
      (@parts α arA t' q).1 * (wp θ W 0 - 1) + (@parts α arA t' q).2 * (wp θ W 1 - 1) := by
    rw [Wi1, e1, e2, v1, v2]; unfold wp wp; grind
  show Bd (_ - ((@parts α arA t' q).1 + (@parts α arA t' q).2)) _
  rw [key, Ring.intCast_add]
  exact A.mono (by grind)
end Cert
end
section
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v σ : α}
/-! ## integrals of the monomials -/
section
variable {K : (α → α → α) → Prop} {J : (α → α → α) → α} (hJ : IsInt K J)
include hJ
theorem J_zero : K (fun _ _ => 0) ∧ J (fun _ _ => 0) = 0 := by
  have h := hJ.smul 0 _ (hJ.mon 0 0).1
  have e : (fun u v : α => 0 * (u ^ 0 * v ^ 0)) = fun _ _ => 0 := by funext u v; grind
  rw [e] at h; exact ⟨h.1, by rw [h.2]; grind⟩
theorem J_cst (c : α) : K (fun _ _ => c) ∧ J (fun _ _ => c) = 4 * c := by
  have h := hJ.smul c _ (hJ.mon 0 0).1
  have e : (fun u v : α => c * (u ^ 0 * v ^ 0)) = fun _ _ => c := by funext u v; rw [Semiring.pow_zero, Semiring.pow_zero]; grind
  have m : (mom 0 : α) = 2 := by
    unfold mom; rw [show ((0 + 1 : Nat) : α) = 1 from Semiring.natCast_one]; simp only [Nat.zero_mod, ite_true]; grind
  rw [e, (hJ.mon 0 0).2, m] at h; exact ⟨h.1, by rw [h.2]; grind⟩
def mm (σ : α) (i : Nat) : α := mom (i % 13) * mom (i / 13 % 13) * σ ^ (i / 169)
theorem evl_J (σ : α) : ∀ (n : Nat) (a : List Int), K (fun u v => evl (mo u v σ) n a) ∧ J (fun u v => evl (mo u v σ) n a) = evl (mm σ) n a
  | _, [] => J_zero hJ
  | n, z :: a => by
    have h := evl_J σ (n + 1) a
    have M := hJ.mon (n % 13) (n / 13 % 13)
    have M2 := hJ.smul ((z : α) * σ ^ (n / 169)) _ M.1
    have A := hJ.add _ _ M2.1 h.1
    have e : (fun u v : α => evl (mo u v σ) n (z :: a)) = fun u v => (z : α) * σ ^ (n / 169) * (u ^ (n % 13) * v ^ (n / 13 % 13)) + evl (mo u v σ) (n + 1) a := by
      funext u v; show (z:α) * mo u v σ n + _ = _; unfold mo; grind
    rw [e]; refine ⟨A.1, ?_⟩
    rw [A.2, M2.2, M.2, h.2]; show _ = (z:α) * mm σ n + _; unfold mm; grind
/-- F is close to a polynomial, so its integral is close to the integral of the polynomial -/
theorem int_bd {F : α → α → α} (hF : K F) {a : List Int} {E : α} (h : ∀ u v, Bd u 1 → Bd v 1 → Bd (QQ * F u v - evl (mo u v σ) 0 a) E) :
    Bd (QQ * J F - evl (mm σ) 0 a) (4 * E) := by
  have k0 := hJ.smul QQ _ hF
  have k1 := evl_J hJ σ 0 a
  have c1 := J_cst hJ E; have c2 := J_cst hJ (-E)
  have a1 := hJ.add _ _ k1.1 c1.1; have a2 := hJ.add _ _ k1.1 c2.1
  have m1 := hJ.mono _ _ k0.1 a1.1 (fun u v h1 h2 h3 h4 => by have := (h u v ⟨h1, h2⟩ ⟨h3, h4⟩).2; grind)
  have m2 := hJ.mono _ _ a2.1 k0.1 (fun u v h1 h2 h3 h4 => by have := (h u v ⟨h1, h2⟩ ⟨h3, h4⟩).1; grind)
  rw [a1.2, c1.2, k0.2, k1.2] at m1; rw [a2.2, c2.2, k0.2, k1.2] at m2
  exact ⟨by grind, by grind⟩
end
/-! ## the integral as a sum over few slots -/
def sR (w : Nat → α) (g : Nat → Int) : Nat → Nat → α
  | _, 0 => 0
  | n, N + 1 => (g n : α) * w n + sR w g (n + 1) N
def sF (w : Nat → α) (g : Nat → Int) : List Nat → α
  | [] => 0
  | i :: L => (g i : α) * w i + sF w g L
theorem sR_0 (w : Nat → α) (g : Nat → Int) : ∀ N n, (∀ i, n ≤ i → g i = 0) → sR w g n N = 0
  | 0, _, _ => rfl
  | N + 1, n, h => by
    unfold sR; rw [h n (Nat.le_refl _), sR_0 w g N (n + 1) (fun i hi => h i (by omega)), Ring.intCast_zero]; grind
theorem evl_sR (w : Nat → α) (g : Nat → Int) : ∀ (a : List Int) (n N : Nat), (∀ i, g (n + i) = a.getD i 0) → a.length ≤ N → evl w n a = sR w g n N
  | [], n, N, h, _ => (sR_0 w g N n (fun i hi => by have := h (i - n); rw [show n + (i - n) = i by omega] at this; exact this)).symm
  | x :: a, n, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | x :: a, n, N + 1, h, hl => by
    unfold sR; rw [← evl_sR w g a (n + 1) N (fun i => by rw [show n + 1 + i = n + (i + 1) by omega]; exact h (i + 1)) (Nat.le_of_succ_le_succ hl)]
    have : g n = x := h 0
    rw [this]; rfl
def rng : Nat → Nat → List Nat
  | _, 0 => []
  | n, N + 1 => n :: rng (n + 1) N
theorem sR_filter (w : Nat → α) (g : Nat → Int) (q : Nat → Bool) (h : ∀ i, q i = false → g i = 0 ∨ w i = 0) : ∀ N n, sR w g n N = sF w g ((rng n N).filter q)
  | 0, _ => rfl
  | N + 1, n => by
    unfold sR rng; rw [List.filter_cons, sR_filter w g q h N (n + 1)]
    cases c : q n with
    | true => rfl
    | false =>
      have : (g n : α) * w n = 0 := by 
        rcases h n c with e | e
        · rw [e, Ring.intCast_zero]; grind
        · rw [e]; grind
      rw [this]; show 0 + sF w g _ = sF w g _; grind
theorem sp_gd {kp : Nat → Bool} : ∀ (a : List Int) (n i : Nat), Sp kp n a → kp (n + i) = false → a.getD i 0 = 0
  | [], _, _, _, _ => rfl
  | x :: a, n, 0, h, k => h.1 k
  | x :: a, n, i + 1, h, k => sp_gd a (n + 1) i h.2 (by rw [show n + 1 + i = n + (i + 1) by omega]; exact k)
def qk (i : Nat) : Bool := kp3 i && decide (i % 13 % 2 = 0) && decide (i / 13 % 13 % 2 = 0)
def J10 : List Nat := [0, 2, 4, 6, 26, 28, 30, 52, 54, 78]
def J50 : List Nat := J10 ++ (J10.map (169 + ·) ++ (J10.map (338 + ·) ++ (J10.map (507 + ·) ++ J10.map (676 + ·))))
set_option maxRecDepth 20000 in
theorem J50_eq : (rng 0 755).filter qk = J50 := by decide +kernel
theorem sF_app (w : Nat → α) (g : Nat → Int) : ∀ L M, sF w g (L ++ M) = sF w g L + sF w g M
  | [], M => by show _ = 0 + _; exact (by grind : sF w g M = 0 + sF w g M)
  | i :: L, M => by have := sF_app w g L M; show _ + sF w g (L ++ M) = _ + sF w g L + _; rw [this]; grind
theorem mom_odd {n : Nat} (h : ¬ n % 2 = 0) : (mom n : α) = 0 := by unfold mom; rw [ite_eq_right h, Field.div_eq_mul_inv]; grind
theorem mom_eq (n : Nat) : (mom n : α) * nc (n + 1) = if n % 2 = 0 then 2 else 0 := by
  unfold mom
  have e : ((n + 1 : Nat) : α) = nc (n + 1) := (Ring.intCast_natCast (n + 1)).symm
  rw [e]
  have p : (0:α) < nc (n + 1) := by have := nc_le (α := α) (show 1 ≤ n + 1 by omega); rw [nc_one] at this; have : (0:α) < 1 := OrderedRing.zero_lt_one; grind
  have i : (nc (n + 1) : α) * (nc (n + 1))⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  rw [Field.div_eq_mul_inv]; grind
theorem mv : (mom 0 : α) = 2 ∧ (mom 2 : α) = 2 / 3 ∧ (mom 4 : α) = 2 / 5 ∧ (mom 6 : α) = 2 / 7 := by
  have t : ∀ n : Nat, (nc n : α) = (((n : Nat) : Int) : α) := fun _ => rfl
  have h0 := mom_eq (α := α) 0; have h2 := mom_eq (α := α) 2; have h4 := mom_eq (α := α) 4; have h6 := mom_eq (α := α) 6
  simp only [Nat.zero_mod, Nat.reduceMod, ite_true] at h0 h2 h4 h6
  rw [show (nc (0 + 1) : α) = 1 from nc_one] at h0
  rw [show (nc (2 + 1) : α) = 3 from Ring.intCast_ofNat 3] at h2
  rw [show (nc (4 + 1) : α) = 5 from Ring.intCast_ofNat 5] at h4
  rw [show (nc (6 + 1) : α) = 7 from Ring.intCast_ofNat 7] at h6
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
theorem blk (g : Nat → Int) (σ : α) (k b : Nat) (hb : b = 169 * k) : 315 * sF (mm σ) g (J10.map (b + ·)) = σ ^ k *
    ((1260 * g b + (420 * (g (b + 2) + g (b + 26)) + (252 * (g (b + 4) + g (b + 52)) + (180 * (g (b + 6) + g (b + 78)) + (140 * g (b + 28) + 84 * (g (b + 30) + g (b + 54)))))) : Int) : α) := by
  have M : ∀ j, j < 169 → mm σ (b + j) = mom (j % 13) * mom (j / 13) * σ ^ k := fun j hj => by
    unfold mm; rw [show (b + j) % 13 = j % 13 by omega, show (b + j) / 13 % 13 = j / 13 by omega, show (b + j) / 169 = k by omega]
  obtain ⟨m0, m2, m4, m6⟩ := mv (α := α)
  simp only [J10, List.map_cons, List.map_nil, sF]
  rw [M 0 (by decide), M 2 (by decide), M 4 (by decide), M 6 (by decide), M 26 (by decide), M 28 (by decide), M 30 (by decide), M 52 (by decide), M 54 (by decide), M 78 (by decide)]
  simp only [Nat.reduceMod, Nat.reduceDiv, Nat.zero_mod, Nat.zero_div, m0, m2, m4, m6, Nat.add_zero, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_ofNat]
  generalize σ ^ k = S
  grind
theorem intK_eq {t : F} {a : List Int} (r : Rp kp3 755 t a) (hm : t.m < 2 ^ 114) (σ : α) :
    let T := (t.c + (L3.H : Nat)).toNat
    315 * evl (mm σ) 0 a = (intK T 0 : α) + σ * (intK T 169 : α) + σ ^ 2 * (intK T 338 : α) + σ ^ 3 * (intK T 507 : α) + σ ^ 4 * (intK T 676 : α) := by
  intro T
  have D : ∀ i, i < 1521 → dgt T i = a.getD i 0 := fun i hi => dgt_ok r hm hi
  have I : ∀ b, b < 1000 → intK T b = 1260 * a.getD b 0 + (420 * (a.getD (b + 2) 0 + a.getD (b + 26) 0) + (252 * (a.getD (b + 4) 0 + a.getD (b + 52) 0) + (180 * (a.getD (b + 6) 0 + a.getD (b + 78) 0) +
      (140 * a.getD (b + 28) 0 + 84 * (a.getD (b + 30) 0 + a.getD (b + 54) 0))))) := fun b hb => by
    rw [← D b (by omega), ← D (b + 2) (by omega), ← D (b + 26) (by omega), ← D (b + 4) (by omega), ← D (b + 52) (by omega), ← D (b + 6) (by omega), ← D (b + 78) (by omega),
      ← D (b + 28) (by omega), ← D (b + 30) (by omega), ← D (b + 54) (by omega)]; rfl
  rw [evl_sR (mm σ) (fun i => a.getD i 0) a 0 755 (fun i => by rw [Nat.zero_add]) r.l, sR_filter (mm σ) _ qk (fun i h => by
      unfold qk at h
      cases k : kp3 i with
      | false => exact .inl (sp_gd a 0 i r.s (by rw [Nat.zero_add]; exact k))
      | true =>
        right; rw [k] at h; unfold mm
        by_cases c : i % 13 % 2 = 0
        · by_cases c2 : i / 13 % 13 % 2 = 0
          · rw [decide_eq_true c, decide_eq_true c2] at h; cases h
          · rw [mom_odd c2]; grind
        · rw [mom_odd c]; grind), J50_eq]
  unfold J50
  rw [sF_app, sF_app, sF_app, sF_app, I 0 (by decide), I 169 (by decide), I 338 (by decide), I 507 (by decide), I 676 (by decide)]
  have b0 := blk (fun i => a.getD i 0) σ 0 0 rfl
  have b1 := blk (fun i => a.getD i 0) σ 1 169 rfl
  have b2 := blk (fun i => a.getD i 0) σ 2 338 rfl
  have b3 := blk (fun i => a.getD i 0) σ 3 507 rfl
  have b4 := blk (fun i => a.getD i 0) σ 4 676 rfl
  have e0 : J10.map (0 + ·) = J10 := by decide
  rw [e0, Semiring.pow_zero] at b0
  rw [show (σ : α) ^ 1 = σ by grind] at b1
  rw [← b2, ← b3, ← b4, ← b1]
  rw [show ∀ x : α, 1 * x = x by intros; grind] at b0
  rw [← b0]; grind
end Cert
end
section
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v σ : α}

/-- the four rectangles of Spec -/
def sOf (m h : Int) (σ : α) : α := ((m : α) + σ * (h : α)) * P 20
def hw (h : Int) : α := (h : α) * P 20
theorem hw_pos {h : Int} (hh : 0 < h) : (0:α) < hw h := OrderedRing.mul_pos (OrderedRing.pos_intCast_of_pos _ hh) (P_pos _)
theorem hP (k : Nat) : (P ((k + 1 : Nat) : Int) : α) = P k / 2 := by
  have := P_add (α := α) k 1; rw [P1] at this; rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, this]; grind
theorem dblm (x : Int) : ((2 * x - 1 : Int) : α) = 2 * x - 1 := by rw [Ring.intCast_sub, Ring.intCast_mul, c2, c1']
theorem dblp (x : Int) : ((2 * x + 1 : Int) : α) = 2 * x + 1 := by rw [Ring.intCast_add, Ring.intCast_mul, c2, c1']
theorem split_t (c : Cell) (u v : α) : cX (split c true).1 u = cX c u ∧ cX (split c true).2 u = cX c u ∧
    cY (split c true).1 v = cY c ((v - 1) / 2) ∧ cY (split c true).2 v = cY c ((v + 1) / 2) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · show (((2 * c.y - 1 : Int) : α) + v) * P ((c.ky + 1 : Nat) : Int) = _; rw [dblm, hP]; unfold cY; grind
  · show (((2 * c.y + 1 : Int) : α) + v) * P ((c.ky + 1 : Nat) : Int) = _; rw [dblp, hP]; unfold cY; grind
theorem split_f (c : Cell) (u v : α) : cY (split c false).1 v = cY c v ∧ cY (split c false).2 v = cY c v ∧
    cX (split c false).1 u = cX c ((u - 1) / 2) ∧ cX (split c false).2 u = cX c ((u + 1) / 2) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · show (((2 * c.x - 1 : Int) : α) + u) * P ((c.kx + 1 : Nat) : Int) = _; rw [dblm, hP]; unfold cX; grind
  · show (((2 * c.x + 1 : Int) : α) + u) * P ((c.kx + 1 : Nat) : Int) = _; rw [dblp, hP]; unfold cX; grind
theorem split_ch (c : Cell) (d : Bool) : (split c d).1.ch = c.ch ∧ (split c d).2.ch = c.ch := by cases d <;> exact ⟨rfl, rfl⟩
/-- the cell lies in rectangle k -/
def InR (k : Fin 4) (c : Cell) : Prop := c.ch = k.val ∧ ∀ u v : α, Bd u 1 → Bd v 1 → InRect k (cX c u) (cY c v)
theorem hm {v : α} (h : Bd v 1) : Bd ((v - 1) / 2) 1 := by obtain ⟨a, b⟩ := h; constructor <;> grind
theorem hp' {v : α} (h : Bd v 1) : Bd ((v + 1) / 2) 1 := by obtain ⟨a, b⟩ := h; constructor <;> grind
theorem InR_split {k : Fin 4} {c : Cell} (h : InR (α := α) k c) (d : Bool) : InR (α := α) k (split c d).1 ∧ InR (α := α) k (split c d).2 := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨⟨(split_ch c d).1.trans h1, fun u v hu hv => ?_⟩, ⟨(split_ch c d).2.trans h1, fun u v hu hv => ?_⟩⟩
  · cases d with
    | true => obtain ⟨a, _, b, _⟩ := split_t c u v; rw [a, b]; exact h2 _ _ hu (hm hv)
    | false => obtain ⟨a, _, b, _⟩ := split_f c u v; rw [a, b]; exact h2 _ _ (hm hu) hv
  · cases d with
    | true => obtain ⟨_, a, _, b⟩ := split_t c u v; rw [a, b]; exact h2 _ _ hu (hp' hv)
    | false => obtain ⟨_, a, _, b⟩ := split_f c u v; rw [a, b]; exact h2 _ _ (hp' hu) hv
/-- the integral of f over a cell -/
def cInt (J : (α → α → α) → α) (f : α → α → α) (c : Cell) : α := P ((c.kx : Int) + c.ky) * J (fun u v => f (cX c u) (cY c v))
/-- the four start cells are the four rectangles -/
theorem root_eq (k : Fin 4) (u v : α) : cX (roots.getD k.val default) u = cx k + hx k * u ∧ cY (roots.getD k.val default) v = hy k * v ∧
    (P (((roots.getD k.val default).kx : Int) + (roots.getD k.val default).ky) : α) = hx k * hy k ∧ (roots.getD k.val default).ch = k.val := by
  have i1 := c1' (α := α)
  have i0 : ((0:Int):α) = 0 := Ring.intCast_zero
  match k with
  | 0 => refine ⟨?_, ?_, ?_, rfl⟩
         · show (((1:Int):α) + u) * P 2 = 1/4 + 1/4 * u; rw [i1, P2]; grind
         · show (((0:Int):α) + v) * P 1 = 1/2 * v; rw [i0, P1]; grind
         · show P 3 = (1/4 : α) * (1/2); rw [P3]; grind
  | 1 => refine ⟨?_, ?_, ?_, rfl⟩
         · show (((1:Int):α) + u) * P 2 = 1/4 + 1/4 * u; rw [i1, P2]; grind
         · show (((0:Int):α) + v) * P 1 = 1/2 * v; rw [i0, P1]; grind
         · show P 3 = (1/4 : α) * (1/2); rw [P3]; grind
  | 2 => refine ⟨?_, ?_, ?_, rfl⟩
         · show (((1:Int):α) + u) * P 1 = 1/2 + 1/2 * u; rw [i1, P1]; grind
         · show (((0:Int):α) + v) * P 0 = 1 * v; rw [i0, P_zero]; grind
         · show P 1 = (1/2 : α) * 1; rw [P1]; grind
  | 3 => refine ⟨?_, ?_, ?_, rfl⟩
         · show (((1:Int):α) + u) * P 1 = 1/2 + 1/2 * u; rw [i1, P1]; grind
         · show (((0:Int):α) + v) * P 0 = 1 * v; rw [i0, P_zero]; grind
         · show P 1 = (1/2 : α) * 1; rw [P1]; grind
theorem root_in (k : Fin 4) : InR (α := α) k (roots.getD k.val default) := by
  refine ⟨(root_eq (α := α) k 0 0).2.2.2, fun u v hu hv => ?_⟩
  obtain ⟨h1, h2, _⟩ := root_eq k u v
  rw [h1, h2]
  have a := (Bd.self (lle (hx_pos (α := α) k))).mul hu; have b := (Bd.self (lle (hy_pos (α := α) k))).mul hv
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  exact ⟨by grind, by grind, by grind, by grind⟩
/-- every point of rectangle k comes from local coordinates in the start cell -/
theorem root_surj (k : Fin 4) {x y : α} (h : InRect k x y) : ∃ u v : α, Bd u 1 ∧ Bd v 1 ∧ cX (roots.getD k.val default) u = x ∧ cY (roots.getD k.val default) v = y := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have p1 := hx_pos (α := α) k; have p2 := hy_pos (α := α) k
  have i1 : hx k * (hx k : α)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have i2 : hy k * (hy k : α)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have a : Bd (x - cx k) (hx k) := ⟨by grind, by grind⟩
  have b : Bd y (hy k) := ⟨h3, h4⟩
  refine ⟨(x - cx k) * (hx k)⁻¹, y * (hy k)⁻¹, ?_, ?_, ?_, ?_⟩
  · have := a.mul (Bd.self (lle (inv_pos p1))); rwa [i1] at this
  · have := b.mul (Bd.self (lle (inv_pos p2))); rwa [i2] at this
  · rw [(root_eq k _ 0).1]; grind
  · rw [(root_eq k 0 _).2.1]; grind
section
variable {K : (α → α → α) → Prop} {J : (α → α → α) → α} (hJ : IsInt K J)
include hJ
theorem split_int (f : α → α → α) (c : Cell) (d : Bool) (h : K (fun u v => f (cX c u) (cY c v))) :
    K (fun u v => f (cX (split c d).1 u) (cY (split c d).1 v)) ∧ K (fun u v => f (cX (split c d).2 u) (cY (split c d).2 v)) ∧
      cInt J f c = cInt J f (split c d).1 + cInt J f (split c d).2 := by
  have e2 : ∀ a b : Nat, (P (((a + 1 : Nat) : Int) + b) : α) = P ((a : Int) + b) / 2 := by
    intro a b; rw [P_add, P_add, hP]; grind
  have e3 : ∀ a b : Nat, (P ((a : Int) + ((b + 1 : Nat) : Int)) : α) = P ((a : Int) + b) / 2 := by
    intro a b; rw [P_add, P_add, hP]; grind
  cases d with
  | true =>
    obtain ⟨a, b, e⟩ := hJ.halfv _ h
    have g1 : (fun u v => f (cX (split c true).1 u) (cY (split c true).1 v)) = fun u v => f (cX c u) (cY c ((v - 1) / 2)) := by
      funext u v; obtain ⟨h1, _, h2, _⟩ := split_t c u v; rw [h1, h2]
    have g2 : (fun u v => f (cX (split c true).2 u) (cY (split c true).2 v)) = fun u v => f (cX c u) (cY c ((v + 1) / 2)) := by
      funext u v; obtain ⟨_, h1, _, h2⟩ := split_t c u v; rw [h1, h2]
    unfold cInt; rw [g1, g2, e]
    refine ⟨a, b, ?_⟩
    show _ = P ((c.kx : Int) + ((c.ky + 1 : Nat) : Int)) * _ + P ((c.kx : Int) + ((c.ky + 1 : Nat) : Int)) * _
    rw [e3]; grind
  | false =>
    obtain ⟨a, b, e⟩ := hJ.halfu _ h
    have g1 : (fun u v => f (cX (split c false).1 u) (cY (split c false).1 v)) = fun u v => f (cX c ((u - 1) / 2)) (cY c v) := by
      funext u v; obtain ⟨h1, _, h2, _⟩ := split_f c u v; rw [h1, h2]
    have g2 : (fun u v => f (cX (split c false).2 u) (cY (split c false).2 v)) = fun u v => f (cX c ((u + 1) / 2)) (cY c v) := by
      funext u v; obtain ⟨_, h1, _, h2⟩ := split_f c u v; rw [h1, h2]
    unfold cInt; rw [g1, g2, e]
    refine ⟨a, b, ?_⟩
    show _ = P (((c.kx + 1 : Nat) : Int) + (c.ky : Int)) * _ + P (((c.kx + 1 : Nat) : Int) + (c.ky : Int)) * _
    rw [e2]; grind
end
theorem one20 : ((2 ^ 20 : Int) : α) * P 20 = 1 := by
  have := P_mul_pow (α := α) 20
  grind
theorem sOf_le {m h : Int} (hh : 0 < h) (hs : Bd σ 1) : sOf m h σ ≤ ((m + h : Int) : α) * P 20 := by
  have := OrderedRing.mul_le_mul_of_nonneg_right hs.2 (lle (hw_pos (α := α) hh))
  rw [Ring.intCast_add]; unfold sOf; unfold hw at this; grind
/-- what an `Out` says about a quantity X: 315·2^60·X is a0 + a1 σ + ... up to er -/
def OutOK (σ : α) (o : Out) (X : α) : Prop :=
  Bd (315 * (QQ * 2 ^ 20) * X - ((o.a0 : α) + σ * (o.a1 : α) + σ ^ 2 * (o.a2 : α) + σ ^ 3 * (o.a3 : α) + σ ^ 4 * (o.a4 : α))) (o.er : α)
theorem OutOK.add {a b : Out} {x y : α} (h : OutOK σ a x) (k : OutOK σ b y) : OutOK σ (a.add b) (x + y) := by
  have := Bd.add h k
  unfold OutOK
  show Bd (_ - (((a.a0 + b.a0 : Int) : α) + σ * ((a.a1 + b.a1 : Int) : α) + σ ^ 2 * ((a.a2 + b.a2 : Int) : α) + σ ^ 3 * ((a.a3 + b.a3 : Int) : α) + σ ^ 4 * ((a.a4 + b.a4 : Int) : α))) ((a.er + b.er : Int) : α)
  rw [Ring.intCast_add, Ring.intCast_add, Ring.intCast_add, Ring.intCast_add, Ring.intCast_add, Ring.intCast_add]
  obtain ⟨h1, h2⟩ := this; constructor <;> grind
/-- everything `cell2` checked, and its result -/
theorem cell3_some {kx ky : Nat} {p : F} {d : Nat} {r : F × F} {o : Out} (h : cell3 kx ky p d r = some o) :
    p.m < 2 ^ 114 ∧ d < 2 ^ 38 ∧ (p.m : Int) < 2 * F.c0 L3 p ∧ r.1.m + r.2.m < 2 ^ 114 ∧ kx + ky ≤ 20 ∧
    ∃ (T : Nat) (z : Int), T = ((F.add r.1 r.2).c + (L3.H : Nat)).toNat ∧ z = 2 ^ (20 - (kx + ky)) ∧
      o = ⟨intK T 0 * z, intK T 169 * z, intK T 338 * z, intK T 507 * z, intK T 676 * z, (upI (F.sup r.1) (kapp d 2) + upI (F.sup r.2) (kapp d 3) + (F.add r.1 r.2).e) * 1260 * z⟩ := by
  have key : ∀ (b : Bool) (x : Out), (bif b then some x else none) = some o → b = true ∧ o = x := by
    intro b x h; cases b with
    | true => cases h; exact ⟨rfl, rfl⟩
    | false => cases h
  unfold cell3 at h
  obtain ⟨a, e⟩ := key _ _ h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := a
  exact ⟨by rw [← Nat.blt_eq]; exact a1, by rw [← Nat.blt_eq]; exact a2, a3, by rw [← Nat.blt_eq]; exact a4, Nat.le_of_ble_eq_true a5, _, _, rfl, rfl, e⟩
theorem bindO_some {β γ : Type} {a : Option β} {f : β → Option γ} {o : γ} (e : bindO a f = some o) : ∃ q, a = some q ∧ f q = some o := by
  cases a with
  | none => cases e
  | some q => exact ⟨q, rfl, e⟩
theorem cellQ_eq (m h : Int) (c : Cell) (q : T3 F) : cellQ m h c q = cellG c.kx c.ky (gm (A := G) (sMod m h) q) := rfl
theorem cellG_eq (kx ky : Nat) (t : GM G) : cellG kx ky t = cell3 kx ky (guessP t.g) (F.sup (dfc (A := G) t.g (guessP t.g))) (parts (A := G) t (guessP t.g)) := rfl
/-! ## the model of s -/
theorem zl_pk : ∀ (n : Nat) (l : List Int), pk (zs n ++ l) = 2 ^ (128 * n) * pk l
  | 0, l => by show pk l = 1 * pk l; omega
  | n + 1, l => by
    show 0 + 340282366920938463463374607431768211456 * pk (zs n ++ l) = _
    rw [zl_pk n l, show 128 * (n + 1) = 128 + 128 * n by omega, Int.pow_add, show (2:Int) ^ 128 = 340282366920938463463374607431768211456 by decide]; grind
theorem zl_ab : ∀ (n : Nat) (l : List Int), abL (zs n ++ l) = abL l
  | 0, l => rfl
  | n + 1, l => by show 0 + abL (zs n ++ l) = _; rw [zl_ab n l]; omega
theorem zl_ev (w : Nat → α) : ∀ (n k : Nat) (l : List Int), evl w k (zs n ++ l) = evl w (k + n) l
  | 0, k, l => rfl
  | n + 1, k, l => by
    show ((0:Int):α) * w k + evl w (k + 1) (zs n ++ l) = _
    rw [zl_ev w n (k + 1) l, Ring.intCast_zero, show k + 1 + n = k + (n + 1) by omega]; grind
theorem zl_sp (kp : Nat → Bool) : ∀ (n k : Nat) (l : List Int), Sp kp (k + n) l → Sp kp k (zs n ++ l)
  | 0, k, l, h => h
  | n + 1, k, l, h => ⟨fun _ => rfl, zl_sp kp n (k + 1) l (by rw [show k + 1 + n = k + (n + 1) by omega]; exact h)⟩
theorem pk2 (n : Nat) (x y : Int) : pk (x :: (zs n ++ [y])) = x + y * 2 ^ (128 * (n + 1)) := by
  show x + 340282366920938463463374607431768211456 * pk (zs n ++ [y]) = _
  rw [zl_pk, show 128 * (n + 1) = 128 + 128 * n by omega, Int.pow_add, show (2:Int) ^ 128 = 340282366920938463463374607431768211456 by decide]
  show x + _ * (_ * (y + _ * (0:Int))) = _; grind
theorem ab2 (n : Nat) (x y : Int) : abL (x :: (zs n ++ [y])) = x.natAbs + y.natAbs := by
  show x.natAbs + abL (zs n ++ [y]) = _; rw [zl_ab]; rfl
theorem sMod_ok (m h : Int) (hs : Bd σ 1) (u v : α) : E3 u v σ (sMod m h) (sOf m h σ) := by
  intro _
  refine ⟨(m * 2 ^ 20) :: (zs 168 ++ [h * 2 ^ 20]), ⟨by unfold zs; rw [List.length_cons, List.length_append, List.length_replicate]; show 168 + 1 + 1 ≤ 755; decide, ⟨fun q => absurd q (by decide), zl_sp kp3 168 1 _ ⟨fun q => absurd q (by decide), trivial⟩⟩, ?_, ?_⟩, ?_⟩
  · rw [pk2, show (128 * (168 + 1)) = 21632 by decide]; rfl
  · rw [ab2]; show _ ≤ (m.natAbs + h.natAbs) * 2 ^ 20; omega
  · show Bd (QQ * sOf m h σ - (((m * 2 ^ 20 : Int) : α) * mo u v σ 0 + evl (mo u v σ) 1 (zs 168 ++ [h * 2 ^ 20]))) (nc 0)
    rw [zl_ev, mo_0, nc_zero]
    have e : (P 20 : α) * QQ = 2 ^ 20 := by unfold QQ; rw [nc_pow, ← P_neg_nat, ← P_neg_nat, ← P_add]; congr 1
    have m1 : mo u v σ (1 + 168) = σ := by unfold mo; show u ^ 0 * v ^ 0 * σ ^ 1 = σ; rw [Semiring.pow_zero, Semiring.pow_zero]; grind
    show Bd (_ - (_ + (((h * 2 ^ 20 : Int) : α) * mo u v σ (1 + 168) + 0))) 0
    unfold sOf
    rw [m1, Ring.intCast_mul, Ring.intCast_mul, cast_two_pow, ← e]; constructor <;> grind
/-! ## one accepted patch -/
/-- 4 (h_w) dh/dσ-free form: what is integrated, 4 dh/ds at the point (x, y) of rectangle k, in terms of the exact formulas -/
def W4 (rt : α → α) (r : α) (k : Nat) (s x y : α) : α :=
  let t := @gm α arA s (cubO r k x y)
  Wi 1 t.M t.M' 0 t.g' 0 (rt t.g) t.g⁻¹
section
variable {r : α} (hr : 0 ≤ r) (hr2 : r ^ 2 = 3) (hs : Bd σ 1)
include hr hr2 hs
theorem cell1_pt {m h : Int} {c : Cell} {o : Out} (e : cell1 m h c = some o) (u v : α) (hu : Bd u 1) (hv : Bd v 1) :
    (nd r c.ch (cX c u) (cY c v)).2.v ≠ 0 ∧ 0 < gSO (cubO r c.ch (cX c u) (cY c v)) (sOf m h σ) := by
  obtain ⟨q, a, b⟩ := bindO_some e
  rw [cellQ_eq] at b
  obtain ⟨n0, T⟩ := cellCubO_sound hu hv hr hr2 a
  have R := gmR hu hv hs (sMod_ok m h hs u v) T
  refine ⟨n0, ?_⟩
  rw [← gm_g _ (cubO_six ..)]
  generalize gm (A := G) (sMod m h) q = t at *
  rw [cellG_eq] at b
  obtain ⟨p, hp⟩ := guess_ex hu hv hs R.h1
  obtain ⟨c1, c2, c3, c4, c5, _⟩ := cell3_some b
  exact (cell_pt3 hu hv hs R hp rfl c1 c2 c3 c4).1
end
end Cert
end
section
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v σ : α}
theorem ep_ok {n : Nat} (h : n ≤ 20) : (2:α) ^ 20 * P (n : Int) = 2 ^ (20 - n) := by
  rw [show 20 = (20 - n) + n by omega, Semiring.pow_add]
  have := P_mul_pow (α := α) n
  rw [show 20 - n + n - n = 20 - n by omega]
  generalize (2:α) ^ (20 - n) = x; grind
theorem fin_ok {q j V U e z p a b c d g σ : α} (S : Bd (315 * z * (q * j - V)) (315 * z * (4 * (U + e)))) (ep : 2 ^ 20 * p = z)
    (KK : 315 * V = a + σ * b + σ ^ 2 * c + σ ^ 3 * d + σ ^ 4 * g) :
    Bd (315 * (q * 2 ^ 20) * (p * j) - (a * z + σ * (b * z) + σ ^ 2 * (c * z) + σ ^ 3 * (d * z) + σ ^ 4 * (g * z))) ((U + e) * 1260 * z) := by
  rw [show 315 * (q * 2 ^ 20) * (p * j) - (a * z + σ * (b * z) + σ ^ 2 * (c * z) + σ ^ 3 * (d * z) + σ ^ 4 * (g * z)) = 315 * z * (q * j - V) by
    rw [show a * z + σ * (b * z) + σ ^ 2 * (c * z) + σ ^ 3 * (d * z) + σ ^ 4 * (g * z) = (a + σ * b + σ ^ 2 * c + σ ^ 3 * d + σ ^ 4 * g) * z by grind, ← KK, ← ep]; grind]
  exact S.mono (by grind)
theorem rp_uniq {t : F} {a b : List Int} (h : Rp kp3 755 t a) (k : Rp kp3 755 t b) (hm : t.m < 2 ^ 114) (w : Nat → α) : evl w 0 a = evl w 0 b := by
  have Za := zs_all (755 - a.length); have Zb := zs_all (755 - b.length)
  have := h.l; have := k.l; have := h.m; have := k.m
  have e := pk_inj (a := a ++ zs (755 - a.length)) (b := b ++ zs (755 - b.length)) (by unfold zs; simp; omega) (by rw [ab_z Za]; omega) (by rw [ab_z Zb]; omega)
    (by rw [pk_z Za, pk_z Zb, h.c, k.c])
  rw [← ev_z w Za 0 a, e, ev_z w Zb]
section
variable {K : (α → α → α) → Prop} {J : (α → α → α) → α} (hJ : IsInt K J) {r : α} (hr : 0 ≤ r) (hr2 : r ^ 2 = 3) (hs : Bd σ 1)
  {rt : α → α} (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
include hJ hr hr2 hs hrt
theorem cell1_int {m h : Int} {c : Cell} {o : Out} (e : cell1 m h c = some o) {Φ : α → α → α} (hK : K (fun u v => Φ (cX c u) (cY c v)))
    (hF : ∀ u v, Bd u 1 → Bd v 1 → Φ (cX c u) (cY c v) = W4 rt r c.ch (sOf m h σ) (cX c u) (cY c v)) : OutOK σ o (cInt J Φ c) := by
  obtain ⟨q, a, b⟩ := bindO_some e
  rw [cellQ_eq] at b
  have R := fun u v hu hv => gmR (σ := σ) hu hv hs (sMod_ok m h hs u v) (cellCubO_sound (r := r) (u := u) (v := v) hu hv hr hr2 a).2
  generalize gm (A := G) (sMod m h) q = t at *
  rw [cellG_eq] at b
  obtain ⟨c1, c2, c3, c4, c5, T, z, eT, ez, eo⟩ := cell3_some b
  have B : ∀ u v : α, Bd u 1 → Bd v 1 → ∃ Z : α, E3 u v σ (F.add (parts (A := G) t (guessP t.g)).1 (parts (A := G) t (guessP t.g)).2) Z ∧
      Bd (W4 rt r c.ch (sOf m h σ) (cX c u) (cY c v) - Z) (P 40 * ((upI (F.sup (parts (A := G) t (guessP t.g)).1) (kapp (F.sup (dfc (A := G) t.g (guessP t.g))) 2) +
        upI (F.sup (parts (A := G) t (guessP t.g)).2) (kapp (F.sup (dfc (A := G) t.g (guessP t.g))) 3) : Int) : α)) := fun u v hu hv => by
    obtain ⟨p, hp⟩ := guess_ex hu hv hs (R u v hu hv).h1
    obtain ⟨g0, H⟩ := cell_pt3 hu hv hs (R u v hu hv) hp rfl c1 c2 c3 c4
    obtain ⟨y0, y5⟩ := hrt _ g0
    have PR := partsR hu hv hs (R u v hu hv) hp
    have X := Tadd hu hv hs PR.1 PR.2
    have H := H _ y0 y5
    exact ⟨_, X, H⟩
  clear e b
  generalize F.sup (dfc (A := G) t.g (guessP t.g)) = d at *
  generalize parts (A := G) t (guessP t.g) = P2 at *
  have tm : (F.add P2.1 P2.2).m < 2 ^ 114 := c4
  generalize F.add P2.1 P2.2 = tot at *
  generalize upI (F.sup P2.1) (kapp d 2) + upI (F.sup P2.2) (kapp d 3) = U at *
  have b0 : Bd (0:α) 1 := Bd.zero.mono OrderedRing.zero_le_one
  obtain ⟨a0, A0⟩ : ∃ a0, Rp kp3 755 tot a0 := by
    obtain ⟨Z, X, _⟩ := B 0 0 b0 b0; obtain ⟨a0, A0, _⟩ := X tm; exact ⟨a0, A0⟩
  have I := int_bd hJ (σ := σ) hK (a := a0) (E := (U : α) + nc tot.e) (fun u v hu hv => by
    obtain ⟨Z, X, H⟩ := B u v hu hv
    obtain ⟨a1, A1, H1⟩ := X tm
    rw [← hF u v hu hv] at H
    rw [rp_uniq A0 A1 tm]
    have H2 := H.scale (lle (QQ_pos (α := α)))
    have q := q40 (α := α)
    rw [show QQ * (P 40 * (U : α)) = (P 40 * QQ) * (U : α) by grind, q] at H2
    have := H2.add H1
    exact Bd.mono (by rw [show ∀ x y w q : α, q * x - w = q * (x - y) + (q * y - w) by intros; grind]; exact this) (by grind))
  have KK := intK_eq A0 tm σ
  simp only at KK
  rw [← eT] at KK
  rw [eo]
  unfold OutOK cInt; simp only
  have ep : (2:α) ^ 20 * P ((c.kx : Int) + c.ky) = (z : α) := by
    rw [ez, cast_two_pow, ← Int.natCast_add]; exact ep_ok c5
  generalize evl (mm σ) 0 a0 = V at *
  have zn : (0:α) ≤ (z : α) := by rw [ez]; exact castnn (Int.le_of_lt (Int.pow_pos (by decide)))
  have S := I.scale (mul_nn (show (0:α) ≤ 315 by have := OrderedRing.zero_lt_one (R := α); grind) zn)
  simp only [Ring.intCast_mul, Ring.intCast_add]
  rw [show ((1260:Int):α) = 1260 from Ring.intCast_ofNat 1260]
  exact fin_ok S ep KK
end
end Cert
end
section
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v σ : α}
section
variable {K : (α → α → α) → Prop} {J : (α → α → α) → α} (hJ : IsInt K J)
include hJ
end
theorem neg_ok (hs : Bd σ 1) {o : Out} {X : α} (h : o.neg = true) (H : OutOK σ o X) : X < 0 := by
  unfold Out.neg at h
  have h := cast_lt (α := α) (_root_.of_decide_eq_true h)
  rw [Ring.intCast_zero, Ring.intCast_add, Ring.intCast_add, Int.natCast_add, Int.natCast_add, Int.natCast_add, Ring.intCast_add, Ring.intCast_add, Ring.intCast_add] at h
  have T : ∀ (n : Nat) (a : Int), Bd (σ ^ n * (a : α)) ((a.natAbs : Int) : α) := fun n a => ((hs.pow1 n).mul (cast_abs a)).mono (by grind)
  have t1 := T 1 o.a1; have t2 := T 2 o.a2; have t3 := T 3 o.a3; have t4 := T 4 o.a4
  rw [show (σ : α) ^ 1 = σ by grind] at t1
  obtain ⟨_, u⟩ := H
  obtain ⟨_, t1⟩ := t1; obtain ⟨_, t2⟩ := t2; obtain ⟨_, t3⟩ := t3; obtain ⟨_, t4⟩ := t4
  by_cases c : X < 0
  · exact c
  · have o1 := OrderedRing.zero_lt_one (R := α)
    have p : (0:α) ≤ 315 * (QQ * 2 ^ 20) := mul_nn (by grind) (mul_nn (lle QQ_pos) (by grind))
    have := mul_nn p (show 0 ≤ X by grind)
    grind
end Cert
end
section
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v σ : α}
attribute [local instance] arA
attribute [local irreducible] F.add F.sub F.neg F.sc G.sc F.cst E3 t1 t2 t3 t4 t5 t6
structure FR (u v σ : α) (a : V5 G) (b : V5 α) : Prop where
  h1 : WR u v σ a.a b.a
  h2 : WR u v σ a.b b.b
  h3 : WR u v σ a.u b.u
  h4 : WR u v σ a.v b.v
  h5 : WR u v σ a.w b.w
section
variable (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1)
include hu hv hs
theorem ev6sR {p : Pw G} {q : Pw α} (hp : PWR u v σ p q) {fF : D5 F → F} {fα : D5 α → α} (hf : Sel fF fα) {l : List (D5 F)} {m : List (D5 α)}
    (h : LL (DR u v) l m) : E3 u v σ (ev6s (A := G) p fF l) (ev6s q fα m) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := hp
  cases h with
  | nil => exact Tzr
  | cons a h => cases h with
  | nil => exact Tzr
  | cons b h => cases h with
  | nil => exact Tzr
  | cons c h => cases h with
  | nil => exact Tzr
  | cons d h => cases h with
  | nil => exact Tzr
  | cons e h => cases h with
  | nil => exact Tzr
  | cons g h => cases h with
  | cons _ _ => exact Tzr
  | nil =>
    have c := Sel3 (σ := σ) hf c; have d := Sel3 (σ := σ) hf d; have e := Sel3 (σ := σ) hf e; have g := Sel3 (σ := σ) hf g
    exact Td4 hu hv hs c (Tcst 2 0) d (Tsc hu hv hs p1 6 0) e (Tsc hu hv hs p2 12 0) g (Tsc hu hv hs p3 20 0)
theorem v5R {p : Pw G} {q : Pw α} (hp : PWR u v σ p q) {c : T3 F} {d : T3 α} (h : TR u v c d) :
    FR u v σ (v5 (A := G) p c) (v5 q d) ∧ FR u v σ (v5' (A := G) p c) (v5' q d) ∧ FR u v σ (v5s (A := G) p c) (v5s q d) := by
  obtain ⟨a, a'⟩ := vecR hu hv hs hp sx h; obtain ⟨b, b'⟩ := vecR hu hv hs hp sy h
  obtain ⟨U, U'⟩ := vecR hu hv hs hp sxx h; obtain ⟨V, V'⟩ := vecR hu hv hs hp sxy h; obtain ⟨X, X'⟩ := vecR hu hv hs hp syy h
  have S : ∀ {fF : D5 F → F} {fα : D5 α → α}, Sel fF fα → WR u v σ (vecs (A := G) p fF c) (vecs q fα d) := fun hf =>
    ⟨ev6sR hu hv hs hp hf h.h1, ev6sR hu hv hs hp hf h.h2, ev6sR hu hv hs hp hf h.h3⟩
  exact ⟨⟨a, b, U, V, X⟩, ⟨a', b', U', V', X'⟩, ⟨S sx, S sy, S sxx, S sxy, S syy⟩⟩
theorem WR.dots {a b a' b' a2 b2 : V3 G} {x y x' y' x2 y2 : V3 α} (h : WR u v σ a x) (k : WR u v σ b y) (h' : WR u v σ a' x') (k' : WR u v σ b' y')
    (h2 : WR u v σ a2 x2) (k2 : WR u v σ b2 y2) : E3 u v σ (Cert.dots (A := G) a b a' b' a2 b2) (Cert.dots x y x' y' x2 y2) :=
  Tadd hu hv hs (h.dot' hu hv hs k h2 k2) (Tsc hu hv hs (h'.dot hu hv hs k') 2 0)
theorem WR.crss {a b a' b' a2 b2 : V3 G} {x y x' y' x2 y2 : V3 α} (h : WR u v σ a x) (k : WR u v σ b y) (h' : WR u v σ a' x') (k' : WR u v σ b' y')
    (h2 : WR u v σ a2 x2) (k2 : WR u v σ b2 y2) : WR u v σ (Cert.crss (A := G) a b a' b' a2 b2) (Cert.crss x y x' y' x2 y2) := by
  obtain ⟨a1, a2, a3⟩ := h; obtain ⟨b1, b2, b3⟩ := k; obtain ⟨c1, c2, c3⟩ := h'; obtain ⟨d1, d2, d3⟩ := k'; obtain ⟨e1, e2, e3⟩ := h2; obtain ⟨g1, g2, g3⟩ := k2
  have K : ∀ {p q r t a b c d e f g h : G} {p' q' r' t' a' b' c' d' e' f' g' h' : α}, E3 u v σ p p' → E3 u v σ q q' → E3 u v σ r r' → E3 u v σ t t' →
      E3 u v σ a a' → E3 u v σ b b' → E3 u v σ c c' → E3 u v σ d d' → E3 u v σ e e' → E3 u v σ f f' → E3 u v σ g g' → E3 u v σ h h' →
      E3 u v σ (@Ar.d6 G _ p q (-r) t a b (-c) d (Ar.sc e 2 0) f (-(Ar.sc g 2 0)) h) (Ar.d6 p' q' (-r') t' a' b' (-c') d' (Ar.sc e' 2 0) f' (-(Ar.sc g' 2 0)) h') :=
    fun p q r t a b c d e f g h => Td6 hu hv hs p q (Tneg hu hv hs r) t a b (Tneg hu hv hs c) d (Tsc hu hv hs e 2 0) f (Tneg hu hv hs (Tsc hu hv hs g 2 0)) h
  exact ⟨K a2 g3 a3 g2 e2 b3 e3 b2 c2 d3 c3 d2, K a3 g1 a1 g3 e3 b1 e1 b3 c3 d1 c1 d3, K a1 g2 a2 g1 e1 b2 e2 b1 c1 d2 c2 d1⟩
theorem gmsR {s : G} {t : α} (hs' : E3 u v σ s t) {c : T3 F} {d : T3 α} (h : TR u v c d) : E3 u v σ (gms (A := G) s c).1 (gms t d).1 ∧ E3 u v σ (gms (A := G) s c).2 (gms t d).2 := by
  have p := pwR hu hv hs hs'
  obtain ⟨⟨a, b, U, V, X⟩, ⟨a', b', U', V', X'⟩, ⟨a2, b2, U2, V2, X2⟩⟩ := v5R hu hv hs p h
  have n := a.crs hu hv hs b; have n' := a.crs' hu hv hs b a' b'; have n2 := a.crss hu hv hs b a' b' a2 b2
  have E := a.dot hu hv hs a; have E' := Tsc hu hv hs (a.dot hu hv hs a') 2 0; have E2 := Tsc hu hv hs (Tadd hu hv hs (a.dot hu hv hs a2) (a'.dot hu hv hs a')) 2 0
  have F := Tsc hu hv hs (a.dot hu hv hs b) 2 0; have F' := Tsc hu hv hs (a.dot' hu hv hs b a' b') 2 0; have F2 := Tsc hu hv hs (a.dots hu hv hs b a' b' a2 b2) 2 0
  have G' := b.dot hu hv hs b; have G1 := Tsc hu hv hs (b.dot hu hv hs b') 2 0; have G2 := Tsc hu hv hs (Tadd hu hv hs (b.dot hu hv hs b2) (b'.dot hu hv hs b')) 2 0
  have l := X.dot hu hv hs n; have m := V.dot hu hv hs n; have k := U.dot hu hv hs n
  have l' := X.dot' hu hv hs n X' n'; have m' := V.dot' hu hv hs n V' n'; have k' := U.dot' hu hv hs n U' n'
  have l2 := X.dots hu hv hs n X' n' X2 n2; have m2 := V.dots hu hv hs n V' n' V2 n2; have k2 := U.dots hu hv hs n U' n' U2 n2
  exact ⟨Tsc hu hv hs (Tadd hu hv hs (n.dot hu hv hs n2) (n'.dot hu hv hs n')) 2 0,
    Tadd hu hv hs (Td6 hu hv hs E2 l E l2 (Tneg hu hv hs F2) m (Tneg hu hv hs F) m2 G2 k G' k2) (Tsc hu hv hs (Td3 hu hv hs E' l' (Tneg hu hv hs F') m' G1 k') 2 0)⟩
theorem gm0R {s : G} {t : α} (hs' : E3 u v σ s t) {c : T3 F} {d : T3 α} (h : TR u v c d) : E3 u v σ (gm0 (A := G) s c).1 (gm0 t d).1 ∧ E3 u v σ (gm0 (A := G) s c).2 (gm0 t d).2 := by
  obtain ⟨⟨a, b, U, V, X⟩, _⟩ := v5R hu hv hs (pwR hu hv hs hs') h
  have n := a.crs hu hv hs b
  exact ⟨n.dot hu hv hs n, Td3 hu hv hs (a.dot hu hv hs a) (X.dot hu hv hs n) (Tneg hu hv hs (Tsc hu hv hs (a.dot hu hv hs b) 2 0)) (V.dot hu hv hs n) (b.dot hu hv hs b) (U.dot hu hv hs n)⟩
theorem pt3R {t : GM G} {t' : GM α} (h : GMR u v σ t t') {r : G × G} {r' : α × α} (h1 : E3 u v σ r.1 r'.1) (h2 : E3 u v σ r.2 r'.2) {p : G} {q : α} (hp : E3 u v σ p q) :
    E3 u v σ (pt3 t r p).1 (pt3 t' r' q).1 ∧ E3 u v σ (pt3 t r p).2.1 (pt3 t' r' q).2.1 ∧ E3 u v σ (pt3 t r p).2.2 (pt3 t' r' q).2.2 := by
  obtain ⟨_, k2, k3, k4⟩ := h
  have p2 := Tmul hu hv hs hp hp; have n0 := Tmul hu hv hs k3 p2; have n1 := Tmul hu hv hs k4 p2; have n2 := Tmul hu hv hs h2 p2
  have g1 := Tmul hu hv hs k2 p2; have g2 := Tmul hu hv hs h1 p2; have n00 := Tmul hu hv hs n0 n0
  exact ⟨Tmul hu hv hs hp (Tsc hu hv hs (Td2 hu hv hs n1 n1 n0 n2) 2 0),
    Tmul hu hv hs hp (Td2 hu hv hs (Tmul hu hv hs n0 n1) (Tsc hu hv hs g1 (-10) 0) n00 (Tsc hu hv hs g2 (-5) 1)),
    Tmul hu hv hs hp (Tsc hu hv hs (Tmul hu hv hs n00 (Tmul hu hv hs g1 g1)) 35 2)⟩
theorem part0R {M p : G} {x q : α} (h : E3 u v σ M x) (hp : E3 u v σ p q) : E3 u v σ (part0 (A := G) M p) (part0 x q) := by
  have n := Tmul hu hv hs h (Tmul hu hv hs hp hp); exact Tmul hu hv hs hp (Tmul hu hv hs n n)
end
end Cert
end
section
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
theorem W_d2 {rt : α → α} (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1) {M g M1 g1 : α → α} {M2 g2 σ : α}
    (hM : HasD M (M1 σ) σ) (hg : HasD g (g1 σ) σ) (hM1 : HasD M1 M2 σ) (hg1 : HasD g1 g2 σ) (h0 : 0 < g σ) :
    HasD (fun t => Wi 1 (M t) (M1 t) 0 (g1 t) 0 (rt (g t)) (g t)⁻¹) (Wi 2 (M σ) (M1 σ) M2 (g1 σ) g2 (rt (g σ)) (g σ)⁻¹) σ := by
  have hy := hg.rt hrt h0
  have hi := hg.inv (by grind)
  have a := ((hM.mul hM1).mul hy).smul 2
  have b := ((((hM.mul hM).mul hy).mul hg1).mul hi).smul (5 / 2)
  refine (a.sub b).congr (fun t => ?_) ?_
  · unfold Wi; rw [ite_eq_right (by decide), ite_eq_left (by decide)]; grind
  · unfold Wi; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    generalize rt (g σ) = y; generalize (g σ)⁻¹ = I; generalize g σ = G; generalize M σ = m; generalize M1 σ = m1; generalize g1 σ = n1
    grind
theorem Wi2 (M M1 M2 g1 g2 y I : α) : Wi 2 M M1 M2 g1 g2 y I =
    2 * (M1 * M1 + M * M2) * y - 10 * M * M1 * y * g1 * I - 5 / 2 * (M * M) * y * g2 * I + 35 / 4 * (M * M) * y * (g1 * g1) * (I * I) := by
  unfold Wi; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
section
theorem e6D2 (s b c d e g : α) : HasD (fun s => b * (((1:Int):α) * P 0) + c * (s * ((2:Int):α) * P 0) + d * (s * s * ((3:Int):α) * P 0) + e * (s * s * s * ((4:Int):α) * P 0) + g * (s * s * (s * s) * ((5:Int):α) * P 0))
    (c * (((2:Int):α) * P 0) + d * (s * ((6:Int):α) * P 0) + e * (s * s * ((12:Int):α) * P 0) + g * (s * s * s * ((20:Int):α) * P 0)) s := by
  have st : ∀ (x : α) {f : α → α} {f' : α}, HasD f f' s → HasD (fun t => x + t * f t) (0 + (1 * f s + s * f')) s := fun x f f' h => (HasD.cst x s).add ((HasD.id s).mul h)
  have := st b (st (2*c) (st (3*d) (st (4*e) (st (5*g) (HasD.cst 0 s)))))
  refine this.congr (fun t => ?_) ?_ <;>
  · simp only [c1', c2, P_zero, show ((3:Int):α) = 3 from Ring.intCast_ofNat 3, show ((4:Int):α) = 4 from Ring.intCast_ofNat 4, show ((5:Int):α) = 5 from Ring.intCast_ofNat 5,
      show ((6:Int):α) = 6 from Ring.intCast_ofNat 6, show ((12:Int):α) = 12 from Ring.intCast_ofNat 12, show ((20:Int):α) = 20 from Ring.intCast_ofNat 20]; grind
end
attribute [local instance] arA
theorem ev6s_D (s : α) (f : D5 α → α) {l : List (D5 α)} (h : Six l) : HasD (fun s => ev6' (pws s) f l) (ev6s (pws s) f l) s := by
  obtain ⟨a, b, c, d, e, g, rfl⟩ := h
  exact (e6D2 s (f b) (f c) (f d) (f e) (f g)).congr (fun t => rfl) rfl
theorem vecs_D (s : α) (f : D5 α → α) {q : T3 α} (h : Six3 q) : VD (fun s => vec' (pws s) f q) (vecs (pws s) f q) s :=
  ⟨ev6s_D s f h.h1, ev6s_D s f h.h2, ev6s_D s f h.h3⟩
theorem scD2 (x : α) : Ar.sc x 2 0 = 2 * x := dbl2 x
/-- the derivative of a·b' + a'·b -/
theorem VD.dot2 {a b a' b' : α → V3 α} {a2 b2 : V3 α} {s : α} (h : VD a (a' s) s) (k : VD b (b' s) s) (h' : VD a' a2 s) (k' : VD b' b2 s) :
    HasD (fun t => Cert.dot' (a t) (b t) (a' t) (b' t)) (dots (a s) (b s) (a' s) (b' s) a2 b2) s := by
  obtain ⟨h1, h2, h3⟩ := h; obtain ⟨k1, k2, k3⟩ := k; obtain ⟨i1, i2, i3⟩ := h'; obtain ⟨j1, j2, j3⟩ := k'
  refine ((((((h1.mul j1).add (h2.mul j2)).add (h3.mul j3)).add (i1.mul k1)).add (i2.mul k2)).add (i3.mul k3)).congr (fun _ => rfl) ?_
  show _ + Ar.sc _ 2 0 = _
  rw [scD2]
  show (a s).x * b2.x + (a s).y * b2.y + (a s).z * b2.z + a2.x * (b s).x + a2.y * (b s).y + a2.z * (b s).z + 2 * ((a' s).x * (b' s).x + (a' s).y * (b' s).y + (a' s).z * (b' s).z) = _
  grind
theorem VD.crs2 {a b a' b' : α → V3 α} {a2 b2 : V3 α} {s : α} (h : VD a (a' s) s) (k : VD b (b' s) s) (h' : VD a' a2 s) (k' : VD b' b2 s) :
    VD (fun t => Cert.crs' (a t) (b t) (a' t) (b' t)) (crss (a s) (b s) (a' s) (b' s) a2 b2) s := by
  obtain ⟨h1, h2, h3⟩ := h; obtain ⟨k1, k2, k3⟩ := k; obtain ⟨i1, i2, i3⟩ := h'; obtain ⟨j1, j2, j3⟩ := k'
  have K : ∀ {p q r t p' q' r' t' : α → α} {p2 q2 r2 t2 : α}, HasD p (p' s) s → HasD q (q' s) s → HasD r (r' s) s → HasD t (t' s) s →
      HasD p' p2 s → HasD q' q2 s → HasD r' r2 s → HasD t' t2 s →
      HasD (fun x => p x * q' x + -r x * t' x + p' x * q x + -r' x * t x)
        (p s * q2 + -r s * t2 + p2 * q s + -r2 * t s + p' s * ((2:Int):α) * P 0 * q' s + -(r' s * ((2:Int):α) * P 0) * t' s) s := fun a b c d e f g h =>
    ((((a.mul f).add (c.neg.mul h)).add (e.mul b)).add (g.neg.mul d)).congr (fun _ => rfl) (by rw [dbl2, dbl2]; grind)
  exact ⟨K h2 k3 h3 k2 i2 j3 i3 j2, K h3 k1 h1 k3 i3 j1 i1 j3, K h1 k2 h2 k1 i1 j2 i2 j1⟩
/-- the derivative of 2 a·a' -/
theorem VD.sq2 {a a' : α → V3 α} {a2 : V3 α} {s : α} (h : VD a (a' s) s) (h' : VD a' a2 s) :
    HasD (fun t => Ar.sc (Cert.dot (a t) (a' t)) 2 0) (Ar.sc (Cert.dot (a s) a2 + Cert.dot (a' s) (a' s)) 2 0) s := by
  refine ((h.dot h').smul 2).congr (fun t => scD2 _) ?_
  rw [scD2]
  show 2 * ((a s).x * a2.x + (a s).y * a2.y + (a s).z * a2.z + ((a' s).x * (a' s).x + (a' s).y * (a' s).y + (a' s).z * (a' s).z)) =
    2 * ((a s).x * a2.x + (a s).y * a2.y + (a s).z * a2.z + (a' s).x * (a' s).x + (a' s).y * (a' s).y + (a' s).z * (a' s).z)
  grind
theorem gms_D (s : α) {q : T3 α} (h : Six3 q) : HasD (fun t => (gm t q).g') (gms s q).1 s ∧ HasD (fun t => (gm t q).M') (gms s q).2 s := by
  have a := vec_D s D5.x h; have b := vec_D s D5.y h; have w := vec_D s D5.yy h; have v := vec_D s D5.xy h; have u := vec_D s D5.xx h
  have a' := vecs_D s D5.x h; have b' := vecs_D s D5.y h; have w' := vecs_D s D5.yy h; have v' := vecs_D s D5.xy h; have u' := vecs_D s D5.xx h
  have n := a.crs b
  have n' := VD.crs2 (a' := fun t => vec' (pws t) D5.x q) (b' := fun t => vec' (pws t) D5.y q) a b a' b'
  refine ⟨VD.sq2 (a' := fun t => crs' (vec (pws t) D5.x q) (vec (pws t) D5.y q) (vec' (pws t) D5.x q) (vec' (pws t) D5.y q)) n n', ?_⟩
  have E := (a.dot a).congr (fun _ => rfl) (dot_self' _ _).symm; have G := (b.dot b).congr (fun _ => rfl) (dot_self' _ _).symm
  have F := ((a.dot b).smul 2).congr (fun t => scD2 _) (scD2 _)
  have l := w.dot n; have m := v.dot n; have k := u.dot n
  have E' := VD.sq2 (a' := fun t => vec' (pws t) D5.x q) a a'; have G' := VD.sq2 (a' := fun t => vec' (pws t) D5.y q) b b'
  have F' := ((VD.dot2 (a' := fun t => vec' (pws t) D5.x q) (b' := fun t => vec' (pws t) D5.y q) a b a' b').smul 2).congr (fun t => scD2 _) (scD2 _)
  have l' := VD.dot2 (a' := fun t => vec' (pws t) D5.yy q) (b' := fun t => crs' (vec (pws t) D5.x q) (vec (pws t) D5.y q) (vec' (pws t) D5.x q) (vec' (pws t) D5.y q)) w n w' n'
  have m' := VD.dot2 (a' := fun t => vec' (pws t) D5.xy q) (b' := fun t => crs' (vec (pws t) D5.x q) (vec (pws t) D5.y q) (vec' (pws t) D5.x q) (vec' (pws t) D5.y q)) v n v' n'
  have k' := VD.dot2 (a' := fun t => vec' (pws t) D5.xx q) (b' := fun t => crs' (vec (pws t) D5.x q) (vec (pws t) D5.y q) (vec' (pws t) D5.x q) (vec' (pws t) D5.y q)) u n u' n'
  have K : ∀ {e l f m g k e' l' f' m' g' k' : α → α} {e2 l2 f2 m2 g2 k2 : α}, HasD e (e' s) s → HasD l (l' s) s → HasD f (f' s) s → HasD m (m' s) s → HasD g (g' s) s → HasD k (k' s) s →
      HasD e' e2 s → HasD l' l2 s → HasD f' f2 s → HasD m' m2 s → HasD g' g2 s → HasD k' k2 s →
      HasD (fun t => e' t * l t + e t * l' t + -f' t * m t + -f t * m' t + g' t * k t + g t * k' t)
        (m2F (e s) (l s) (f s) (m s) (g s) (k s) (e' s) (l' s) (f' s) (m' s) (g' s) (k' s) e2 l2 f2 m2 g2 k2) s := fun {e l f m g k e' l' f' m' g' k' e2 l2 f2 m2 g2 k2} c1 c2 c3 c4 c5 c6 d1 d2 d3 d4 d5 d6 =>
    ((((((d1.mul c2).add (c1.mul d2)).add (d3.neg.mul c4)).add (c3.neg.mul d4)).add (d5.mul c6)).add (c5.mul d6)).congr (fun _ => rfl) (by
      unfold m2F; rw [scD2]
      show e2 * l s + e s * l2 + -f2 * m s + -f s * m2 + g2 * k s + g s * k2 + 2 * (e' s * l' s + -f' s * m' s + g' s * k' s) = _
      grind)
  exact K E l F m G k E' l' F' m' G' k'
end Cert
end
section
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v σ : α}
theorem okP_some {kx ky : Nat} {p : F} {d m : Nat} (h : okP kx ky p d m = true) :
    p.m < 2 ^ 114 ∧ d < 2 ^ 38 ∧ (p.m : Int) < 2 * F.c0 L3 p ∧ m < 2 ^ 114 ∧ kx + ky ≤ 20 := by
  unfold okP at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h
  exact ⟨by rw [← Nat.blt_eq]; exact a1, by rw [← Nat.blt_eq]; exact a2, a3, by rw [← Nat.blt_eq]; exact a4, Nat.le_of_ble_eq_true a5⟩
theorem bif_some {β : Type} {b : Bool} {x o : β} (h : (bif b then some x else none) = some o) : b = true ∧ x = o := by
  cases b with
  | true => cases h; exact ⟨rfl, rfl⟩
  | false => cases h
/-- a guess p that passes the checks gives g > 0, and y = g^(-5/2), 1/g in terms of p -/
theorem root_pt (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1) {g p : F} {x q : α} (hg : E3 u v σ g x) (hp : E3 u v σ p q) (he : p.e = 0)
    (h0 : p.m < 2 ^ 114) (h1 : F.sup (dfc (A := G) g p) < 2 ^ 38) (h2 : (p.m : Int) < 2 * F.c0 L3 p) :
    0 < x ∧ ∀ y, 0 < y → y ^ 2 * x ^ 5 = 1 → ∃ θ w, y = q * q * (q * q) * q * θ ∧ x⁻¹ = q * q * w ∧
      ∀ j, Bd (wp θ w j - 1) (P 40 * (kapp ((F.sup (dfc (A := G) g p) : Nat) : Int) (2 + j) : α)) := by
  have W3 := (wt3 hu hv hs).b
  have pq := q40 (α := α)
  have up : ∀ {f : F} {x : α}, E3 u v σ f x → f.m < 2 ^ 114 → Bd x (P 40 * ((F.sup f : Int) : α)) := fun {f x} h hm => by
    have := (Enc.sup W3 h hm).scale (Pn (α := α) 40)
    rw [show P 40 * (QQ * x) = (P 40 * QQ) * x by grind, pq, show 1 * x = x by grind] at this; exact this
  have q0 := pos_ok hu hv hs hp he h0 h2
  have D0 := dfcR hu hv hs hg hp
  generalize dfc (A := G) g p = df at *
  have D := up D0 (by have : df.m + df.e < 2 ^ 38 := h1; omega)
  have De : @dfc α arA x q = 1 - x * (q * q) := by
    show ((1:Int):α) * P 0 - _ = _; rw [c1', P_zero]; show (1:α) * 1 - x * (q * q) = _; grind
  rw [De] at D
  generalize F.sup df = d at *
  have hlt : P 40 * (((d : Nat) : Int) : α) < 1 := by
    have := cast_lt (α := α) (show ((d:Nat):Int) < ((2 ^ 40 : Nat) : Int) by omega)
    have := OrderedRing.mul_lt_mul_of_pos_left this (P_pos (α := α) 40)
    change _ < P 40 * QQ at this; rwa [pq] at this
  have hc : 1 ≤ P 40 * ((2 ^ 80 / (2 ^ 40 - (d:Int)) + 1 : Int) : α) * (1 - P 40 * (((d:Nat):Int) : α)) := by
    have := recip (α := α) (m := 2 ^ 40 - (d:Int)) (by omega)
    rw [Ring.intCast_sub _ (d:Int)] at this
    have p40' := p40 (α := α)
    rw [show P 40 * (((2 ^ 40 : Int) : α) - (((d:Nat):Int) : α)) = 1 - P 40 * (((d:Nat):Int) : α) by grind] at this; exact this
  have hnn : 0 ≤ 2 ^ 80 / (2 ^ 40 - (d:Int)) + 1 := by have := Int.ediv_nonneg (a := 2 ^ 80) (b := 2 ^ 40 - (d:Int)) (by decide) (by omega); omega
  refine ⟨(g_pos D hlt).1, fun y y0 y5 => ?_⟩
  obtain ⟨_, θ, W, e1, e2, b1, b2⟩ := root_rel q0 D hlt hc y0 y5
  exact ⟨θ, W, e1, e2, fun j => (wp_bd b1 b2 j).mono (kapp_sound hnn (2 + j))⟩
theorem up3 (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1) {f : F} {x : α} (h : E3 u v σ f x) (hm : f.m < 2 ^ 114) : Bd x (P 40 * ((F.sup f : Int) : α)) := by
  have := (Enc.sup (wt3 hu hv hs).b h hm).scale (Pn (α := α) 40)
  rw [show P 40 * (QQ * x) = (P 40 * QQ) * x by grind, q40, show 1 * x = x by grind] at this; exact this
theorem s35 (x : α) : x * ((35:Int):α) * P 2 = 35 / 4 * x := by rw [show ((35:Int):α) = 35 from Ring.intCast_ofNat 35, P2]; grind
theorem s10 (x : α) : x * ((-10:Int):α) * P 0 = -10 * x := by rw [Ring.intCast_neg, show ((10:Int):α) = 10 from Ring.intCast_ofNat 10, P_zero]; grind
/-- second derivative -/
theorem cellS_pt (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1) {t : GM G} {t' : GM α} (R : GMR u v σ t t') {r : G × G} {r' : α × α} (r1 : E3 u v σ r.1 r'.1) (r2 : E3 u v σ r.2 r'.2)
    {p : F} {q : α} (hp : E3 u v σ p q) (he : p.e = 0)
    (h0 : p.m < 2 ^ 114) (h1 : F.sup (dfc (A := G) t.g p) < 2 ^ 38) (h2 : (p.m : Int) < 2 * F.c0 L3 p)
    (h3 : (pt3 (A := G) t r p).1.m + (pt3 (A := G) t r p).2.1.m + (pt3 (A := G) t r p).2.2.m < 2 ^ 114) :
    0 < t'.g ∧ ∀ y, 0 < y → y ^ 2 * t'.g ^ 5 = 1 →
      Bd (Wi 2 t'.M t'.M' r'.2 t'.g' r'.1 y t'.g⁻¹ - (@Ar.toAdd α arA).add ((@Ar.toAdd α arA).add (@pt3 α arA t' r' q).1 (@pt3 α arA t' r' q).2.1) (@pt3 α arA t' r' q).2.2)
        (P 40 * ((upI (F.sup (pt3 (A := G) t r p).1) (kapp (F.sup (dfc (A := G) t.g p)) 2) + upI (F.sup (pt3 (A := G) t r p).2.1) (kapp (F.sup (dfc (A := G) t.g p)) 3) +
          upI (F.sup (pt3 (A := G) t r p).2.2) (kapp (F.sup (dfc (A := G) t.g p)) 4) : Int) : α)) := by
  obtain ⟨g0, H⟩ := root_pt hu hv hs R.h1 hp he h0 h1 h2
  have PR := pt3R hu hv hs R r1 r2 hp
  generalize F.sup (dfc (A := G) t.g p) = d at *
  generalize pt3 (A := G) t r p = X at *
  have B1 := up3 hu hv hs PR.1 (by omega); have B2 := up3 hu hv hs PR.2.1 (by omega); have B3 := up3 hu hv hs PR.2.2 (by omega)
  refine ⟨g0, fun y y0 y5 => ?_⟩
  obtain ⟨θ, W, e1, e2, w⟩ := H y y0 y5
  have A := (((B1.mul (w 0)).mono (upI_le _ _)).add ((B2.mul (w 1)).mono (upI_le _ _))).add ((B3.mul (w 2)).mono (upI_le _ _))
  have v1 : (@pt3 α arA t' r' q).1 = 2 * (t'.M' * t'.M' + t'.M * r'.2) * (q * q * (q * q) * q) := by
    show q * ((t'.M' * (q * q) * (t'.M' * (q * q)) + t'.M * (q * q) * (r'.2 * (q * q))) * ((2:Int):α) * P 0) = _; rw [dbl2]; grind
  have v2 : (@pt3 α arA t' r' q).2.1 = (-10 * (t'.M * t'.M' * t'.g') - 5 / 2 * (t'.M * t'.M * r'.1)) * (q * q * (q * q) * q) * (q * q) := by
    show q * (t'.M * (q * q) * (t'.M' * (q * q)) * (t'.g' * (q * q) * ((-10:Int):α) * P 0) + t'.M * (q * q) * (t'.M * (q * q)) * (r'.1 * (q * q) * ((-5:Int):α) * P 1)) = _; rw [m52, s10]; grind
  have v3 : (@pt3 α arA t' r' q).2.2 = 35 / 4 * (t'.M * t'.M) * (t'.g' * t'.g') * (q * q * (q * q) * q) * (q * q * (q * q)) := by
    show q * (t'.M * (q * q) * (t'.M * (q * q)) * (t'.g' * (q * q) * (t'.g' * (q * q))) * ((35:Int):α) * P 2) = _; rw [s35]; grind
  have key : Wi 2 t'.M t'.M' r'.2 t'.g' r'.1 y t'.g⁻¹ - ((@pt3 α arA t' r' q).1 + (@pt3 α arA t' r' q).2.1 + (@pt3 α arA t' r' q).2.2) =
      (@pt3 α arA t' r' q).1 * (wp θ W 0 - 1) + (@pt3 α arA t' r' q).2.1 * (wp θ W 1 - 1) + (@pt3 α arA t' r' q).2.2 * (wp θ W 2 - 1) := by
    rw [Wi2, e1, e2, v1, v2, v3]; unfold wp wp wp; grind
  show Bd (_ - ((@pt3 α arA t' r' q).1 + (@pt3 α arA t' r' q).2.1 + (@pt3 α arA t' r' q).2.2)) _
  rw [key, Ring.intCast_add, Ring.intCast_add]
  exact A.mono (by grind)
/-- the energy itself -/
theorem cellZ_pt (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1) {t : G × G} {t' : α × α} (r1 : E3 u v σ t.1 t'.1) (r2 : E3 u v σ t.2 t'.2)
    {p : F} {q : α} (hp : E3 u v σ p q) (he : p.e = 0)
    (h0 : p.m < 2 ^ 114) (h1 : F.sup (dfc (A := G) t.1 p) < 2 ^ 38) (h2 : (p.m : Int) < 2 * F.c0 L3 p)
    (h3 : (part0 (A := G) t.2 p).m < 2 ^ 114) :
    0 < t'.1 ∧ ∀ y, 0 < y → y ^ 2 * t'.1 ^ 5 = 1 →
      Bd (t'.2 * t'.2 * y - @part0 α arA t'.2 q) (P 40 * ((upI (F.sup (part0 (A := G) t.2 p)) (kapp (F.sup (dfc (A := G) t.1 p)) 2) : Int) : α)) := by
  obtain ⟨g0, H⟩ := root_pt hu hv hs r1 hp he h0 h1 h2
  have PR := part0R hu hv hs r2 hp
  generalize F.sup (dfc (A := G) t.1 p) = d at *
  generalize part0 (A := G) t.2 p = X at *
  have B1 := up3 hu hv hs PR h3
  refine ⟨g0, fun y y0 y5 => ?_⟩
  obtain ⟨θ, W, e1, e2, w⟩ := H y y0 y5
  have A := (B1.mul (w 0)).mono (upI_le _ _)
  have v1 : @part0 α arA t'.2 q = t'.2 * t'.2 * (q * q * (q * q) * q) := by
    show q * (t'.2 * (q * q) * (t'.2 * (q * q))) = _; grind
  rw [show t'.2 * t'.2 * y - @part0 α arA t'.2 q = @part0 α arA t'.2 q * (wp θ W 0 - 1) by rw [e1, v1]; unfold wp; grind]
  exact A
section
variable {K : (α → α → α) → Prop} {J : (α → α → α) → α} (hJ : IsInt K J) (hs : Bd σ 1)
include hJ hs
/-- from a bound at every point to the integral over the patch -/
theorem core_int {c : Cell} {tot : F} {U : Int} (c4 : tot.m < 2 ^ 114) (c5 : c.kx + c.ky ≤ 20) {Φ : α → α → α} (hK : K (fun u v => Φ (cX c u) (cY c v)))
    (B : ∀ u v : α, Bd u 1 → Bd v 1 → ∃ Z : α, E3 u v σ tot Z ∧ Bd (Φ (cX c u) (cY c v) - Z) (P 40 * (U : α))) : OutOK σ (outE c.kx c.ky tot U) (cInt J Φ c) := by
  have b0 : Bd (0:α) 1 := Bd.zero.mono OrderedRing.zero_le_one
  obtain ⟨a0, A0⟩ : ∃ a0, Rp kp3 755 tot a0 := by
    obtain ⟨Z, X, _⟩ := B 0 0 b0 b0; obtain ⟨a0, A0, _⟩ := X c4; exact ⟨a0, A0⟩
  have I := int_bd hJ (σ := σ) hK (a := a0) (E := (U : α) + nc tot.e) (fun u v hu hv => by
    obtain ⟨Z, X, H⟩ := B u v hu hv
    obtain ⟨a1, A1, H1⟩ := X c4
    rw [rp_uniq A0 A1 c4]
    have H2 := H.scale (lle (QQ_pos (α := α)))
    have q := q40 (α := α)
    rw [show QQ * (P 40 * (U : α)) = (P 40 * QQ) * (U : α) by grind, q] at H2
    have := H2.add H1
    exact Bd.mono (by rw [show ∀ x y w q : α, q * x - w = q * (x - y) + (q * y - w) by intros; grind]; exact this) (by grind))
  have KK := intK_eq A0 c4 σ
  simp only at KK
  obtain ⟨T, eT⟩ : ∃ T : Nat, T = (tot.c + (L3.H : Nat)).toNat := ⟨_, rfl⟩
  obtain ⟨z, ez⟩ : ∃ z : Int, z = 2 ^ (20 - (c.kx + c.ky)) := ⟨_, rfl⟩
  rw [← eT] at KK
  have eo : outE c.kx c.ky tot U = ⟨intK T 0 * z, intK T 169 * z, intK T 338 * z, intK T 507 * z, intK T 676 * z, (U + tot.e) * 1260 * z⟩ := by rw [eT, ez]; rfl
  rw [eo]
  unfold OutOK cInt; simp only
  have ep : (2:α) ^ 20 * P ((c.kx : Int) + c.ky) = (z : α) := by
    rw [ez, cast_two_pow, ← Int.natCast_add]; exact ep_ok c5
  generalize evl (mm σ) 0 a0 = V at *
  have zn : (0:α) ≤ (z : α) := by rw [ez]; exact castnn (Int.le_of_lt (Int.pow_pos (by decide)))
  have S := I.scale (mul_nn (show (0:α) ≤ 315 by have := OrderedRing.zero_lt_one (R := α); grind) zn)
  simp only [Ring.intCast_mul, Ring.intCast_add]
  rw [show ((1260:Int):α) = 1260 from Ring.intCast_ofNat 1260]
  exact fin_ok S ep KK
end
end Cert
end
