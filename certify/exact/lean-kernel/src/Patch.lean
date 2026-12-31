/- One patch: the answer of the program encloses the integral, and the surface has no crease there. -/
import Calculus
section
open Lean Lean.Grind Std Spec
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v σ s : α}
/-! ## the program encloses the exact formulas -/
section
attribute [local instance] arA
attribute [local irreducible] F.add F.sub F.neg F.sc G.sc F.cst E3 t1 t2 t3 t4 t6
theorem Tcst (n j : Int) : E3 u v σ (@Ar.cst G _ n j) (Ar.cst n j : α) := E3.cst n j
theorem Tzr : E3 u v σ (@zr G _) (zr : α) := Tcst 0 0
structure WR (u v σ : α) (a : V3 G) (b : V3 α) : Prop where
  h1 : E3 u v σ a.x b.x
  h2 : E3 u v σ a.y b.y
  h3 : E3 u v σ a.z b.z
/-- one step for goals built from enclosures in the context; `relG` also knows the vector operations -/
macro "rel1" : tactic => `(tactic| first
  | assumption | exact Tzr | apply Tcst | apply Tadd | apply Tmul | apply Tneg | apply Tsc | apply Td2 | apply Td3 | apply Td4 | apply Td6 | apply Ts1)
variable (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1)
include hu hv hs
theorem WR.dot {a b : V3 G} {x y : V3 α} (h : WR u v σ a x) (k : WR u v σ b y) : E3 u v σ (Cert.dot (A := G) a b) (Cert.dot x y) := by
  cases h; cases k; unfold Cert.dot; repeat rel1
theorem WR.dot' {a b a' b' : V3 G} {x y x' y' : V3 α} (h : WR u v σ a x) (k : WR u v σ b y) (h' : WR u v σ a' x') (k' : WR u v σ b' y') :
    E3 u v σ (Cert.dot' (A := G) a b a' b') (Cert.dot' x y x' y') := by
  cases h; cases k; cases h'; cases k'; unfold Cert.dot'; repeat rel1
theorem WR.crs {a b : V3 G} {x y : V3 α} (h : WR u v σ a x) (k : WR u v σ b y) : WR u v σ (Cert.crs (A := G) a b) (Cert.crs x y) := by
  cases h; cases k; constructor <;> unfold Cert.crs <;> repeat rel1
theorem WR.crs' {a b a' b' : V3 G} {x y x' y' : V3 α} (h : WR u v σ a x) (k : WR u v σ b y) (h' : WR u v σ a' x') (k' : WR u v σ b' y') :
    WR u v σ (Cert.crs' (A := G) a b a' b') (Cert.crs' x y x' y') := by
  cases h; cases k; cases h'; cases k'; constructor <;> unfold Cert.crs' <;> repeat rel1
theorem WR.crss {a b a' b' a2 b2 : V3 G} {x y x' y' x2 y2 : V3 α} (h : WR u v σ a x) (k : WR u v σ b y) (h' : WR u v σ a' x') (k' : WR u v σ b' y')
    (h2 : WR u v σ a2 x2) (k2 : WR u v σ b2 y2) : WR u v σ (Cert.crss (A := G) a b a' b' a2 b2) (Cert.crss x y x' y' x2 y2) := by
  cases h; cases k; cases h'; cases k'; cases h2; cases k2; constructor <;> unfold Cert.crss <;> repeat rel1
/-- the coordinate polynomials and their derivatives in s -/
theorem ev4R {x : G} (hx : E3 u v σ x s) {fF : D5 F → F} {fα : D5 α → α} (hf : Sel fF fα) {l : List (D5 F)} {m : List (D5 α)} (h : LL (DR u v) l m) :
    E3 u v σ (ev4 (A := G) (pws x) fF l) (ev4 (pws s) fα m) ∧ E3 u v σ (ev4' (A := G) (pws x) fF l) (ev4' (pws s) fα m) ∧
      E3 u v σ (ev4s (A := G) (pws x) fF l) (ev4s (pws s) fα m) := by
  have S : ∀ {a b}, DR u v a b → E3 u v σ (fF a) (fα b) := fun h => (hf _ _ _ _ h).to3 σ
  rcases h with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
  case cons.cons.cons.cons.nil =>
    have := S a; have := S b; have := S c; have := S d
    refine ⟨?_, ?_, ?_⟩ <;> unfold pws <;> simp only [ev4, ev4', ev4s] <;> repeat rel1
  all_goals exact ⟨Tzr, Tzr, Tzr⟩
theorem vecR {x : G} (hx : E3 u v σ x s) {fF : D5 F → F} {fα : D5 α → α} (hf : Sel fF fα) {c : T3 F} {d : T3 α} (h : TR u v c d) :
    WR u v σ (vec (A := G) (pws x) fF c) (vec (pws s) fα d) ∧ WR u v σ (vec' (A := G) (pws x) fF c) (vec' (pws s) fα d) ∧
      WR u v σ (vecs (A := G) (pws x) fF c) (vecs (pws s) fα d) := by
  obtain ⟨a, a', a2⟩ := ev4R hu hv hs hx hf h.h1; obtain ⟨b, b', b2⟩ := ev4R hu hv hs hx hf h.h2; obtain ⟨c, c', c2⟩ := ev4R hu hv hs hx hf h.h3
  exact ⟨⟨a, b, c⟩, ⟨a', b', c'⟩, ⟨a2, b2, c2⟩⟩
macro "relG" : tactic => `(tactic| repeat first | apply WR.dot | apply WR.dot' | apply WR.crs | apply WR.crs' | apply WR.crss | rel1)
structure GMR (u v σ : α) (a : GM G) (r : G × G) (b : GM α) (q : α × α) : Prop where
  g : E3 u v σ a.g b.g
  g' : E3 u v σ a.g' b.g'
  M : E3 u v σ a.M b.M
  M' : E3 u v σ a.M' b.M'
  g2 : E3 u v σ r.1 q.1
  M2 : E3 u v σ r.2 q.2
theorem gmR {x : G} (hx : E3 u v σ x s) {c : T3 F} {d : T3 α} (h : TR u v c d) : GMR u v σ (gm (A := G) x c) (gms (A := G) x c) (gm s d) (gms s d) := by
  obtain ⟨_, _, _⟩ := vecR hu hv hs hx sx h; obtain ⟨_, _, _⟩ := vecR hu hv hs hx sy h
  obtain ⟨_, _, _⟩ := vecR hu hv hs hx sxx h; obtain ⟨_, _, _⟩ := vecR hu hv hs hx sxy h; obtain ⟨_, _, _⟩ := vecR hu hv hs hx syy h
  constructor <;> dsimp only [gm, gms, gmsP, gmsV, gmsF, gsF, m2N, m2F, dots, v5, v5', v5s] <;> relG
theorem dfcR {g p : G} {x q : α} (h : E3 u v σ g x) (hp : E3 u v σ p q) : E3 u v σ (dfc (A := G) g p) (dfc x q) := by unfold dfc; relG
theorem part0R {M p : G} {x q : α} (h : E3 u v σ M x) (hp : E3 u v σ p q) : E3 u v σ (part0 (A := G) M p) (part0 x q) := by unfold part0 p0F; relG
theorem pt3R {t : GM G} {t' : GM α} {r : G × G} {r' : α × α} (h : GMR u v σ t r t' r') {p : G} {q : α} (hp : E3 u v σ p q) :
    E3 u v σ (pt3 t r p).1 (pt3 t' r' q).1 ∧ E3 u v σ (pt3 t r p).2.1 (pt3 t' r' q).2.1 ∧ E3 u v σ (pt3 t r p).2.2 (pt3 t' r' q).2.2 := by
  cases h; refine ⟨?_, ?_, ?_⟩ <;> dsimp only [pt3, pt3', pq3] <;> relG
end
/-! ## the exact formulas are the derivatives in s -/
/-- the operations of `Ar α` are those of the field -/
theorem ar2 (a b c d : α) : @Ar.d2 α arA a b c d = a * b + c * d := rfl
theorem ar3 (a b c d e f : α) : @Ar.d3 α arA a b c d e f = a * b + c * d + e * f := rfl
theorem ar4 (a b c d e f g h : α) : @Ar.d4 α arA a b c d e f g h = a * b + c * d + e * f + g * h := rfl
theorem ar6 (a b c d e f g h i j k l : α) : @Ar.d6 α arA a b c d e f g h i j k l = a * b + c * d + e * f + g * h + i * j + k * l := rfl
theorem arS (x : α) (k j : Int) : @Ar.sc α arA x k j = x * k * P j := rfl
theorem arC (n : Int) : @Ar.cst α arA n 0 = n := by show _ * P 0 = _; rw [P_zero]; grind
/-- f' and f2 are the first two derivatives of f -/
def D2 (f f' f2 : α → α) : Prop := ∀ t, HasD f (f' t) t ∧ HasD f' (f2 t) t
section
variable {f f' f2 g g' g2 : α → α} (h : D2 f f' f2) (k : D2 g g' g2)
include h
theorem D2.congr {F F' F2 : α → α} (e : ∀ t, F t = f t ∧ F' t = f' t ∧ F2 t = f2 t) : D2 F F' F2 := fun t =>
  ⟨(h t).1.congr (fun t => (e t).1) (e t).2.1, (h t).2.congr (fun t => (e t).2.1) (e t).2.2⟩
theorem D2.smul (c : α) : D2 (fun t => c * f t) (fun t => c * f' t) (fun t => c * f2 t) := fun t => ⟨(h t).1.smul c, (h t).2.smul c⟩
include k
theorem D2.add : D2 (fun t => f t + g t) (fun t => f' t + g' t) (fun t => f2 t + g2 t) := fun t => ⟨(h t).1.add (k t).1, (h t).2.add (k t).2⟩
theorem D2.mul : D2 (fun t => f t * g t) (fun t => f' t * g t + f t * g' t) (fun t => f2 t * g t + 2 * (f' t * g' t) + f t * g2 t) := fun t =>
  ⟨(h t).1.mul (k t).1, (((h t).2.mul (k t).1).add ((h t).1.mul (k t).2)).congr (fun _ => rfl) (by grind)⟩
end
section
attribute [local instance] arA
structure VD (a a' a2 : α → V3 α) : Prop where
  h1 : D2 (fun t => (a t).x) (fun t => (a' t).x) (fun t => (a2 t).x)
  h2 : D2 (fun t => (a t).y) (fun t => (a' t).y) (fun t => (a2 t).y)
  h3 : D2 (fun t => (a t).z) (fun t => (a' t).z) (fun t => (a2 t).z)
macro "ar" : tactic => `(tactic| (simp only [Cert.dot, Cert.dot', dots, Cert.crs, crs', crss, ar2, ar3, ar4, ar6, arS, arC, P_zero, P1, P2]))
section
variable {a a' a2 b b' b2 : α → V3 α} (h : VD a a' a2) (k : VD b b' b2)
include h
theorem VD.sq : D2 (fun t => Cert.dot (a t) (a t)) (fun t => Ar.sc (Cert.dot (a t) (a' t)) 2 0)
    (fun t => Ar.sc (Cert.dot (a t) (a2 t) + Cert.dot (a' t) (a' t)) 2 0) :=
  (((h.h1.mul h.h1).add (h.h2.mul h.h2)).add (h.h3.mul h.h3)).congr fun t => by ar; grind
include k
theorem VD.dot : D2 (fun t => Cert.dot (a t) (b t)) (fun t => dot' (a t) (b t) (a' t) (b' t)) (fun t => dots (a t) (b t) (a' t) (b' t) (a2 t) (b2 t)) :=
  (((h.h1.mul k.h1).add (h.h2.mul k.h2)).add (h.h3.mul k.h3)).congr fun t => by ar; grind
theorem VD.crs : VD (fun t => Cert.crs (a t) (b t)) (fun t => crs' (a t) (b t) (a' t) (b' t)) (fun t => crss (a t) (b t) (a' t) (b' t) (a2 t) (b2 t)) :=
  ⟨((h.h2.mul k.h3).add ((h.h3.mul k.h2).smul (-1))).congr fun t => by ar; grind, ((h.h3.mul k.h1).add ((h.h1.mul k.h3).smul (-1))).congr fun t => by ar; grind,
    ((h.h1.mul k.h2).add ((h.h2.mul k.h1).smul (-1))).congr fun t => by ar; grind⟩
end
/-- every coordinate polynomial has the four coefficients of 1, s, s², s³ -/
def Four (l : List (D5 α)) : Prop := ∃ a b c d, l = [a, b, c, d]
def Four3 (q : T3 α) : Prop := Four q.1 ∧ Four q.2.1 ∧ Four q.2.2
theorem cubO_four (r : α) (j k : Nat) (x y : α) : Four3 (cubO r j k x y) := by
  unfold cubO turnT; cases Nat.beq j 1 <;> exact ⟨⟨_, _, _, _, rfl⟩, ⟨_, _, _, _, rfl⟩, ⟨_, _, _, _, rfl⟩⟩
theorem ev4_v (f : D5 α → α) {l : List (D5 α)} (h : Four l) : ev4 (pws s) f l = evD s f l := by
  obtain ⟨a, b, c, d, rfl⟩ := h; simp only [ev4, evD, pws]; ar; grind
theorem ev4_D (f : D5 α → α) {l : List (D5 α)} (h : Four l) : D2 (fun s => ev4 (pws s) f l) (fun s => ev4' (pws s) f l) (fun s => ev4s (pws s) f l) := by
  obtain ⟨a, b, c, d, rfl⟩ := h
  have X : D2 (fun t : α => t) (fun _ => 1) (fun _ => 0) := fun t => ⟨.id t, .cst 1 t⟩
  have C : ∀ c : α, D2 (fun _ => c) (fun _ => 0) (fun _ => 0) := fun c t => ⟨.cst c t, .cst 0 t⟩
  exact ((C (f a)).add (X.mul ((C (f b)).add (X.mul ((C (f c)).add (X.mul (C (f d)))))))).congr fun t => by simp only [ev4, ev4', ev4s, pws]; ar; grind
theorem vec_D (f : D5 α → α) {q : T3 α} (h : Four3 q) : VD (fun s => vec (pws s) f q) (fun s => vec' (pws s) f q) (fun s => vecs (pws s) f q) :=
  ⟨ev4_D f h.1, ev4_D f h.2.1, ev4_D f h.2.2⟩
theorem gm_D {q : T3 α} (h : Four3 q) : D2 (fun s => (gm s q).g) (fun s => (gm s q).g') (fun s => (gms s q).1) ∧
    D2 (fun s => (gm s q).M) (fun s => (gm s q).M') (fun s => (gms s q).2) := by
  have a := vec_D D5.x h; have b := vec_D D5.y h; have n := a.crs b
  have F := (a.dot b).smul 2; have l := (vec_D D5.yy h).dot n; have m := (vec_D D5.xy h).dot n; have k := (vec_D D5.xx h).dot n
  refine ⟨n.sq, (((a.sq.mul l).add ((F.mul m).smul (-1))).add (b.sq.mul k)).congr fun t => ?_⟩
  simp only [gm, gms, gmsP, gmsV, gmsF, m2N, m2F, v5, v5', v5s, ar3, ar6, arS, P_zero]; grind
/-- the vector as a function on the three coordinates -/
def vV (a : V3 α) : Vec α
  | 0 => a.x
  | 1 => a.y
  | 2 => a.z
theorem gm_eq (r : α) (j : Nat) (k : Fin 4) (x y : α) :
    (gm s (cubO r j k.val x y)).g = Spec.g (parts r j k s) x y ∧ (gm s (cubO r j k.val x y)).M = Spec.M (parts r j k s) x y := by
  have h := cubO_four r j k.val x y
  obtain ⟨e1, e2⟩ := dvec_eqO r j k s x y
  rw [e1, e2]
  generalize cubO r j k.val x y = q at *
  have V : ∀ f, dvecO f q s = vV (vec (pws s) f q) := fun f =>
    funext fun c => match c with | 0 => (ev4_v f h.1).symm | 1 => (ev4_v f h.2.1).symm | 2 => (ev4_v f h.2.2).symm
  simp only [gSO, MSO, V, Spec.dot, Spec.cross, vV, gm]; ar; constructor <;> grind
end
/-! ## the density -/
/-- rt t is t^(-5/2) -/
abbrev IsRt (rt : α → α) : Prop := ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1
/-- 4 d^i/dσ^i (M² y/4) in terms of M, g, y = g^(-5/2) and derivatives; I = 1/g -/
def Wi (i : Nat) (M M1 M2 g1 g2 y I : α) : α := match i with
  | 0 => M * M * y
  | 1 => 2 * M * M1 * y - 5 / 2 * (M * M) * y * g1 * I
  | _ => 2 * (M1 * M1 + M * M2) * y - 10 * M * M1 * y * g1 * I - 5 / 2 * (M * M) * y * g2 * I + 35 / 4 * (M * M) * y * (g1 * g1) * (I * I)
/-- the same at the point (x, y) of rectangle k -/
def Wx (i : Nat) (rt : α → α) (r : α) (j k : Nat) (s x y : α) : α :=
  let t := @gm α arA s (cubO r j k x y); let z := @gms α arA s (cubO r j k x y)
  Wi i t.M t.M' z.2 t.g' z.1 (rt t.g) t.g⁻¹
theorem h_eq (r : α) (rt : α → α) (j : Nat) (k : Fin 4) (s x y : α) : 4 * Spec.h (parts r j k s) x y rt = Wx 0 rt r j k.val s x y := by
  unfold Wx Spec.h; rw [← (gm_eq ..).1, ← (gm_eq ..).2]; simp only [Wi]; grind
theorem h_D (r : α) {rt : α → α} (hrt : IsRt rt) (k : Fin 4) (x y : α) (g0 : 0 < Spec.g (parts r 0 k s) x y) :
    HasD (fun t => Spec.h (parts r 0 k t) x y rt) (Wx 1 rt r 0 k.val s x y / 4) s ∧ HasD (fun t => Wx 1 rt r 0 k.val t x y / 4) (Wx 2 rt r 0 k.val s x y / 4) s := by
  obtain ⟨G, M⟩ := gm_D (cubO_four r 0 k.val x y)
  obtain ⟨G, G1⟩ := G s; obtain ⟨M, M1⟩ := M s
  rw [← (gm_eq ..).1] at g0
  have Y := G.rt hrt g0
  have I := G.inv (by grind)
  exact ⟨(((M.mul M).mul Y).smul (1 / 4)).congr (fun t => by have := h_eq r rt 0 k t x y; simp only [Wx, Wi] at this; grind) (by simp only [Wx, Wi]; grind),
    ((((M.mul M1).mul Y).smul (1 / 2)).sub (((((M.mul M).mul Y).mul G1).mul I).smul (5 / 8))).congr
      (fun t => by simp only [Wx, Wi]; grind) (by simp only [Wx, Wi]; grind)⟩
/-! ## rounding and the guess -/
theorem upI_le (a b : Int) : (P 40 * (a : α)) * (P 40 * (b : α)) ≤ P 40 * (upI a b : α) := by
  have p := P_pos (α := α) 40
  have h := OrderedRing.mul_le_mul_of_nonneg_left (fdiv (α := α) (a * b) (m := 2 ^ 40) (by decide)).2 (lle (OrderedRing.mul_pos p p))
  have := p40 (α := α)
  unfold upI; rw [Ring.intCast_add, Ring.intCast_one]; rw [Ring.intCast_mul] at h
  generalize ((2 ^ 40 : Int) : α) = N at *
  grind
/-- c = 2^-40 iv bounds the powers of w up to rounding -/
theorem powI_sound {θ w : α} {iv : Int} (h : Bd (θ - 1) (P 40 * (iv : α) * (P 40 * (iv : α)) * (P 40 * (iv : α)) - 1)) (k : Bd (w - 1) (P 40 * (iv : α) - 1)) :
    ∀ j, Bd (θ * w ^ j - 1) (P 40 * (powI iv (2 + j) : α) - 1)
  | 0 => by
    have a := OrderedRing.mul_le_mul_of_nonneg_right (upI_le (α := α) iv iv) (show 0 ≤ P 40 * (iv : α) by have := k.nonneg; grind)
    have b := upI_le (α := α) (upI iv iv) iv
    rw [show θ * w ^ 0 = θ by grind]; exact h.mono (by show _ ≤ P 40 * (upI (upI iv iv) iv : α) - 1; grind)
  | j + 1 => by
    have a := powI_sound h k j
    have b := upI_le (α := α) (powI iv (2 + j)) iv
    rw [show θ * w ^ (j + 1) - 1 = (θ * w ^ j - 1) * (w - 1) + (θ * w ^ j - 1) + (w - 1) by grind]
    exact (((a.mul k).add a).add k).mono (by show _ ≤ P 40 * (upI (powI iv (2 + j)) iv : α) - 1; grind)
/-- y = g^(-5/2) and 1/g in terms of the guess p, when |1 - g p²| ≤ d < 1 and c ≥ 1/(1-d) -/
theorem root_rel {g p y d c : α} (hp : 0 < p) (h : Bd (1 - g * (p * p)) d) (hd : d < 1) (hc : 1 ≤ c * (1 - d)) (hy : 0 < y) (hy2 : y ^ 2 * g ^ 5 = 1) :
    ∃ θ w, y = p ^ 5 * θ ∧ g⁻¹ = p ^ 2 * w ∧ Bd (θ - 1) (c * c * c - 1) ∧ Bd (w - 1) (c - 1) := by
  have hg := (g_pos h hd).1
  have ip : p * p⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have ig : g * g⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have i := inv_pos hp; have j := OrderedRing.mul_pos (inv_pos hg) (pow_ps i 2)
  refine ⟨y * p⁻¹ ^ 5, g⁻¹ * p⁻¹ ^ 2, by grind, by grind, rel_bound h hd hc (OrderedRing.mul_pos hy (pow_ps i 5)) ?_, ?_⟩
  · rw [show y * p⁻¹ ^ 5 * (y * p⁻¹ ^ 5) * (1 - (1 - g * (p * p))) ^ 5 = (y ^ 2 * g ^ 5) * (p * p⁻¹) ^ 10 by grind, hy2, ip]; grind
  · have e : g⁻¹ * p⁻¹ ^ 2 * (1 - (1 - g * (p * p))) = 1 := by grind
    generalize g⁻¹ * p⁻¹ ^ 2 = W at *; generalize 1 - g * (p * p) = t at *
    have a := mul_nn (lle j) (show 0 ≤ d - t by have := h.2; grind)
    have b : W ≤ c := le_of_mul_le (c := 1 - d) (by grind) (by grind)
    rw [show W - 1 = W * t by grind]; exact (((Bd.self (lle j)).mono b).mul h).mono (by grind)
/-! ## reading off coefficients -/
local notation "ℍ" => 20769187434139310514121985316880384
theorem gd_ab : ∀ (a : List Int) (i : Nat), (a.getD i 0).natAbs ≤ abL a
  | [], _ => Nat.zero_le _
  | _ :: _, 0 => Nat.le_add_right _ _
  | _ :: a, i + 1 => Nat.le_trans (gd_ab a i) (Nat.le_add_left _ _)
theorem map_dg : ∀ (n : Nat) (a : List Int), (ixl n a).map dg = a.map fun x => (x + ℍ).toNat
  | _, [] => rfl
  | n, _ :: a => congrArg (_ :: ·) (map_dg (n + 1) a)
theorem dgt_ok {t : F} {a : List Int} (r : Rp kp3 755 t a) (hm : t.m < 2 ^ 114) {i : Nat} (hi : i < 1521) : dgt (t.c + (L3.H : Nat)).toNat i = a.getD i 0 := by
  have Z := zs_all (1521 - a.length)
  have ln : (a ++ zs (1521 - a.length)).length = L3.n := by have := r.l; simp [zs]; show _ = 1521; omega
  have hs : abL (a ++ zs (1521 - a.length)) < ℍ := by rw [ab_z Z]; have := r.m; omega
  have T := T_eq ok3 ln hs
  have D := pn_digit ((ixl 0 (a ++ zs (1521 - a.length))).map dg) i fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; have := (dg_lt hs y hy).1; omega
  rw [← T, pk_z Z, r.c, map_dg] at D
  have b := gd_ab a i; have := r.m
  have e : ((a ++ zs (1521 - a.length)).map fun x => (x + ℍ).toNat).getD i 0 = (a.getD i 0 + ℍ).toNat := by
    change _ = 1521 at ln; grind [zs]
  show ((_ >>> (128 * i) % 2 ^ 128 : Nat) : Int) - 2 ^ 114 = _
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  exact (congrArg (fun n : Nat => (n : Int) - 2 ^ 114) (D.trans e)).trans (by omega)
/-! ## integrals of polynomials -/
/-- the integral of monomial i -/
def mm (σ : α) (i : Nat) : α := mom (i % 13) * mom (i / 13 % 13) * σ ^ (i / 169)
theorem mom_odd {n : Nat} (h : n % 2 ≠ 0) : (mom n : α) = 0 := by unfold mom; rw [ite_eq_right h]; grind
section
variable {K : (α → α → α) → Prop} {J : (α → α → α) → α} (hJ : IsInt K J)
include hJ
theorem J_cst (c : α) : K (fun _ _ => c) ∧ J (fun _ _ => c) = 4 * c := by
  obtain ⟨a, b⟩ := hJ.smul c _ (hJ.mon 0 0).1
  have e : (fun u v : α => c * (u ^ 0 * v ^ 0)) = fun _ _ => c := by funext u v; grind
  rw [e] at a b; exact ⟨a, by rw [b, (hJ.mon 0 0).2]; simp [mom]; grind⟩
theorem evl_J (σ : α) : ∀ (n : Nat) (a : List Int), K (fun u v => evl (mo u v σ) n a) ∧ J (fun u v => evl (mo u v σ) n a) = evl (mm σ) n a
  | _, [] => by have := J_cst hJ 0; exact ⟨this.1, this.2.trans (by show _ = 0; grind)⟩
  | n, z :: a => by
    have h := evl_J σ (n + 1) a
    have M := hJ.mon (n % 13) (n / 13 % 13)
    have M2 := hJ.smul ((z : α) * σ ^ (n / 169)) _ M.1
    have A := hJ.add _ _ M2.1 h.1
    have e : (fun u v : α => evl (mo u v σ) n (z :: a)) = fun u v => (z : α) * σ ^ (n / 169) * (u ^ (n % 13) * v ^ (n / 13 % 13)) + evl (mo u v σ) (n + 1) a := by
      funext u v; simp only [evl, mo]; grind
    rw [e]; exact ⟨A.1, by rw [A.2, M2.2, M.2, h.2]; simp only [evl, mm]; grind⟩
/-- F is close to a polynomial, so its integral is close to the integral of the polynomial -/
theorem int_bd {F : α → α → α} (hF : K F) {a : List Int} {E : α} (h : ∀ u v, Bd u 1 → Bd v 1 → Bd (QQ * F u v - evl (mo u v σ) 0 a) E) :
    Bd (QQ * J F - evl (mm σ) 0 a) (4 * E) := by
  have k0 := hJ.smul QQ _ hF
  have k1 := evl_J hJ σ 0 a
  have c := J_cst hJ (-E)
  have a1 := hJ.add _ _ k0.1 c.1; have a2 := hJ.add _ _ k1.1 c.1
  have m1 := hJ.mono _ _ a1.1 k1.1 fun u v h1 h2 h3 h4 => by have := (h u v ⟨h1, h2⟩ ⟨h3, h4⟩).2; grind
  have m2 := hJ.mono _ _ a2.1 k0.1 fun u v h1 h2 h3 h4 => by have := (h u v ⟨h1, h2⟩ ⟨h3, h4⟩).1; grind
  constructor <;> grind
end
/-! ## the integral as a sum over few slots -/
def sF (w : Nat → α) (g : Nat → Int) : List Nat → α
  | [] => 0
  | i :: L => (g i : α) * w i + sF w g L
theorem sF_app (w : Nat → α) (g : Nat → Int) (M : List Nat) : ∀ L, sF w g (L ++ M) = sF w g L + sF w g M
  | [] => by show _ = 0 + _; grind
  | i :: L => by simp only [List.cons_append, sF, sF_app w g M L]; grind
/-- slots whose weight is 0 and slots that are not kept drop out -/
theorem evl_sF (w : Nat → α) (g : Nat → Int) (kp q : Nat → Bool) (hq : ∀ i, q i = false → kp i = false ∨ w i = 0) :
    ∀ (N n : Nat) (a : List Int), a.length ≤ N → Sp kp n a → (∀ i, i < N → g (n + i) = a.getD i 0) → evl w n a = sF w g ((List.range' n N).filter q)
  | 0, _, [], _, _, _ => rfl
  | N + 1, n, a, l, s, h => by
    have t : evl w n a = (g n : α) * w n + evl w (n + 1) a.tail := by
      have := h 0 (by omega); cases a <;> simp [evl] at *
      · rw [this, Ring.intCast_zero]; grind
      · rw [this]
    have s0 : kp n = false → g n = 0 := fun e => by have := h 0 (by omega); cases a; exact this; exact this.trans (s.1 e)
    rw [t, evl_sF w g kp q hq N (n + 1) a.tail (by simp; omega) (by cases a; trivial; exact s.2)
      (fun i hi => by have := h (i + 1) (by omega); rw [show n + 1 + i = n + (i + 1) by omega, this]; cases a <;> rfl), List.range'_succ, List.filter_cons]
    cases c : q n
    · rcases hq n c with e | e
      · rw [s0 e, Ring.intCast_zero]; simp; grind
      · rw [e]; simp; grind
    · rfl
/-- the slots with even powers of u and v -/
def J10 : List Nat := [0, 2, 4, 6, 26, 28, 30, 52, 54, 78]
def qk (i : Nat) : Bool := kp3 i && decide (i % 13 % 2 = 0) && decide (i / 13 % 13 % 2 = 0)
set_option maxRecDepth 20000 in
theorem J50_eq : (List.range' 0 755).filter qk =
    J10.map (169 * 0 + ·) ++ (J10.map (169 * 1 + ·) ++ (J10.map (169 * 2 + ·) ++ (J10.map (169 * 3 + ·) ++ J10.map (169 * 4 + ·)))) := by decide +kernel
theorem blk (T : Nat) (σ : α) (k : Nat) : 315 * sF (mm σ) (dgt T) (J10.map (169 * k + ·)) = σ ^ k * (intK T (169 * k) : α) := by
  have M : ∀ j, j < 169 → mm σ (169 * k + j) = mom (j % 13) * mom (j / 13) * σ ^ k := fun j hj => by
    unfold mm; rw [show (169 * k + j) % 13 = j % 13 by omega, show (169 * k + j) / 13 % 13 = j / 13 by omega, show (169 * k + j) / 169 = k by omega]
  have m : (mom 0 : α) = 2 ∧ (mom 2 : α) = 2 / 3 ∧ (mom 4 : α) = 2 / 5 ∧ (mom 6 : α) = 2 / 7 := by simp [mom]; grind
  simp only [J10, List.map_cons, List.map_nil, sF, M, Nat.reduceLT, Nat.reduceMod, Nat.reduceDiv, m, intK,
    Int.add_def, Int.mul_def, Nat.add_eq, Nat.add_zero, Ring.intCast_add, Ring.intCast_mul]
  have := M 0; simp [m] at this; grind
theorem intK_eq {t : F} {a : List Int} (r : Rp kp3 755 t a) (hm : t.m < 2 ^ 114) (σ : α) :
    let T := (t.c + (L3.H : Nat)).toNat
    315 * evl (mm σ) 0 a = (intK T 0 : α) + σ * (intK T 169 : α) + σ ^ 2 * (intK T 338 : α) + σ ^ 3 * (intK T 507 : α) + σ ^ 4 * (intK T 676 : α) := by
  intro T
  have b := fun k => blk T σ k
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3; have b4 := b 4
  rw [evl_sF (mm σ) (dgt T) kp3 qk (fun i h => ?_) 755 0 a r.l r.s (fun i hi => by rw [Nat.zero_add]; exact dgt_ok r hm (by omega)), J50_eq]
  · simp only [sF_app, Nat.reduceMul] at *; grind
  · by_cases c : i % 13 % 2 = 0
    · by_cases d : i / 13 % 13 % 2 = 0
      · simp [qk, c, d] at h; exact .inl h
      · right; unfold mm; rw [mom_odd d]; grind
    · right; unfold mm; rw [mom_odd c]; grind
/-! ## the model of s -/
/-- s = (m + σ h)/2^20 -/
def sOf (m h : Int) (σ : α) : α := ((m : α) + σ * (h : α)) * P 20
theorem sMod_ok (m h : Int) (u v σ : α) : E3 u v σ (sMod m h) (sOf m h σ) := by
  refine Enc.two 168 (by decide) (by decide) (by decide) (mo_0 _ _ _) (x := m * 2 ^ 20) (y := h * 2 ^ 20) (by omega) ?_
  have e : (P 20 : α) * QQ = 2 ^ 20 := by unfold QQ; rw [nc_pow, ← P_neg_nat, ← P_neg_nat, ← P_add]; congr 1
  have m1 : mo u v σ (1 + 168) = σ := by simp only [mo]; grind
  unfold sOf; rw [m1, Ring.intCast_mul, Ring.intCast_mul, cast_two_pow, ← e]; grind
/-! ## cells -/
/-- the cell lies in rectangle k -/
def InR (k : Fin 4) (c : Cell) : Prop := c.ch = k.val ∧ ∀ u v : α, Bd u 1 → Bd v 1 → InRect k (cX c u) (cY c v)
/-- the integral of f over a cell -/
def cInt (J : (α → α → α) → α) (f : α → α → α) (c : Cell) : α := P ((c.kx : Int) + c.ky) * J (fun u v => f (cX c u) (cY c v))
theorem hP (k : Nat) : (P ((k + 1 : Nat) : Int) : α) = P k / 2 := by
  have := P_add (α := α) k 1; rw [P1] at this; rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, this]; grind
/-- the two halves of a cell in the coordinates of the cell -/
theorem split_eq (c : Cell) (d : Bool) (x : α) :
    cX (split c d).1 x = cX c (bif d then x else (x - 1) / 2) ∧ cX (split c d).2 x = cX c (bif d then x else (x + 1) / 2) ∧
    cY (split c d).1 x = cY c (bif d then (x - 1) / 2 else x) ∧ cY (split c d).2 x = cY c (bif d then (x + 1) / 2 else x) := by
  cases d <;> simp only [split, cX, cY, cond_true, cond_false, hP, Ring.intCast_sub, Ring.intCast_add, Ring.intCast_mul, c2, c1'] <;> grind
theorem InR.split {k : Fin 4} {c : Cell} (h : InR (α := α) k c) (d : Bool) : InR (α := α) k (split c d).1 ∧ InR (α := α) k (split c d).2 := by
  have H : ∀ {v : α}, Bd v 1 → Bd ((v - 1) / 2) 1 ∧ Bd ((v + 1) / 2) 1 := fun ⟨a, b⟩ => ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩
  refine ⟨⟨by cases d <;> exact h.1, fun u v hu hv => ?_⟩, ⟨by cases d <;> exact h.1, fun u v hu hv => ?_⟩⟩ <;>
    simp only [split_eq] <;> cases d <;> refine h.2 _ _ ?_ ?_
  all_goals first | exact hu | exact hv | exact (H hu).1 | exact (H hv).1 | exact (H hu).2 | exact (H hv).2
theorem split_int {K : (α → α → α) → Prop} {J : (α → α → α) → α} (hJ : IsInt K J) (f : α → α → α) (c : Cell) (d : Bool)
    (h : K (fun u v => f (cX c u) (cY c v))) :
    K (fun u v => f (cX (split c d).1 u) (cY (split c d).1 v)) ∧ K (fun u v => f (cX (split c d).2 u) (cY (split c d).2 v)) ∧
      cInt J f c = cInt J f (split c d).1 + cInt J f (split c d).2 := by
  simp only [cInt, split_eq]
  cases d
  · obtain ⟨a, b, e⟩ := hJ.halfu _ h
    refine ⟨a, b, ?_⟩; rw [e]; simp only [split, cond_false, cond_true, P_add, hP]; grind
  · obtain ⟨a, b, e⟩ := hJ.halfv _ h
    refine ⟨a, b, ?_⟩; rw [e]; simp only [split, cond_false, cond_true, P_add, hP]; grind
/-- the four start cells are the four rectangles -/
abbrev start (k : Fin 4) : Cell := roots.getD k.val default
theorem root_eq (k : Fin 4) : (∀ u : α, cX (start k) u = cx k + hx k * u) ∧ (∀ v : α, cY (start k) v = hy k * v) ∧
    (P (((start k).kx : Int) + (start k).ky) : α) = hx k * hy k ∧ (start k).ch = k.val := by
  match k with
  | 0 | 1 | 2 | 3 =>
    refine ⟨fun _ => ?_, fun _ => ?_, ?_, rfl⟩ <;> simp [start, roots, cX, cY, cx, hx, hy, P1, P2, P3, P_zero, c1',
      Ring.intCast_zero, show (3 : Fin 4).val = 3 from rfl] <;> grind
theorem root_in (k : Fin 4) : InR (α := α) k (start k) := by
  refine ⟨(root_eq (α := α) k).2.2.2, fun u v hu hv => ?_⟩
  simp only [root_eq]
  obtain ⟨a, _⟩ := (Bd.self (lle (hx_pos (α := α) k))).mul hu; obtain ⟨b, _⟩ := (Bd.self (lle (hy_pos (α := α) k))).mul hv
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
/-- every point of rectangle k comes from local coordinates in the start cell -/
theorem root_surj (k : Fin 4) {x y : α} (h : InRect k x y) : ∃ u v : α, Bd u 1 ∧ Bd v 1 ∧ cX (start k) u = x ∧ cY (start k) v = y := by
  obtain ⟨h1, h2, h3⟩ := h
  have S : ∀ {a z : α}, 0 < a → Bd z a → Bd (z * a⁻¹) 1 ∧ a * (z * a⁻¹) = z := fun {a z} p b => by
    have i : a * a⁻¹ = 1 := Field.mul_inv_cancel (by grind)
    have := b.mul (Bd.self (lle (inv_pos p))); rw [i] at this; exact ⟨this, by grind⟩
  have a := S (hx_pos k) (show Bd (x - cx k) (hx k) from ⟨by grind, by grind⟩); have b := S (hy_pos k) h3
  exact ⟨_, _, a.1, b.1, by simp only [root_eq]; grind, by simp only [root_eq]; exact b.2⟩
/-! ## the guess p for g^(-1/2) -/
theorem up3 (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1) {f : F} {x : α} (h : E3 u v σ f x) (hm : f.m < 2 ^ 114) : Bd x (P 40 * ((F.sup f : Int) : α)) := by
  have := (Enc.sup (wt3 hu hv hs).b h hm).scale (Pn (α := α) 40)
  rwa [show P 40 * (QQ * x) = P 40 * QQ * x by grind, show P 40 * QQ = (1:α) from p40, Semiring.one_mul] at this
section
variable (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1)
include hu hv hs
theorem guess_ex {g : F} {x : α} (h : E3 u v σ g x) : ∃ y, E3 u v σ (guessP g) y := by
  obtain ⟨z, hz⟩ := Enc.strip h
  have N : ∀ {p}, (∃ y : α, E3 u v σ p y) → ∃ y : α, E3 u v σ (nwP (t1 g.strip (F.cst 1 1)) p) y := fun ⟨y, hp⟩ =>
    Enc.strip (Td2 hu hv hs hp (E3.cst 3 1) (Tneg hu hv hs (Tmul hu hv hs (Tmul hu hv hs (Tmul hu hv hs hz (E3.cst 1 1)) hp) hp)) hp)
  exact N (N (N ⟨_, E3.cst _ 40⟩))
/-- a model whose constant coefficient is more than half of the sum of all is positive -/
theorem pos_ok {p : F} {y : α} (h : E3 u v σ p y) (he : p.e = 0) (hm : p.m < 2 ^ 114) (hc : (p.m : Int) < 2 * F.c0 L3 p) : 0 < y := by
  obtain ⟨a, r, b⟩ := h hm
  rw [show F.c0 L3 p = dgt (p.c + (L3.H : Nat)).toNat 0 from rfl, dgt_ok r hm (by decide)] at hc
  have m := r.m
  cases a with
  | nil => change (p.m : Int) < 2 * 0 at hc; omega
  | cons z a =>
    change (p.m : Int) < 2 * z at hc; change z.natAbs + abL a ≤ p.m at m
    have R := ev_bd (mo u v σ) (wt3 hu hv hs).b 1 a
    have c : (nc (abL a) : α) < (z : α) := cast_lt (by omega)
    rw [he, nc_zero, show evl (mo u v σ) 0 (z :: a) = (z : α) * mo u v σ 0 + evl (mo u v σ) 1 a from rfl, mo_0] at b
    have : 0 < QQ * y := by have := b.1; have := R.1; grind
    by_cases c : 0 < y
    · exact c
    · have := mul_nn (lle (QQ_pos (α := α))) (show 0 ≤ -y by grind); grind
/-- a guess p that passes the checks gives g > 0; and rt g = g^(-5/2), 1/g in terms of p -/
theorem root_pt {rt : α → α} (hrt : IsRt rt) {g : F} {x : α} (hg : E3 u v σ g x)
    (h : (guessP g).m < 2 ^ 114 ∧ F.sup (dfc (A := G) g (guessP g)) < 2 ^ 38 ∧ ((guessP g).m : Int) < 2 * F.c0 L3 (guessP g)) :
    0 < x ∧ ∃ q θ w, E3 u v σ (guessP g) q ∧ rt x = q ^ 5 * θ ∧ x⁻¹ = q ^ 2 * w ∧ ∀ (j : Nat) {X : F} {z : α}, E3 u v σ X z → X.m < 2 ^ 114 →
      Bd (z * (θ * w ^ j - 1)) (P 40 * (upI (F.sup X) (kapp (F.sup (dfc (A := G) g (guessP g))) (2 + j)) : α)) := by
  obtain ⟨q, hp⟩ := guess_ex hu hv hs hg
  obtain ⟨h0, h1, h2⟩ := h
  have q0 := pos_ok hu hv hs hp rfl h0 h2
  have D := up3 hu hv hs (dfcR hu hv hs hg hp) (by have : _ + _ < 2 ^ 38 := h1; omega)
  rw [show @dfc α arA x q = 1 - x * (q * q) by simp only [dfc, arC]; show _ - _ * _ = _; grind] at D
  generalize F.sup (dfc (A := G) g (guessP g)) = d at *
  have pq := p40 (α := α)
  have hlt : P 40 * (((d : Nat) : Int) : α) < 1 := by
    have := OrderedRing.mul_lt_mul_of_pos_left (cast_lt (α := α) (show (d : Int) < 2 ^ 40 by omega)) (P_pos (α := α) 40); rwa [pq] at this
  have hc := recip (α := α) (m := 2 ^ 40 - (d:Int)) (by omega)
  rw [Ring.intCast_sub _ (d:Int), show ∀ a b : α, P 40 * (a - b) = P 40 * a - P 40 * b by intros; grind, pq] at hc
  have g0 := (g_pos D hlt).1
  obtain ⟨θ, W, e1, e2, b1, b2⟩ := root_rel q0 D hlt hc (hrt x g0).1 (hrt x g0).2
  refine ⟨g0, q, θ, W, hp, e1, e2, fun j {X z} h hm => ((up3 hu hv hs h hm).mul ((powI_sound b1 b2 j).mono ?_)).mono (upI_le _ _)⟩
  unfold kapp; rw [Ring.intCast_sub]; grind
end
/-! ## from bounds at the points to the integral -/
/-- what an `Out` says about a quantity X: 315·2^60·X is a0 + a1 σ + ... up to er -/
def OutOK (σ : α) (o : Out) (X : α) : Prop :=
  Bd (315 * (QQ * 2 ^ 20) * X - ((o.a0 : α) + σ * (o.a1 : α) + σ ^ 2 * (o.a2 : α) + σ ^ 3 * (o.a3 : α) + σ ^ 4 * (o.a4 : α))) (o.er : α)
theorem OutOK.add {a b : Out} {x y : α} (h : OutOK σ a x) (k : OutOK σ b y) : OutOK σ (a.add b) (x + y) := by
  obtain ⟨h1, h2⟩ := Bd.add h k
  simp only [OutOK, Out.add, Int.add_def, Ring.intCast_add]; constructor <;> grind
/-- a model without error has only one value -/
theorem rp_uniq {t : F} {a b : List Int} (h : Rp kp3 755 t a) (k : Rp kp3 755 t b) (hm : t.m < 2 ^ 114) (w : Nat → α) : evl w 0 a = evl w 0 b := by
  have Za := zs_all (755 - a.length); have Zb := zs_all (755 - b.length)
  have := h.l; have := k.l; have := h.m; have := k.m
  rw [← ev_z w Za 0 a, ← ev_z w Zb 0 b]
  exact congrArg _ (pk_inj (by simp [zs]; omega) (by rw [ab_z Za]; omega) (by rw [ab_z Zb]; omega) (by rw [pk_z Za, pk_z Zb, h.c, k.c]))
theorem core_int {K : (α → α → α) → Prop} {J : (α → α → α) → α} (hJ : IsInt K J) {c : Cell} {tot : F} {U : Int}
    (c4 : tot.m < 2 ^ 114) (c5 : c.kx + c.ky ≤ 20) {Φ : α → α → α} (hK : K (fun u v => Φ (cX c u) (cY c v)))
    (B : ∀ u v : α, Bd u 1 → Bd v 1 → ∃ Z : α, E3 u v σ tot Z ∧ Bd (Φ (cX c u) (cY c v) - Z) (P 40 * (U : α))) :
    OutOK σ (outE c.kx c.ky tot U) (cInt J Φ c) := by
  have b0 : Bd (0:α) 1 := Bd.zero.mono OrderedRing.zero_le_one
  obtain ⟨_, X, _⟩ := B 0 0 b0 b0
  obtain ⟨a, A, _⟩ := X c4
  have I := int_bd hJ (σ := σ) hK (a := a) (E := (U : α) + nc tot.e) fun u v hu hv => by
    obtain ⟨Z, X, H⟩ := B u v hu hv
    obtain ⟨a1, A1, H1⟩ := X c4
    have H2 := H.scale (lle (QQ_pos (α := α)))
    rw [show QQ * (P 40 * (U : α)) = (P 40 * QQ) * (U : α) by grind, show P 40 * QQ = (1:α) from p40] at H2
    rw [rp_uniq A A1 c4, show ∀ x w q : α, q * x - w = q * (x - Z) + (q * Z - w) by intros; grind]; exact (H2.add H1).mono (by grind)
  have KK := intK_eq A c4 σ
  have ep : (2:α) ^ 20 * P ((c.kx : Int) + c.ky) = 2 ^ (20 - (c.kx + c.ky)) := by
    have := P_mul_pow (α := α) (c.kx + c.ky)
    rw [show 20 = (20 - (c.kx + c.ky)) + (c.kx + c.ky) by omega, Semiring.pow_add, ← Int.natCast_add]; simp; grind
  have S := I.scale (mul_nn (show (0:α) ≤ 315 by grind) (lle (pow_ps two_pos (20 - (c.kx + c.ky)))))
  have T : ∀ {x y b c : α}, Bd x b → y = x → b ≤ c → Bd y c := fun h e k => e ▸ h.mono k
  unfold OutOK cInt outE
  simp only [Int.mul_def, Int.add_def, Int.ofNat_eq_natCast, Nat.sub_eq, Nat.add_eq, Ring.intCast_mul, Ring.intCast_add, cast_two_pow, nc] at *
  exact T S (by grind) (by grind)
/-! ## the checks -/
theorem bindO_some {β γ : Type} {a : Option β} {f : β → Option γ} {o : γ} (e : bindO a f = some o) : ∃ q, a = some q ∧ f q = some o := by
  cases a; cases e; exact ⟨_, rfl, e⟩
theorem okP_some {kx ky : Nat} {p : F} {d m : Nat} {x o : Out} (h : (bif okP kx ky p d m then some x else none) = some o) :
    (p.m < 2 ^ 114 ∧ d < 2 ^ 38 ∧ (p.m : Int) < 2 * F.c0 L3 p) ∧ m < 2 ^ 114 ∧ kx + ky ≤ 20 ∧ x = o := by
  cases b : okP kx ky p d m <;> rw [b] at h <;> cases h
  simp only [okP, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.ble_eq] at b
  exact ⟨⟨b.1.1.1.1, b.1.1.1.2, b.1.1.2⟩, b.1.2, b.2, rfl⟩
/-- mode i: which piece of the path, and which derivative -/
def pie : Nat → Nat | 1 => 1 | _ => 0
def der : Nat → Nat | 1 => 0 | i => i
theorem Wi_pt3 (t : GM α) (z : α × α) (q θ w : α) : let r := @pt3 α arA t z q
    r.1 * (θ * w ^ 0 - 1) + r.2.1 * (θ * w ^ 1 - 1) + r.2.2 * (θ * w ^ 2 - 1) = Wi 2 t.M t.M' z.2 t.g' z.1 (q ^ 5 * θ) (q ^ 2 * w) - (r.1 + r.2.1 + r.2.2) := by
  simp only [Wi, pt3, pt3', pq3, ar2, arS, P_zero, P1, P2]; grind
theorem Wi_part0 (M q θ w : α) : @part0 α arA M q * (θ * w ^ 0 - 1) = M * M * (q ^ 5 * θ) - @part0 α arA M q := by
  simp only [part0, p0F]; grind
/-- An accepted cell: at its points the surface has no crease, and the density differs from a model `tot` by at most 2^-40 U. -/
theorem cell_ok {r : α} (hr : 0 ≤ r) (hr2 : r ^ 2 = 3) (hs : Bd σ 1) {rt : α → α} (hrt : IsRt rt) {i : Nat} {m h : Int}
    {c : Cell} {o : Out} (e : cellI i m h c = some o) :
    ∃ (tot : F) (U : Int), outE c.kx c.ky tot U = o ∧ tot.m < 2 ^ 114 ∧ c.kx + c.ky ≤ 20 ∧ ∀ u v : α, Bd u 1 → Bd v 1 →
      (nd r c.ch (cX c u) (cY c v)).2.v ≠ 0 ∧ 0 < (@gm α arA (sOf m h σ) (cubO r (pie i) c.ch (cX c u) (cY c v))).g ∧
        ∃ Z, E3 u v σ tot Z ∧ Bd (Wx (der i) rt r (pie i) c.ch (sOf m h σ) (cX c u) (cY c v) - Z) (P 40 * (U : α)) := by
  have I : (der i = 0 ∧ cellI i m h c = cellZ (pie i) m h c) ∨ ∃ j, i = j + 2 := match i with | 0 | 1 => .inl ⟨rfl, rfl⟩ | j + 2 => .inr ⟨j, rfl⟩
  rcases I with ⟨d, z⟩ | ⟨i, rfl⟩
  · rw [z] at e; unfold cellZ at e; rw [d]; obtain ⟨q, a, b⟩ := bindO_some e
    have Q := fun u v hu hv => cellCubO_sound (r := r) (u := u) (v := v) hu hv hr hr2 a
    have R := fun u v hu hv => gmR (σ := σ) hu hv hs (sMod_ok m h u v σ) ((Q u v hu hv).2.turn (pie i))
    change c0C c.kx c.ky ((gm (A := G) (sMod m h) (turnT (A := F) (pie i) q)).g, (gm (A := G) (sMod m h) (turnT (A := F) (pie i) q)).M) = some o at b
    generalize gm (A := G) (sMod m h) (turnT (A := F) (pie i) q) = t at *
    unfold c0C c0B c0A at b
    obtain ⟨c1, c4, c5, c6⟩ := okP_some b
    refine ⟨_, _, c6, c4, c5, fun u v hu hv => ⟨(Q u v hu hv).1, ?_⟩⟩
    have R := R u v hu hv
    obtain ⟨g0, p, θ, W, hp, e1, e2, w⟩ := root_pt hu hv hs hrt R.g c1
    have B := part0R hu hv hs R.M hp
    have A := w 0 B c4
    rw [Wi_part0, ← e1] at A; exact ⟨g0, _, B, A⟩
  · unfold cellI cellS at e; obtain ⟨q, a, b⟩ := bindO_some e
    have Q := fun u v hu hv => cellCubO_sound (r := r) (u := u) (v := v) hu hv hr hr2 a
    have R := fun u v hu hv => gmR (σ := σ) hu hv hs (sMod_ok m h u v σ) (Q u v hu hv).2
    change c2C c.kx c.ky (gm (A := G) (sMod m h) q) (gms (A := G) (sMod m h) q) = some o at b
    generalize gm (A := G) (sMod m h) q = t at *
    generalize gms (A := G) (sMod m h) q = z at *
    unfold c2C c2B c2A at b
    obtain ⟨c1, c4, c5, c6⟩ := okP_some b
    refine ⟨_, _, c6, c4, c5, fun u v hu hv => ⟨(Q u v hu hv).1, ?_⟩⟩
    have R := R u v hu hv
    obtain ⟨g0, p, θ, W, hp, e1, e2, w⟩ := root_pt hu hv hs hrt R.g c1
    obtain ⟨B1, B2, B3⟩ := pt3R hu hv hs R hp
    refine ⟨g0, _, Tadd hu hv hs (Tadd hu hv hs B1 B2) B3, ?_⟩
    have c4 : _ + _ + _ < 2 ^ 114 := c4
    have A := ((w 0 B1 (by omega)).add (w 1 B2 (by omega))).add (w 2 B3 (by omega))
    rw [← Semiring.left_distrib, ← Semiring.left_distrib, ← Ring.intCast_add, ← Ring.intCast_add] at A
    rw [Wi_pt3, ← e1, ← e2] at A; exact A
end Cert
end
