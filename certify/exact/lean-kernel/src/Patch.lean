/- One patch: the answer of the program encloses the integral, and the surface has no crease there. -/
import Bounds
section
open Lean Lean.Grind Std Spec
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v σ s : α}
/-! ## the program encloses the exact formulas -/
/-- f on all entries -/
def GM.map {A B} (f : A → B) (t : GM A) : GM B := ⟨f t.g, f t.g', f t.M, f t.M'⟩
attribute [local instance] arA in
/-- g, M and their derivatives as computed by the program enclose the exact ones: they can be computed for pairs (model, value) -/
theorem gmR (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1) (I : Ar F) (e : I = arS L3) {x : F} (hx : E3 u v σ x s) {q : T3 (Md kp3 1975 (mo u v σ))} (f : Four3 q) :
    ∃ (t : GM (Md kp3 1975 (mo u v σ))) (z : Md kp3 1975 (mo u v σ) × Md kp3 1975 (mo u v σ)),
      gm (A := F) x (q.map (·.1.1)) = t.map (·.1.1) ∧ gm s (q.map (·.1.2)) = t.map (·.1.2) ∧
      gms (A := F) x (q.map (·.1.1)) = (z.1.1.1, z.2.1.1) ∧ gms s (q.map (·.1.2)) = (z.1.1.2, z.2.1.2) := by
  letI := arM ok3 (wt3 hu hv hs) I e
  refine ⟨gm ⟨(x, s), hx⟩ q, gms ⟨(x, s), hx⟩ q, ?_⟩
  obtain ⟨p, q, r⟩ := q; obtain ⟨⟨_, _, _, _, rfl⟩, ⟨_, _, _, _, rfl⟩, ⟨_, _, _, _, rfl⟩⟩ := f
  exact ⟨rfl, rfl, rfl, rfl⟩
/-! ## the exact formulas are the derivatives in s -/
/-- f' and f2 are the first two derivatives of f -/
def D2 (f f' f2 : α → α) : Prop := ∀ t, HasD f (f' t) t ∧ HasD f' (f2 t) t
section
variable {f f' f2 g g' g2 : α → α} (h : D2 f f' f2) (k : D2 g g' g2)
include h
/-- rules for first and second derivatives -/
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
macro "ar" : tactic => `(tactic| (simp only [Cert.dot, Cert.dot', dots, Cert.crs, crs', crss, Ar.d2, Ar.d3, Ar.d4, Ar.d6, Ar.sc, Ar.cst, P_zero, P1, P2, c2, c1']))
section
variable {a a' a2 b b' b2 : α → V3 α} (h : VD a a' a2) (k : VD b b' b2)
include h
/-- the formulas of the program for the derivatives of a·a, a·b and a × b are right -/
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
/-- the shapes of the path have four coefficients for each coordinate -/
theorem cubO_four (r : α) (j k : Nat) (x y : α) : Four3 (cubO r j k x y) :=
  cubI_four r j k x y _ _
/-- the program evaluates coordinate polynomials correctly -/
theorem ev4_v (f : D5 α → α) {l : List (D5 α)} (h : Four l) : ev4 (pws s) f l = evD s f l := by
  obtain ⟨a, b, c, d, rfl⟩ := h; simp only [ev4, evD, pws]; ar; grind
/-- and their derivatives in s -/
theorem ev4_D (f : D5 α → α) {l : List (D5 α)} (h : Four l) : D2 (fun s => ev4 (pws s) f l) (fun s => ev4' (pws s) f l) (fun s => ev4s (pws s) f l) := by
  obtain ⟨a, b, c, d, rfl⟩ := h
  have X : D2 (fun t : α => t) (fun _ => 1) (fun _ => 0) := fun t => ⟨.id t, .cst 1 t⟩
  have C : ∀ c : α, D2 (fun _ => c) (fun _ => 0) (fun _ => 0) := fun c t => ⟨.cst c t, .cst 0 t⟩
  exact ((C (f a)).add (X.mul ((C (f b)).add (X.mul ((C (f c)).add (X.mul (C (f d)))))))).congr fun t => by simp only [ev4, ev4', ev4s, pws]; ar; grind
theorem vec_D (f : D5 α → α) {q : T3 α} (h : Four3 q) : VD (fun s => vec (pws s) f q) (fun s => vec' (pws s) f q) (fun s => vecs (pws s) f q) :=
  ⟨ev4_D f h.1, ev4_D f h.2.1, ev4_D f h.2.2⟩
/-- g', g'' and M', M'' of the program are the derivatives of g and M -/
theorem gm_D {q : T3 α} (h : Four3 q) : D2 (fun s => (gm s q).g) (fun s => (gm s q).g') (fun s => (gms s q).1) ∧
    D2 (fun s => (gm s q).M) (fun s => (gm s q).M') (fun s => (gms s q).2) := by
  have a := vec_D D5.x h; have b := vec_D D5.y h; have n := a.crs b
  have F := (a.dot b).smul 2; have l := (vec_D D5.yy h).dot n; have m := (vec_D D5.xy h).dot n; have k := (vec_D D5.xx h).dot n
  refine ⟨n.sq, (((a.sq.mul l).add ((F.mul m).smul (-1))).add (b.sq.mul k)).congr fun t => ?_⟩
  simp only [gm, gms, gmsP, gmsV, gmsF, m2N, m2F, v5, v5', v5s, Ar.d3, Ar.d6, Ar.sc, P_zero]; grind
/-- the vector as a function on the three coordinates -/
def vV (a : V3 α) : Vec α
  | 0 => a.x
  | 1 => a.y
  | 2 => a.z
/-- g and M of the program are those of the claim -/
theorem gm_eq (r : α) (j : Nat) (k : Fin 4) (x y : α) :
    (gm s (cubO r j k.val x y)).g = Spec.g (pj r j k s x y) ∧ (gm s (cubO r j k.val x y)).M = Spec.M (pj r j k s x y) := by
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
/-- h is one fourth of the 0-th density formula -/
theorem h_eq (r : α) (rt : α → α) (j : Nat) (k : Fin 4) (s x y : α) : Spec.h (pj r j k s x y) rt = Wx 0 rt r j k.val s x y / 4 := by
  unfold Wx Spec.h; rw [← (gm_eq ..).1, ← (gm_eq ..).2]; simp only [Wi]; grind
/-- the other two density formulas are the derivatives of the first in s -/
theorem h_D (r : α) {rt : α → α} (hrt : IsRt rt) (j : Nat) (k : Fin 4) (x y : α) (g0 : 0 < Spec.g (pj r j k s x y)) :
    HasD (fun t => Wx 0 rt r j k.val t x y / 4) (Wx 1 rt r j k.val s x y / 4) s ∧ HasD (fun t => Wx 1 rt r j k.val t x y / 4) (Wx 2 rt r j k.val s x y / 4) s := by
  obtain ⟨G, M⟩ := gm_D (cubO_four r j k.val x y)
  obtain ⟨G, G1⟩ := G s; obtain ⟨M, M1⟩ := M s
  rw [← (gm_eq ..).1] at g0
  have Y := G.rt hrt g0
  have I := G.inv (by grind)
  exact ⟨(((M.mul M).mul Y).smul (1 / 4)).congr (fun t => by simp only [Wx, Wi]; grind) (by simp only [Wx, Wi]; grind),
    ((((M.mul M1).mul Y).smul (1 / 2)).sub (((((M.mul M).mul Y).mul G1).mul I).smul (5 / 8))).congr
      (fun t => by simp only [Wx, Wi]; grind) (by simp only [Wx, Wi]; grind)⟩
/-! ## rounding and the guess -/
/-- `upI` rounds the product of two numbers with 40 binary digits up -/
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
/-- and so for the distance between θ w^j and θ -/
theorem powI_gap {θ w : α} {iv : Int} (h : Bd (θ - 1) (P 40 * (iv : α) * (P 40 * (iv : α)) * (P 40 * (iv : α)) - 1)) (k : Bd (w - 1) (P 40 * (iv : α) - 1)) :
    ∀ j, Bd (θ * (w ^ j - 1)) (P 40 * (powI iv (2 + j) : α) - P 40 * (powI iv 2 : α))
  | 0 => by rw [show θ * (w ^ 0 - 1) = 0 by grind]; exact Bd.zero.mono (by grind)
  | j + 1 => by
    have a := powI_gap h k j
    have t := powI_sound h k 0
    have b := upI_le (α := α) (powI iv (2 + j)) iv
    rw [show θ * w ^ 0 - 1 = θ - 1 by grind, show 2 + 0 = 2 from rfl] at t
    rw [show θ * (w ^ (j + 1) - 1) = θ * (w ^ j - 1) * (w - 1) + θ * (w ^ j - 1) + (θ - 1) * (w - 1) + (w - 1) by grind]
    exact ((((a.mul k).add a).add (t.mul k)).add k).mono (by show _ ≤ P 40 * (upI (powI iv (2 + j)) iv : α) - _; grind)
/-- `upN` rounds up -/
theorem upN_le (k : Nat) (a b : Int) : P k * ((a : α) * (b : α)) ≤ (upN k a b : α) := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left (fdiv (α := α) (a * b) (m := 2 ^ k) (Int.pow_pos (by decide))).2 (Pn (α := α) k)
  have e : P k * ((2 ^ k : Int) : α) = 1 := by rw [cast_two_pow]; exact P_mul_pow k
  unfold upN; rw [Ring.intCast_add, Ring.intCast_one]; rw [Ring.intCast_mul] at h
  generalize ((2 ^ k : Int) : α) = N at *
  grind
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
local notation "ℍ" => 332306998946228968225951765070086144
/-- one entry is at most the sum of all -/
theorem gd_ab (a : List Int) (i : Nat) : (a.getD i 0).natAbs ≤ abL a := by
  induction a generalizing i <;> cases i <;> simp only [abL, List.getD_nil, List.getD_cons_zero, List.getD_cons_succ] <;> grind
/-- the digits that stand for a list of coefficients -/
theorem map_dg (n : Nat) (a : List Int) : (ixl n a).map dg = a.map fun x => (x + ℍ).toNat := by induction a generalizing n <;> grind [ixl, dg]
/-- `dgt` reads off the coefficients of a model -/
theorem dgt_ok {t : F} {a : List Int} (r : Rp kp3 1975 t a) (hm : t.m < 2 ^ 118) {i : Nat} (hi : i < 3969) : dgt (t.c + (L3.H : Nat)).toNat i = a.getD i 0 := by
  have Z := zs_all (3969 - a.length)
  have ln : (a ++ zs (3969 - a.length)).length = L3.n := by have := r.l; simp [zs]; show _ = 3969; omega
  have hs : abL (a ++ zs (3969 - a.length)) < ℍ := by rw [ab_z Z]; have := r.m; omega
  have T := T_eq ok3 ln hs
  have D := pn_digit ((ixl 0 (a ++ zs (3969 - a.length))).map dg) i fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; have := (dg_lt hs y hy).1; omega
  rw [← T, pk_z Z, r.c, map_dg] at D
  have b := gd_ab a i; have := r.m
  have e : ((a ++ zs (3969 - a.length)).map fun x => (x + ℍ).toNat).getD i 0 = (a.getD i 0 + ℍ).toNat := by
    change _ = 3969 at ln; grind [zs]
  show ((_ >>> (128 * i) % 2 ^ 128 : Nat) : Int) - 2 ^ 118 = _
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  exact (congrArg (fun n : Nat => (n : Int) - 2 ^ 118) (D.trans e)).trans (by omega)
/-- the sum of g i · w i over the slots i in a list -/
def sF (w : Nat → α) (g : Nat → Int) : List Nat → α
  | [] => 0
  | i :: L => (g i : α) * w i + sF w g L
/-- a sum over two lists -/
theorem sF_app (w : Nat → α) (g : Nat → Int) (L M : List Nat) : sF w g (L ++ M) = sF w g L + sF w g M := by
  induction L <;> simp only [List.nil_append, List.cons_append, sF] <;> grind
theorem sF_filter {w : Nat → α} {g : Nat → Int} {q : Nat → Bool} {L : List Nat} (h : ∀ i ∈ L, q i = false → g i = 0 ∨ w i = 0) :
    sF w g L = sF w g (L.filter q) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have := Ring.intCast_zero (α := α)
    rw [List.filter_cons, sF, ih fun j m => h j (.tail _ m)]; cases c : q i
    · rcases h i (.head _) c with e | e <;> rw [e] <;> simp only [Bool.false_eq_true, if_false] <;> grind
    · rfl
/-- the value at w of the polynomial in the model t, whose coefficients are digits of t.c -/
def mv (w : Nat → α) (t : F) : α := sF w (dgt (t.c + (L3.H : Nat)).toNat) (List.range' 0 1975)
/-- a polynomial as such a sum -/
theorem evl_sF (w : Nat → α) (g : Nat → Int) : ∀ (N n : Nat) (a : List Int), a.length ≤ N → (∀ i, i < N → g (n + i) = a.getD i 0) →
      evl w n a = sF w g (List.range' n N)
  | 0, _, [], _, _ => rfl
  | N + 1, n, a, l, h => by
    have t : evl w n a = (g n : α) * w n + evl w (n + 1) a.tail := by
      have := h 0 (by omega); have := Ring.intCast_zero (α := α); cases a <;>
        simp only [Nat.add_zero, List.getD_nil, List.getD_cons_zero, evl, List.tail] at * <;> rw [this] <;> grind
    rw [t, evl_sF w g N (n + 1) a.tail (by simp; omega) fun i hi => by have := h (i + 1) (by omega); cases a <;> grind]; rfl
/-- the coefficients of a model can be read off, and those that are not kept are 0 -/
theorem Rp.val {t : F} {a : List Int} (r : Rp kp3 1975 t a) (hm : t.m < 2 ^ 118) (w : Nat → α) :
    evl w 0 a = mv w t ∧ ∀ i, i < 1975 → kp3 i = false → dgt (t.c + (L3.H : Nat)).toNat i = 0 := by
  have D := fun i (h : i < 1975) => dgt_ok r hm (i := i) (by omega)
  have S : ∀ (a : List Int) n, Sp kp3 n a → ∀ i, kp3 (n + i) = false → a.getD i 0 = 0 := fun a => by
    induction a with
    | nil => simp
    | cons z a ih => intro n s i h; cases i with | zero => exact s.1 h | succ i => exact ih (n + 1) s.2 i (by grind)
  exact ⟨evl_sF w _ 1975 0 a r.l fun i h => by rw [Nat.zero_add]; exact D i h, fun i h k => (D i h).trans (S a 0 r.s i (by rwa [Nat.zero_add]))⟩
/-- a model encloses x: x is close to the value of its polynomial -/
theorem E3.val {t : F} {x : α} (h : E3 u v σ t x) (hm : t.m < 2 ^ 118) : Bd (QQ * x - mv (mo u v σ) t) (nc t.e) := by
  obtain ⟨a, r, b⟩ := h hm; rwa [(r.val hm _).1] at b
/-! ## integrals of polynomials -/
/-- the integral of monomial i -/
def mm (σ : α) (i : Nat) : α := mom (i % 21) * mom (i / 21 % 21) * σ ^ (i / 441)
section
variable (H : Complete α)
include H
/-- the integral of a constant -/
theorem J_cst (c : α) : Sq (fun _ _ => c) ∧ integral2 (fun _ _ => c) = 4 * c := by
  obtain ⟨a, b⟩ := (rules H).smul c _ ((rules H).mon 0 0).1
  have e : (fun u v : α => c * (u ^ 0 * v ^ 0)) = fun _ _ => c := by funext u v; grind
  rw [e] at a b; exact ⟨a, by rw [b, ((rules H).mon 0 0).2]; simp [mom]; grind⟩
/-- the integral of a polynomial -/
theorem sF_J (σ : α) (g : Nat → Int) : ∀ L, Sq (fun u v => sF (mo u v σ) g L) ∧ integral2 (fun u v => sF (mo u v σ) g L) = sF (mm σ) g L
  | [] => by have := J_cst H 0; exact ⟨this.1, this.2.trans (Semiring.mul_zero _)⟩
  | i :: L => by
    have M := (rules H).mon (i % 21) (i / 21 % 21)
    have M2 := (rules H).smul ((g i : α) * σ ^ (i / 441)) _ M.1
    have A := (rules H).add _ _ M2.1 (sF_J σ g L).1
    rw [M2.2, M.2, (sF_J σ g L).2] at A
    have e : (fun u v => sF (mo u v σ) g (i :: L)) = fun u v => (g i : α) * σ ^ (i / 441) * (u ^ (i % 21) * v ^ (i / 21 % 21)) + sF (mo u v σ) g L := by
      funext u v; simp only [sF, mo]; grind
    rw [e]
    exact ⟨A.1, A.2.trans (by simp only [sF, mm]; grind)⟩
/-- f is close to a polynomial, so its integral is close to the integral of the polynomial -/
theorem int_bd {f : α → α → α} (hf : Sq f) {t : F} {E : α} (h : ∀ u v, Bd u 1 → Bd v 1 → Bd (QQ * f u v - mv (mo u v σ) t) E) :
    Bd (QQ * integral2 f - mv (mm σ) t) (4 * E) := by
  have k0 := (rules H).smul QQ _ hf
  have k1 := sF_J H σ (dgt (t.c + (L3.H : Nat)).toNat) (List.range' 0 1975)
  have c := J_cst H (-E)
  have a1 := (rules H).add _ _ k0.1 c.1; have a2 := (rules H).add _ _ k1.1 c.1
  have m1 := (rules H).mono _ _ a1.1 k1.1 fun u v h1 h2 h3 h4 => by have := (h u v ⟨h1, h2⟩ ⟨h3, h4⟩).2; unfold mv at this; grind
  have m2 := (rules H).mono _ _ a2.1 k0.1 fun u v h1 h2 h3 h4 => by have := (h u v ⟨h1, h2⟩ ⟨h3, h4⟩).1; unfold mv at this; grind
  unfold mv; constructor <;> grind
end
/-- odd powers have integral 0 -/
theorem mom_odd {n : Nat} (h : n % 2 ≠ 0) : (mom n : α) = 0 := by unfold mom; rw [ite_eq_right h]; grind
def qk (i : Nat) : Bool := kp3 i && decide (i % 21 % 2 = 0) && decide (i / 21 % 21 % 2 = 0)
set_option maxRecDepth 20000 in
/-- the slots that count: kept, and even in u and v -/
theorem qk_eq : (List.range' 0 1975).filter qk = (List.range 5).flatMap fun k => evens.map (441 * k + ·.1) := by decide +kernel
theorem evens_ok : ∀ p ∈ evens, p.1 < 441 ∧ p.1 % 21 % 2 = 0 ∧ p.1 / 21 % 2 = 0 ∧ (p.1 % 21 + 1) * (p.1 / 21 + 1) * p.2 = 207900 := by decide
/-- `intK` adds up the part with σ^k -/
theorem blk (T : Nat) (σ : α) (k : Nat) : 51975 * sF (mm σ) (dgt T) (evens.map (441 * k + ·.1)) = σ ^ k * (intK T (441 * k) evens : α) := by
  have h := evens_ok
  generalize evens = L at h
  induction L with
  | nil => simp only [List.map_nil, sF, intK, Ring.intCast_zero]; grind
  | cons p L ih =>
    obtain ⟨j, w⟩ := p
    obtain ⟨h1, h2, h3, h4⟩ := h _ (.head _); have ih := ih fun q m => h q (.tail _ m)
    simp only at h1 h2 h3 h4
    simp only [List.map_cons, sF, intK, Int.add_def, Int.mul_def, Nat.add_eq, Ring.intCast_add, Ring.intCast_mul]
    have M : mm σ (441 * k + j) = mom (j % 21) * mom (j / 21) * σ ^ k := by
      unfold mm; rw [show (441 * k + j) % 21 = j % 21 by omega, show (441 * k + j) / 21 % 21 = j / 21 by rw [show (441 * k + j) / 21 = 21 * k + j / 21 by omega]; omega, show (441 * k + j) / 441 = k by omega]
    have e : 51975 * (mom (j % 21) * mom (j / 21)) = ((Int.ofNat w : Int) : α) := by
      have q : ((((j % 21 + 1 : Nat) : Int) : α) * (((j / 21 + 1 : Nat) : Int) : α)) * ((Int.ofNat w : Int) : α) = 207900 := by
        rw [← Ring.intCast_mul, ← Ring.intCast_mul]; exact (congrArg (fun n : Nat => ((n : Int) : α)) h4).trans (Ring.intCast_ofNat 207900)
      have a0 := OrderedRing.pos_intCast_of_pos (R := α) _ (show (0:Int) < ((j % 21 + 1 : Nat) : Int) by omega); have b0 := OrderedRing.pos_intCast_of_pos (R := α) _ (show (0:Int) < ((j / 21 + 1 : Nat) : Int) by omega)
      unfold mom; rw [if_pos h2, if_pos h3, ← Ring.intCast_natCast (j % 21 + 1), ← Ring.intCast_natCast (j / 21 + 1), Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      generalize (((j % 21 + 1 : Nat) : Int) : α) = a at *; generalize (((j / 21 + 1 : Nat) : Int) : α) = b at *; generalize ((Int.ofNat w : Int) : α) = w at *
      have i := Field.mul_inv_cancel (show a ≠ 0 by grind); have j := Field.mul_inv_cancel (show b ≠ 0 by grind)
      rw [show 51975 * (2 * a⁻¹ * (2 * b⁻¹)) = 207900 * (a⁻¹ * b⁻¹) by grind, ← q, show a * b * w * (a⁻¹ * b⁻¹) = a * a⁻¹ * (b * b⁻¹) * w by grind, i, j]; grind
    rw [M]; grind
/-- 51975 times the integral of the polynomial in t, as the program computes it -/
theorem intK_eq {t : F} {a : List Int} (r : Rp kp3 1975 t a) (hm : t.m < 2 ^ 118) (σ : α) :
    let T := (t.c + (L3.H : Nat)).toNat
    51975 * mv (mm σ) t = (intK T 0 evens : α) + σ * (intK T 441 evens : α) + σ ^ 2 * (intK T 882 evens : α) + σ ^ 3 * (intK T 1323 evens : α) + σ ^ 4 * (intK T 1764 evens : α) := by
  intro T
  have b0 := blk T σ 0; have b1 := blk T σ 1; have b2 := blk T σ 2; have b3 := blk T σ 3; have b4 := blk T σ 4
  have e := (r.val hm (mm σ)).2
  unfold mv; rw [sF_filter (q := qk) fun i l h => ?_, qk_eq]
  · simp only [List.range, List.range.loop, List.flatMap_cons, List.flatMap_nil, sF_app, Nat.reduceMul] at *; simp only [sF]; grind
  · by_cases c : i % 21 % 2 = 0 ∧ i / 21 % 21 % 2 = 0
    · simp only [qk, c.1, c.2, decide_true, Bool.and_true] at h; exact .inl (e i (by simpa using l) h)
    · right; unfold mm; by_cases d : i % 21 % 2 = 0
      · rw [mom_odd fun e => c ⟨d, e⟩]; grind
      · rw [mom_odd d]; grind
/-! ## the model of s -/
/-- s = (m + σ h)/2^20 -/
def sOf (m h : Int) (σ : α) : α := ((m : α) + σ * (h : α)) * P 20
/-- the model `sMod` encloses s -/
theorem sMod_ok (m h : Int) (u v σ : α) : E3 u v σ (sMod m h) (sOf m h σ) := by
  refine Enc.two 440 (by decide) (by decide) (by decide) (mo_0 _ _ _) (x := m * 2 ^ 20) (y := h * 2 ^ 20) (by omega) ?_
  have e : (P 20 : α) * QQ = 2 ^ 20 := by unfold QQ; rw [nc_pow, ← P_neg_nat, ← P_neg_nat, ← P_add]; congr 1
  have m1 : mo u v σ (1 + 440) = σ := by simp only [mo]; grind
  unfold sOf; rw [m1, Ring.intCast_mul, Ring.intCast_mul, cast_two_pow, ← e]; grind
/-! ## cells -/
/-- the integral of f over a cell -/
noncomputable def cInt (f : α → α → α) (c : Cell) : α := P ((c.kx : Int) + c.ky) * integral2 (fun u v => f (cX c u) (cY c v))
/-- halving the width -/
theorem hP (k : Nat) : (P ((k + 1 : Nat) : Int) : α) = P k / 2 := by
  have := P_add (α := α) k 1; rw [P1] at this; rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, this]; grind
/-- the two halves of a cell in the coordinates of the cell -/
theorem split_eq (c : Cell) (d : Bool) (x : α) :
    cX (split c d).1 x = cX c (bif d then x else (x - 1) / 2) ∧ cX (split c d).2 x = cX c (bif d then x else (x + 1) / 2) ∧
    cY (split c d).1 x = cY c (bif d then (x - 1) / 2 else x) ∧ cY (split c d).2 x = cY c (bif d then (x + 1) / 2 else x) := by
  cases d <;> simp only [split, cX, cY, cond_true, cond_false, hP, Ring.intCast_sub, Ring.intCast_add, Ring.intCast_mul, c2, c1'] <;> grind
/-- the integral over a cell is the sum of those over its halves -/
theorem split_int (H : Complete α) {f : α → α → α} {c : Cell} (d : Bool) (h : Sq (fun u v => f (cX c u) (cY c v))) :
    Sq (fun u v => f (cX (split c d).1 u) (cY (split c d).1 v)) ∧ Sq (fun u v => f (cX (split c d).2 u) (cY (split c d).2 v)) ∧
      cInt f c = cInt f (split c d).1 + cInt f (split c d).2 := by
  simp only [cInt, split_eq]
  cases d
  · obtain ⟨a, b, e⟩ := (rules H).halfu _ h
    exact ⟨a, b, by rw [e]; simp only [split, cond_false, cond_true, P_add, hP]; grind⟩
  · obtain ⟨a, b, e⟩ := (rules H).halfv _ h
    exact ⟨a, b, by rw [e]; simp only [split, cond_false, cond_true, P_add, hP]; grind⟩
/-- the four start cells are the four rectangles -/
abbrev start (k : Fin 4) : Cell := roots.getD k.val default
/-- the coordinates of the start cells -/
theorem root_eq (k : Fin 4) : (∀ u : α, cX (start k) u = cx k + hx k * u) ∧ (∀ v : α, cY (start k) v = hy k * v) ∧
    (P (((start k).kx : Int) + (start k).ky) : α) = hx k * hy k ∧ (start k).ch = k.val := by
  match k with
  | 0 | 1 | 2 | 3 =>
    refine ⟨fun _ => ?_, fun _ => ?_, ?_, rfl⟩ <;> simp [start, roots, cX, cY, cx, hx, hy, P1, P2, P3, P_zero, c1',
      Ring.intCast_zero, show (3 : Fin 4).val = 3 from rfl] <;> grind
/-- (u, v) in [-1,1]² gives a point of the rectangle -/
theorem in_rect (k : Fin 4) {u v : α} (hu : Bd u 1) (hv : Bd v 1) : InRect k (cx k + hx k * u) (hy k * v) := by
  obtain ⟨a, _⟩ := (Bd.self (lle (hx_pos (α := α) k))).mul hu; obtain ⟨b, _⟩ := (Bd.self (lle (hy_pos (α := α) k))).mul hv
  and_intros <;> grind
/-- every point of rectangle k comes from local coordinates in the start cell -/
theorem root_surj (k : Fin 4) {x y : α} (h : InRect k x y) : ∃ u v : α, Bd u 1 ∧ Bd v 1 ∧ cX (start k) u = x ∧ cY (start k) v = y := by
  obtain ⟨h1, h2, h3⟩ := h
  have S : ∀ {a z : α}, 0 < a → Bd z a → Bd (z * a⁻¹) 1 ∧ a * (z * a⁻¹) = z := fun {a z} p b => by
    have i : a * a⁻¹ = 1 := Field.mul_inv_cancel (by grind)
    have := b.mul (Bd.self (lle (inv_pos p))); rw [i] at this; exact ⟨this, by grind⟩
  have a := S (hx_pos k) (show Bd (x - cx k) (hx k) from ⟨by grind, by grind⟩); have b := S (hy_pos k) h3
  exact ⟨_, _, a.1, b.1, by simp only [root_eq]; grind, by simp only [root_eq]; exact b.2⟩
/-! ## the guess p for g^(-1/2) -/
/-- a bound for x from its model -/
theorem up3 (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1) {f : F} {x : α} (h : E3 u v σ f x) (hm : f.m < 2 ^ 118) : Bd x (P 40 * ((F.sup f : Int) : α)) := by
  have := (Enc.sup (wt3 hu hv hs).b h hm).scale (Pn (α := α) 40)
  rwa [show P 40 * (QQ * x) = P 40 * QQ * x by grind, show P 40 * QQ = (1:α) from p40, Semiring.one_mul] at this
section
variable (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1)
include hu hv hs
/-- the guess encloses some value -/
theorem guess_ex {g : F} {x : α} (h : E3 u v σ g x) : ∃ y, E3 u v σ (guessP g) y := by
  letI := arM ok3 (wt3 hu hv hs) instArG arF_eq.2
  obtain ⟨z, hz⟩ := Enc.strip h
  have N : ∀ {p}, (∃ y : α, E3 u v σ p y) → ∃ y : α, E3 u v σ (nwP (t1 g.strip (F.cst 1 1)) p) y := fun {p} ⟨y, hp⟩ =>
    let q : Md kp3 1975 (mo u v σ) := ⟨(p, y), hp⟩; let z : Md kp3 1975 (mo u v σ) := ⟨(g.strip, z), hz⟩
    have E : E3 u v σ (t2 p (F.cst 3 1) (F.neg (t1 (t1 (t1 g.strip (F.cst 1 1)) p) p)) p) _ := (Ar.d2 q (Ar.cst 3 1) (-(z * Ar.cst 1 1 * q * q)) q).2
    Enc.strip E
  exact N (N (N (N ⟨_, cst_one ok3 (wt3 hu hv hs) _ 40⟩)))
/-- a model whose constant coefficient is more than half of the sum of all is positive -/
theorem pos_ok {p : F} {y : α} (h : E3 u v σ p y) (he : p.e = 0) (hm : p.m < 2 ^ 118) (hc : (p.m : Int) < 2 * F.c0 L3 p) : 0 < y := by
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
    exact Classical.byContradiction fun c => by have := mul_nn (lle (QQ_pos (α := α))) (show 0 ≤ -y by grind); grind
/-- a guess p that passes the checks gives g > 0; and rt g = g^(-5/2), 1/g in terms of p -/
theorem root_pt {rt : α → α} (hrt : IsRt rt) {g : F} {x : α} (hg : E3 u v σ g x)
    (h : (guessP g).m < 2 ^ 118 ∧ F.sup (dfc (A := G) g (guessP g)) < 2 ^ 38 ∧ ((guessP g).m : Int) < 2 * F.c0 L3 (guessP g)) :
    0 < x ∧ ∃ q θ w, E3 u v σ (guessP g) q ∧ rt x = q ^ 5 * θ ∧ x⁻¹ = q ^ 2 * w ∧ Bd (θ - 1) (P 40 * (kapp (F.sup (dfc (A := G) g (guessP g))) 2 : α)) ∧
      ∀ j : Nat, Bd (θ * (w ^ j - 1)) (P 40 * ((kapp (F.sup (dfc (A := G) g (guessP g))) (2 + j) - kapp (F.sup (dfc (A := G) g (guessP g))) 2 : Int) : α)) := by
  obtain ⟨q, hp⟩ := guess_ex hu hv hs hg
  obtain ⟨h0, h1, h2⟩ := h
  have q0 := pos_ok hu hv hs hp rfl h0 h2
  have D := up3 hu hv hs (f := dfc (A := G) g (guessP g)) (x := @dfc α arA x q)
    (letI := arM ok3 (wt3 hu hv hs) instArG arF_eq.2; (dfc ⟨(g, x), hg⟩ ⟨(guessP g, q), hp⟩ : Md kp3 1975 (mo u v σ)).2)
    (by have : _ + _ < 2 ^ 38 := h1; omega)
  rw [show @dfc α arA x q = 1 - x * (q * q) by simp only [dfc, cst1]; exact congrArg (1 - ·) (Semiring.mul_assoc x q q)] at D
  generalize F.sup (dfc (A := G) g (guessP g)) = d at *
  have pq := p40 (α := α)
  have hlt : P 40 * (((d : Nat) : Int) : α) < 1 := by
    have := OrderedRing.mul_lt_mul_of_pos_left (cast_lt (α := α) (show (d : Int) < 2 ^ 40 by omega)) (P_pos (α := α) 40); rwa [pq] at this
  have hc := recip (α := α) (m := 2 ^ 40 - (d:Int)) (by omega)
  rw [Ring.intCast_sub _ (d:Int), show ∀ a b : α, P 40 * (a - b) = P 40 * a - P 40 * b by intros; grind, pq] at hc
  have g0 := (g_pos D hlt).1
  obtain ⟨θ, W, e1, e2, b1, b2⟩ := root_rel q0 D hlt hc (hrt x g0).1 (hrt x g0).2
  have t := powI_sound b1 b2 0
  rw [show θ * W ^ 0 - 1 = θ - 1 by grind] at t
  refine ⟨g0, q, θ, W, hp, e1, e2, t.mono ?_, fun j => (powI_gap b1 b2 j).mono ?_⟩
  · unfold kapp; rw [Ring.intCast_sub, show 2 + 0 = 2 from rfl]; grind
  · unfold kapp; rw [Ring.intCast_sub, Ring.intCast_sub, Ring.intCast_sub]; grind
end
/-! ## from bounds at the points to the integral -/
/-- what an `Out` says about a quantity X: 51975·2^60·X is a0 + a1 σ + ... up to er -/
def OutOK (σ : α) (o : Out) (X : α) : Prop :=
  Bd (51975 * (QQ * 2 ^ 20) * X - ((o.a0 : α) + σ * (o.a1 : α) + σ ^ 2 * (o.a2 : α) + σ ^ 3 * (o.a3 : α) + σ ^ 4 * (o.a4 : α))) (o.er : α)
/-- sums of enclosures -/
theorem OutOK.add {a b : Out} {x y : α} (h : OutOK σ a x) (k : OutOK σ b y) : OutOK σ (a.add b) (x + y) := by
  obtain ⟨h1, h2⟩ := Bd.add h k
  simp only [OutOK, Out.add, Int.add_def, Ring.intCast_add]; constructor <;> grind
/-- if the density f of a cell differs from the model tot by at most 2^-40 U, then the program's answer encloses the integral of f over the cell -/
theorem core_int (H : Complete α) {c : Cell} {tot : F} {U : Int} (c4 : tot.m < 2 ^ 118) (c5 : c.kx + c.ky ≤ 20) {f : α → α → α}
    (B : ∀ u v : α, Bd u 1 → Bd v 1 → ∃ Z : α, E3 u v σ tot Z ∧ Bd (f (cX c u) (cY c v) - Z) (P 40 * (U : α))) (hK : Sq (fun u v => f (cX c u) (cY c v))) :
    OutOK σ (outE c.kx c.ky tot U) (cInt f c) := by
  have b0 : Bd (0:α) 1 := Bd.zero.mono OrderedRing.zero_le_one
  obtain ⟨_, X, _⟩ := B 0 0 b0 b0
  obtain ⟨a, A, _⟩ := X c4
  have I := int_bd H (σ := σ) hK (t := tot) (E := (U : α) + nc tot.e) fun u v hu hv => by
    obtain ⟨Z, X, B⟩ := B u v hu hv
    have p := p40 (α := α)
    exact cast (by congr 1 <;> grind [QQ, nc]) ((B.scale (lle (QQ_pos (α := α)))).add (X.val c4))
  have KK := intK_eq A c4 σ
  have ep : (2:α) ^ 20 * P ((c.kx : Int) + c.ky) = 2 ^ (20 - (c.kx + c.ky)) := by
    have := P_mul_pow (α := α) (c.kx + c.ky)
    rw [show 20 = (20 - (c.kx + c.ky)) + (c.kx + c.ky) by omega, Semiring.pow_add, ← Int.natCast_add]; simp; grind
  have S := I.scale (mul_nn (show (0:α) ≤ 51975 by grind) (lle (pow_ps two_pos (20 - (c.kx + c.ky)))))
  unfold OutOK cInt outE
  simp only [Int.mul_def, Int.add_def, Int.ofNat_eq_natCast, Nat.sub_eq, Nat.add_eq, Ring.intCast_mul, Ring.intCast_add, cast_two_pow, nc] at *
  exact cast (by congr 1; grind) (S.mono (Std.le_of_eq (by grind)))
/-- what a passed check says -/
theorem okP_some {kx ky : Nat} {p : F} {d m : Nat} {x o : Out} (h : (bif okP kx ky p d m then some x else none) = some o) :
    (p.m < 2 ^ 118 ∧ d < 2 ^ 38 ∧ (p.m : Int) < 2 * F.c0 L3 p) ∧ m < 2 ^ 118 ∧ kx + ky ≤ 20 ∧ x = o := by
  cases b : okP kx ky p d m <;> rw [b] at h <;> cases h
  simp only [okP, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.ble_eq] at b
  exact ⟨⟨b.1.1.1.1, b.1.1.1.2, b.1.1.2⟩, b.1.2, b.2, rfl⟩
/-- mode i: which piece of the path, and which derivative -/
def pie : Nat → Nat | 0 | 2 => 0 | _ => 1
def der : Nat → Nat | 0 | 1 => 1 | _ => 2
/-- how far the first density formula is from T -/
theorem Wi_pt1 (t : GM α) (M2 g2 q θ w : α) : let r := @pt1 α arA t q
    Wi 1 t.M t.M' M2 t.g' g2 (q ^ 5 * θ) (q ^ 2 * w) - r.2.2 = r.2.2 * (θ - 1) + -(r.1 * (5 / 2 * r.2.1 * (θ * (w ^ 1 - 1)))) := by
  simp only [Wi, pt1, pt1A, Ar.d2, Ar.cst, P_zero, P1, c2]; grind
/-- and the second -/
theorem Wi_pt2 (t : GM α) (z : α × α) (q θ w : α) : let r := @pt2 α arA t z q
    Wi 2 t.M t.M' z.2 t.g' z.1 (q ^ 5 * θ) (q ^ 2 * w) - r.2.2.2.2 = r.2.2.2.2 * (θ - 1) +
      q * (-((10 * (r.2.1 * r.2.2.1) + 5 / 2 * (r.1 * r.2.2.2.1)) * (θ * (w ^ 1 - 1))) + 35 / 4 * (r.2.2.1 * r.2.2.1) * (θ * (w ^ 2 - 1))) := by
  simp only [Wi, pt2, pt2A, Ar.d2, Ar.d3, Ar.sc, Ar.cst, P_zero, P1, P2, c2]; grind
/-- the error bounds of `c1A` and `c2A` -/
theorem err1 (a b c : Nat) (k l : Int) : P 40 * ((c : Int) : α) * (P 40 * (k : α)) + P 40 * ((a : Int) : α) * (5 / 2 * (P 40 * ((b : Int) : α)) * (P 40 * ((l - k : Int) : α))) ≤
    P 40 * ((Int.add (upI c k) (upN 81 a (Int.mul (Nat.mul 5 b) (Int.sub l k))) : Int) : α) := by
  have h := upI_le (α := α) c k
  have g := OrderedRing.mul_le_mul_of_nonneg_left (upN_le (α := α) 81 a (((5 * b : Nat) : Int) * (l - k))) (Pn 40)
  have e : (P ((81 : Nat) : Int) : α) = 1 / 2 * (P 40 * P 40) := by rw [← P1, ← P_add, ← P_add]; rfl
  rw [e, Ring.intCast_mul, Int.natCast_mul, Ring.intCast_mul, show (((5 : Nat) : Int) : α) = 5 from Ring.intCast_ofNat 5] at g
  show _ ≤ P 40 * ((upI c k + upN 81 a (((5 * b : Nat) : Int) * (l - k)) : Int) : α)
  rw [Ring.intCast_add]; grind
theorem err2 (p a b c d e : Nat) (k l m : Int) : P 40 * ((e : Int) : α) * (P 40 * (k : α)) + P 40 * ((p : Int) : α) * ((10 * (P 40 * ((b : Int) : α) * (P 40 * ((c : Int) : α))) +
      5 / 2 * (P 40 * ((a : Int) : α) * (P 40 * ((d : Int) : α)))) * (P 40 * ((l - k : Int) : α)) + 35 / 4 * (P 40 * ((c : Int) : α) * (P 40 * ((c : Int) : α))) * (P 40 * ((m - k : Int) : α))) ≤
    P 40 * ((Int.add (upI e k) (upN 122 p (Int.add (Int.mul (Nat.add (Nat.mul 40 (Nat.mul b c)) (Nat.mul 10 (Nat.mul a d))) (Int.sub l k)) (Int.mul (Nat.mul 35 (Nat.mul c c)) (Int.sub m k)))) : Int) : α) := by
  have h := upI_le (α := α) e k
  have g := OrderedRing.mul_le_mul_of_nonneg_left (upN_le (α := α) 122 p (((40 * (b * c) + 10 * (a * d) : Nat) : Int) * (l - k) + ((35 * (c * c) : Nat) : Int) * (m - k))) (Pn 40)
  have e' : (P ((122 : Nat) : Int) : α) = 1 / 4 * (P 40 * P 40 * P 40) := by rw [← P2, ← P_add, ← P_add, ← P_add]; rfl
  simp only [Int.natCast_add, Int.natCast_mul, Ring.intCast_add, Ring.intCast_mul] at g
  rw [e', show (((40 : Nat) : Int) : α) = 40 from Ring.intCast_ofNat 40, show (((10 : Nat) : Int) : α) = 10 from Ring.intCast_ofNat 10, show (((35 : Nat) : Int) : α) = 35 from Ring.intCast_ofNat 35] at g
  show _ ≤ P 40 * ((upI e k + upN 122 p (((40 * (b * c) + 10 * (a * d) : Nat) : Int) * (l - k) + ((35 * (c * c) : Nat) : Int) * (m - k)) : Int) : α)
  rw [Ring.intCast_add]; grind
/-- what is proved about a cell c in rectangle k with the answer o: the surface has no crease there, and o encloses the integral of the density formula -/
def Good (r : α) (rt : α → α) (σ : α) (i : Nat) (m h : Int) (k : Fin 4) (c : Cell) (o : Out) : Prop :=
  (∀ u v, Bd u 1 → Bd v 1 → C r (za k (cX c u) (cY c v)) (zb k (cX c u) (cY c v)) ≠ 0 ∧ 0 < Spec.g (pj r (pie i) k (sOf m h σ) (cX c u) (cY c v))) ∧
    (Sq (fun u v => Wx (der i) rt r (pie i) k.val (sOf m h σ) (cX c u) (cY c v)) → OutOK σ o (cInt (Wx (der i) rt r (pie i) k.val (sOf m h σ)) c))
/-- an accepted cell is good -/
theorem cell_ok (H : Complete α) {r : α} (hr : 0 ≤ r ∧ r ^ 2 = 3) (hs : Bd σ 1) {rt : α → α} (hrt : IsRt rt) {i : Nat} {m h : Int}
    {c : Cell} {q : T3 F} {o : Out} (a : cellCubO c = some q) (b : cQ i m h c q = some o) {k : Fin 4} (hk : c.ch = k.val) : Good r rt σ i m h k c o := by
  have R : ∀ u v, Bd u 1 → Bd v 1 → C r (za k (cX c u) (cY c v)) (zb k (cX c u) (cY c v)) ≠ 0 ∧ _ := fun u v hu hv => by
    obtain ⟨n, Q, f, e, e'⟩ := cellCubO_sound hu hv hr a hk σ (pie i)
    have := gmR hu hv hs instArG arF_eq.2 (sMod_ok m h u v σ) f
    rw [e, e'] at this; exact ⟨n, this⟩
  simp only [Good, ← (gm_eq ..).1]
  suffices S : ∃ (tot : F) (U : Int), outE c.kx c.ky tot U = o ∧ tot.m < 2 ^ 118 ∧ c.kx + c.ky ≤ 20 ∧ ∀ u v : α, Bd u 1 → Bd v 1 →
      0 < (@gm α arA (sOf m h σ) (cubO r (pie i) k.val (cX c u) (cY c v))).g ∧
        ∃ Z, E3 u v σ tot Z ∧ Bd (Wx (der i) rt r (pie i) k.val (sOf m h σ) (cX c u) (cY c v) - Z) (P 40 * (U : α)) by
    obtain ⟨_, _, rfl, c4, c5, S⟩ := S
    exact ⟨fun u v hu hv => ⟨(R u v hu hv).1, (S u v hu hv).1⟩, core_int H c4 c5 fun u v hu hv => (S u v hu hv).2⟩
  generalize hT : @gm F instArG (sMod m h) (turnT (pie i) q) = t at R
  generalize hZ : @gms F instArG (sMod m h) (turnT (pie i) q) = z at R
  have I : (der i = 1 ∧ cQ i m h c q = c1C c.kx c.ky t) ∨ (der i = 2 ∧ cQ i m h c q = c2C c.kx c.ky t z) := by
    subst hT hZ; match i with | 0 | 1 => exact .inl ⟨rfl, rfl⟩ | 2 | j + 3 => exact .inr ⟨rfl, rfl⟩
  rcases I with ⟨d, I⟩ | ⟨d, I⟩
  all_goals
    rw [I] at b; obtain ⟨c1, c4, c5, c6⟩ := okP_some b
    refine ⟨_, _, c6, ?_, c5, fun u v hu hv => ?_⟩
  · exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) c4
  · obtain ⟨T, Z, rfl, e2, rfl, e4⟩ := (R u v hu hv).2
    obtain ⟨g0, p, θ, W, hp, e5, e6, t, w⟩ := root_pt hu hv hs hrt T.g.2 c1
    letI := arM ok3 (wt3 hu hv hs) instArG arF_eq.2
    simp only [Wx]; rw [d, e2, e4]; refine ⟨g0, ?_⟩
    let B := pt1 T ⟨(guessP T.g.1.1, p), hp⟩
    have c4 : B.1.1.1.m + B.2.1.1.1.m + B.2.2.1.1.m < 2 ^ 118 := c4
    have b1 := up3 hu hv hs B.1.2 (by omega); have b2 := up3 hu hv hs B.2.1.2 (by omega); have b3 := up3 hu hv hs B.2.2.2 (by omega)
    refine ⟨_, B.2.2.2, ?_⟩
    have E := Wi_pt1 (T.map (·.1.2)) Z.2.1.2 Z.1.1.2 p θ W
    rw [← e5, ← e6] at E
    refine cast (congrArg (Bd · _) E.symm) (((b3.mul t).add (b1.mul ((b2.scale (show (0:α) ≤ 5 / 2 by grind)).mul (w 1))).neg).mono ?_)
    exact err1 _ _ _ _ _
  · exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) c4
  · obtain ⟨T, Z, rfl, e2, rfl, e4⟩ := (R u v hu hv).2
    obtain ⟨g0, p, θ, W, hp, e5, e6, t, w⟩ := root_pt hu hv hs hrt T.g.2 c1
    letI := arM ok3 (wt3 hu hv hs) instArG arF_eq.2
    simp only [Wx]; rw [d, e2, e4]; refine ⟨g0, ?_⟩
    let B := pt2 T Z ⟨(guessP T.g.1.1, p), hp⟩
    have c4 : B.1.1.1.m + B.2.1.1.1.m + B.2.2.1.1.1.m + B.2.2.2.1.1.1.m + B.2.2.2.2.1.1.m < 2 ^ 118 := c4
    have b0 := up3 hu hv hs B.1.2 (by omega); have b1 := up3 hu hv hs B.2.1.2 (by omega); have b2 := up3 hu hv hs B.2.2.1.2 (by omega)
    have b3 := up3 hu hv hs B.2.2.2.1.2 (by omega); have b4 := up3 hu hv hs B.2.2.2.2.2 (by omega); have b5 := up3 hu hv hs hp c1.1
    refine ⟨_, B.2.2.2.2.2, ?_⟩
    have E := Wi_pt2 (T.map (·.1.2)) (Z.1.1.2, Z.2.1.2) p θ W
    rw [← e5, ← e6] at E
    have n : (0:α) ≤ 10 ∧ (0:α) ≤ 5 / 2 ∧ (0:α) ≤ 35 / 4 := by grind
    exact cast (congrArg (Bd · _) E.symm) (((b4.mul t).add (b5.mul ((((((b1.mul b2).scale n.1).add ((b0.mul b3).scale n.2.1)).mul (w 1)).neg).add
      (((b2.mul b2).scale n.2.2).mul (w 2))))).mono (err2 ..))
end Cert
end
