/- The divergence theorem on the sphere: for a smooth vector field V along an immersed surface f, the integrals of the divergence of the
   tangential part of V over the six faces add up to 0. -/
import Plane
open Lean Lean.Grind Std Spec Energy
open Cert hiding dot
universe w
namespace Plane
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-! ## The flux of a vector through a curve -/
/-- |a × b|² -/
def gg (a b : Vec α) : α := dot a a * dot b b - dot a b ^ 2
/-- V · (b × ν), ν = a × b/|a × b| : the flux of V through the direction b. (t² pow52 t = 1/√t) -/
noncomputable def fl (V a b : Vec α) : α := (dot V a * dot b b - dot V b * dot a b) * (gg a b ^ 2 * pow52 (gg a b))
/-- the divergence of the tangential part of V, times the area element w = √g; d, e are the partial derivatives of the surface and of V:
    (G V_x·f_x - F (V_x·f_y + V_y·f_x) + E V_y·f_y)/w + M V·(f_x × f_y)/w³, and M/w³ = 2H -/
noncomputable def div (d e : Parts α) (V : Vec α) : α :=
  (G1 d * dot e.x d.x - F1 d * (dot e.x d.y + dot e.y d.x) + E1 d * dot e.y d.y) * (g d ^ 2 * pow52 (g d)) + M d * dot V (normal d) * (g d * pow52 (g d))
theorem dcomm (u v : Vec α) : dot u v = dot v u := by simp only [Spec.dot]; grind
theorem gg_comm (a b : Vec α) : gg a b = gg b a := by unfold gg; rw [dcomm a b]; grind
/-- the vectors p a + q b -/
def cmb (a b : Vec α) (p q : α) : Vec α := fun c => a c * p + b c * q
theorem dot_cmb (V a b : Vec α) (p q : α) : dot V (cmb a b p q) = dot V a * p + dot V b * q := by simp only [Spec.dot, cmb]; grind
theorem dot_cmb' (V a b : Vec α) (p q : α) : dot (cmb a b p q) V = dot a V * p + dot b V * q := by simp only [Spec.dot, cmb]; grind
theorem gg_cmb (a b : Vec α) (Xu Xv Yu Yv : α) : gg (cmb a b Xu Yu) (cmb a b Xv Yv) = (Xu * Yv - Xv * Yu) ^ 2 * gg a b := by
  unfold gg; simp only [dot_cmb, dot_cmb']; rw [dcomm b a]; grind
/-- the flux after a change of coordinates with positive determinant -/
theorem fl_sub (H : Complete α) (V a b : Vec α) {Xu Xv Yu Yv : α} (h : 0 < Xu * Yv - Xv * Yu) :
    fl V (cmb a b Xu Yu) (cmb a b Xv Yv) = Yv * fl V a b - Xv * fl V b a := by
  have R := pow52_hom H (gg a b) h
  unfold fl; rw [gg_cmb, gg_comm b a]; simp only [dot_cmb, dot_cmb']; rw [dcomm b a, ← R]
  generalize (pow52 _ : α) = r; generalize gg a b = g; grind
/-- (p·n)(q·n) for n = a × b -/
theorem gram (a b p q : Vec α) : dot p (cross a b) * dot q (cross a b) = dot p q * gg a b - dot p a * (dot q a * dot b b - dot q b * dot a b)
    - dot p b * (dot q b * dot a a - dot q a * dot a b) := by simp only [gg, Spec.dot, cross]; grind
/-! ## The derivative of the flux -/
/-- the derivative of `fl` for V' , a', b' -/
noncomputable def dfl (V a b V' a' b' : Vec α) : α :=
  let N := dot V a * dot b b - dot V b * dot a b
  let g' := (2 * dot a a' * dot b b + dot a a * (2 * dot b b')) - 2 * dot a b * (dot b a' + dot a b')
  ((dot V' a + dot V a') * dot b b + dot V a * (2 * dot b b') - ((dot V' b + dot V b') * dot a b + dot V b * (dot b a' + dot a b'))) * (gg a b ^ 2 * pow52 (gg a b))
      - N * (gg a b * g' * pow52 (gg a b)) / 2
/-- c ↦ V c moves with velocity V' at time s -/
def VD (V : α → Vec α) (V' : Vec α) (s : α) : Prop := ∀ c, HasD (fun t => V t c) (V' c) s
theorem VD.dot {U V : α → Vec α} {U' V' : Vec α} {s : α} (h : VD U U' s) (k : VD V V' s) : HasD (fun t => Spec.dot (U t) (V t)) (Spec.dot U' (V s) + Spec.dot (U s) V') s :=
  ((((h 0).mul (k 0)).add ((h 1).mul (k 1))).add ((h 2).mul (k 2))).congr (fun _ => rfl) (by simp only [Spec.dot]; grind)
theorem fl_D (H : Complete α) {V a b : α → Vec α} {V' a' b' : Vec α} {s : α} (hV : VD V V' s) (ha : VD a a' s) (hb : VD b b' s) (p : 0 < gg (a s) (b s)) :
    HasD (fun t => fl (V t) (a t) (b t)) (dfl (V s) (a s) (b s) V' a' b') s := by
  have aa := ha.dot ha; have ab := ha.dot hb; have bb := hb.dot hb
  have G := ((aa.mul bb).sub (ab.mul ab)).congr (g := fun t => gg (a t) (b t)) (fun _ => by unfold gg; grind) rfl
  have R := G.rt (pow52_ok H) p
  refine ((((hV.dot ha).mul bb).sub ((hV.dot hb).mul ab)).mul ((G.mul G).mul R)).congr (fun _ => by unfold fl; grind) ?_
  have i := Field.mul_inv_cancel (show gg (a s) (b s) ≠ 0 by grind)
  unfold dfl; simp only [dcomm a', dcomm b']; clear aa ab bb G R hV ha hb p
  generalize (pow52 _ : α) = r at *; generalize (gg (a s) (b s))⁻¹ = I at *; generalize gg (a s) (b s) = g at *
  generalize dot (a s) (a s) = x1, dot (b s) (b s) = x2, dot (a s) (b s) = x3, dot (V s) (a s) = x4, dot (V s) (b s) = x5, dot V' (a s) = x6, dot V' (b s) = x7,
    dot (a s) a' = x8, dot (a s) b' = x9, dot (b s) a' = y1, dot (b s) b' = y2, dot (V s) a' = y3, dot (V s) b' = y4
  grind
/-- the derivatives of the two components of the flux add up to the divergence -/
theorem div_eq (d e : Parts α) (V : Vec α) : dfl V d.x d.y e.x d.xx d.xy + dfl V d.y d.x e.y d.yy d.xy = div d e V := by
  have p := gram d.x d.y d.xx V; have q := gram d.x d.y d.xy V; have r := gram d.x d.y d.yy V
  have g0 : g d = gg d.x d.y := rfl
  unfold div M dfl E1 F1 G1 normal; rw [g0, gg_comm d.y d.x]; simp only [dcomm d.y d.x]
  generalize (pow52 _ : α) = R
  simp only [dcomm d.xx, dcomm d.xy, dcomm d.yy] at *
  have G : gg d.x d.y = dot d.x d.x * dot d.y d.y - dot d.x d.y ^ 2 := rfl
  generalize gg d.x d.y = Q at *; generalize dot (cross d.x d.y) d.xx = n1 at *; generalize dot (cross d.x d.y) d.xy = n2 at *; generalize dot (cross d.x d.y)
      d.yy = n3 at *
  generalize dot V (cross d.x d.y) = n at *
  generalize dot d.x d.x = x1 at *; generalize dot d.y d.y = x2 at *; generalize dot d.x d.y = x3 at *; generalize dot V d.x = x4 at *; generalize dot V d.y = x5 at *
  generalize dot e.x d.x = x6; generalize dot e.x d.y = x7; generalize dot e.y d.x = x8; generalize dot e.y d.y = x9
  generalize dot d.x d.xx = y1 at *; generalize dot d.x d.xy = y2 at *; generalize dot d.x d.yy = y3 at *
  generalize dot d.y d.xx = z1 at *; generalize dot d.y d.xy = z2 at *; generalize dot d.y d.yy = z3 at *
  generalize dot V d.xx = w1 at *; generalize dot V d.xy = w2 at *; generalize dot V d.yy = w3 at *
  clear g0
  have e : (x2 * n1 - 2 * x3 * n2 + x1 * n3) * n = x2 * (n1 * n) - 2 * x3 * (n2 * n) + x1 * (n3 * n) := by grind
  rw [show x1 * n3 - 2 * x3 * n2 + x2 * n1 = x2 * n1 - 2 * x3 * n2 + x1 * n3 by grind, e, p, q, r]; clear p q r e; subst G; grind
/-! ## The divergence theorem on one square -/
/-- a surface with smooth coordinates -/
def Sm (P : α → α → Vec α) : Prop := ∀ c, Smooth fun x y => P x y c
/-- the partial derivatives of a vector function -/
noncomputable def du (P : α → α → Vec α) (x y : α) : Vec α := fun c => d1 (fun x y => P x y c) x y
noncomputable def dv (P : α → α → Vec α) (x y : α) : Vec α := fun c => d2 (fun x y => P x y c) x y
theorem Sm.d {P : α → α → Vec α} (h : Sm P) : Sm (du P) ∧ Sm (dv P) := ⟨fun c => (h c).d.1, fun c => (h c).d.2.1⟩
/-- the flux of W through the lines x = const and y = const of the surface P -/
noncomputable def FA (P W : α → α → Vec α) (x y : α) : α := fl (W x y) (du P x y) (dv P x y)
noncomputable def FB (P W : α → α → Vec α) (x y : α) : α := fl (W x y) (dv P x y) (du P x y)
theorem swp {d : Parts α} (h : 0 < g d) : 0 < gg d.y d.x := by rw [gg_comm]; exact h
/-- `Near` for vectors -/
def NV (s : α) (P : X3 α → Vec α) : Prop := ∀ c, Near s fun p => P p c
theorem NV.dot {s : α} {P Q : X3 α → Vec α} (h : NV s P) (k : NV s Q) : Near s fun p => Spec.dot (P p) (Q p) :=
    (((h 0).mul (k 0)).add ((h 1).mul (k 1))).add ((h 2).mul (k 2))
theorem NV.cross {s : α} {P Q : X3 α → Vec α} (h : NV s P) (k : NV s Q) : NV s fun p => Spec.cross (P p) (Q p) := fun c => by
  match c with
  | 0 => exact ((h 1).mul (k 2)).sub ((h 2).mul (k 1))
  | 1 => exact ((h 2).mul (k 0)).sub ((h 0).mul (k 2))
  | 2 => exact ((h 0).mul (k 1)).sub ((h 1).mul (k 0))
section
variable (H : Complete α)
include H
theorem Sm.near {P : α → α → Vec α} (h : Sm P) {s : α} {U V : X3 α → α} (a : Near s U) (b : Near s V) : NV s fun p => P (U p) (V p) := fun c => (h c).near H a b
theorem NV.fl {s : α} {V a b : X3 α → Vec α} (hV : NV s V) (ha : NV s a) (hb : NV s b) (p : ∀ u v, Bd u 1 → Bd v 1 → 0 < gg (a (s, u, v)) (b (s, u, v))) :
    Near s fun p => Plane.fl (V p) (a p) (b p) := by
  have := ha.dot ha; have := ha.dot hb; have := hb.dot hb; have := hV.dot ha; have := hV.dot hb
  have G : Near s fun p => gg (a p) (b p) := by unfold gg; near
  have R := G.rt H (pow52_ok H) p
  unfold Plane.fl; near
theorem NV.dfl {s : α} {V a b V' a' b' : X3 α → Vec α} (hV : NV s V) (ha : NV s a) (hb : NV s b) (hV' : NV s V') (ha' : NV s a') (hb' : NV s b')
    (p : ∀ u v, Bd u 1 → Bd v 1 → 0 < gg (a (s, u, v)) (b (s, u, v))) : Near s fun p => Plane.dfl (V p) (a p) (b p) (V' p) (a' p) (b' p) := by
  have := ha.dot ha; have := ha.dot hb; have := hb.dot hb; have := hV.dot ha; have := hV.dot hb; have := ha.dot ha'; have := ha.dot hb'; have := hb.dot ha'; have :=
      hb.dot hb'
  have := hV'.dot ha; have := hV'.dot hb; have := hV.dot ha'; have := hV.dot hb'
  have G : Near s fun p => gg (a p) (b p) := by unfold gg; near
  have R := G.rt H (pow52_ok H) p
  unfold Plane.dfl; simp only [Field.div_eq_mul_inv]; near
/-- the integral of ∂F/∂x + ∂G/∂y over the square is the integral of F and G over the edges (`Half.green` asks for the derivatives on the whole plane) -/
theorem green {F F1 G G1 : α → α → α} (hF : ∀ s, Bd s 1 → Near s fun p => F p.1 p.2.2) (hF1 : ∀ s, Bd s 1 → Near s fun p => F1 p.1 p.2.2)
    (hG : ∀ s, Bd s 1 → Near s fun p => G p.2.2 p.1) (DF : ∀ x, Bd x 1 → ∃ δ, 0 < δ ∧ ∀ s y, Bd (s - x) δ → Bd y 1 → HasD (fun t => F t y) (F1 s y) s)
    (DG : ∀ x y, Bd x 1 → Bd y 1 → HasD (fun t => G x t) (G1 x y) y) :
    integral2 (fun x y => F1 x y + G1 x y) = integral (-1) 1 (F 1) - integral (-1) 1 (F (-1)) + (integral (-1) 1 (fun x => G x 1) - integral (-1) 1 fun x => G x (-1)) := by
  have ab : (-1 : α) ≤ 1 := by grind
  have o : Bd (1 : α) 1 := .self (by grind)
  obtain ⟨Φ, hΦ⟩ := ((hG 1 o).prm H).lin ((hG (-1) o.neg).prm H) 1 (-1)
  unfold integral2
  have E := (int_lin H ab ((hG 1 o).prm H) ((hG (-1) o.neg).prm H) 1 (-1) fun _ _ _ => rfl).symm.trans (integral_eq H ab hΦ)
  rw [integral_eq H ab (F := fun x => integral (-1) 1 (F x) + Φ x) fun x h k => ?_]
  · dsimp only at E ⊢; clear hΦ; grind
  obtain ⟨P, hP⟩ := (hF1 x ⟨h, k⟩).prm H
  obtain ⟨δ, d0, DF⟩ := DF x ⟨h, k⟩
  rw [integral_eq H ab fun y h' k' => (hP y h' k').add (DG x y ⟨h, k⟩ ⟨h', k'⟩), show ∀ a b c d : α, a + b - (c + d) = a - c + (1 * b + -1 * d) by intros; grind,
      ← integral_eq H ab hP]
  refine HasD.add ?_ (hΦ x h k)
  exact (hF x ⟨h, k⟩).both (P := fun _ => _) (hF1 x ⟨h, k⟩) fun δ' K K' d0' a b => by
    obtain ⟨d, k0, k1, k2⟩ := min2 d0 d0'
    exact On.int_D H ((a.mono k2).le (show K ≤ K + K' by have := b.1; grind)) ((b.mono k2).le (show K' ≤ K + K' by have := a.1; grind)) k0
      (fun s _ v c _ e => DF s v (c.mono k1) e) (u := 0) (Bd.zero.mono (by grind)) (.z (by grind))
variable {P W : α → α → Vec α} (hP : Sm P) (hW : Sm W) (im : ∀ u v, Bd u 1 → Bd v 1 → 0 < g (parts P u v))
include hP hW im
/-- the flux on the edges can be integrated -/
theorem edge_prm {c : α} (hc : Bd c 1) : Prm (-1) 1 (FA P W c) ∧ Prm (-1) 1 (fun u => FB P W u c) := by
  constructor
  · exact ((hW.near H .s .v).fl H (hP.d.1.near H .s .v) (hP.d.2.near H .s .v) fun _ v _ b => im c v hc b).prm H
  · exact ((hW.near H .v .s).fl H (hP.d.2.near H .v .s) (hP.d.1.near H .v .s) fun _ v _ b => swp (im v c b hc)).prm H
/-- the divergence can be integrated -/
theorem div_sq : Sq fun u v => div (parts P u v) (parts W u v) (W u v) := by
  have x : Near 0 fun p : X3 α => p.2.1 := .u
  have y : Near 0 fun p : X3 α => p.2.2 := .v
  have a := hP.d.1.near H x y; have b := hP.d.2.near H x y
  have A := (hW.near H x y).dfl H a b (hW.d.1.near H x y) (hP.d.1.d.1.near H x y) (hP.d.1.d.2.near H x y) fun u v a b => im u v a b
  have B := (hW.near H x y).dfl H b a (hW.d.2.near H x y) (hP.d.2.d.2.near H x y) (hP.d.1.d.2.near H x y) fun u v a b => swp (im u v a b)
  exact cast (congrArg (Near 0) (funext fun p => div_eq (parts P p.2.1 p.2.2) (parts W p.2.1 p.2.2) (W p.2.1 p.2.2))) (A.add B)
/-- the integral of the divergence is the flux through the edges -/
theorem div_int : integral2 (fun u v => div (parts P u v) (parts W u v) (W u v)) =
    integral (-1) 1 (FA P W 1) - integral (-1) 1 (FA P W (-1)) + (integral (-1) 1 (fun u => FB P W u 1) - integral (-1) 1 fun u => FB P W u (-1)) := by
  have V1 : ∀ {Q : α → α → Vec α}, Sm Q → ∀ x y, VD (fun t => Q t y) (du Q x y) x := fun h x y c => ((h c).d.2.2 x y).1
  have V2 : ∀ {Q : α → α → Vec α}, Sm Q → ∀ x y, VD (Q x) (dv Q x y) y := fun h x y c => ((h c).d.2.2 x y).2
  have a := hP.d.1; have b := hP.d.2
  have S : dv (du P) = du (dv P) := funext fun x => funext fun y => funext fun c => (hP c).symm H x y
  have pos : ∀ x, Bd x 1 → ∀ u v : α, Bd u 1 → Bd v 1 → 0 < gg (du P x v) (dv P x v) := fun x h _ v _ k => im x v h k
  rw [← green H (F := FA P W) (G := FB P W) (F1 := fun x y => dfl (W x y) (du P x y) (dv P x y) (du W x y) (du (du P) x y) (dv (du P) x y))
    (G1 := fun x y => dfl (W x y) (dv P x y) (du P x y) (dv W x y) (dv (dv P) x y) (dv (du P) x y)) (fun s h =>
        (hW.near H .s .v).fl H (a.near H .s .v) (b.near H .s .v) (pos s h))
    (fun s h => (hW.near H .s .v).dfl H (a.near H .s .v) (b.near H .s .v) (hW.d.1.near H .s .v) (a.d.1.near H .s .v) (a.d.2.near H .s .v) (pos s h))
    (fun s h => (hW.near H .v .s).fl H (b.near H .v .s) (a.near H .v .s) fun _ v _ k => swp (im v s k h)) (fun x h => ?_) fun x y h k => ?_]
  · exact congrArg integral2 (funext fun u => funext fun v => (div_eq (parts P u v) (parts W u v) (W u v)).symm)
  · have G : Near x fun p => gg (du P p.1 p.2.2) (dv P p.1 p.2.2) := by
      have p := a.near H (s := x) .s .v; have q := b.near H (s := x) .s .v
      have := p.dot p; have := p.dot q; have := q.dot q; unfold gg; near
    obtain ⟨δ, _, m, d0, m0, _, M⟩ := G.low H (pos x h)
    exact ⟨δ, d0, fun s y c d => fl_D H (V1 hW s y) (V1 a s y) (S ▸ V1 b s y) (by have := M (s, 0, y) c (Bd.zero.mono (by grind)) d; dsimp only at this; grind)⟩
  · exact fl_D H (V2 hW x y) (V2 b x y) (V2 a x y) (swp (im x y h k))
end
/-! ## Change of the chart -/
/-- if Q = P(X, Y) near (u, v), the tangent vectors are related by the matrix of the derivatives of (X, Y) -/
theorem tangent (H : Complete α) {P Q : α → α → Vec α} (hP : Sm P) {X Y : α → α → α} {u v Xu Xv Yu Yv : α}
    (e : Box (fun u v => Q u v = P (X u v) (Y u v)) u v) (hX : HasD (fun t => X t v) Xu u ∧ HasD (X u) Xv v) (hY : HasD (fun t => Y t v) Yu u ∧ HasD (Y u) Yv v) :
    du Q u v = cmb (du P (X u v) (Y u v)) (dv P (X u v) (Y u v)) Xu Yu ∧ dv Q u v = cmb (du P (X u v) (Y u v)) (dv P (X u v) (Y u v)) Xv Yv := by
  obtain ⟨δ, d0, e⟩ := e
  exact ⟨funext fun c => deriv_eq (((hP c).chain H hX.1 hY.1).near ⟨δ, d0, fun t p q => by
      have := e t 0 p q (by grind) d0; rw [show v + 0 = v by grind] at this; exact congrFun this c⟩),
    funext fun c => deriv_eq (((hP c).chain H hX.2 hY.2).near ⟨δ, d0, fun t p q => by
      have := e 0 t (by grind) d0 p q; rw [show u + 0 = u by grind] at this; exact congrFun this c⟩)⟩
/-- if Q = P(X, Y) and W' = W(X, Y) near (u, v), and (X, Y) keeps the orientation, the fluxes are related by the matrix of its derivatives -/
theorem flux_sub (H : Complete α) {P W Q W' : α → α → Vec α} (hP : Sm P) {X Y : α → α → α} {u v Xu Xv Yu Yv : α} (e : Box (fun u v => Q u v = P (X u v) (Y u v)) u v)
    (e' : W' u v = W (X u v) (Y u v)) (hX : HasD (fun t => X t v) Xu u ∧ HasD (X u) Xv v) (hY : HasD (fun t => Y t v) Yu u ∧ HasD (Y u) Yv v) (h : 0 < Xu * Yv - Xv * Yu) :
    FA Q W' u v = Yv * FA P W (X u v) (Y u v) - Xv * FB P W (X u v) (Y u v) ∧ FB Q W' u v = Xu * FB P W (X u v) (Y u v) - Yu * FA P W (X u v) (Y u v) := by
  obtain ⟨a, b⟩ := tangent H hP e hX hY
  unfold FA FB; rw [a, b, e']
  refine ⟨fl_sub H _ _ _ h, ?_⟩
  have s : ∀ a b : Vec α, ∀ p q : α, cmb a b p q = cmb b a q p := fun a b p q => funext fun c => by unfold cmb; grind
  rw [s _ _ Xv, s _ _ Xu]; exact fl_sub H _ _ _ (by grind)
/-! ## The sphere -/
/-- a smooth vector function of the point a/b of the sphere (the first two conditions of `Regular` at one time) -/
structure OnSphere (f : Surf α) : Prop where
  point : ∀ c a b, (c.re ≠ 0 ∨ c.im ≠ 0) → f (c * a) (c * b) = f a b
  smooth : ∀ i c, Smooth fun u v => f (face i u v).1 (face i u v).2 c
/-- f in the coordinate z = x + iy, and in 1/z = x + iy -/
def ch0 (f : Surf α) (x y : α) : Vec α := f ⟨x, y⟩ ⟨1, 0⟩
def ch1 (f : Surf α) (x y : α) : Vec α := f ⟨1, 0⟩ ⟨x, y⟩
/-- f on face i -/
def fc (f : Surf α) (i : Fin 6) (u v : α) : Vec α := f (face i u v).1 (face i u v).2
/-- the faces 2, 3, 4, 5 are z = (c + is) q/(1 - iv) with (c, s) = (1,0), (0,1), (-1,0), (0,-1) -/
def qq (u v : α) : α := 1 + u + (1 - u) * (1 + v ^ 2) / 4
def band (f : Surf α) (c s u v : α) : Vec α := f ⟨c * qq u v, s * qq u v⟩ ⟨1, -v⟩
theorem fc_band (f : Surf α) : fc f 2 = band f 1 0 ∧ fc f 3 = band f 0 1 ∧ fc f 4 = band f (-1) 0 ∧ fc f 5 = band f 0 (-1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext u v <;> unfold fc band qq face <;> dsimp only <;> congr <;> grind
theorem qq_D (u v : α) : HasD (fun t => qq t v) (1 - (1 + v ^ 2) / 4) u ∧ HasD (qq u) ((1 - u) * v / 2) v :=
  ⟨((HasD.cst (1 + (1 + v ^ 2) / 4) u).add ((HasD.id u).smul (1 - (1 + v ^ 2) / 4))).congr (fun _ => by unfold qq; grind) (by grind),
    ((HasD.cst (1 + u + (1 - u) / 4) v).add (((HasD.id v).mul (HasD.id v)).smul ((1 - u) / 4))).congr (fun _ => by unfold qq; grind) (by grind)⟩
theorem ne1 (v : α) : (1 + v ^ 2) * (1 + v ^ 2)⁻¹ = 1 := Field.mul_inv_cancel (by have := OrderedRing.sq_nonneg (a := v); have := OrderedRing.zero_lt_one (R := α); grind)
/-- q/(1 + v²) and its derivatives in u and in v -/
def mm (u v : α) : α := qq u v * (1 + v ^ 2)⁻¹
def mu (v : α) : α := (1 - (1 + v ^ 2) / 4) * (1 + v ^ 2)⁻¹
def mv (u v : α) : α := (1 - u) * v / 2 * (1 + v ^ 2)⁻¹ - 2 * v * mm u v * (1 + v ^ 2)⁻¹
theorem mm_D (u v : α) : HasD (fun t => mm t v) (mu v) u ∧ HasD (mm u) (mv u v) v := by
  have o := OrderedRing.zero_lt_one (R := α); have v0 := OrderedRing.sq_nonneg (a := v)
  have J : HasD (fun t : α => (1 + t ^ 2)⁻¹) (-(2 * v * ((1 + v ^ 2)⁻¹ * (1 + v ^ 2)⁻¹))) v :=
    (((HasD.cst 1 v).add ((HasD.id v).mul (HasD.id v))).congr (g := fun t : α => 1 + t ^ 2) (fun t => by grind) (show 2 * v = _ by grind)).inv (by grind)
  obtain ⟨a, b⟩ := qq_D u v
  exact ⟨mulr _ a, (b.mul J).congr (fun _ => rfl) (by unfold mv mm; grind)⟩
theorem mm_pos {u v : α} (hu : Bd u 1) (hv : Bd v 1) : 0 < mu v ∧ 0 < mm u v := by
  have o := OrderedRing.zero_lt_one (R := α); have v2 := (hv.mul hv).2; have v0 := OrderedRing.sq_nonneg (a := v)
  have ip := inv_pos (show 0 < 1 + v ^ 2 by grind)
  exact ⟨OrderedRing.mul_pos (by grind) ip, OrderedRing.mul_pos (by have := mul_nn (show 0 ≤ 1 - u by grind [Bd]) v0; unfold qq; grind [Bd]) ip⟩
/-- the derivatives of the map (1 + iv)(c + is) q/(1 + v²) and their determinant -/
theorem band_D {c s : α} (h : c ^ 2 + s ^ 2 = 1) (u v : α) :
    (HasD (fun t => (c - s * v) * mm t v) ((c - s * v) * mu v) u ∧ HasD (fun t => (c - s * t) * mm u t) (-s * mm u v + (c - s * v) * mv u v) v) ∧
    (HasD (fun t => (s + c * v) * mm t v) ((s + c * v) * mu v) u ∧ HasD (fun t => (s + c * t) * mm u t) (c * mm u v + (s + c * v) * mv u v) v) ∧
    (c - s * v) * mu v * (c * mm u v + (s + c * v) * mv u v) - (-s * mm u v + (c - s * v) * mv u v) * ((s + c * v) * mu v) = mu v * mm u v := by
  obtain ⟨a, b⟩ := mm_D u v
  exact ⟨⟨a.smul _, (((HasD.cst c v).sub ((HasD.id v).smul s)).mul b).congr (fun _ => rfl) (by grind)⟩,
    ⟨a.smul _, (((HasD.cst s v).add ((HasD.id v).smul c)).mul b).congr (fun _ => rfl) (by grind)⟩, by clear a b; grind⟩
/-- in the coordinate z the bands are z = (c + is)(1 + iv) q/(1 + v²) -/
theorem band0 {f : Surf α} (hf : OnSphere f) (c s u v : α) :
    band f c s u v = ch0 f ((c - s * v) * mm u v) ((s + c * v) * mm u v) := by
  have i := ne1 v; unfold ch0 band mm
  rw [← hf.point ⟨1, -v⟩ _ ⟨1, 0⟩ (.inl (show (1:α) ≠ 0 by have := OrderedRing.zero_lt_one (R := α); grind))]
  generalize (1 + v ^ 2)⁻¹ = I at *; congr 1 <;> apply ce <;> simp only [mre, mim] <;> grind
/-- and 1/z = (c - is)(1 - iv)/q -/
theorem band1 {f : Surf α} (hf : OnSphere f) {c s u v : α} (h : c ^ 2 + s ^ 2 = 1) (q0 : qq u v ≠ 0) :
    band f c s u v = ch1 f ((c - s * v) * (qq u v)⁻¹) (-(s + c * v) * (qq u v)⁻¹) := by
  have i := Field.mul_inv_cancel q0; unfold ch1 band
  rw [← hf.point ⟨c * qq u v, s * qq u v⟩ ⟨1, 0⟩ _ (Classical.byContradiction fun n => ?_)]
  · generalize (qq u v)⁻¹ = I at *; congr 1 <;> apply ce <;> simp only [mre, mim] <;> grind
  · have := @Field.of_mul_eq_zero _ _ c (qq u v); have := @Field.of_mul_eq_zero _ _ s (qq u v); dsimp only at n; grind
section
variable (H : Complete α) {f V : Surf α} (hf : OnSphere f) (hV : OnSphere V)
include H hf
/-- both coordinates are smooth on the whole plane -/
theorem OnSphere.ch : Sm (ch0 f) ∧ Sm (ch1 f) := by
  have a := (Smooth.cst H (2:α)).mul H (.u H); have b := (Smooth.cst H (2:α)).mul H (.v H)
  constructor <;> intro c
  · refine cast (congrArg Smooth (funext fun x => funext fun y => ?_)) ((hf.smooth 0 c).comp H a b)
    simp only [face, ch0]; rw [show 1 / 2 * (2 * x) = x by grind, show 1 / 2 * (2 * y) = y by grind]
  · refine cast (congrArg Smooth (funext fun x => funext fun y => ?_)) ((hf.smooth 1 c).comp H a b)
    simp only [face, ch1]; rw [show 1 / 2 * (2 * x) = x by grind, show 1 / 2 * (2 * y) = y by grind]
/-- the fluxes on the faces 0 and 1, from those in the coordinates z and 1/z -/
theorem flux01 (u v : α) : (FA (fc f 0) (fc V 0) u v = 1/2 * FA (ch0 f) (ch0 V) (1/2 * u) (1/2 * v) ∧
    FB (fc f 0) (fc V 0) u v = 1/2 * FB (ch0 f) (ch0 V) (1/2 * u) (1/2 * v)) ∧
    FA (fc f 1) (fc V 1) u v = 1/2 * FA (ch1 f) (ch1 V) (1/2 * u) (1/2 * v) ∧ FB (fc f 1) (fc V 1) u v = 1/2 * FB (ch1 f) (ch1 V) (1/2 * u) (1/2 * v) := by
  have X : HasD (fun t => (fun u _ => 1/2 * u : α → α → α) t v) (1/2) u ∧ HasD ((fun u _ => 1/2 * u : α → α → α) u) 0 v := ⟨((HasD.id u).smul (1/2)).congr (fun _ =>
      rfl) (by grind), .cst _ _⟩
  have Y : HasD (fun t => (fun _ v => 1/2 * v : α → α → α) t v) 0 u ∧ HasD ((fun _ v => 1/2 * v : α → α → α) u) (1/2) v :=
      ⟨.cst _ _, ((HasD.id v).smul (1/2)).congr (fun _ => rfl) (by grind)⟩
  have a := flux_sub H (hf.ch H).1 (W := ch0 V) (Q := fc f 0) (W' := fc V 0) (.all (fun _ _ => rfl) u v) rfl X Y (by grind)
  have b := flux_sub H (hf.ch H).2 (W := ch1 V) (Q := fc f 1) (W' := fc V 1) (.all (fun _ _ => rfl) u v) rfl X Y (by grind)
  clear X Y; grind
include hV
/-- the fluxes on the bands in the coordinate z -/
theorem flux_band {c s u v : α} (h : c ^ 2 + s ^ 2 = 1) (hu : Bd u 1) (hv : Bd v 1) :
    let A := FA (ch0 f) (ch0 V) ((c - s * v) * mm u v) ((s + c * v) * mm u v); let B := FB (ch0 f) (ch0 V) ((c - s * v) * mm u v) ((s + c * v) * mm u v)
    FA (band f c s) (band V c s) u v = (c * mm u v + (s + c * v) * mv u v) * A - (-s * mm u v + (c - s * v) * mv u v) * B ∧
    FB (band f c s) (band V c s) u v = (c - s * v) * mu v * B - (s + c * v) * mu v * A := by
  obtain ⟨a, b, d⟩ := band_D h u v; have p := mm_pos hu hv
  exact flux_sub H (hf.ch H).1 (W := ch0 V) (Q := band f c s) (W' := band V c s) (X := fun u v => (c - s * v) * mm u v) (Y := fun u v => (s + c * v) * mm u v)
    (.all (fun _ _ => band0 hf ..) u v) (band0 hV ..) a b (d ▸ OrderedRing.mul_pos p.1 p.2)

/-- the inner edge u = -1, from the coordinate z -/
theorem flux_in {c s v : α} (h : c ^ 2 + s ^ 2 = 1) (hv : Bd v 1) : let x := 1/2 * (c - s * v); let y := 1/2 * (s + c * v)
    FA (band f c s) (band V c s) (-1) v = 1/2 * (c * FA (ch0 f) (ch0 V) x y + s * FB (ch0 f) (ch0 V) x y) := by
  have i := ne1 v
  have := (flux_band H hf hV h (Bd.self (OrderedRing.zero_le_one (R := α))).neg hv).1
  unfold mv mm at this; dsimp only at this ⊢; rw [show qq (-1) v = (1 + v ^ 2) / 2 by unfold qq; grind] at this; generalize (1 + v ^ 2)⁻¹ = I at *
  rw [show (1 + v ^ 2) / 2 * I = 1/2 by grind] at this; rw [this, show ∀ a : α, a * (1/2) = 1/2 * a by intros; grind, show ∀ a : α, a * (1/2)
      = 1/2 * a by intros; grind]; clear this; grind
/-- the sides v = 1 and v = -1 -/
theorem flux_side {c s u v : α} (h : c ^ 2 + s ^ 2 = 1) (hu : Bd u 1) (hv : v = 1 ∨ v = -1) : let x := (c - s * v) * (qq u 1 / 2); let y := (s + c * v) * (qq u 1 / 2)
    FB (band f c s) (band V c s) u v = 1/4 * ((c - s * v) * FB (ch0 f) (ch0 V) x y - (s + c * v) * FA (ch0 f) (ch0 V) x y) := by
  have o := OrderedRing.zero_le_one (R := α)
  have := (flux_band H hf hV h hu (show Bd v 1 by grind [Bd])).2
  have v2 : v ^ 2 = 1 := by grind
  unfold mu mm at this; dsimp only at this ⊢; rw [show qq u v = qq u 1 by unfold qq; grind, v2, inv_eq (show (1 + 1 : α) * (1/2) = 1 by grind), show ∀ a : α, a * (1/2)
      = a / 2 by intros; grind] at this
  rw [this]; grind
/-- the outer edge u = 1, from the coordinate 1/z -/
theorem flux_out {c s v : α} (h : c ^ 2 + s ^ 2 = 1) (hv : Bd v 1) : let x := 1/2 * (c - s * v); let y := 1/2 * -(s + c * v)
    FA (band f c s) (band V c s) 1 v = 1/2 * (s * FB (ch1 f) (ch1 V) x y - c * FA (ch1 f) (ch1 V) x y) := by
  have o := OrderedRing.zero_lt_one (R := α); have v2 := (hv.mul hv).2
  have q2 : qq 1 v = 2 := by unfold qq; grind
  have qi : (qq 1 v)⁻¹ = 1/2 := inv_eq (by grind)
  obtain ⟨a, b⟩ := qq_D 1 v
  have a := a.inv (by grind); have b := b.inv (by grind); rw [qi] at a b
  have := (flux_sub H (hf.ch H).2 (W := ch1 V) (Q := band f c s) (W' := band V c s) (X := fun u v => (c - s * v) * (qq u v)⁻¹) (Y := fun u v =>
      -(s + c * v) * (qq u v)⁻¹) (u := 1) (v := v)
    ⟨1/2, by grind, fun x y x1 x2 y1 y2 => band1 hf h ?_⟩ (band1 hV h (by grind)) ⟨a.smul _, ((HasD.cst c v).sub ((HasD.id v).smul s)).mul b⟩ ⟨a.smul _,
        (((HasD.cst s v).add ((HasD.id v).smul c)).neg).mul b⟩ ?_).1
  · dsimp only at this ⊢; rw [this]; simp only [qi]
    rw [show ∀ a : α, a * (1/2) = 1/2 * a by intros; grind, show ∀ a : α, a * (1/2) = 1/2 * a by intros; grind]; clear this a b; grind
  · have Y : Bd (v + y) (3/2) := by grind [Bd]
    have Y := (Y.mul Y).2; have := mul_nn (show 0 ≤ 1/2 - x by grind) (show 0 ≤ 1 + (v + y) ^ 2 by have := OrderedRing.sq_nonneg (a := v + y); grind)
    have := mul_nn (show 0 ≤ 1/2 + x by grind) (show 0 ≤ 1 + (v + y) ^ 2 by have := OrderedRing.sq_nonneg (a := v + y); grind)
    generalize v + y = t at *; unfold qq; clear a b hf hV H y1 y2 hv; grind
  · rw [qi]; clear a b hf hV H qi q2; refine cast (congrArg (0 < ·) ?_) (show 0 < (3 - v * v) / 32 by grind); grind
end
/-- the integrals over an edge that is run through in the same or in the opposite direction -/
theorem edge (H : Complete α) {p q : α → α} (h : Prm (-1) 1 p) (e : α) : ((∀ v, Bd v 1 → q v = e * p v) → integral (-1) 1 q = e * integral (-1) 1 p) ∧
    ((∀ v, Bd v 1 → q v = e * p (-v)) → integral (-1) 1 q = e * integral (-1) 1 p) := by
  have ab : (-1 : α) ≤ 1 := by grind
  have n := int_neg H h
  constructor <;> intro k
  · rw [int_lin H ab h h e 0 fun x a b => (k x ⟨a, b⟩).trans (by grind)]; grind
  · rw [int_lin H ab n.1 n.1 e 0 fun x a b => (k x ⟨a, b⟩).trans (by grind), n.2]; grind
/-- STOKES: f and V are smooth vector functions on the sphere, and f has no crease. Then the integrals over the six faces of the divergence of the
    tangential part of V add up to 0: the fluxes through the twelve edges cancel in pairs. -/
theorem stokes (H : Complete α) {f V : Surf α} (hf : OnSphere f) (hV : OnSphere V) (im : Immersed f) :
    let D := fun i u v => div (on f i u v) (on V i u v) (V (face i u v).1 (face i u v).2)
    (∀ i, Sq (D i)) ∧ integral2 (D 0) + integral2 (D 1) + integral2 (D 2) + integral2 (D 3) + integral2 (D 4) + integral2 (D 5) = 0 := by
  have o := OrderedRing.zero_lt_one (R := α)
  have o1 : Bd (1 : α) 1 := .self (lle o)
  have im : ∀ i u v, Bd u 1 → Bd v 1 → 0 < g (parts (fc f i) u v) := fun i u v a b => im i u v a.1 a.2 b.1 b.2
  have F : ∀ i, Sm (fc f i) := hf.smooth
  have W : ∀ i, Sm (fc V i) := hV.smooth
  refine ⟨fun i => div_sq H (F i) (W i) (im i), ?_⟩
  have S := fun i => div_int H (F i) (W i) (im i)
  have P := fun i {c} hc => edge_prm H (F i) (W i) (im i) (c := c) hc
  have E := fun i => (show integral2 (fun u v => div (on f i u v) (on V i u v) (V (face i u v).1 (face i u v).2)) = _ from S i)
  dsimp only; rw [E 0, E 1, E 2, E 3, E 4, E 5]; clear S E
  obtain ⟨f2, f3, f4, f5⟩ := fc_band f; obtain ⟨V2, V3, V4, V5⟩ := fc_band V
  have A0 := fun u v => (flux01 H hf (V := V) u v).1.1; have B0 := fun u v => (flux01 H hf (V := V) u v).1.2
  have A1 := fun u v => (flux01 H hf (V := V) u v).2.1; have B1 := fun u v => (flux01 H hf (V := V) u v).2.2
  have r2 : (1 : α) ^ 2 + 0 ^ 2 = 1 := by grind
  have r3 : (0 : α) ^ 2 + 1 ^ 2 = 1 := by grind
  have r4 : (-1 : α) ^ 2 + 0 ^ 2 = 1 := by grind
  have r5 : (0 : α) ^ 2 + (-1) ^ 2 = 1 := by grind
  have z : ∀ a b : α, 1/2 * (1 * a + 0 * b) = 1 * (1/2 * a) ∧ 1/2 * (0 * a + 1 * b) = 1 * (1/2 * b) ∧ 1/2 * (-1 * a + 0 * b) = -1 * (1/2 * a) ∧
      1/2 * (0 * a + -1 * b) = -1 * (1/2 * b) ∧
    1/2 * (0 * b - 1 * a) = -1 * (1/2 * a) ∧ 1/2 * (1 * b - 0 * a) = 1 * (1/2 * b) ∧ 1/2 * (0 * b - -1 * a) = 1 * (1/2 * a) ∧
        1/2 * (-1 * b - 0 * a) = -1 * (1/2 * b) := fun a b => by and_intros <;> grind
  -- the inner edges
  have i2 := (edge H (q := FA (fc f 2) (fc V 2) (-1)) (P 0 o1).1 1).1 fun v h => by
    rw [f2, V2, flux_in H hf hV r2 h, A0, (z _ _).1]; congr <;> grind
  have i3 := (edge H (q := FA (fc f 3) (fc V 3) (-1)) (P 0 o1).2 1).2 fun v h => by
    rw [f3, V3, flux_in H hf hV r3 h, B0, (z _ _).2.1]; congr <;> grind
  have i4 := (edge H (q := FA (fc f 4) (fc V 4) (-1)) (P 0 o1.neg).1 (-1)).2 fun v h => by
    rw [f4, V4, flux_in H hf hV r4 h, A0, (z _ _).2.2.1]; congr <;> grind
  have i5 := (edge H (q := FA (fc f 5) (fc V 5) (-1)) (P 0 o1.neg).2 (-1)).1 fun v h => by
    rw [f5, V5, flux_in H hf hV r5 h, B0, (z _ _).2.2.2.1]; congr <;> grind
  -- the outer edges
  have o2 := (edge H (q := FA (fc f 2) (fc V 2) 1) (P 1 o1).1 (-1)).2 fun v h => by
    rw [f2, V2, flux_out H hf hV r2 h, A1, (z _ _).2.2.2.2.1]; congr <;> grind
  have o3 := (edge H (q := FA (fc f 3) (fc V 3) 1) (P 1 o1.neg).2 1).2 fun v h => by
    rw [f3, V3, flux_out H hf hV r3 h, B1, (z _ _).2.2.2.2.2.1]; congr <;> grind
  have o4 := (edge H (q := FA (fc f 4) (fc V 4) 1) (P 1 o1.neg).1 1).1 fun v h => by
    rw [f4, V4, flux_out H hf hV r4 h, A1, (z _ _).2.2.2.2.2.2.1]; congr <;> grind
  have o5 := (edge H (q := FA (fc f 5) (fc V 5) 1) (P 1 o1).2 (-1)).1 fun v h => by
    rw [f5, V5, flux_out H hf hV r5 h, B1, (z _ _).2.2.2.2.2.2.2]; congr <;> grind
  -- the sides
  have T : ∀ {c s c' s' : α}, c ^ 2 + s ^ 2 = 1 → c' ^ 2 + s' ^ 2 = 1 → c' = -s → s' = c → ∀ u, Bd u 1 →
      FB (band f c' s') (band V c' s') u (-1) = FB (band f c s) (band V c s) u 1 := fun {c s c' s'} h h' a b u hu => by
    rw [flux_side H hf hV h hu (.inl rfl), flux_side H hf hV h' hu (.inr rfl), show c' - s' * -1 = c - s * 1 by grind, show s' + c' * -1 = s + c * 1 by grind]
  have s1 := int_congr fun u a b => T r2 r3 (by grind) rfl u ⟨a, b⟩
  have s2 := int_congr fun u a b => T r3 r4 rfl rfl u ⟨a, b⟩
  have s3 := int_congr fun u a b => T r4 r5 (by grind) rfl u ⟨a, b⟩
  have s4 := int_congr fun u a b => T r5 r2 (by grind) rfl u ⟨a, b⟩
  rw [← f2, ← V2, ← f3, ← V3] at s1; rw [← f3, ← V3, ← f4, ← V4] at s2; rw [← f4, ← V4, ← f5, ← V5] at s3; rw [← f5, ← V5, ← f2, ← V2] at s4
  rw [i2, i3, i4, i5, o2, o3, o4, o5, s1, s2, s3, s4]
  clear H hf hV im F W P A0 B0 A1 B1 z T i2 i3 i4 i5 o2 o3 o4 o5 s1 s2 s3 s4; grind
end Plane
