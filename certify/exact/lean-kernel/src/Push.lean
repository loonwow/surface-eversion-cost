/- A path of immersions from -U to U (U the round sphere) is pushed along a field ν transverse to it: F(t, b, x) = P(t, x) + b ν(t, x).
   Near the diagonal F is bi-Lipschitz in (x, b), uniformly in t, and without quadruple points four distant points are never sent close together.
   `Data` collects what is used later; `data` proves that an eversion without quadruple points gives such data. -/
import Param
open Lean Lean.Grind Std Spec Energy
open Cert hiding dot lin
open Plane
universe w
namespace Sheets
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-! ## The normal field at one time -/
/-- (1 + |z|²)² ∂_u × ∂_v, in a chart -/
def wt (u v : α) : α := 1 + (1/2 * u) ^ 2 + (1/2 * v) ^ 2
noncomputable def nc (f : Surf α) (i : Bool) (u v : α) : Vec α := fun c => wt u v ^ 2 * cross (du (fc f (ix i)) u v) (dv (fc f (ix i)) u v) c
open Classical in
/-- the same as a function of the point of the sphere -/
noncomputable def nf (f : Surf α) : Surf α := fun a b =>
  let y := sph a b; if 1 + y 2 = 0 then nc f true 0 0 else nc f false (cu false y) (cv false y)
theorem wt_1 (u v : α) : 1 ≤ wt u v := by unfold wt; have := OrderedRing.sq_nonneg (a := 1/2 * u); have := OrderedRing.sq_nonneg (a := 1/2 * v); grind
theorem nf_hg (f : Surf α) : Hg (nf f) := fun c a b n => by unfold nf; rw [Geo.sph_scale c a b n]
theorem cross_cmb (a b : Vec α) (p q r s : α) (c : Fin 3) : cross (cmb a b p q) (cmb a b r s) c = (p * s - r * q) * cross a b c := by
  match c with | 0 | 1 | 2 => simp only [cross, cmb]; grind
/-- the two charts give the same field -/
theorem nc_inv (H : Complete α) {f : Surf α} (hf : Hg f) (h : Sm (fc f 0)) {u v : α} (n : u ≠ 0 ∨ v ≠ 0) {J : α} (hJ : ((1/2 * u) ^ 2 + (1/2 * v) ^ 2) * J = 1) :
    nc f true u v = nc f false (u * J) (-v * J) := by
  have r0 : ∀ u v : α, u ≠ 0 ∨ v ≠ 0 → 0 < (1/2 * u) ^ 2 + (1/2 * v) ^ 2 := fun u v n => by have := Geo.rc_pos ⟨u, v⟩ n; unfold Co.reConj at this; grind
  obtain rfl := inv_eq hJ
  have X : HasD (fun t => ((1/2 * t) ^ 2 + (1/2 * v) ^ 2)⁻¹) (-(1/2 * u * (((1/2 * u) ^ 2 + (1/2 * v) ^ 2)⁻¹ * ((1/2 * u) ^ 2 + (1/2 * v) ^ 2)⁻¹))) u :=
    ((((HasD.id u).mul (HasD.id u)).smul (1/4)).add (.cst ((1/2 * v) ^ 2) u) |>.congr (g := fun t => (1/2 * t) ^ 2 + (1/2 * v) ^ 2) (fun t => by grind)
      (show 1/2 * u = _ by grind)).inv (by have := r0 u v n; grind)
  have Y : HasD (fun t => ((1/2 * u) ^ 2 + (1/2 * t) ^ 2)⁻¹) (-(1/2 * v * (((1/2 * u) ^ 2 + (1/2 * v) ^ 2)⁻¹ * ((1/2 * u) ^ 2 + (1/2 * v) ^ 2)⁻¹))) v :=
    ((((HasD.id v).mul (HasD.id v)).smul (1/4)).add (.cst ((1/2 * u) ^ 2) v) |>.congr (g := fun t => (1/2 * u) ^ 2 + (1/2 * t) ^ 2) (fun t => by grind)
      (show 1/2 * v = _ by grind)).inv (by have := r0 u v n; grind)
  have e : ∀ x y : α, x ≠ 0 ∨ y ≠ 0 → fc f 1 x y = fc f 0 (x * ((1/2 * x) ^ 2 + (1/2 * y) ^ 2)⁻¹) (-y * ((1/2 * x) ^ 2 + (1/2 * y) ^ 2)⁻¹) := fun x y m => by
    have i := inv1 (r0 x y m); generalize ((1/2 * x) ^ 2 + (1/2 * y) ^ 2)⁻¹ = K at *; clear X Y hJ
    refine (congr (congrArg f (ce ?_ ?_)) (ce ?_ ?_)).trans (hf ⟨1/2 * x, 1/2 * y⟩ _ _ ?_) <;> simp only [face, mre, mim] <;> grind
  have B : Box (fun x y => fc f 1 x y = fc f 0 (x * ((1/2 * x) ^ 2 + (1/2 * y) ^ 2)⁻¹) (-y * ((1/2 * x) ^ 2 + (1/2 * y) ^ 2)⁻¹)) u v := by
    have k : ∀ z : α, z ≠ 0 → ∃ d, 0 < d ∧ ∀ t, -d < t → t < d → z + t ≠ 0 := fun z hz => by
      obtain ⟨d, hd, k⟩ := abs_ex z; have := hd.nonneg; exact ⟨d, by grind, fun t _ _ => by grind⟩
    rcases n with n | n
    · obtain ⟨d, d0, k⟩ := k u n; exact ⟨d, d0, fun s t a b _ _ => e _ _ (.inl (k s a b))⟩
    · obtain ⟨d, d0, k⟩ := k v n; exact ⟨d, d0, fun s t _ _ a b => e _ _ (.inr (k t a b))⟩
  obtain ⟨a, b⟩ := tangent H h (X := fun x y => x * ((1/2 * x) ^ 2 + (1/2 * y) ^ 2)⁻¹) (Y := fun x y => -y * ((1/2 * x) ^ 2 + (1/2 * y) ^ 2)⁻¹) B
    ⟨(HasD.id u).mul X, Y.smul u⟩ ⟨X.smul (-v), (HasD.id v).neg.mul Y⟩
  funext c; unfold nc; simp only [ix]; rw [a, b, cross_cmb]; generalize (cross _ _ c : α) = g; clear a b B X Y e r0 h n; unfold wt
  generalize ((1/2 * u) ^ 2 + (1/2 * v) ^ 2)⁻¹ = J at *
  rw [show (1 * J + u * -(1/2 * u * (J * J))) * (-1 * J + -v * -(1/2 * v * (J * J))) - u * -(1/2 * v * (J * J)) * (-v * -(1/2 * u * (J * J))) =
    2 * (((1/2 * u) ^ 2 + (1/2 * v) ^ 2) * J) * J ^ 2 - J ^ 2 by grind, hJ,
    show 1 + (1/2 * (u * J)) ^ 2 + (1/2 * (-v * J)) ^ 2 = 1 + ((1/2 * u) ^ 2 + (1/2 * v) ^ 2) * J * J by grind, hJ,
    show 1 + (1/2 * u) ^ 2 + (1/2 * v) ^ 2 = 1 + ((1/2 * u) ^ 2 + (1/2 * v) ^ 2) by grind]
  generalize (1/2 * u) ^ 2 + (1/2 * v) ^ 2 = s at *
  rw [show (1 + s) ^ 2 * ((2 * 1 * J ^ 2 - J ^ 2) * g) = ((1 + s) * J) ^ 2 * g by grind, show (1 + s) * J = J + s * J by grind, hJ]; grind
theorem nf_fc (H : Complete α) {f : Surf α} (hf : Hg f) (h : Sm (fc f 0)) (i : Bool) : fc (nf f) (ix i) = nc f i := by
  funext u v
  have e : ∀ c, sph (face (ix i) u v).1 (face (ix i) u v).2 c = _ := congrFun (sph_fc i u v)
  have o := OrderedRing.zero_lt_one (R := α)
  have w1 := wt_1 u v; unfold wt at w1
  have j := inv1 (show 0 < 1 + (1/2 * u) ^ 2 + (1/2 * v) ^ 2 by grind)
  have jp := inv_pos (show 0 < 1 + (1/2 * u) ^ 2 + (1/2 * v) ^ 2 by grind)
  show nf f (face (ix i) u v).1 (face (ix i) u v).2 = _
  unfold nf cu cv; generalize sph (face (ix i) u v).1 (face (ix i) u v).2 = y at *
  generalize (1 + (1/2 * u) ^ 2 + (1/2 * v) ^ 2)⁻¹ = w at *
  have e0 := e 0; have e1 := e 1; have e2 := e 2; clear e; dsimp only at e0 e1 e2 ⊢
  cases i <;> simp only [si] at *
  · rw [e0, e1, e2]; have k : (1 + 1 * (1 * (2 * w - 1))) * (1/2 * (1 + (1/2 * u) ^ 2 + (1/2 * v) ^ 2)) = 1 := by grind
    rw [ite_eq_right (by grind), inv_eq k]; congr 1 <;> grind
  · rw [e0, e1, e2]; by_cases z : 1 + -1 * (2 * w - 1) = 0
    · have s : (1/2 * u) ^ 2 + (1/2 * v) ^ 2 = 0 := by grind
      have q : ∀ x y : α, x ^ 2 + y ^ 2 = 0 → x = 0 := fun x y h => by
        have a := sqs x; have b := sqs y; exact (Field.of_mul_eq_zero (show x * x = 0 by grind)).elim id id
      have a := q _ _ s; have b := q (1/2 * v) (1/2 * u) (by clear e0 e1 e2 j jp w1 z; grind)
      rw [ite_eq_left z, show u = 0 by grind, show v = 0 by grind]
    · have n : u ≠ 0 ∨ v ≠ 0 := Classical.byContradiction fun k => by
        obtain ⟨a, b⟩ : u = 0 ∧ v = 0 := by grind
        rw [a, b, show 1 + (1/2 * (0:α)) ^ 2 + (1/2 * 0) ^ 2 = 1 by grind] at j; exact z (by grind)
      have i := Field.mul_inv_cancel z
      have r : ((1/2 * u) ^ 2 + (1/2 * v) ^ 2) * (2 * w * (1 + -1 * (2 * w - 1))⁻¹) = 1 := by grind
      rw [ite_eq_right z, nc_inv H hf h n r]
      generalize (1 + -1 * (2 * w - 1))⁻¹ = K at *; congr 1 <;> grind
/-- for the round sphere it is the sphere itself -/
theorem nc_sph (i : Bool) (u v : α) : nc sph i u v = fc sph (ix i) u v := by
  have w1 := wt_1 u v; have o := OrderedRing.zero_lt_one (R := α)
  have j := inv1 (show 0 < wt u v by grind)
  have X : HasD (fun t => (wt t v)⁻¹) (-(1/2 * u * ((wt u v)⁻¹ * (wt u v)⁻¹))) u :=
    ((((HasD.id u).mul (HasD.id u)).smul (1/4)).add (.cst (1 + (1/2 * v) ^ 2) u) |>.congr (g := fun t => wt t v) (fun t => by unfold wt; grind)
      (show 1/2 * u = _ by grind)).inv (by grind)
  have Y : HasD (fun t => (wt u t)⁻¹) (-(1/2 * v * ((wt u v)⁻¹ * (wt u v)⁻¹))) v :=
    ((((HasD.id v).mul (HasD.id v)).smul (1/4)).add (.cst (1 + (1/2 * u) ^ 2) v) |>.congr (g := fun t => wt u t) (fun t => by unfold wt; grind)
      (show 1/2 * v = _ by grind)).inv (by grind)
  have E : fc sph (ix i) = fun u v => (fun | 0 => u * (wt u v)⁻¹ | 1 => si i * (v * (wt u v)⁻¹) | 2 => si i * (2 * (wt u v)⁻¹ - 1) : Vec α) :=
    funext fun u => funext fun v => sph_fc i u v
  have s := si_2 (α := α) i
  unfold nc; rw [E]; generalize hw : (wt u v)⁻¹ = w at *
  have A : du (fun u v => (fun | 0 => u * (wt u v)⁻¹ | 1 => si i * (v * (wt u v)⁻¹) | 2 => si i * (2 * (wt u v)⁻¹ - 1) : Vec α)) u v =
      fun | 0 => w - 1/2 * u * u * w ^ 2 | 1 => si i * (-(1/2 * u * v * w ^ 2)) | 2 => si i * (-(u * w ^ 2)) := funext fun c => deriv_eq (by
    match c with
    | 0 => exact ((HasD.id u).mul X).congr (fun _ => rfl) (by rw [hw]; grind)
    | 1 => exact ((X.smul v).smul _).congr (fun _ => rfl) (by grind)
    | 2 => exact (((X.smul 2).sub (.cst 1 u)).smul _).congr (fun _ => rfl) (by grind))
  have B : dv (fun u v => (fun | 0 => u * (wt u v)⁻¹ | 1 => si i * (v * (wt u v)⁻¹) | 2 => si i * (2 * (wt u v)⁻¹ - 1) : Vec α)) u v =
      fun | 0 => -(1/2 * u * v * w ^ 2) | 1 => si i * (w - 1/2 * v * v * w ^ 2) | 2 => si i * (-(v * w ^ 2)) := funext fun c => deriv_eq (by
    match c with
    | 0 => exact (Y.smul u).congr (fun _ => rfl) (by grind)
    | 1 => exact (((HasD.id v).mul Y).smul _).congr (fun _ => rfl) (by rw [hw]; grind)
    | 2 => exact (((Y.smul 2).sub (.cst 1 v)).smul _).congr (fun _ => rfl) (by grind))
  rw [A, B]; clear A B X Y E w1 o; generalize (si i : α) = σ at *
  have j' : (1 + (1/2 * u) ^ 2 + (1/2 * v) ^ 2) * w = 1 := by unfold wt at j; exact j
  have g : ∀ x y : α, x = w ^ 2 * y → wt u v ^ 2 * x = y := fun x y h => by rw [h, show wt u v ^ 2 * (w ^ 2 * y) = (wt u v * w) ^ 2 * y by grind, j]; grind
  funext c; match c with | 0 | 1 | 2 => refine g _ _ ?_; simp only [cross, hw]; clear g j hw; grind
/-! ## Compactness of the sphere -/
/-- the points of the two charts with |u|, |v| ≤ 4 -/
abbrev Pt (α : Type w) [Field α] [LE α] := Bool × I (4 : α) × I (4 : α)
def BP (x : Pt α) (δ : α) (y : Pt α) : Prop := x.1 = y.1 ∧ BI 4 x.2.1 δ y.2.1 ∧ BI 4 x.2.2 δ y.2.2
def at_ (f : Surf α) (x : Pt α) : Vec α := fc f (ix x.1) x.2.1.1 x.2.2.1
theorem cptP (H : Complete α) : Cpt (BP (α := α)) :=
  have o := OrderedRing.zero_lt_one (R := α)
  have c := Cpt.int H (show (0:α) ≤ 4 by grind)
  Cpt.bool.prod (c.prod c BI.mono) fun _ _ _ _ _ h => h
theorem BP.mono (x : Pt α) (δ δ' : α) (y : Pt α) (h : δ' ≤ δ) (k : BP x δ' y) : BP x δ y := ⟨k.1, Bd.mono k.2.1 h, Bd.mono k.2.2 h⟩
/-- each point of the sphere is one of them -/
theorem pt4 {z : Co α × Co α} (h : IsPoint z) : ∃ x : Pt α, ∀ f, Hg f → f z.1 z.2 = at_ f x := by
  have o := OrderedRing.zero_lt_one (R := α)
  obtain ⟨i, n, b, _⟩ := chart (sph_1 h) (sph_1 h) (r := 1/10) (by rw [ds_self]; grind) (Std.le_refl _)
  exact ⟨(i, ⟨_, b.1⟩, ⟨_, b.2.1⟩), fun f hf => rep hf h i n.1⟩
theorem at_pt (x : Pt α) : IsPoint (face (ix x.1) x.2.1.1 x.2.2.1) := fc_point ..
theorem sph_hg : Hg (sph (α := α)) := Geo.sph_scale
/-- a property of c = 0, 1, 2 and of the two charts that is inherited by larger L holds for one L -/
theorem up3 {ι : Type _} {Q : ι → Bool → Fin 3 → α → Prop} (m : ∀ j i c L L', L ≤ L' → Q j i c L → Q j i c L') (h : ∀ i c, ∃ L, 0 ≤ L ∧ ∀ j, Q j i c L) :
    ∃ L, 0 ≤ L ∧ ∀ j i c, Q j i c L := by
  obtain ⟨a, a0, ha⟩ := h false 0; obtain ⟨b, b0, hb⟩ := h false 1; obtain ⟨c, c0, hc⟩ := h false 2
  obtain ⟨a', a0', ha'⟩ := h true 0; obtain ⟨b', b0', hb'⟩ := h true 1; obtain ⟨c', c0', hc'⟩ := h true 2
  exact ⟨a + b + c + (a' + b' + c'), by grind, fun j i t => match i, t with
    | false, 0 => m _ _ _ _ _ (by grind) (ha j) | false, 1 => m _ _ _ _ _ (by grind) (hb j) | false, 2 => m _ _ _ _ _ (by grind) (hc j)
    | true, 0 => m _ _ _ _ _ (by grind) (ha' j) | true, 1 => m _ _ _ _ _ (by grind) (hb' j) | true, 2 => m _ _ _ _ _ (by grind) (hc' j)⟩
/-- bounded by L, and changes by at most L times the distance, in the two charts -/
def Lp (G : Bool → α → α → Vec α) (L : α) : Prop := ∀ i u v u' v' r c, Bd u 4 → Bd v 4 → Bd u' 4 → Bd v' 4 → Bd (u' - u) r → Bd (v' - v) r →
  Bd (G i u v c) L ∧ Bd (G i u' v' c - G i u v c) (L * r)
theorem lipS (H : Complete α) {G : Bool → α → α → Vec α} (h : ∀ i, Sm (G i)) : ∃ L, 0 ≤ L ∧ Lp G L := by
  obtain ⟨L, L0, k⟩ := up3 (ι := Unit) (Q := fun _ i c L => ∀ x y x' y' r, Bd x 4 → Bd y 4 → Bd x' 4 → Bd y' 4 → Bd (x' - x) r → Bd (y' - y) r →
    Bd (G i x y c) L ∧ Bd (G i x' y' c - G i x y c) (L * r)) (fun _ i c L L' l h x y x' y' r a b a' b' d e =>
      ⟨(h x y x' y' r a b a' b' d e).1.mono l, (h x y x' y' r a b a' b' d e).2.mono (OrderedRing.mul_le_mul_of_nonneg_right l d.nonneg)⟩)
    fun i c => by obtain ⟨L, L0, k⟩ := (h i c).lip H 4; exact ⟨L, L0, fun _ => k⟩
  exact ⟨L, L0, fun i u v u' v' r c => k () i c u v u' v' r⟩
theorem wt_sm (H : Complete α) : Smooth (wt : α → α → α) :=
  ((Smooth.cst H 1).add H (((Smooth.cst H _).mul H (.u H)).pow H 2)).add H (((Smooth.cst H _).mul H (.v H)).pow H 2)
theorem nc_sm (H : Complete α) {f : Surf α} {i : Bool} (h : Sm (fc f (ix i))) : Sm (nc f i) := fun c => by
  refine ((wt_sm H).pow H 2).mul H (g := fun u v => cross (du (fc f (ix i)) u v) (dv (fc f (ix i)) u v) c) ?_
  have a := h.d.1; have b := h.d.2
  match c with
  | 0 => exact ((a 1).mul H (b 2)).sub H ((a 2).mul H (b 1))
  | 1 => exact ((a 2).mul H (b 0)).sub H ((a 0).mul H (b 2))
  | 2 => exact ((a 0).mul H (b 1)).sub H ((a 1).mul H (b 0))
/-- three functions that are continuous in (s, u, v), at one point -/
theorem ct3 {F : α → α → α → Vec α} (h : ∀ c, Ct fun s u v => F s u v c) (s u v : α) {ε : α} (hs : Bd s 1) (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ s' u' v', Bd s' 1 → Bd (s' - s) δ → Bd (u' - u) δ → Bd (v' - v) δ → ∀ c, Bd (F s' u' v' c - F s u v c) ε := by
  obtain ⟨a, a0, h0⟩ := h 0 s u v ε hs he; obtain ⟨b, b0, h1⟩ := h 1 s u v ε hs he; obtain ⟨c, c0, h2⟩ := h 2 s u v ε hs he
  obtain ⟨d, d0, d1, d2⟩ := min2 a0 b0; obtain ⟨e, e0, e1, e2⟩ := min2 d0 c0
  exact ⟨e, e0, fun s' u' v' x p q r t => match t with
    | 0 => h0 _ _ _ x (p.mono (by grind)) (q.mono (by grind)) (r.mono (by grind)) | 1 => h1 _ _ _ x (p.mono (by grind)) (q.mono (by grind)) (r.mono (by grind))
    | 2 => h2 _ _ _ x (p.mono (by grind)) (q.mono (by grind)) (r.mono (by grind))⟩
section
variable (H : Complete α) {P : α → Surf α} (h : Hom P)
include H h
theorem nc_ct (i : Bool) (c : Fin 3) : Ct fun s u v => nc (P s) i u v c := by
  refine (Ct.smooth ((wt_sm H).pow H 2)).mul (G := fun s u v => cross (du (fc (P s) (ix i)) u v) (dv (fc (P s) (ix i)) u v) c) ?_
  have a := h.cu i; have b := h.cv i
  match c with
  | 0 => exact ((a 1).mul (b 2)).sub ((a 2).mul (b 1))
  | 1 => exact ((a 2).mul (b 0)).sub ((a 0).mul (b 2))
  | 2 => exact ((a 0).mul (b 1)).sub ((a 1).mul (b 0))
theorem nf_at {s : α} (hs : Bd s 1) (i : Bool) : fc (nf (P s)) (ix i) = nc (P s) i := nf_fc H (h.hg s hs) (h.sm s false hs) i
/-! ## The transverse field -/
/-- the normals at two times near x have a positive product -/
theorem trans {x : α} (hx : Bd x 1) : ∃ δ, 0 < δ ∧ ∀ y : Pt α, ∀ s s', Bd s 1 → Bd s' 1 → Bd (s - x) δ → Bd (s' - x) δ →
    0 < dot (nc (P s) y.1 y.2.1.1 y.2.2.1) (nc (P s') y.1 y.2.1.1 y.2.2.1) := by
  refine cptP H (fun y δ => ∀ s s', Bd s 1 → Bd s' 1 → Bd (s - x) δ → Bd (s' - x) δ →
    0 < dot (nc (P s) y.1 y.2.1.1 y.2.2.1) (nc (P s') y.1 y.2.1.1 y.2.2.1)) (fun y δ δ' _ l q s s' a b c d => q s s' a b (c.mono l) (d.mono l)) fun ⟨i, ⟨u, hu⟩, ⟨v, hv⟩⟩ => by
    have n : 0 < dot (nc (P x) i u v) (nc (P x) i u v) := by
      have g := h.im x i u v hx; have o := OrderedRing.zero_lt_one (R := α); have w1 := wt_1 u v
      have e : dot (nc (P x) i u v) (nc (P x) i u v) = wt u v ^ 4 * gg (du (fc (P x) (ix i)) u v) (dv (fc (P x) (ix i)) u v) := by
        unfold nc; simp only [gg, Spec.dot, cross]; grind
      rw [e]; exact OrderedRing.mul_pos (pow_ps (by grind) 4) g
    obtain ⟨ε, e0, k⟩ := dot_near n
    obtain ⟨δ, d0, m⟩ := ct3 (nc_ct H h i) x u v hx e0
    exact ⟨δ, d0, fun ⟨j, ⟨u', _⟩, ⟨v', _⟩⟩ ⟨a, b, c⟩ s s' s1 s2 s3 s4 => by
      cases a; exact k _ _ (m _ _ _ s1 s3 b c) (m _ _ _ s2 s4 b c)⟩
end
/-- ν is a field on [a, b] × the sphere, Lipschitz with constant L, transverse to P, and the normal field at the times a and b -/
structure Nu (P : α → Surf α) (a b : α) (ν : α → Surf α) (L : α) : Prop where
  hg : ∀ s, Hg (ν s)
  l0 : 0 ≤ L
  lip : ∀ i s s' u v u' v' r c, a ≤ s → s ≤ b → a ≤ s' → s' ≤ b → Bd u 4 → Bd v 4 → Bd u' 4 → Bd v' 4 → Bd (s' - s) r → Bd (u' - u) r → Bd (v' - v) r →
    Bd (fc (ν s) (ix i) u v c) L ∧ Bd (fc (ν s') (ix i) u' v' c - fc (ν s) (ix i) u v c) (L * r)
  ea : ν a = nf (P a)
  eb : ν b = nf (P b)
  pos : ∀ (y : Pt α) s, a ≤ s → s ≤ b → 0 < dot (nc (P s) y.1 y.2.1.1 y.2.2.1) (at_ (ν s) y)
/-- fields on [a, b] and on [b, c] fit together -/
theorem Nu.join {P ν ν' : α → Surf α} {a b c L L' : α} (ab : a ≤ b) (bc : b ≤ c) (h : Nu P a b ν L) (k : Nu P b c ν' L') :
    ∃ ν'' L'', Nu P a c ν'' L'' := by
  classical
  have l0 := h.l0; have l0' := k.l0
  let f := fun s => if s ≤ b then ν s else ν' s
  have f1 : ∀ {s}, s ≤ b → f s = ν s := fun h => ite_eq_left h
  have f2 : ∀ {s}, b ≤ s → f s = ν' s := fun {s} h' => by
    by_cases e : s ≤ b
    · obtain rfl : s = b := by grind
      rw [f1 e, h.eb, k.ea]
    · exact ite_eq_right e
  have W : ∀ {r}, 0 ≤ r → L * r ≤ (L + L') * r ∧ L' * r ≤ (L + L') * r := fun r => by have := mul_nn l0 r; have := mul_nn l0' r; grind
  refine ⟨f, L + L', ?_, by grind, ?_, by rw [f1 ab]; exact h.ea, by rw [f2 bc]; exact k.eb, fun y s p q => ?_⟩
  · intro s; by_cases e : s ≤ b
    · rw [f1 e]; exact h.hg s
    · rw [f2 (by grind)]; exact k.hg s
  · have A : ∀ i s s' u v u' v' r c', a ≤ s → s ≤ s' → s' ≤ c → Bd u 4 → Bd v 4 → Bd u' 4 → Bd v' 4 → Bd (s' - s) r → Bd (u' - u) r → Bd (v' - v) r →
        Bd (fc (f s) (ix i) u v c') (L + L') ∧ Bd (fc (f s') (ix i) u' v' c') (L + L') ∧ Bd (fc (f s') (ix i) u' v' c' - fc (f s) (ix i) u v c') ((L + L') * r) :=
      fun i s s' u v u' v' r t s1 s2 s3 hu hv hu' hv' d1 d2 d3 => by
        have r0 := d1.nonneg; obtain ⟨w1, w2⟩ := W r0
        by_cases e : s' ≤ b
        · rw [f1 e, f1 (show s ≤ b by grind)]
          obtain ⟨x, y⟩ := h.lip i s s' u v u' v' r t s1 (by grind) (by grind) e hu hv hu' hv' d1 d2 d3
          have x' := (h.lip i s' s' u' v' u' v' 0 t (by grind) e (by grind) e hu' hv' hu' hv' (.z (by grind)) (.z (by grind)) (.z (by grind))).1
          exact ⟨x.mono (by grind), x'.mono (by grind), y.mono w1⟩
        by_cases e' : b ≤ s
        · rw [f2 e', f2 (show b ≤ s' by grind)]
          obtain ⟨x, y⟩ := k.lip i s s' u v u' v' r t e' (by grind) (by grind) s3 hu hv hu' hv' d1 d2 d3
          have x' := (k.lip i s' s' u' v' u' v' 0 t (by grind) s3 (by grind) s3 hu' hv' hu' hv' (.z (by grind)) (.z (by grind)) (.z (by grind))).1
          exact ⟨x.mono (by grind), x'.mono (by grind), y.mono w2⟩
        · rw [f1 (show s ≤ b by grind), f2 (show b ≤ s' by grind)]
          have z := fun x : α => Bd.z (x := x) r0
          obtain ⟨x, y⟩ := h.lip i s b u v u v r t s1 (by grind) ab (by grind) hu hv hu hv (by grind [Bd]) (z u) (z v)
          obtain ⟨_, y'⟩ := k.lip i b s' u v u' v' r t (Std.le_refl _) bc (by grind) s3 hu hv hu' hv' (by grind [Bd]) d2 d3
          have x' := (k.lip i s' s' u' v' u' v' 0 t (by grind) s3 (by grind) s3 hu' hv' hu' hv' (.z (by grind)) (.z (by grind)) (.z (by grind))).1
          rw [k.ea, ← h.eb] at y'
          exact ⟨x.mono (by grind), x'.mono (by grind), cast (by congr 1 <;> grind) (y.add y')⟩
    intro i s s' u v u' v' r t s1 s2 s3 s4 hu hv hu' hv' d1 d2 d3
    by_cases e : s ≤ s'
    · have := A i s s' u v u' v' r t s1 e s4 hu hv hu' hv' d1 d2 d3; exact ⟨this.1, this.2.2⟩
    · have sw : ∀ {x y : α}, Bd (x - y) r → Bd (y - x) r := fun h => cast (by congr 1; grind) h.neg
      have := A i s' s u' v' u v r t s3 (by grind) s2 hu' hv' hu hv (sw d1) (sw d2) (sw d3)
      exact ⟨this.2.1, cast (by congr 1; grind) this.2.2.neg⟩
  · by_cases e : s ≤ b
    · rw [f1 e]; exact h.pos y s p e
    · rw [f2 (by grind)]; exact k.pos y s (by grind) q
section
variable (H : Complete α) {P : α → Surf α} (h : Hom P)
include H h
/-- on a short interval the field is interpolated between the normal fields at the ends -/
theorem Nu.short {a b : α} (ab : a ≤ b) (ha : Bd a 1) (hb : Bd b 1) (T : ∀ (y : Pt α) s s', a ≤ s → s ≤ b → a ≤ s' → s' ≤ b →
    0 < dot (nc (P s) y.1 y.2.1.1 y.2.2.1) (nc (P s') y.1 y.2.1.1 y.2.2.1)) : ∃ ν L, Nu P a b ν L := by
  obtain ⟨A, A0, hA⟩ := lipS H fun i => nc_sm H (h.sm a i ha); obtain ⟨B, B0, hB⟩ := lipS H fun i => nc_sm H (h.sm b i hb)
  have na := nf_at H h ha; have nb := nf_at H h hb
  obtain ⟨J, J0, hJ⟩ : ∃ J, 0 ≤ J ∧ (b - a = 0 ∨ (b - a) * J = 1) := by
    by_cases e : b - a = 0
    · exact ⟨0, Std.le_refl _, .inl e⟩
    · exact ⟨_, lle (inv_pos (show 0 < b - a by grind)), .inr (inv1 (by grind))⟩
  have o := OrderedRing.zero_lt_one (R := α)
  have lam : ∀ s, a ≤ s → s ≤ b → 0 ≤ (s - a) * J ∧ (s - a) * J ≤ 1 := fun s p q => by
    have := mul_nn (show 0 ≤ s - a by grind) J0; have := mul_nn (show 0 ≤ b - s by grind) J0; rcases hJ with e | e
    · have : s - a = 0 := by grind
      rw [this]; grind
    · grind
  let ν : α → Surf α := fun s x y c => nf (P a) x y c + (s - a) * J * (nf (P b) x y c - nf (P a) x y c)
  have fe : ∀ s i u v c, fc (ν s) (ix i) u v c = nc (P a) i u v c + (s - a) * J * (nc (P b) i u v c - nc (P a) i u v c) := fun s i u v c => by
    rw [← na, ← nb]; rfl
  refine ⟨ν, A + (A + B) + J * (A + B), fun s c x y n => ?_, by have := mul_nn J0 (show 0 ≤ A + B by grind); grind, ?_, ?_, ?_, fun ⟨i, u, v⟩ s p q => ?_⟩
  · funext t; show nf (P a) _ _ t + _ * (nf (P b) _ _ t - nf (P a) _ _ t) = _; rw [nf_hg _ c x y n, nf_hg _ c x y n]
  · intro i s s' u v u' v' r t s1 s2 s3 s4 hu hv hu' hv' d1 d2 d3
    obtain ⟨x1, x2⟩ := hA i u v u' v' r t hu hv hu' hv' d2 d3; obtain ⟨y1, y2⟩ := hB i u v u' v' r t hu hv hu' hv' d2 d3
    obtain ⟨l1, l2⟩ := lam s s1 s2; obtain ⟨l1', l2'⟩ := lam s' s3 s4
    have l : Bd ((s - a) * J) 1 := ⟨by grind, l2⟩
    have l' : Bd ((s' - a) * J) 1 := ⟨by grind, l2'⟩
    have r0 := d1.nonneg; have jr := mul_nn J0 (show 0 ≤ A + B by grind)
    dsimp only at x1 x2 y1 y2; rw [fe, fe]; generalize nc (P a) i u v t = n at *; generalize nc (P b) i u v t = m at *
    generalize nc (P a) i u' v' t = n' at *; generalize nc (P b) i u' v' t = m' at *
    have k1 := x1.add (l.mul (y1.sub x1)); have k2 := (x2.add (l'.mul (y2.sub x2))).add ((d1.mul (Bd.self J0)).mul (y1.sub x1))
    refine ⟨k1.mono (by grind), ?_⟩
    rw [show n' + (s' - a) * J * (m' - n') - (n + (s - a) * J * (m - n)) = n' - n + (s' - a) * J * (m' - m - (n' - n)) + (s' - s) * J * (m - n) by grind]
    exact k2.mono (by grind)
  · funext x y t; show _ + (a - a) * J * _ = _; grind
  · funext x y t; show nf (P a) x y t + (b - a) * J * (nf (P b) x y t - nf (P a) x y t) = _; rcases hJ with e | e
    · obtain rfl : a = b := by grind
      grind
    · rw [e]; grind
  · obtain ⟨l1, l2⟩ := lam s p q
    have t1 := T (i, u, v) s a p q (Std.le_refl _) ab; have t2 := T (i, u, v) s b p q ab (Std.le_refl _)
    have e : dot (nc (P s) i u.1 v.1) (at_ (ν s) (i, u, v)) = (1 - (s - a) * J) * dot (nc (P s) i u.1 v.1) (nc (P a) i u.1 v.1) +
        (s - a) * J * dot (nc (P s) i u.1 v.1) (nc (P b) i u.1 v.1) := by
      simp only [Spec.dot, at_, fe]; grind
    dsimp only at t1 t2 ⊢; rw [e]; generalize (s - a) * J = l at *
    have := mul_nn (show 0 ≤ 1 - l by grind) (lle t1); have := mul_nn l1 (lle t2)
    by_cases c : l = 0
    · subst c; grind
    · have := OrderedRing.mul_pos (show 0 < l by grind) t2; grind
/-- 3.3 -/
theorem push_field : ∃ ν L, Nu P (-1) 1 ν L := by
  have o := OrderedRing.zero_lt_one (R := α)
  refine cousin H (R := fun a b => ∃ ν L, Nu P a b ν L) (show (-1 : α) ≤ 1 by grind) (fun x y z _ a b _ ⟨_, _, h⟩ ⟨_, _, k⟩ => h.join a b k) fun x a b => ?_
  obtain ⟨δ, d0, T⟩ := trans H h ⟨a, b⟩
  exact ⟨δ, d0, fun p q p1 p2 q1 q2 l m => Nu.short H h (by grind) ⟨p1, by grind⟩ ⟨by grind, q2⟩ fun y s s' s1 s2 s3 s4 =>
    T y s s' ⟨by grind, by grind⟩ ⟨by grind, by grind⟩ ⟨by grind, by grind⟩ ⟨by grind, by grind⟩⟩
end
/-! ## The local estimate -/
/-- the times -/
abbrev Tm (α : Type w) [Field α] [LE α] := I (1 : α)
theorem cptT (H : Complete α) : Cpt fun (x : Tm α × Pt α) δ (y : Tm α × Pt α) => BI 1 x.1 δ y.1 ∧ BP x.2 δ y.2 :=
  (Cpt.int H (OrderedRing.zero_le_one (R := α))).prod (cptP H) BI.mono
/-- vectors with det > 0: the coefficients are bounded by the combination -/
theorem lin_low {a b n : Vec α} (h : 0 < dot (cross a b) n) : ∃ κ, 0 < κ ∧ ∀ x y β r : α, (∀ c, Bd (x * a c + y * b c + β * n c) r) → Bd (κ * x) r ∧ Bd (κ * y) r ∧ Bd (κ * β) r := by
  have o := OrderedRing.zero_lt_one (R := α)
  let M := 1 + nm (cross b n) + nm (cross n a) + nm (cross a b)
  have := nm_nn (cross b n); have := nm_nn (cross n a); have := nm_nn (cross a b)
  have M1 : 1 ≤ M := by grind
  have B : ∀ i, Bd (cross b n i) M ∧ Bd (cross n a i) M ∧ Bd (cross a b i) M := fun i =>
    ⟨(nm_bd _ i).mono (by grind), (nm_bd _ i).mono (by grind), (nm_bd _ i).mono (by grind)⟩
  obtain ⟨κ, k0, l⟩ := small (show 0 ≤ 3 * M by grind) h
  refine ⟨κ, k0, fun x y β r hr => ?_⟩
  have r0 := (hr 0).nonneg
  have key : ∀ (z : α) (w : Vec α), (∀ i, Bd (w i) M) → dot (fun c => x * a c + y * b c + β * n c) w = dot (cross a b) n * z → Bd (κ * z) r := fun z w hw e => by
    have s := (((hr 0).mul (hw 0)).add ((hr 1).mul (hw 1))).add ((hr 2).mul (hw 2))
    have s : Bd (dot (cross a b) n * z) (3 * M * r) := e ▸ s.mono (by grind)
    obtain ⟨Z, hZ, eZ⟩ := abs_ex z
    have Z0 := hZ.nonneg
    have s' : dot (cross a b) n * Z ≤ 3 * M * r := by rcases eZ with e | e <;> rw [e] <;> grind [Bd]
    have := OrderedRing.mul_le_mul_of_nonneg_right l Z0
    have : κ * Z ≤ r := le_of_mul_le (c := 3 * M) (by grind) (by grind)
    exact (hZ.scale (lle k0)).mono this
  refine ⟨key x _ (fun i => (B i).1) ?_, key y _ (fun i => (B i).2.1) ?_, key β _ (fun i => (B i).2.2) ?_⟩ <;> simp only [Spec.dot, cross] <;> grind
/-- if the derivatives of F are within η of a and b near (u, v), then F is nearly linear -/
theorem taylor (H : Complete α) {F : α → α → Vec α} (hF : Sm F) {a b : Vec α} {u v u' v' δ η X Y : α} (hu : Bd (u' - u) X) (hv : Bd (v' - v) Y) (hX : X ≤ δ) (hY : Y ≤ δ)
    (D : ∀ x y c, Bd (x - u) δ → Bd (y - v) δ → Bd (du F x y c - a c) η ∧ Bd (dv F x y c - b c) η) (c : Fin 3) :
    Bd (F u' v' c - F u v c - ((u' - u) * a c + (v' - v) * b c)) (η * X + η * Y) := by
  have Y0 := hv.nonneg; have X0 := hX
  have p := mean' H hu (F := fun x => F x v' c - a c * x) (f := fun x => du F x v' c - a c) (x := u) (e := η) fun s hs =>
    ⟨((hF.V1 s v' c).sub ((HasD.id s).smul _)).congr (fun _ => rfl) (by grind), (D s v' c (hs.mono hX) (hv.mono hY)).1⟩
  have q := mean' H hv (F := fun y => F u y c - b c * y) (f := fun y => dv F u y c - b c) (x := v) (e := η) fun s hs =>
    ⟨((hF.V2 u s c).sub ((HasD.id s).smul _)).congr (fun _ => rfl) (by grind), (D u s c (.z (by grind)) (hs.mono hY)).2⟩
  rw [show u + (u' - u) = u' by grind] at p; rw [show v + (v' - v) = v' by grind] at q
  exact cast (by congr 1; grind) (p.add q)
section
variable (H : Complete α) {P : α → Surf α} (h : Hom P) {ν : α → Surf α} {L : α} (n : Nu P (-1) 1 ν L)
include H h n
theorem Nu.ct (y y' : Pt α) (e : y.1 = y'.1) (t t' : α) (ht : Bd t 1) (ht' : Bd t' 1) {r : α} (d : Bd (t' - t) r) (b : BP y r y') (c : Fin 3) :
    Bd (at_ (ν t') y' c - at_ (ν t) y c) (L * r) := by
  obtain ⟨i, u, v⟩ := y; obtain ⟨i', u', v'⟩ := y'; cases e
  exact (n.lip i t t' u.1 v.1 u'.1 v'.1 r c ht.1 ht.2 ht'.1 ht'.2 u.2 v.2 u'.2 v'.2 d b.2.1 b.2.2).2
/-- 3.5 in a chart: near a point the changes of u, v and b are bounded by the change of P + b ν -/
theorem near_inj : ∃ δ, 0 < δ ∧ ∀ (x : Tm α × Pt α) u' v' β r, Bd (u' - x.2.2.1.1) δ → Bd (v' - x.2.2.2.1) δ →
    (∀ c, Bd (fc (P x.1.1) (ix x.2.1) u' v' c - at_ (P x.1.1) x.2 c + β * at_ (ν x.1.1) x.2 c) r) →
    Bd (δ * (u' - x.2.2.1.1)) r ∧ Bd (δ * (v' - x.2.2.2.1)) r ∧ Bd (δ * β) r := by
  refine cptT H (fun x δ => ∀ u' v' β r, Bd (u' - x.2.2.1.1) δ → Bd (v' - x.2.2.2.1) δ →
    (∀ c, Bd (fc (P x.1.1) (ix x.2.1) u' v' c - at_ (P x.1.1) x.2 c + β * at_ (ν x.1.1) x.2 c) r) →
    Bd (δ * (u' - x.2.2.1.1)) r ∧ Bd (δ * (v' - x.2.2.2.1)) r ∧ Bd (δ * β) r) (fun x δ δ' d0 l k u' v' β r a b c => ?_) fun ⟨⟨t, ht⟩, ⟨i, ⟨u, hu⟩, ⟨v, hv⟩⟩⟩ => ?_
  · have s : ∀ {z : α}, Bd (δ * z) r → Bd (δ' * z) r := fun {z} k => by
      obtain ⟨Z, hZ, e⟩ := abs_ex z; have := hZ.nonneg; have := OrderedRing.mul_le_mul_of_nonneg_right l hZ.nonneg
      exact (hZ.scale (lle d0)).mono (by rcases e with rfl | rfl <;> grind [Bd])
    obtain ⟨p, q, z⟩ := k u' v' β r (a.mono l) (b.mono l) c; exact ⟨s p, s q, s z⟩
  have o := OrderedRing.zero_lt_one (R := α)
  -- the three vectors at the point
  have dt : 0 < dot (cross (du (fc (P t) (ix i)) u v) (dv (fc (P t) (ix i)) u v)) (fc (ν t) (ix i) u v) := by
    have p := n.pos (i, ⟨u, hu⟩, ⟨v, hv⟩) t ht.1 ht.2
    have w1 := wt_1 u v; have w2 := pow_ps (show 0 < wt u v by grind) 2
    have e : dot (nc (P t) i u v) (at_ (ν t) (i, ⟨u, hu⟩, ⟨v, hv⟩)) = wt u v ^ 2 * dot (cross (du (fc (P t) (ix i)) u v) (dv (fc (P t) (ix i)) u v)) (fc (ν t) (ix i) u v) := by
      simp only [Spec.dot, at_, nc]; grind
    dsimp only at p; rw [e] at p; refine Classical.byContradiction fun k => ?_
    have := mul_nn (lle w2) (show 0 ≤ -dot (cross (du (fc (P t) (ix i)) u v) (dv (fc (P t) (ix i)) u v)) (fc (ν t) (ix i) u v) by grind); grind
  obtain ⟨κ, k0, low⟩ := lin_low dt
  obtain ⟨η, e0, eκ⟩ : ∃ η, 0 < η ∧ 6 * η = κ := ⟨κ / 6, by grind, by grind⟩
  obtain ⟨a, a0, ha⟩ := ct3 (h.cu i) t u v ht e0; obtain ⟨b, b0, hb⟩ := ct3 (h.cv i) t u v ht e0
  obtain ⟨g, g0, gL⟩ := small n.l0 e0
  obtain ⟨d1, d10, l1, l2⟩ := min2 a0 b0; obtain ⟨d2, d20, l3, l4⟩ := min2 d10 g0; obtain ⟨d3, d30, l5, l6⟩ := min2 d20 k0
  refine ⟨d3 / 6, by grind, fun ⟨⟨t', ht'⟩, ⟨i', ⟨x, hx⟩, ⟨y, hy⟩⟩⟩ ⟨bt, e, bu, bv⟩ u' v' β r c1 c2 hr => ?_⟩
  cases e
  replace bt : Bd (t' - t) (d3 / 6) := bt
  replace bu : Bd (x - u) (d3 / 6) := bu
  replace bv : Bd (y - v) (d3 / 6) := bv
  dsimp only at c1 c2 hr ⊢
  obtain ⟨X, hX, eX⟩ := abs_ex (u' - x); obtain ⟨Y, hY, eY⟩ := abs_ex (v' - y); obtain ⟨Z, hZ, eZ⟩ := abs_ex β
  have X0 := hX.nonneg; have Y0 := hY.nonneg; have Z0 := hZ.nonneg
  have T := taylor H (h.sm t' i ht') hX hY (δ := d3 / 6) (η := η) (by rcases eX with e | e <;> grind [Bd]) (by rcases eY with e | e <;> grind [Bd])
    fun ξ ζ c p q => ⟨ha t' ξ ζ ht' (bt.mono (by grind)) (by grind [Bd]) (by grind [Bd]) c, hb t' ξ ζ ht' (bt.mono (by grind)) (by grind [Bd]) (by grind [Bd]) c⟩
  have N : ∀ c, Bd (fc (ν t') (ix i) x y c - fc (ν t) (ix i) u v c) η := fun c =>
    (n.lip i t t' u v x y (d3 / 6) c ht.1 ht.2 ht'.1 ht'.2 hu hv hx hy bt bu bv).2.mono
      (Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left (show d3 / 6 ≤ g by grind) n.l0) gL)
  have Lw := low (u' - x) (v' - y) β (r + η * (X + Y + Z)) fun c => by
    have := ((hr c).add (T c).neg).add (hZ.mul (N c)).neg
    exact cast (by unfold at_; congr 1 <;> grind) this
  -- the error is absorbed
  have q1 : ∀ {z Z' : α}, Bd z Z' → Z' = z ∨ Z' = -z → ∀ s, Bd (κ * z) s → κ * Z' ≤ s := fun h e s k => by rcases e with rfl | rfl <;> grind [Bd]
  have k1 := q1 hX eX _ Lw.1; have k2 := q1 hY eY _ Lw.2.1; have k3 := q1 hZ eZ _ Lw.2.2
  have S : η * (X + Y + Z) ≤ r := by rw [← eκ] at k1 k2 k3; grind
  have r0 := (hr 0).nonneg
  have e1 := mul_nn (show 0 ≤ κ - d3 by grind) X0; have e2 := mul_nn (show 0 ≤ κ - d3 by grind) Y0; have e3 := mul_nn (show 0 ≤ κ - d3 by grind) Z0
  have s0 : 0 ≤ d3 / 6 := by grind
  exact ⟨(hX.scale s0).mono (by grind), (hY.scale s0).mono (by grind), (hZ.scale s0).mono (by grind)⟩
end
/-! ## The pushed surfaces F(t, b, z) = P(t, z) + b ν(t, z) -/
def Fs (P ν : α → Surf α) (t b : α) (z : Co α × Co α) : Vec α := fun c => P t z.1 z.2 c + b * ν t z.1 z.2 c
/-- the unit vector of a point -/
abbrev uv (z : Co α × Co α) : Vec α := sph z.1 z.2
theorem abs_le {z Z r : α} (h : Bd z r) (e : Z = z ∨ Z = -z) : Z ≤ r := by rcases e with rfl | rfl <;> grind [Bd]
theorem bdt {x y a b : α} (h : Bd x a) (e : y = x) (l : a ≤ b) : Bd y b := e ▸ h.mono l
/-- continuous functions are bounded -/
theorem bddT (H : Complete α) {G : α → Bool → α → α → Vec α} (h : ∀ i c, Ct fun s u v => G s i u v c) :
    ∃ B, 0 < B ∧ ∀ (x : Tm α × Pt α) c, Bd (G x.1.1 x.2.1 x.2.2.1.1 x.2.2.2.1 c) B := by
  have o := OrderedRing.zero_lt_one (R := α)
  obtain ⟨δ, d0, k⟩ := cptT H (fun x δ => ∀ c, Bd (δ * G x.1.1 x.2.1 x.2.2.1.1 x.2.2.2.1 c) 1) (fun x δ δ' d0 l k c => by
      obtain ⟨Z, hZ, e⟩ := abs_ex (G x.1.1 x.2.1 x.2.2.1.1 x.2.2.2.1 c)
      have := OrderedRing.mul_le_mul_of_nonneg_right l hZ.nonneg; have k := k c
      exact (hZ.scale (lle d0)).mono (by rcases e with e | e <;> rw [e] at this ⊢ <;> grind [Bd])) fun ⟨⟨t, ht⟩, ⟨i, ⟨u, hu⟩, ⟨v, hv⟩⟩⟩ => by
    obtain ⟨a, a0, ha⟩ := ct3 (F := fun s u v => G s i u v) (h i) t u v ht o
    have M0 := nm_nn (G t i u v)
    obtain ⟨b, b0, hb⟩ := small (show 0 ≤ nm (G t i u v) + 1 by grind) o
    obtain ⟨d, d0, d1, d2⟩ := min2 a0 b0
    refine ⟨d, d0, fun ⟨⟨t', ht'⟩, ⟨i', ⟨x, hx⟩, ⟨y, hy⟩⟩⟩ ⟨bt, e, bu, bv⟩ c => ?_⟩
    cases e
    have k : Bd (G t' i x y c) (nm (G t i u v) + 1) :=
      cast (by congr 1; grind) ((nm_bd (G t i u v) c).add (ha t' x y ht' (Bd.mono bt d1) (Bd.mono bu d1) (Bd.mono bv d1) c))
    exact (k.scale (lle d0)).mono (by have := OrderedRing.mul_le_mul_of_nonneg_right d2 (show 0 ≤ nm (G t i u v) + 1 by grind); grind)
  refine ⟨δ⁻¹, inv_pos d0, fun x c => ?_⟩
  have := (k x c).scale (lle (inv_pos d0)); have i := inv1 d0
  exact cast (by congr 1 <;> grind) this
/-- the mean value inequality in [-4, 4] -/
theorem mean4 (H : Complete α) {F f : α → α} {e x x' r : α} (D : ∀ x, HasD F (f x) x) (b : ∀ x, Bd x 4 → Bd (f x) e) (hx : Bd x 4) (hx' : Bd x' 4) (hr : Bd (x' - x) r) :
    Bd (F x' - F x) (e * r) := by
  have e0 := (b x hx).nonneg
  by_cases c : x ≤ x'
  · exact (mean H c fun s _ _ => ⟨D s, b s (by grind [Bd])⟩).mono (OrderedRing.mul_le_mul_of_nonneg_left hr.2 e0)
  · exact cast (by congr 1; grind) ((mean H (show x' ≤ x by grind) fun s _ _ => ⟨D s, b s (by grind [Bd])⟩).mono
      (OrderedRing.mul_le_mul_of_nonneg_left (show x - x' ≤ r by grind [Bd]) e0)).neg
section
variable (H : Complete α) {P : α → Surf α} (h : Hom P) {ν : α → Surf α} {L : α} (n : Nu P (-1) 1 ν L)
include H h n
/-- 3.5, lower half -/
theorem F_low : ∃ ρ C, 0 < ρ ∧ 0 < C ∧ ∀ t b b' z z' r, Bd t 1 → Bd b ρ → Bd b' ρ → IsPoint z → IsPoint z' → ds (uv z) (uv z') ≤ ρ →
    ds (Fs P ν t b z) (Fs P ν t b' z') ≤ r → ds (uv z) (uv z') ≤ C * r ∧ Bd (b - b') (C * r) := by
  have o := OrderedRing.zero_lt_one (R := α)
  obtain ⟨δ, d0, N⟩ := near_inj H h n
  obtain ⟨S, S0, hS⟩ := lipS H fun i => h.e1 ▸ h.sm 1 i ⟨by grind, Std.le_refl _⟩
  have L0 := n.l0
  obtain ⟨a, a0, ha⟩ := small (show 0 ≤ 4 * L + 12 by grind) d0
  obtain ⟨ρ, p0, p1, p2⟩ := min2 a0 (show (0:α) < 1/10 by grind)
  have D0 := inv_pos d0; have iD := inv1 d0
  have hr : 4 * L * ρ + 12 * ρ ≤ δ := by have := OrderedRing.mul_le_mul_of_nonneg_left p1 (show 0 ≤ 4 * L + 12 by grind); grind
  have lr := mul_nn L0 (lle p0)
  refine ⟨ρ, 4 * δ⁻¹ * (S + 1), p0, OrderedRing.mul_pos (by grind) (by grind), fun t b b' z z' r ht hb hb' hz hz' d hF => ?_⟩
  obtain ⟨i, ⟨n1, n2⟩, ⟨u1, v1, u2, v2⟩, c1, c2⟩ := chart (sph_1 hz) (sph_1 hz') d p2
  have e1 := rep (h.hg t ht) hz i n1; have e2 := rep (h.hg t ht) hz' i n2; have e3 := rep (n.hg t) hz i n1; have e4 := rep (n.hg t) hz' i n2
  have e5 := rep sph_hg hz i n1; have e6 := rep sph_hg hz' i n2
  have hF := ds_le.1 hF; unfold Fs at hF; simp only [e1, e2, e3, e4] at hF
  have r0 := (hF 0).nonneg
  have B := N (⟨t, ht⟩, (i, ⟨_, u1⟩, ⟨_, v1⟩)) (cu i (uv z')) (cv i (uv z')) (b' - b)
  dsimp only [at_] at B
  rw [show ds (uv z) (uv z') = ds (sph z.1 z.2) (sph z'.1 z'.2) from rfl, e5, e6]
  generalize cu i (uv z) = u at *; generalize cv i (uv z) = v at *; generalize cu i (uv z') = u' at *; generalize cv i (uv z') = v' at *
  obtain ⟨X, hX, eX⟩ := abs_ex (u' - u); obtain ⟨Y, hY, eY⟩ := abs_ex (v' - v)
  have X0 := hX.nonneg; have Y0 := hY.nonneg
  have V := fun c => (n.lip i t t u v u' v' (X + Y) c ht.1 ht.2 ht.1 ht.2 u1 v1 u2 v2 (.z (by grind)) (hX.mono (by grind)) (hY.mono (by grind))).2
  obtain ⟨g1, g2, g3⟩ := B (r + ρ * (L * (X + Y))) (c1.mono (by grind)) (c2.mono (by grind)) fun c =>
    cast (by congr 1; grind) ((hF c).neg.add (hb'.mul (V c)).neg)
  have k1 : δ * X ≤ r + ρ * (L * (X + Y)) := abs_le g1 (by rcases eX with e | e <;> rw [e]; exact .inl rfl; exact .inr (by grind))
  have k2 : δ * Y ≤ r + ρ * (L * (X + Y)) := abs_le g2 (by rcases eY with e | e <;> rw [e]; exact .inl rfl; exact .inr (by grind))
  have k3 := mul_nn (show 0 ≤ δ - 4 * L * ρ by grind) (show 0 ≤ X + Y by grind)
  have k4 : δ * (X + Y) ≤ 4 * r := by grind
  have k5 : X + Y ≤ 4 * δ⁻¹ * r := by
    have := OrderedRing.mul_le_mul_of_nonneg_left k4 (lle D0); rw [show δ⁻¹ * (δ * (X + Y)) = δ * δ⁻¹ * (X + Y) by grind, iD] at this; grind
  have q0 := mul_nn (lle D0) r0; have q1 := mul_nn q0 S0
  refine ⟨ds_le.2 fun c => ?_, ?_⟩
  · have := (hS i u' v' u v (X + Y) c u2 v2 u1 v1 (hX.neg.mono (show _ ≤ X + Y by grind) |> cast (by congr 1; grind))
      (hY.neg.mono (show _ ≤ X + Y by grind) |> cast (by congr 1; grind))).2
    exact this.mono (by have := OrderedRing.mul_le_mul_of_nonneg_left k5 S0; grind)
  · have k6 := (g3.mono (show _ ≤ 4 * r by grind)).scale (lle D0)
    rw [show δ⁻¹ * (δ * (b' - b)) = δ * δ⁻¹ * (b' - b) by grind, iD] at k6
    exact (cast (by congr 1; grind) k6.neg : Bd (b - b') (δ⁻¹ * (4 * r))).mono (by grind)
/-- 3.5, upper half -/
theorem F_up : ∃ C, 0 < C ∧ L ≤ C ∧ ∀ t b b' z z' r, Bd t 1 → Bd b 1 → Bd b' 1 → IsPoint z → IsPoint z' → Bd (b - b') r →
    ds (Fs P ν t b z) (Fs P ν t b' z') ≤ C * (ds (uv z) (uv z') + r) := by
  have o := OrderedRing.zero_lt_one (R := α); have L0 := n.l0
  obtain ⟨A, A0, hA⟩ := bddT H (G := fun s i => fc (P s) (ix i)) h.ct
  obtain ⟨B, B0, hB⟩ := bddT H (G := fun s i => du (fc (P s) (ix i))) h.cu
  obtain ⟨D, D0, hD⟩ := bddT H (G := fun s i => dv (fc (P s) (ix i))) h.cv
  refine ⟨20 * (A + B + D + L), by grind, by grind, fun t b b' z z' r ht hb hb' hz hz' hr => ds_le.2 fun c => ?_⟩
  have r0 := hr.nonneg; have d0 := ds_nn (uv z) (uv z')
  have a1 := mul_nn (lle A0) d0; have a2 := mul_nn (lle B0) d0; have a3 := mul_nn (lle D0) d0; have a4 := mul_nn L0 d0
  have b1 := mul_nn (lle A0) r0; have b2 := mul_nn (lle B0) r0; have b3 := mul_nn (lle D0) r0; have b4 := mul_nn L0 r0
  unfold Fs
  by_cases l : ds (uv z) (uv z') ≤ 1/10
  · obtain ⟨i, ⟨n1, n2⟩, ⟨u1, v1, u2, v2⟩, c1, c2⟩ := chart (sph_1 hz) (sph_1 hz') (Std.le_refl _) l
    rw [rep (h.hg t ht) hz i n1, rep (h.hg t ht) hz' i n2, rep (n.hg t) hz i n1, rep (n.hg t) hz' i n2]
    replace c1 : Bd (cu i (uv z') - cu i (uv z)) (12 * ds (uv z) (uv z')) := c1
    replace c2 : Bd (cv i (uv z') - cv i (uv z)) (12 * ds (uv z) (uv z')) := c2
    generalize ds (uv z) (uv z') = d at *
    generalize cu i (uv z) = u at *; generalize cv i (uv z) = v at *; generalize cu i (uv z') = u' at *; generalize cv i (uv z') = v' at *
    have S := h.sm t i ht
    have p := mean4 H (fun x => S.V1 x v' c) (fun x hx => hB (⟨t, ht⟩, (i, ⟨x, hx⟩, ⟨v', v2⟩)) c) u1 u2 c1
    have q := mean4 H (fun x => S.V2 u x c) (fun x hx => hD (⟨t, ht⟩, (i, ⟨u, u1⟩, ⟨x, hx⟩)) c) v1 v2 c2
    obtain ⟨x, y⟩ := n.lip i t t u v u' v' (12 * d) c ht.1 ht.2 ht.1 ht.2 u1 v1 u2 v2 (.z (by grind)) c1 c2
    exact bdt (((p.add q).neg.add (hr.mul x)).add (hb'.mul y).neg) (by grind)
      (show B * (12 * d) + D * (12 * d) + r * L + 1 * (L * (12 * d)) ≤ 20 * (A + B + D + L) * (d + r) by grind)
  · obtain ⟨x, hx⟩ := pt4 hz; obtain ⟨x', hx'⟩ := pt4 hz'
    rw [hx _ (h.hg t ht), hx' _ (h.hg t ht), hx _ (n.hg t), hx' _ (n.hg t)]
    have z0 := fun x : α => Bd.z (x := x) (Std.le_refl 0)
    have N := fun x : Pt α => (n.lip x.1 t t x.2.1.1 x.2.2.1 x.2.1.1 x.2.2.1 0 c ht.1 ht.2 ht.1 ht.2 x.2.1.2 x.2.2.2 x.2.1.2 x.2.2.2 (z0 _) (z0 _) (z0 _)).1
    have m1 := mul_nn (lle A0) (show 0 ≤ ds (uv z) (uv z') - 1/10 by grind); have m2 := mul_nn L0 (show 0 ≤ ds (uv z) (uv z') - 1/10 by grind)
    exact bdt (((hA (⟨t, ht⟩, x) c).add (hb.mul (N x))).add ((hA (⟨t, ht⟩, x') c).add (hb'.mul (N x'))).neg) (by unfold at_; grind)
      (show A + 1 * L + (A + 1 * L) ≤ _ by grind)
/-- F is uniformly continuous in t -/
theorem F_tm {η : α} (h0 : 0 < η) : ∃ δ, 0 < δ ∧ ∀ t t' b z, Bd t 1 → Bd t' 1 → Bd (t - t') δ → Bd b 1 → IsPoint z → ds (Fs P ν t b z) (Fs P ν t' b z) ≤ η := by
  have o := OrderedRing.zero_lt_one (R := α)
  obtain ⟨a, a0, ha⟩ := cptT H (fun x δ => ∀ t', Bd t' 1 → Bd (x.1.1 - t') δ → ∀ c, Bd (at_ (P x.1.1) x.2 c - at_ (P t') x.2 c) (η / 2))
    (fun x δ δ' d0 l k t' a b => k t' a (b.mono l)) fun ⟨⟨t, ht⟩, ⟨i, ⟨u, hu⟩, ⟨v, hv⟩⟩⟩ => by
      obtain ⟨d, d0, k⟩ := ct3 (F := fun s u v => fc (P s) (ix i) u v) (h.ct i) t u v ht (show 0 < η / 4 by grind)
      refine ⟨d / 2, half_pos' d0, fun ⟨⟨s, hs⟩, ⟨i', ⟨x, hx⟩, ⟨y, hy⟩⟩⟩ ⟨bt, e, bu, bv⟩ t' h1 h2 c => ?_⟩
      cases e
      replace bt : Bd (s - t) (d / 2) := bt
      have p := k s x y hs (bt.mono (by grind)) (Bd.mono bu (by grind)) (Bd.mono bv (by grind)) c
      have q := k t' x y h1 (by grind [Bd]) (Bd.mono bu (by grind)) (Bd.mono bv (by grind)) c
      show Bd (fc (P s) (ix i) x y c - fc (P t') (ix i) x y c) _
      exact bdt (p.add q.neg) (by grind) (show η / 4 + η / 4 ≤ _ by grind)
  obtain ⟨b, b0, hb⟩ := small n.l0 (half_pos' h0); obtain ⟨d, d0, d1, d2⟩ := min2 a0 b0
  refine ⟨d, d0, fun t t' s z ht ht' k hs hz => ds_le.2 fun c => ?_⟩
  obtain ⟨x, hx⟩ := pt4 hz; unfold Fs; rw [hx _ (h.hg t ht), hx _ (h.hg t' ht'), hx _ (n.hg t), hx _ (n.hg t')]
  have p := ha (⟨t, ht⟩, x) t' ht' (k.mono d1) c
  have q := n.ct H h x x rfl t' t ht' ht (k.mono d2) ⟨rfl, .z (lle b0), .z (lle b0)⟩ c
  exact bdt (p.add (hs.mul q)) (by grind) (show η / 2 + 1 * (L * b) ≤ η by grind)
end
/-! ## No quadruple point -/
section
variable (H : Complete α) {P : α → Surf α} (h : Hom P)
include H h
/-- different values stay apart near a pair of points -/
theorem apart {t : α} (ht : Bd t 1) (x x' : Pt α) (n : at_ (P t) x ≠ at_ (P t) x') : ∃ δ, 0 < δ ∧ ∀ t' y y', Bd t' 1 → Bd (t' - t) δ → BP x δ y → BP x' δ y' →
    ¬ds (at_ (P t') y) (at_ (P t') y') ≤ δ := by
  have p : 0 < ds (at_ (P t) x) (at_ (P t) x') := Classical.byContradiction fun k => n (ds_eq (by grind))
  generalize hm : ds (at_ (P t) x) (at_ (P t) x') = m at p
  obtain ⟨i, u, v⟩ := x; obtain ⟨i', u', v'⟩ := x'
  obtain ⟨a, a0, ha⟩ := ct3 (F := fun s u v => fc (P s) (ix i) u v) (h.ct i) t u.1 v.1 ht (show 0 < m / 4 by grind)
  obtain ⟨b, b0, hb⟩ := ct3 (F := fun s u v => fc (P s) (ix i') u v) (h.ct i') t u'.1 v'.1 ht (show 0 < m / 4 by grind)
  obtain ⟨d, d0, d1, d2⟩ := min2 a0 b0; obtain ⟨e, e0, e1, e2⟩ := min2 d0 (show 0 < m / 4 by grind)
  refine ⟨e, e0, fun t' ⟨j, x, y⟩ ⟨j', x', y'⟩ ht' k1 ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩ l => ?_⟩
  cases h1; cases h1'
  have p := ds_le.2 (ha t' x.1 y.1 ht' (k1.mono (by grind)) (Bd.mono h2 (by grind)) (Bd.mono h3 (by grind)))
  have q := ds_le.2 (hb t' x'.1 y'.1 ht' (k1.mono (by grind)) (Bd.mono h2' (by grind)) (Bd.mono h3' (by grind)))
  have t1 := ds_tri (at_ (P t) (i, u, v)) (at_ (P t') (i, x, y)) (at_ (P t) (i', u', v'))
  have t2 := ds_tri (at_ (P t') (i, x, y)) (at_ (P t') (i', x', y')) (at_ (P t) (i', u', v'))
  rw [ds_comm] at p
  replace p : ds (at_ (P t) (i, u, v)) (at_ (P t') (i, x, y)) ≤ m / 4 := p
  replace q : ds (at_ (P t') (i', x', y')) (at_ (P t) (i', u', v')) ≤ m / 4 := q
  grind
/-- points closer than ρ stay so -/
theorem close {ρ : α} (x x' : Pt α) (n : ¬ρ ≤ ds (at_ sph x) (at_ sph x')) : ∃ δ, 0 < δ ∧ ∀ y y', BP x δ y → BP x' δ y' → ¬ρ ≤ ds (at_ sph y) (at_ sph y') := by
  have o := OrderedRing.zero_lt_one (R := α)
  obtain ⟨S, S0, hS⟩ := lipS H fun i => h.e1 ▸ h.sm 1 i ⟨by grind, Std.le_refl _⟩
  obtain ⟨d, d0, l⟩ := small S0 (show 0 < (ρ - ds (at_ sph x) (at_ sph x')) / 3 by grind)
  have A : ∀ x y : Pt α, BP x d y → ds (at_ sph y) (at_ sph x) ≤ S * d := fun ⟨i, u, v⟩ ⟨j, u', v'⟩ ⟨a, b, c⟩ => by
    cases a; exact ds_le.2 fun c' => (hS i u.1 v.1 u'.1 v'.1 d c' u.2 v.2 u'.2 v'.2 b c).2
  refine ⟨d, d0, fun y y' a b k => ?_⟩
  have p := A _ _ a; have q := A _ _ b; rw [ds_comm] at q
  have := ds_tri (at_ sph y) (at_ sph x) (at_ sph y'); have := ds_tri (at_ sph x) (at_ sph x') (at_ sph y'); grind
/-- 3.7: if P(t) never sends four different points to one, then four points at distances ≥ ρ are not sent to four points at distances ≤ κ -/
theorem quad (no : ∀ s, Bd s 1 → ¬FourSheets (P s)) (ρ : α) (r0 : 0 < ρ) : ∃ κ, 0 < κ ∧ ∀ t z1 z2 z3 z4, Bd t 1 → IsPoint z1 → IsPoint z2 → IsPoint z3 → IsPoint z4 →
    ρ ≤ ds (uv z1) (uv z2) → ρ ≤ ds (uv z1) (uv z3) → ρ ≤ ds (uv z1) (uv z4) → ρ ≤ ds (uv z2) (uv z3) → ρ ≤ ds (uv z2) (uv z4) → ρ ≤ ds (uv z3) (uv z4) →
    ¬(ds (P t z1.1 z1.2) (P t z2.1 z2.2) ≤ κ ∧ ds (P t z1.1 z1.2) (P t z3.1 z3.2) ≤ κ ∧ ds (P t z1.1 z1.2) (P t z4.1 z4.2) ≤ κ) := by
  have o := OrderedRing.zero_lt_one (R := α)
  have mP := fun x δ δ' (y : Pt α) => BP.mono x δ δ' y
  have c2 := (cptP H).prod (cptP H) mP
  have c4 := (cptT H).prod ((cptP H).prod c2 mP) fun _ _ _ _ l k => ⟨Bd.mono k.1 l, mP _ _ _ _ l k.2⟩
  obtain ⟨κ, k0, k⟩ := c4 (fun X κ => ρ ≤ ds (at_ sph X.1.2) (at_ sph X.2.1) → ρ ≤ ds (at_ sph X.1.2) (at_ sph X.2.2.1) → ρ ≤ ds (at_ sph X.1.2) (at_ sph X.2.2.2) →
      ρ ≤ ds (at_ sph X.2.1) (at_ sph X.2.2.1) → ρ ≤ ds (at_ sph X.2.1) (at_ sph X.2.2.2) → ρ ≤ ds (at_ sph X.2.2.1) (at_ sph X.2.2.2) →
      ¬(ds (at_ (P X.1.1.1) X.1.2) (at_ (P X.1.1.1) X.2.1) ≤ κ ∧ ds (at_ (P X.1.1.1) X.1.2) (at_ (P X.1.1.1) X.2.2.1) ≤ κ ∧
        ds (at_ (P X.1.1.1) X.1.2) (at_ (P X.1.1.1) X.2.2.2) ≤ κ))
    (fun X δ δ' _ l k h1 h2 h3 h4 h5 h6 ⟨a, b, c⟩ => k h1 h2 h3 h4 h5 h6 ⟨by grind, by grind, by grind⟩) fun ⟨⟨⟨t, ht⟩, x1⟩, x2, x3, x4⟩ => by
    dsimp only
    by_cases h1 : ρ ≤ ds (at_ sph x1) (at_ sph x2)
    case neg => obtain ⟨d, d0, k⟩ := close H h _ _ h1; exact ⟨d, d0, fun Y ⟨⟨_, b1⟩, b2, b3, b4⟩ l1 _ _ _ _ _ => (k _ _ b1 b2 l1).elim⟩
    by_cases h2 : ρ ≤ ds (at_ sph x1) (at_ sph x3)
    case neg => obtain ⟨d, d0, k⟩ := close H h _ _ h2; exact ⟨d, d0, fun Y ⟨⟨_, b1⟩, b2, b3, b4⟩ _ l2 _ _ _ _ => (k _ _ b1 b3 l2).elim⟩
    by_cases h3 : ρ ≤ ds (at_ sph x1) (at_ sph x4)
    case neg => obtain ⟨d, d0, k⟩ := close H h _ _ h3; exact ⟨d, d0, fun Y ⟨⟨_, b1⟩, b2, b3, b4⟩ _ _ l3 _ _ _ => (k _ _ b1 b4 l3).elim⟩
    by_cases h4 : ρ ≤ ds (at_ sph x2) (at_ sph x3)
    case neg => obtain ⟨d, d0, k⟩ := close H h _ _ h4; exact ⟨d, d0, fun Y ⟨⟨_, b1⟩, b2, b3, b4⟩ _ _ _ l4 _ _ => (k _ _ b2 b3 l4).elim⟩
    by_cases h5 : ρ ≤ ds (at_ sph x2) (at_ sph x4)
    case neg => obtain ⟨d, d0, k⟩ := close H h _ _ h5; exact ⟨d, d0, fun Y ⟨⟨_, b1⟩, b2, b3, b4⟩ _ _ _ _ l5 _ => (k _ _ b2 b4 l5).elim⟩
    by_cases h6 : ρ ≤ ds (at_ sph x3) (at_ sph x4)
    case neg => obtain ⟨d, d0, k⟩ := close H h _ _ h6; exact ⟨d, d0, fun Y ⟨⟨_, b1⟩, b2, b3, b4⟩ _ _ _ _ _ l6 => (k _ _ b3 b4 l6).elim⟩
    have D : ∀ {x y : Pt α}, ρ ≤ ds (at_ sph x) (at_ sph y) → Differ (face (ix x.1) x.2.1.1 x.2.2.1) (face (ix y.1) y.2.1.1 y.2.2.1) := fun {x y} l =>
      differ (at_pt x) (at_pt y) fun e => by
        have e : at_ sph x = at_ sph y := e
        rw [e, ds_self] at l; grind
    have some : at_ (P t) x1 ≠ at_ (P t) x2 ∨ at_ (P t) x1 ≠ at_ (P t) x3 ∨ at_ (P t) x1 ≠ at_ (P t) x4 := Classical.byContradiction fun k => by
      have : at_ (P t) x1 = at_ (P t) x2 ∧ at_ (P t) x1 = at_ (P t) x3 ∧ at_ (P t) x1 = at_ (P t) x4 := by
        exact ⟨Classical.byContradiction fun l => k (.inl l), Classical.byContradiction fun l => k (.inr (.inl l)), Classical.byContradiction fun l => k (.inr (.inr l))⟩
      exact no t ht ⟨_, _, _, _, D h1, D h2, D h3, D h4, D h5, D h6, this⟩
    rcases some with s | s | s
    · obtain ⟨d, d0, k⟩ := apart H h ht _ _ s
      exact ⟨d, d0, fun Y ⟨⟨bt, b1⟩, b2, b3, b4⟩ _ _ _ _ _ _ l => k _ _ _ Y.1.1.2 bt b1 b2 l.1⟩
    · obtain ⟨d, d0, k⟩ := apart H h ht _ _ s
      exact ⟨d, d0, fun Y ⟨⟨bt, b1⟩, b2, b3, b4⟩ _ _ _ _ _ _ l => k _ _ _ Y.1.1.2 bt b1 b3 l.2.1⟩
    · obtain ⟨d, d0, k⟩ := apart H h ht _ _ s
      exact ⟨d, d0, fun Y ⟨⟨bt, b1⟩, b2, b3, b4⟩ _ _ _ _ _ _ l => k _ _ _ Y.1.1.2 bt b1 b4 l.2.2⟩
  refine ⟨κ, k0, fun t z1 z2 z3 z4 ht p1 p2 p3 p4 => ?_⟩
  obtain ⟨x1, e1⟩ := pt4 p1; obtain ⟨x2, e2⟩ := pt4 p2; obtain ⟨x3, e3⟩ := pt4 p3; obtain ⟨x4, e4⟩ := pt4 p4
  have hg := h.hg t ht
  unfold uv; rw [e1 _ sph_hg, e2 _ sph_hg, e3 _ sph_hg, e4 _ sph_hg, e1 _ hg, e2 _ hg, e3 _ hg, e4 _ hg]
  exact k ((⟨t, ht⟩, x1), x2, x3, x4)
end
/-! ## What the later sections use -/
/-- F(t, b, x) = P(t, x) + b ν(t, x), x = (k, p) -/
def pF (P ν : α → α × α → Vec α) (t b : α) (x : α × α) : Vec α := fun c => P t x c + b * ν t x c
/-- The path P and the push field ν as functions of t and of the parameters x = (k, p) of the sphere, and the constants ρ, ε, η (all small, η ≪ ρ ε) and C.
    Distances of points of the sphere are ds (U x) (U y). -/
structure Data (α : Type w) [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] where
  (P ν : α → α × α → Vec α)
  (ρ ε η C : α)
  ρ0 : 0 < ρ
  ρ1 : ρ ≤ 1/10
  ε0 : 0 < ε
  ε1 : ε ≤ ρ / 10
  η0 : 0 < η
  C1 : 1 ≤ C
  /-- η is small compared with ρ ε/C, and so with ρ² (this is wanted for `near_ref`) -/
  tiny : 1000000 * C * η ≤ ρ * ε
  P1 : P 1 = U
  P0 : ∀ x c, P (-1) x c = -U x c
  n1 : ν 1 = U
  n0 : ν (-1) = U
  /-- the poles and the period -/
  per : ∀ t x y, Bd t 1 → U x = U y → P t x = P t y ∧ ν t x = ν t y
  /-- 3.5 -/
  low : ∀ t b b' x y r, Bd t 1 → Bd b (4 * ε) → Bd b' (4 * ε) → ds (U x) (U y) ≤ ρ → ds (pF P ν t b x) (pF P ν t b' y) ≤ r → ds (U x) (U y) ≤ C * r ∧ Bd (b - b') (C * r)
  up : ∀ t b b' x y r, Bd t 1 → Bd b 1 → Bd b' 1 → Bd (b - b') r → ds (pF P ν t b x) (pF P ν t b' y) ≤ C * (ds (U x) (U y) + r)
  /-- 3.4, for the mesh -/
  slow : ∀ e, 0 < e → ∃ δ, 0 < δ ∧ ∀ t t' b b' (x y : α × α), Bd t 1 → Bd t' 1 → Bd b 1 → Bd b' 1 → (0 ≤ x.1 ∧ x.1 ≤ 1) → (0 ≤ y.1 ∧ y.1 ≤ 1) →
    Bd (t - t') δ → Bd (b - b') δ → Bd (x.1 - y.1) δ → Bd (x.2 - y.2) δ → ds (pF P ν t b x) (pF P ν t' b' y) ≤ e ∧ ds (U x) (U y) ≤ e
  /-- 3.7 -/
  quad : ∀ t b1 b2 b3 b4 x1 x2 x3 x4, Bd t 1 → Bd b1 (4 * ε) → Bd b2 (4 * ε) → Bd b3 (4 * ε) → Bd b4 (4 * ε) →
    ρ / 4 ≤ ds (U x1) (U x2) → ρ / 4 ≤ ds (U x1) (U x3) → ρ / 4 ≤ ds (U x1) (U x4) → ρ / 4 ≤ ds (U x2) (U x3) → ρ / 4 ≤ ds (U x2) (U x4) → ρ / 4 ≤ ds (U x3) (U x4) →
    ¬(ds (pF P ν t b1 x1) (pF P ν t b2 x2) ≤ 100 * η ∧ ds (pF P ν t b1 x1) (pF P ν t b3 x3) ≤ 100 * η ∧ ds (pF P ν t b1 x1) (pF P ν t b4 x4) ≤ 100 * η)
/-- 3.8: an eversion without quadruple points gives such data -/
theorem data (H : Complete α) {p : α → Surf α} (rp : Regular p) (ep : OppositeEnds p) (no : ∀ s, -1 ≤ s → s ≤ 1 → ¬FourSheets (p s)) : Nonempty (Data α) := by
  have o := OrderedRing.zero_lt_one (R := α)
  obtain ⟨P, h, back⟩ := coords H rp ep
  obtain ⟨ν, L, n⟩ := push_field H h
  have one : Bd (1:α) 1 := .self (by grind)
  obtain ⟨ρ1, C1, r1, c1, low⟩ := F_low H h n
  obtain ⟨C2, c2, cL, up⟩ := F_up H h n
  obtain ⟨ρ, r0, l1, l2⟩ := min2 r1 (show (0:α) < 1/10 by grind)
  obtain ⟨κ, k0, quad⟩ := quad H h (fun s hs ⟨z1, z2, z3, z4, d1, d2, d3, d4, d5, d6, e1, e2, e3⟩ => no s hs.1 hs.2
    ⟨z1, z2, z3, z4, d1, d2, d3, d4, d5, d6, back _ _ _ _ _ e1, back _ _ _ _ _ e2, back _ _ _ _ _ e3⟩) (ρ / 4) (by grind)
  have L0 := n.l0
  obtain ⟨e1, e10, m1⟩ := small (show 0 ≤ 16 * L + 4 by grind) k0
  obtain ⟨e2, e20, m2, m3⟩ := min2 e10 (show 0 < ρ / 10 by grind)
  have cp : 0 ≤ 1000000 * (C1 + C2 + 1) := by grind
  obtain ⟨η1, h1, m4⟩ := small cp (OrderedRing.mul_pos r0 e20)
  obtain ⟨η, h0, m5, m6⟩ := min2 h1 (show 0 < κ / 200 by grind)
  have m7 := OrderedRing.mul_le_mul_of_nonneg_left m5 cp
  have m8 := OrderedRing.mul_le_mul_of_nonneg_left m2 (show 0 ≤ 16 * L + 4 by grind)
  have pt := fun x : α × α => sp_pt H x
  have W : ∀ {r : α}, 0 ≤ r → C1 * r ≤ (C1 + C2 + 1) * r ∧ C2 * r ≤ (C1 + C2 + 1) * r := fun {r} r0 => by
    have := mul_nn (lle c1) r0; have := mul_nn (lle c2) r0; grind
  have nb : ∀ t (x : α × α) c, Bd t 1 → Bd (ν t (sp x).1 (sp x).2 c) L := fun t x c ht => by
    obtain ⟨y, e⟩ := pt4 (pt x); rw [e _ (n.hg t)]
    have z0 := fun x : α => Bd.z (x := x) (Std.le_refl 0)
    exact (n.lip y.1 t t y.2.1.1 y.2.2.1 y.2.1.1 y.2.2.1 0 c ht.1 ht.2 ht.1 ht.2 y.2.1.2 y.2.2.2 y.2.1.2 y.2.2.2 (z0 _) (z0 _) (z0 _)).1
  have E : ∀ f : Surf α, Hg f → (∀ i, Sm (fc f (ix i))) → (∀ i, nc f i = fc sph (ix i)) → ∀ x : α × α, nf f (sp x).1 (sp x).2 = U x := fun f hg sm e x => by
    obtain ⟨y, k⟩ := pt4 (pt x)
    rw [k _ (nf_hg f)]; unfold at_; rw [nf_fc H hg (sm false), e]; exact (k _ sph_hg).symm
  refine ⟨{
    P := fun t x => P t (sp x).1 (sp x).2, ν := fun t x => ν t (sp x).1 (sp x).2, ρ := ρ, ε := e2, η := η, C := C1 + C2 + 1, ρ0 := r0, ρ1 := l2, ε0 := e20, ε1 := (by grind),
    η0 := h0, C1 := (by grind), tiny := (by grind), P1 := (by rw [h.e1]; rfl), P0 := fun x c => h.e0 _ _ c, n1 := ?_, n0 := ?_, per := fun t x y ht e => ?_, low := ?_, up := ?_,
    slow := ?_, quad := ?_ }⟩
  · funext x; rw [n.eb, h.e1]
    exact E sph sph_hg (fun i => h.e1 ▸ h.sm 1 i one) (fun i => funext fun u => funext fun v => nc_sph i u v) x
  · funext x; rw [n.ea]
    have b1 : Bd (-1 : α) 1 := one.neg
    have S : ∀ i, Sm (fc sph (ix i)) := fun i => h.e1 ▸ h.sm (1:α) i one
    refine E _ (h.hg _ b1) (fun i => h.sm _ i b1) (fun i => funext fun u => funext fun v => ?_) x
    rw [← nc_sph]; have e : fc (P (-1)) (ix i) = fun u v c => -fc sph (ix i) u v c := funext fun u => funext fun v => funext fun c => h.e0 _ _ c
    unfold nc; rw [e, show du (fun u v c => -fc sph (ix i) u v c) u v = fun c => -du (fc sph (ix i)) u v c from funext fun c => deriv_eq ((S i).V1 u v c).neg,
      show dv (fun u v c => -fc sph (ix i) u v c) u v = fun c => -dv (fc sph (ix i)) u v c from funext fun c => deriv_eq ((S i).V2 u v c).neg]
    funext c; match c with | 0 | 1 | 2 => simp only [cross]; grind
  · exact ⟨(h.hg t ht).eq (pt x) (pt y) e, (n.hg t).eq (pt x) (pt y) e⟩
  · intro t b b' x y r ht hb hb' d f
    obtain ⟨a, b⟩ := low t b b' (sp x) (sp y) r ht (hb.mono (by grind)) (hb'.mono (by grind)) (pt x) (pt y) (Std.le_trans d l1) f
    have w := (W (Std.le_trans (ds_nn _ _) f)).1; exact ⟨Std.le_trans a w, b.mono w⟩
  · intro t b b' x y r ht hb hb' hr
    have a := up t b b' (sp x) (sp y) r ht hb hb' (pt x) (pt y) hr
    exact Std.le_trans a (W (show 0 ≤ ds (uv (sp x)) (uv (sp y)) + r by have := ds_nn (uv (sp x)) (uv (sp y)); have := hr.nonneg; grind)).2
  · intro e e0
    obtain ⟨a, a0, ha⟩ := F_tm H h n (half_pos' e0)
    obtain ⟨b, b0, hb⟩ := small (show 0 ≤ 17 * C2 + 16 by grind) (half_pos' e0)
    obtain ⟨d, d0, d1, d2⟩ := min2 a0 b0
    refine ⟨d, d0, fun t t' s s' x y ht ht' hs hs' hx hy q1 q2 q3 q4 => ?_⟩
    have u := U_lip H hx hy q3 q4
    have A := ha t t' s (sp x) ht ht' (q1.mono d1) hs (pt x)
    have B := up t' s s' (sp x) (sp y) d ht' hs hs' (pt x) (pt y) q2
    have T := ds_tri (Fs P ν t s (sp x)) (Fs P ν t' s (sp x)) (Fs P ν t' s' (sp y))
    have m := OrderedRing.mul_le_mul_of_nonneg_left (show ds (uv (sp x)) (uv (sp y)) + d ≤ 17 * d by have : ds (uv (sp x)) (uv (sp y)) ≤ 16 * d := u; grind) (lle c2)
    have m' := OrderedRing.mul_le_mul_of_nonneg_left d2 (show 0 ≤ 17 * C2 + 16 by grind); have := mul_nn (lle c2) (lle d0)
    exact ⟨show ds (Fs P ν t s (sp x)) (Fs P ν t' s' (sp y)) ≤ e by grind, by grind⟩
  · intro t b1 b2 b3 b4 x1 x2 x3 x4 ht h1 h2 h3 h4 g1 g2 g3 g4 g5 g6 ⟨f1, f2, f3⟩
    have K : ∀ b b' x y, Bd b (4 * e2) → Bd b' (4 * e2) → ds (pF (fun t x => P t (sp x).1 (sp x).2) (fun t x => ν t (sp x).1 (sp x).2) t b x)
        (pF (fun t x => P t (sp x).1 (sp x).2) (fun t x => ν t (sp x).1 (sp x).2) t b' y) ≤ 100 * η → ds (P t (sp x).1 (sp x).2) (P t (sp y).1 (sp y).2) ≤ κ :=
      fun b b' x y hb hb' f => ds_le.2 fun c => by
        have f := ds_le.1 f c; unfold pF at f
        exact bdt ((f.add (hb.mul (nb t x c ht)).neg).add (hb'.mul (nb t y c ht))) (by grind) (show 100 * η + 4 * e2 * L + 4 * e2 * L ≤ κ by grind)
    exact quad t (sp x1) (sp x2) (sp x3) (sp x4) ht (pt x1) (pt x2) (pt x3) (pt x4) g1 g2 g3 g4 g5 g6 ⟨K _ _ _ _ h1 h2 f1, K _ _ _ _ h1 h3 f2, K _ _ _ _ h1 h4 f3⟩
namespace Data
variable (D : Data α)
/-- the pushed surface -/
def F (t b : α) (x : α × α) : Vec α := pF D.P D.ν t b x
/-- the ends are concentric round spheres -/
theorem F_1 (b : α) (x : α × α) (c : Fin 3) : D.F 1 b x c = (1 + b) * U x c := by unfold F pF; rw [D.P1, D.n1]; grind
theorem F_0 (b : α) (x : α × α) (c : Fin 3) : D.F (-1) b x c = -((1 - b) * U x c) := by unfold F pF; rw [D.P0, D.n0]; grind
/-- the constants in the form in which they are used -/
theorem small : 1000000 * D.C * D.η ≤ D.ρ / 100 ∧ 1000000 * D.C * D.η ≤ D.ε / 10 ∧ 1000000 * D.η ≤ D.ρ / 100 ∧ 10000000 * D.η ≤ D.ρ ^ 2 := by
  have a := mul_nn (lle D.ρ0) (show 0 ≤ 1/100 - D.ε by have := D.ε1; have := D.ρ1; grind); have b := mul_nn (lle D.ε0) (show 0 ≤ 1/10 - D.ρ by have := D.ρ1; grind)
  have c := mul_nn (show 0 ≤ D.C - 1 by have := D.C1; grind) (lle D.η0); have t := D.tiny
  have d := mul_nn (lle D.ρ0) (show 0 ≤ D.ρ / 10 - D.ε by have := D.ε1; grind); exact ⟨by grind, by grind, by grind, by grind⟩
/-- where the pushed surfaces nearly meet, the points are very near or far apart -/
theorem near_far {t b b' r : α} {x y : α × α} (ht : Bd t 1) (hb : Bd b (4 * D.ε)) (hb' : Bd b' (4 * D.ε)) (h : ds (D.F t b x) (D.F t b' y) ≤ r) :
    (ds (U x) (U y) ≤ D.C * r ∧ Bd (b - b') (D.C * r)) ∨ D.ρ < ds (U x) (U y) := by
  by_cases l : ds (U x) (U y) ≤ D.ρ
  · exact .inl (D.low t b b' x y r ht hb hb' l h)
  · exact .inr (by grind)
/-- S1 -/
theorem s1 {t b : α} {x y : α × α} (ht : Bd t 1) (hb : Bd b (4 * D.ε)) (h : ds (D.F t b x) (D.F t b y) ≤ 100 * D.η) (d : D.ρ / 4 ≤ ds (U x) (U y)) : D.ρ < ds (U x) (U y) := by
  have := D.small; have := D.ρ0; rcases D.near_far ht hb hb h with h | h <;> grind
/-- S1 at the ends -/
theorem s1_end {t b : α} {x y : α × α} (ht : t = 1 ∨ t = -1) (hb : Bd b (4 * D.ε)) (h : ds (D.F t b x) (D.F t b y) ≤ 100 * D.η) : ds (U x) (U y) < D.ρ / 4 := by
  have h := ds_le.1 h; have e1 := D.ε1; have h0 := D.η0; have s := D.small.2.2.1; have r1 := D.ρ1
  have K : ∀ m, 1/2 ≤ m → (∀ c, Bd (m * (U x c - U y c)) (100 * D.η)) → ds (U x) (U y) < D.ρ / 4 := fun m hm k => by
    have : ds (U x) (U y) ≤ 200 * D.η := ds_le.2 fun c => by
      obtain ⟨Z, hZ, e⟩ := abs_ex (U x c - U y c)
      have a := abs_le (k c) (show m * Z = _ ∨ m * Z = _ by rcases e with e | e <;> rw [e]; exact .inl rfl; exact .inr (by grind))
      have := mul_nn (show 0 ≤ m - 1/2 by grind) hZ.nonneg; exact hZ.mono (by grind)
    have := D.ρ0; grind
  rcases ht with rfl | rfl
  · exact K (1 + b) (by grind [Bd]) fun c => by have := h c; rw [F_1, F_1] at this; exact bdt this (by grind) (Std.le_refl _)
  · exact K (1 - b) (by grind [Bd]) fun c => by have := h c; rw [F_0, F_0] at this; exact bdt this.neg (by grind) (Std.le_refl _)
/-- S2: where all four nearly meet, one of x, y is very near one of z, w, and b is very small -/
theorem s2 {t b : α} {x y z w : α × α} (ht : Bd t 1) (hb : Bd b D.ε) (hxy : D.ρ / 2 ≤ ds (U x) (U y)) (hzw : D.ρ / 2 ≤ ds (U z) (U w))
    (h1 : ds (D.F t (-b) x) (D.F t (-b) y) ≤ 100 * D.η) (h2 : ds (D.F t (-b) x) (D.F t b z) ≤ 100 * D.η) (h3 : ds (D.F t (-b) x) (D.F t b w) ≤ 100 * D.η) :
    (ds (U x) (U z) ≤ 200 * D.C * D.η ∨ ds (U x) (U w) ≤ 200 * D.C * D.η ∨ ds (U y) (U z) ≤ 200 * D.C * D.η ∨ ds (U y) (U w) ≤ 200 * D.C * D.η) ∧
      Bd b (100 * D.C * D.η) := by
  have e0 := D.ε0; have r0 := D.ρ0; have h0 := D.η0; have cη := mul_nn (show 0 ≤ D.C by have := D.C1; grind) (lle h0)
  have b1 : Bd b (4 * D.ε) := hb.mono (by grind)
  have sw := fun u v s => ds_comm (α := α) (D.F t s u) (D.F t (-b) v)
  have h4 : ds (D.F t (-b) y) (D.F t b z) ≤ 200 * D.η := by have := ds_tri (D.F t (-b) y) (D.F t (-b) x) (D.F t b z); rw [sw] at this; grind
  have h5 : ds (D.F t (-b) y) (D.F t b w) ≤ 200 * D.η := by have := ds_tri (D.F t (-b) y) (D.F t (-b) x) (D.F t b w); rw [sw] at this; grind
  have G : ∀ u v, ds (D.F t (-b) u) (D.F t b v) ≤ 200 * D.η → ds (U u) (U v) < D.ρ / 4 → ds (U u) (U v) ≤ 200 * D.C * D.η ∧ Bd b (100 * D.C * D.η) := fun u v f l => by
    obtain ⟨p, q⟩ := D.low t (-b) b u v _ ht b1.neg b1 (by grind) f; exact ⟨by grind, by grind [Bd]⟩
  have e2 : ds (D.F t (-b) x) (D.F t b z) ≤ 200 * D.η := by grind
  have e3 : ds (D.F t (-b) x) (D.F t b w) ≤ 200 * D.η := by grind
  by_cases k1 : ds (U x) (U z) < D.ρ / 4
  · have := G x z e2 k1; exact ⟨.inl this.1, this.2⟩
  by_cases k2 : ds (U x) (U w) < D.ρ / 4
  · have := G x w e3 k2; exact ⟨.inr (.inl this.1), this.2⟩
  by_cases k3 : ds (U y) (U z) < D.ρ / 4
  · have := G y z h4 k3; exact ⟨.inr (.inr (.inl this.1)), this.2⟩
  by_cases k4 : ds (U y) (U w) < D.ρ / 4
  · have := G y w h5 k4; exact ⟨.inr (.inr (.inr this.1)), this.2⟩
  exact (D.quad t (-b) (-b) b b x y z w ht b1.neg b1.neg b1 b1 (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) ⟨h1, h2, h3⟩).elim
end Data
end Sheets
