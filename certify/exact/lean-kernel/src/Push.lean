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
/-- three fields of directions on the sphere, linear in z = (a, b): the rotations i a, and b, -a, and i b, i a -/
def tg (k : Fin 3) (z : Co α × Co α) : Co α × Co α := match k with
  | 0 => (⟨-z.1.im, z.1.re⟩, ⟨0, 0⟩) | 1 => (z.2, ⟨-z.1.re, -z.1.im⟩) | 2 => (⟨-z.2.im, z.2.re⟩, ⟨-z.1.im, z.1.re⟩)
def mv (k : Fin 3) (t : α) (z : Co α × Co α) : Co α × Co α :=
  (⟨z.1.re + t * (tg k z).1.re, z.1.im + t * (tg k z).1.im⟩, ⟨z.2.re + t * (tg k z).2.re, z.2.im + t * (tg k z).2.im⟩)
/-- the same rotations of the unit vectors -/
def rot (k : Fin 3) (y : Vec α) : Vec α := match k with
  | 0 => v3 (-y 1) (y 0) 0 | 1 => v3 (2 * y 2) 0 (-(2 * y 0)) | 2 => v3 0 (2 * y 2) (-(2 * y 1))
def sq2 (z : Co α × Co α) : α := Co.reConj z.1 z.1 + Co.reConj z.2 z.2
theorem mv_sq (k : Fin 3) (t : α) (z : Co α × Co α) : sq2 (mv k t z) = sq2 z + t * (t * sq2 (tg k z)) := by
  match k with | 0 | 1 | 2 => simp only [sq2, mv, tg, Co.reConj]; grind
theorem mv_pt (k : Fin 3) (t : α) {z : Co α × Co α} (h : IsPoint z) : IsPoint (mv k t z) := Classical.byContradiction fun n => by
  have p : 0 < sq2 z := ptn h; have e := mv_sq k t z; generalize mv k t z = w at *
  have q : 0 ≤ sq2 (tg k z) := by have := sqs (tg k z).1.re; have := sqs (tg k z).1.im; have := sqs (tg k z).2.re; have := sqs (tg k z).2.im; unfold sq2 Co.reConj; grind
  have := mul_nn (sqs t) q; unfold IsPoint at n; have : sq2 w = 0 := by unfold sq2 Co.reConj; grind
  grind
theorem mv_D (k : Fin 3) {z : Co α × Co α} (h : IsPoint z) (c : Fin 3) : HasD (fun t => uv (mv k t z) c) (rot k (uv z) c) 0 := by
  let y := fun z : Co α × Co α => v3 (2 * Co.reConj z.1 z.2) (2 * (z.1.im * z.2.re - z.1.re * z.2.im)) (Co.reConj z.2 z.2 - Co.reConj z.1 z.1)
  have E : ∀ z c, uv z c = y z c * (sq2 z)⁻¹ := fun z c => by match c with | 0 | 1 | 2 => exact Field.div_eq_mul_inv _ _
  have N : ∀ t, y (mv k t z) c = y z c + t * (rot k (y z) c + t * y (tg k z) c) := fun t => by
    match k, c with | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => simp only [y, v3, mv, tg, rot, Co.reConj]; grind
  have X := (HasD.cst (y z c) 0).add ((HasD.id 0).mul ((HasD.cst (rot k (y z) c) 0).add ((HasD.id 0).mul (.cst (y (tg k z) c) 0))))
  have Y := ((HasD.cst (sq2 z) 0).add ((HasD.id 0).mul ((HasD.id 0).mul (.cst (sq2 (tg k z)) 0)))).inv (by have : 0 < sq2 z := ptn h; grind)
  refine (X.mul Y).congr (fun t => by rw [E, N, mv_sq]) ?_
  have : rot k (uv z) c = rot k (y z) c * (sq2 z)⁻¹ := by match k, c with | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => simp only [rot, v3, E] <;> grind
  rw [this, show sq2 z + 0 * (0 * sq2 (tg k z)) = sq2 z by grind]; grind
/-- the derivatives of f in these directions, and the normal field: (y3/4) f2 × f3 - (y1/2) f1 × f2 - (y2/2) f1 × f3 at the point y -/
noncomputable def Dr (f : Surf α) (k : Fin 3) (z : Co α × Co α) : Vec α := fun c => deriv (fun t => f (mv k t z).1 (mv k t z).2 c) 0
noncomputable def nf (f : Surf α) : Surf α := fun a b c => let D := fun k => Dr f k (a, b); let y := sph a b
  1/4 * y 2 * cross (D 1) (D 2) c - 1/2 * (y 0 * cross (D 0) (D 1) c + y 1 * cross (D 0) (D 2) c)
theorem nf_hg {f : Surf α} (hf : Hg f) : Hg (nf f) := fun c a b n => by
  have : ∀ k, Dr f k (c * a, c * b) = Dr f k (a, b) := fun k => by
    unfold Dr; congr; funext d; congr; funext t; refine Eq.trans (congrFun (congr (congrArg f (ce ?_ ?_)) (ce ?_ ?_)) d) (congrFun (hf c _ _ n) d) <;>
      (match k with | 0 | 1 | 2 => simp only [mv, tg, mre, mim]; grind)
  unfold nf; rw [Geo.sph_scale c a b n]; simp only [this]
/-- the normal field of the round sphere and of its opposite is the sphere -/
theorem nf_sph {f : Surf α} {σ : α} (s : σ * σ = 1) (e : ∀ a b c, f a b c = σ * sph a b c) {z : Co α × Co α} (h : IsPoint z) : nf f z.1 z.2 = uv z := by
  have D : ∀ k c, Dr f k z c = σ * rot k (uv z) c := fun k c => deriv_eq (((mv_D k h c).smul σ).congr (fun t => e ..) rfl)
  have u : dot (uv z) (uv z) = 1 := sph_1 h; funext c
  show 1/4 * uv z 2 * cross (Dr f 1 z) (Dr f 2 z) c - 1/2 * (uv z 0 * cross (Dr f 0 z) (Dr f 1 z) c + uv z 1 * cross (Dr f 0 z) (Dr f 2 z) c) = _
  generalize uv z = y at *; clear e h
  refine Eq.trans (b := σ * σ * dot y y * y c) ?_ (by rw [s, u]; grind)
  clear s u; match c with | 0 | 1 | 2 => simp only [Spec.dot, cross, D, rot, v3]; grind
theorem cross_cmb (a b : Vec α) (p q r s : α) (c : Fin 3) : cross (cmb a b p q) (cmb a b r s) c = (p * s - r * q) * cross a b c := by
  match c with | 0 | 1 | 2 => simp only [cross, cmb]; grind
/-- in a chart it is (1 + |z|²)² ∂_u × ∂_v -/
noncomputable def nc (f : Surf α) (i : Bool) (u v : α) : Vec α := fun c => wt u v ^ 2 * cross (du (fc f (ix i)) u v) (dv (fc f (ix i)) u v) c
theorem nf_fc (H : Complete α) {f : Surf α} (hf : OnSphere f) (i : Bool) : fc (nf f) (ix i) = nc f i := by
  funext u v c; unfold nc
  have o := OrderedRing.zero_lt_one (R := α); have w1 := wt_1 u v; have s2 := si_2 (α := α) i
  have hw : wt u v = 1 + (1/2 * u) ^ 2 + (1/2 * v) ^ 2 := rfl; have j := inv1 (show 0 < wt u v by grind); have jp := inv_pos (show 0 < wt u v by grind)
  have hz : IsPoint (face (ix i) u v) := fc_point ..
  have hy : uv (face (ix i) u v) = v3 _ _ _ := sph_fc i u v
  have z0 : ∀ k, mv k 0 (face (ix i) u v) = face (ix i) u v := fun k => by unfold mv; refine Prod.ext (ce ?_ ?_) (ce ?_ ?_) <;> dsimp only <;> grind
  show 1/4 * uv _ 2 * cross (Dr f 1 (face (ix i) u v)) (Dr f 2 (face (ix i) u v)) c - 1/2 * (uv (face (ix i) u v) 0 * cross (Dr f 0 (face (ix i) u v)) (Dr f 1 (face (ix i) u v)) c +
    uv (face (ix i) u v) 1 * cross (Dr f 0 (face (ix i) u v)) (Dr f 2 (face (ix i) u v)) c) = _
  have D := fun k => mv_D k hz; generalize face (ix i) u v = z at *; generalize (wt u v)⁻¹ = W at *; generalize wt u v = w at *
  have y0 : uv z 0 = u * W := congrFun hy 0
  have y1 : uv z 1 = si i * (v * W) := congrFun hy 1
  have y2 : uv z 2 = si i * (2 * W - 1) := congrFun hy 2
  have n : 1 + si i * uv z 2 = 2 * W := by rw [y2, show ∀ s x : α, 1 + s * (s * (2 * x - 1)) = s * s * (2 * x) + (1 - s * s) by intros; grind, s2]; grind
  have J : (1 + si i * uv z 2)⁻¹ = 1/2 * w := inv_eq (by rw [n]; grind)
  let pq : Fin 3 → α × α := fun | 0 => (-(si i * v), si i * u) | 1 => (si i * (2 * (2 - w) + u * u), si i * u * v) | 2 => (u * v, 2 * (2 - w) + v * v)
  have R : ∀ k, Dr f k z = cmb (du (fc f (ix i)) u v) (dv (fc f (ix i)) u v) (pq k).1 (pq k).2 := fun k => funext fun c => by
    have L := (HasD.cst 1 0).add ((D k 2).smul (si i)); have I := L.inv (by rw [z0, n]; grind)
    have C := Smooth.chain H (hf.smooth (ix i) c) (((D k 0).smul 2).mul I) ((((D k 1).smul 2).mul I).smul (si i))
    refine deriv_eq ((C.near ((L.cont.near (b := 0) (by rw [z0, n]; grind)).imp fun t l =>
      congrFun (rep hf.point (mv_pt k (0 + t) hz) i (by grind)) c)).congr (fun _ => rfl) ?_)
    simp only [z0, J]; rw [show 2 * uv z 0 * (1/2 * w) = u by rw [y0]; grind, show si i * (2 * uv z 1 * (1/2 * w)) = v by rw [y1]; grind, y0, y1]
    show _ = du (fc f (ix i)) u v c * _ + dv (fc f (ix i)) u v c * _
    congr 2 <;> (clear hy D J L I C hf hz hw w1 jp n; match k with | 0 | 1 | 2 => simp only [rot, v3, pq, y0, y1, y2]; clear y0 y1 y2 pq; generalize (si i : α) = s at *; grind)
  simp only [R, cross_cmb]; generalize (cross _ _ c : α) = g; rw [y0, y1, y2]; dsimp only [pq]; clear R D hy J n y0 y1 y2 hf hz w1 jp pq; generalize (si i : α) = s at *; grind
/-! ## Continuous and Lipschitz fields -/
theorem cptP (H : Complete α) : Cpt (BP (α := α)) :=
  have o := OrderedRing.zero_lt_one (R := α)
  have c := Cpt.int H (show (0:α) ≤ 4 by grind)
  Cpt.bool.prod (c.prod c BI.mono) fun _ _ _ _ _ h => h
/-- the times -/
abbrev Tm (α : Type w) [Field α] [LE α] := I (1 : α)
def BT (x : Tm α × Pt α) (δ : α) (y : Tm α × Pt α) : Prop := BI 1 x.1 δ y.1 ∧ BP x.2 δ y.2
theorem cptT (H : Complete α) : Cpt (BT (α := α)) := (Cpt.int H (OrderedRing.zero_le_one (R := α))).prod (cptP H) BI.mono
theorem BT.mono (x : Tm α × Pt α) (δ δ' : α) (y : Tm α × Pt α) (h : δ' ≤ δ) (k : BT x δ' y) : BT x δ y := ⟨Bd.mono k.1 h, BP.mono _ _ _ _ h k.2⟩
theorem sph_hg : Hg (sph (α := α)) := Geo.sph_scale
/-- three functions that are continuous in (s, u, v), at one point -/
theorem ct3 {F : α → α → α → Vec α} (h : ∀ c, Ct fun s u v => F s u v c) {s : α} (u v : α) {ε : α} (hs : Bd s 1) (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ s' u' v', Bd s' 1 → Bd (s' - s) δ → Bd (u' - u) δ → Bd (v' - v) δ → ds (F s' u' v') (F s u v) ≤ ε := by
  obtain ⟨a, a0, h0⟩ := h 0 s u v ε hs he; obtain ⟨b, b0, h1⟩ := h 1 s u v ε hs he; obtain ⟨c, c0, h2⟩ := h 2 s u v ε hs he
  obtain ⟨d, d0, d1, d2⟩ := min2 a0 b0; obtain ⟨e, e0, e1, e2⟩ := min2 d0 c0
  have m : ∀ {x d : α}, e ≤ d → Bd x e → Bd x d := fun h k => k.mono h
  have l := Std.le_trans e1 d1; have l' := Std.le_trans e1 d2
  exact ⟨e, e0, fun s' u' v' x p q r => ds_le.2 (all3.2 ⟨h0 _ _ _ x (m l p) (m l q) (m l r), h1 _ _ _ x (m l' p) (m l' q) (m l' r), h2 _ _ _ x (m e2 p) (m e2 q) (m e2 r)⟩)⟩
theorem tr {x y z δ d : α} (l : δ ≤ d / 2) (a : Bd (y - x) δ) (b : Bd (z - y) δ) : Bd (y - x) d ∧ Bd (z - x) d := by constructor <;> grind [Bd]
/-- a continuous path of fields is uniformly continuous -/
theorem unif (H : Complete α) {P : α → Surf α} (h : ∀ i c, Ct fun s u v => fc (P s) (ix i) u v c) {η : α} (e0 : 0 < η) :
    ∃ δ, 0 < δ ∧ ∀ x y : Tm α × Pt α, BT x δ y → ds (at_ (P y.1.1) y.2) (at_ (P x.1.1) x.2) ≤ η := by
  obtain ⟨δ, d0, k⟩ := cptT H (fun x δ => ∀ y, BT x δ y → ds (at_ (P y.1.1) y.2) (at_ (P x.1.1) x.2) ≤ η) (fun x δ δ' _ l k y b => k y (b.mono _ _ _ _ l))
    fun ⟨⟨t, ht⟩, ⟨i, ⟨u, hu⟩, ⟨v, hv⟩⟩⟩ => by
      obtain ⟨d, d0, k⟩ := ct3 (F := fun s u v => fc (P s) (ix i) u v) (h i) u v ht (half_pos' e0)
      refine ⟨d / 2, half_pos' d0, fun ⟨⟨t', h'⟩, ⟨i', ⟨x, hx⟩, ⟨y, hy⟩⟩⟩ ⟨bt, e, bu, bv⟩
        ⟨⟨t'', h''⟩, ⟨i'', ⟨x', hx'⟩, ⟨y', hy'⟩⟩⟩ ⟨bt', e', bu', bv'⟩ => ?_⟩
      cases e; cases e'; have a := tr (Std.le_refl _) bt bt'; have b := tr (Std.le_refl _) bu bu'; have c := tr (Std.le_refl _) bv bv'
      have p := k t' x y h' a.1 b.1 c.1; have q := k t'' x' y' h'' a.2 b.2 c.2; rw [ds_comm] at p
      have := ds_tri (fc (P t'') (ix i) x' y') (fc (P t) (ix i) u v) (fc (P t') (ix i) x y); show ds (fc _ _ x' y') (fc _ _ x y) ≤ η; grind
  exact ⟨δ, d0, k⟩
/-- g, a field at each time, is bounded by L and changes by at most L times the distance -/
def Lp (g : α → Pt α → Vec α) (L : α) : Prop := 0 ≤ L ∧ ∀ s s' x y r, Bd (s' - s) r → BP x r y → nm (g s x) ≤ L ∧ ds (g s' y) (g s x) ≤ L * r
theorem Lp.bd {g : α → Pt α → Vec α} {L : α} (h : Lp g L) (s : α) (x : Pt α) : nm (g s x) ≤ L := (h.2 s s x x 0 (.z (Std.le_refl 0)) (.rfl (Std.le_refl 0))).1
theorem Lp.at {g : α → Pt α → Vec α} {L : α} (h : Lp g L) (s : α) : Lp (fun _ => g s) L := ⟨h.1, fun _ _ x y r a b => h.2 s s x y r (.z a.nonneg) b⟩
theorem Lp.add {g g' : α → Pt α → Vec α} {L L' : α} (h : Lp g L) (k : Lp g' L') : Lp (fun s x c => g s x c + g' s x c) (L + L') :=
  ⟨by have := h.1; have := k.1; grind, fun s s' x y r a b => by
    obtain ⟨p, q⟩ := h.2 s s' x y r a b; obtain ⟨p', q'⟩ := k.2 s s' x y r a b
    have := nm_add (x := fun c => g s x c + g' s x c) fun _ => rfl
    exact ⟨by grind, ds_le.2 fun c => bdt ((ds_le.1 q c).add (ds_le.1 q' c)) (by grind) (by grind)⟩⟩
theorem Lp.mul {g : α → Pt α → Vec α} {L : α} (h : Lp g L) {f : α → α} {J : α} (J0 : 0 ≤ J) (hf : ∀ s, Bd (f s) 1) (hJ : ∀ s s' r, Bd (s' - s) r → Bd (f s' - f s) (J * r)) :
    Lp (fun s x c => f s * g s x c) (L + J * L) :=
  ⟨by have := h.1; have := mul_nn J0 h.1; grind, fun s s' x y r a b => by
    obtain ⟨p, q⟩ := h.2 s s' x y r a b; have := mul_nn J0 h.1
    exact ⟨nm_le.2 fun c => ((hf s).mul (nm_le.1 p c)).mono (by grind),
      ds_le.2 fun c => bdt (((hf s').mul (ds_le.1 q c)).add ((hJ s s' r a).mul (nm_le.1 p c))) (by grind) (by grind)⟩⟩
/-- smooth fields are Lipschitz -/
theorem lipS (H : Complete α) {G : Bool → α → α → Vec α} (h : ∀ i, Sm (G i)) : ∃ L, Lp (fun _ x => G x.1 x.2.1.1 x.2.2.1) L := by
  let Q := fun i c (L : α) => 0 ≤ L ∧ ∀ x y x' y' r, Bd x 4 → Bd y 4 → Bd x' 4 → Bd y' 4 → Bd (x' - x) r → Bd (y' - y) r → Bd (G i x y c) L ∧ Bd (G i x' y' c - G i x y c) (L * r)
  have m : ∀ {i c L L'}, Q i c L → L ≤ L' → Q i c L' := fun h l => ⟨Std.le_trans h.1 l, fun x y x' y' r a b a' b' d e =>
    have k := h.2 x y x' y' r a b a' b' d e; ⟨k.1.mono l, k.2.mono (OrderedRing.mul_le_mul_of_nonneg_right l d.nonneg)⟩⟩
  have T : ∀ i, ∃ L, ∀ c, Q i c L := fun i => by
    obtain ⟨a, ha⟩ := (h i 0).lip H 4; obtain ⟨b, hb⟩ := (h i 1).lip H 4; obtain ⟨c, hc⟩ := (h i 2).lip H 4
    have := ha.1; have := hb.1; have := hc.1
    exact ⟨a + b + c, all3.2 ⟨m ha (by grind), m hb (by grind), m hc (by grind)⟩⟩
  obtain ⟨a, ha⟩ := T false; obtain ⟨b, hb⟩ := T true; have a0 := (ha 0).1; have b0 := (hb 0).1
  have k : ∀ i c, Q i c (a + b) := fun i c => match i with | false => m (ha c) (by grind) | true => m (hb c) (by grind)
  exact ⟨a + b, by grind, fun _ _ ⟨i, u, v⟩ ⟨j, u', v'⟩ r _ ⟨e, p, q⟩ => by
    cases e; have K := fun c => (k i c).2 u.1 v.1 u'.1 v'.1 r u.2 v.2 u'.2 v'.2 p q
    exact ⟨nm_le.2 fun c => (K c).1, ds_le.2 fun c => (K c).2⟩⟩
/-- the unit vector of (k, p) as a smooth function, for 0 ≤ p ≤ 2; U is ± this function or its reflection on each interval 2 n ≤ p ≤ 2 n + 2 -/
def Uh (k p : α) : Vec α := let D := (k * k + (1 - k) * (1 - k))⁻¹; v3 (2 * k * (1 - k) * D * (half p).1) (2 * k * (1 - k) * D * (half p).2) ((1 - 2 * k) * D)
theorem Uh_sm (H : Complete α) : Sm (Uh : α → α → Vec α) := by
  have o := OrderedRing.zero_lt_one (R := α); have c := Smooth.cst (α := α) H; have u := Smooth.u (α := α) H; have v := (c 1).sub H (Smooth.v H)
  have D := ((u.mul H u).add H (((c 1).sub H u).mul H ((c 1).sub H u))).inv H fun k _ => by have := (den k).1; intro e; rw [e] at this; grind
  have I := ((c 1).add H (v.pow H 2)).inv H fun _ p => by have := OrderedRing.sq_nonneg (a := 1 - p); grind
  have A := (((c 2).mul H u).mul H ((c 1).sub H u)).mul H D
  exact all3.2 ⟨A.mul H (((c 2).mul H v).mul H I), A.mul H (((c 1).sub H (v.pow H 2)).mul H I), ((c 1).sub H ((c 2).mul H u)).mul H D⟩
theorem U_lip (H : Complete α) : ∃ L, 0 ≤ L ∧ ∀ (x y : α × α) r,
    0 ≤ x.1 ∧ x.1 ≤ 1 → 0 ≤ y.1 ∧ y.1 ≤ 1 → Bd (x.1 - y.1) r → Bd (x.2 - y.2) r → ds (U x) (U y) ≤ L * r := by
  have o := OrderedRing.zero_lt_one (R := α); obtain ⟨L, L0, hL⟩ := lipS H (G := fun _ => Uh) fun _ => Uh_sm H
  -- on one of the intervals
  have E : ∀ (n : Int) (k p k' p' r : α), Bd k 4 → Bd k' 4 → 2 * (n : α) ≤ p → p ≤ 2 * n + 2 → 2 * (n : α) ≤ p' → p' ≤ 2 * n + 2 →
      Bd (k - k') r → Bd (p - p') r → ds (U (k, p)) (U (k', p')) ≤ L * r := fun n k p k' p' r hk hk' a b a' b' h h' => by
    have K := ds_le.1 (hL 0 0 (false, ⟨k', hk'⟩, ⟨p' - 2 * n, by constructor <;> grind⟩) (false, ⟨k, hk⟩, ⟨p - 2 * n, by constructor <;> grind⟩) r
      (.z h.nonneg) ⟨rfl, h, bdt h' (by grind) (Std.le_refl _)⟩).2
    have s : Bd (sg n : α) 1 := by unfold sg; split <;> constructor <;> grind
    obtain ⟨e0, e1, e2⟩ := U_eq H k p; obtain ⟨f0, f1, f2⟩ := U_eq H k' p'; rw [q_on n a b] at e0 e1; rw [q_on n a' b'] at f0 f1
    refine ds_le.2 (all3.2 ⟨bdt (s.mul (K 0)) ?_ (by grind), bdt (s.mul (K 1)) ?_ (by grind), bdt (K 2) ?_ (Std.le_refl _)⟩) <;> simp only [e0, e1, e2, f0, f1, f2, Uh, v3] <;> grind
  have W : ∀ k p k' p' r : α, p ≤ p' → Bd k 4 → Bd k' 4 → Bd (k - k') r → Bd (p - p') r → ds (U (k, p)) (U (k', p')) ≤ (2 * L + 1) * r := fun k p k' p' r l hk hk' h h' => by
    obtain ⟨n, a, b⟩ := floor H p; have c := int_1 (α := α) n; have r0 := h.nonneg; have := mul_nn L0 r0
    by_cases i : p' ≤ 2 * n + 2
    · have := E n k p k' p' r hk hk' a (lle b) (by grind) i h h'; grind
    by_cases i' : p' ≤ 2 * n + 4
    · have e1 := E n k p k' (2 * n + 2) r hk hk' a (lle b) (by grind) (by grind) h (by constructor <;> grind [Bd])
      have e2 := E (n + 1) k' (2 * n + 2) k' p' r hk' hk' (by grind) (by grind) (by grind) (by grind) (.z r0) (by constructor <;> grind [Bd])
      have := ds_tri (U (k, p)) (U (k', 2 * n + 2)) (U (k', p')); grind
    · exact ds_le.2 fun c => bdt ((U_bd H (k, p) c).add (U_bd H (k', p') c).neg) (by grind) (by grind [Bd])
  refine ⟨2 * L + 1, by grind, fun x y r hx hy h h' => ?_⟩; have X : Bd x.1 4 := by constructor <;> grind
  have Y : Bd y.1 4 := by constructor <;> grind
  by_cases c : x.2 ≤ y.2
  · exact W _ _ _ _ r c X Y h h'
  · rw [ds_comm]; exact W _ _ _ _ r (by grind) Y X (bdt h.neg (by grind) (Std.le_refl _)) (bdt h'.neg (by grind) (Std.le_refl _))
/-- a component of a × b -/
theorem cross_ij (c : Fin 3) : ∃ i j, ∀ a b : Vec α, cross a b c = a i * b j - a j * b i :=
  match c with | 0 => ⟨1, 2, fun _ _ => rfl⟩ | 1 => ⟨2, 0, fun _ _ => rfl⟩ | 2 => ⟨0, 1, fun _ _ => rfl⟩
theorem wt_sm (H : Complete α) : Smooth (wt : α → α → α) :=
  ((Smooth.cst H 1).add H (((Smooth.cst H _).mul H (.u H)).pow H 2)).add H (((Smooth.cst H _).mul H (.v H)).pow H 2)
theorem nc_sm (H : Complete α) {f : Surf α} {i : Bool} (h : Sm (fc f (ix i))) : Sm (nc f i) := fun c => by
  obtain ⟨i, j, e⟩ := cross_ij (α := α) c; have a := h.d.1; have b := h.d.2
  unfold nc; simp only [e]; exact ((wt_sm H).pow H 2).mul H (((a i).mul H (b j)).sub H ((a j).mul H (b i)))
/-- ν is a Lipschitz field, transverse to P at the times from a to b, and the normal field of P a before and of P b after them -/
structure Nu (P : α → Surf α) (a b : α) (ν : α → Surf α) (L : α) : Prop where
  hg : ∀ s, Hg (ν s)
  lip : Lp (fun s => at_ (ν s)) L
  ea : ∀ s, s ≤ a → ν s = nf (P a)
  eb : ∀ s, b ≤ s → ν s = nf (P b)
  pos : ∀ y s, a ≤ s → s ≤ b → 0 < dot (at_ (nf (P s)) y) (at_ (ν s) y)
/-- fields for [a, b] and for [b, c] are joined by adding them and subtracting the normal field of P b -/
theorem Nu.join {P ν ν' : α → Surf α} {a b c L L' : α} (ab : a ≤ b) (bc : b ≤ c) (h : Nu P a b ν L) (k : Nu P b c ν' L') : ∃ ν'' L'', Nu P a c ν'' L'' := by
  let f : α → Surf α := fun s x y c => ν s x y c + ν' s x y c + -1 * nf (P b) x y c
  have f1 : ∀ s, s ≤ b → f s = ν s := fun s l => by funext x y c; show _ + ν' s x y c + _ = _; rw [k.ea s l]; grind
  have f2 : ∀ s, b ≤ s → f s = ν' s := fun s l => by funext x y c; show ν s x y c + _ + _ = _; rw [h.eb s l]; grind
  have l := h.lip.at b; have hb := h.hg b; rw [h.eb b (Std.le_refl _)] at l hb
  have o := OrderedRing.zero_lt_one (R := α)
  refine ⟨f, _, fun s z x y n => ?_, (h.lip.add k.lip).add (l.mul (Std.le_refl 0) (f := fun _ => -1) (fun _ => by constructor <;> grind) fun _ _ r _ => bdt .zero (by grind) (by grind)),
    fun s l => (f1 s (by grind)).trans (h.ea s l), fun s l => (f2 s (by grind)).trans (k.eb s l), fun y s p q => ?_⟩
  · funext c; show ν s _ _ c + ν' s _ _ c + _ * nf _ _ _ c = _; rw [h.hg s z x y n, k.hg s z x y n, hb z x y n]
  · by_cases e : s ≤ b
    · rw [f1 s e]; exact h.pos y s p e
    · rw [f2 s (by grind)]; exact k.pos y s (by grind) q
/-- a function that goes from 0 at a to 1 at b -/
theorem ramp (a b : α) : ∃ (f : α → α) (J : α), 0 ≤ J ∧ (∀ s, 0 ≤ f s ∧ f s ≤ 1) ∧ (∀ s, s ≤ a → f s = 0) ∧ (∀ s, a < b → b ≤ s → f s = 1) ∧
    ∀ s s' r, Bd (s' - s) r → Bd (f s' - f s) (J * r) := by
  classical
  have o := OrderedRing.zero_lt_one (R := α)
  by_cases e : a ≤ b
  case neg => exact ⟨fun _ => 0, 0, Std.le_refl _, fun _ => by grind, fun _ _ => rfl, fun _ l => by grind, fun _ _ _ _ => bdt .zero (by grind) (by grind)⟩
  have J0 : 0 ≤ (b - a)⁻¹ := Field.IsOrdered.inv_nonneg_iff.2 (by grind)
  have hJ : a < b → (b - a) * (b - a)⁻¹ = 1 := fun h => inv1 (by grind)
  generalize (b - a)⁻¹ = J at *
  refine ⟨fun s => if (s - a) * J ≤ 0 then 0 else if 1 ≤ (s - a) * J then 1 else (s - a) * J, J, J0, fun s => by dsimp only; grind, fun s l => ?_, fun s l k => ?_, fun s s' r h => ?_⟩
  · have := mul_nn (show 0 ≤ a - s by grind) J0; exact ite_eq_left (by grind)
  · have := mul_nn (show 0 ≤ s - b by grind) J0; have := hJ l; dsimp only; rw [ite_eq_right (by grind), ite_eq_left (by grind)]
  · have : Bd ((s' - a) * J - (s - a) * J) (J * r) := bdt (h.mul (.self J0)) (by grind) (by grind)
    dsimp only; generalize (s' - a) * J = x at *; generalize (s - a) * J = y at *; clear h hJ; grind [Bd]
/-- vectors near each other have a positive product -/
theorem dot_pos {a b : Vec α} {κ : α} (k0 : 0 < κ) (h : κ ≤ nm a) (k : ds b a ≤ κ / 4) : 0 < dot a b := by
  have P := fun c => (nm_bd a c).mul (ds_le.1 k c); have := (P 0).1; have := (P 1).1; have := (P 2).1
  have := nm_sq a; have := OrderedRing.mul_pos k0 (show 0 < nm a by grind); have := mul_nn (nm_nn a) (show 0 ≤ nm a - κ by grind)
  clear P; unfold Spec.dot at *; grind
section
variable (H : Complete α) {P : α → Surf α} (h : Hom P)
include H h
theorem nf_at {s : α} (hs : Bd s 1) (i : Bool) : fc (nf (P s)) (ix i) = nc (P s) i := nf_fc H (h.os s hs) i
theorem nf_ct (i : Bool) (c : Fin 3) : Ct fun s u v => fc (nf (P s)) (ix i) u v c := by
  obtain ⟨j, k, e⟩ := cross_ij (α := α) c; have a := h.cu i; have b := h.cv i
  refine Ct.congr ((Ct.smooth ((wt_sm H).pow H 2)).mul H (((a j).mul H (b k)).sub H ((a k).mul H (b j)))) fun s u v hs => ?_
  rw [nf_at H h hs]; unfold nc; rw [e]
theorem nf_sm {s : α} (hs : Bd s 1) (i : Bool) : Sm (fc (nf (P s)) (ix i)) := nf_at H h hs i ▸ nc_sm H ((h.os s hs).smooth (ix i))
/-! ## The transverse field -/
/-- the normals at two near times have a positive product -/
theorem trans : ∃ δ, 0 < δ ∧ ∀ (y : Pt α) s s', Bd s 1 → Bd s' 1 → Bd (s' - s) δ → 0 < dot (at_ (nf (P s)) y) (at_ (nf (P s')) y) := by
  obtain ⟨κ, k0, k⟩ := cptT H (fun x κ => κ ≤ nm (at_ (nf (P x.1.1)) x.2)) (fun _ _ _ _ l k => Std.le_trans l k) fun ⟨⟨t, ht⟩, ⟨i, u, v⟩⟩ => by
    have n : 0 < nm (at_ (nf (P t)) (i, u, v)) := Classical.byContradiction fun z => by
      have z := fun c => nm_le.1 (show nm (at_ (nf (P t)) (i, u, v)) ≤ 0 by grind) c
      have g := h.im t i u.1 v.1 ht; have w := pow_ps (show 0 < wt u.1 v.1 by have := wt_1 u.1 v.1; have := OrderedRing.zero_lt_one (R := α); grind) 4
      have e : wt u.1 v.1 ^ 4 * gg (du (fc (P t) (ix i)) u.1 v.1) (dv (fc (P t) (ix i)) u.1 v.1) = dot (nc (P t) i u.1 v.1) (nc (P t) i u.1 v.1) := by
        unfold nc; simp only [gg, Spec.dot, cross]; grind
      have := OrderedRing.mul_pos w g; unfold at_ at z; rw [nf_at H h ht] at z; rw [e] at this
      have z := fun c => show nc (P t) i u.1 v.1 c = 0 by have := z c; grind [Bd]
      unfold Spec.dot at this; rw [z 0, z 1, z 2] at this; grind
    obtain ⟨δ, d0, k⟩ := unif H (nf_ct H h) (half_pos' n); obtain ⟨d, e0, d1, d2⟩ := min2 d0 (half_pos' n)
    refine ⟨d, e0, fun y b => ?_⟩
    have := k _ _ (b.mono _ _ _ _ d1); rw [ds_comm] at this; have := nm_tri (at_ (nf (P t)) (i, u, v)) (at_ (nf (P y.1.1)) y.2)
    exact Std.le_trans d2 (by clear k; grind)
  obtain ⟨δ, d0, m⟩ := unif H (nf_ct H h) (show 0 < κ / 4 by grind)
  exact ⟨δ, d0, fun y s s' a b l => dot_pos k0 (k (⟨s, a⟩, y)) (m (⟨s, a⟩, y) (⟨s', b⟩, y) ⟨l, .rfl (lle d0)⟩)⟩
/-- on a short interval the field is interpolated between the normal fields at the ends -/
theorem Nu.short {a b : α} (ab : a ≤ b) (ha : Bd a 1) (hb : Bd b 1)
    (T : ∀ y s s', a ≤ s → s ≤ b → a ≤ s' → s' ≤ b → 0 < dot (at_ (nf (P s)) y) (at_ (nf (P s')) y)) : ∃ ν L, Nu P a b ν L := by
  obtain ⟨A, hA⟩ := lipS H (nf_sm H h ha); obtain ⟨B, hB⟩ := lipS H (nf_sm H h hb); obtain ⟨f, J, J0, f01, fa, fb, fJ⟩ := ramp a b
  have f1 : ∀ s, Bd (f s) 1 ∧ Bd (1 - f s) 1 := fun s => by have := f01 s; constructor <;> constructor <;> grind
  have l := (hA.mul (f := fun s => 1 - f s) J0 (fun s => (f1 s).2) fun s s' r l => bdt (fJ s s' r l).neg (by grind) (Std.le_refl _)).add (hB.mul J0 (fun s => (f1 s).1) fJ)
  refine ⟨fun s x y c => (1 - f s) * nf (P a) x y c + f s * nf (P b) x y c, _, fun s z x y n => ?_, l, fun s l => ?_, fun s l => ?_, fun y s p q => ?_⟩
  · rw [nf_hg (h.os a ha).point z x y n, nf_hg (h.os b hb).point z x y n]
  · funext x y c; rw [fa s l]; grind
  · funext x y c; by_cases e : a < b
    · rw [fb s e l]; grind
    · obtain rfl : a = b := by grind
      grind
  · have t1 := T y s a p q (Std.le_refl _) ab; have t2 := T y s b p q ab (Std.le_refl _); obtain ⟨l1, l2⟩ := f01 s
    have e : dot (at_ (nf (P s)) y) (at_ (fun x y c => (1 - f s) * nf (P a) x y c + f s * nf (P b) x y c) y) =
        (1 - f s) * dot (at_ (nf (P s)) y) (at_ (nf (P a)) y) + f s * dot (at_ (nf (P s)) y) (at_ (nf (P b)) y) := by
      simp only [Spec.dot, at_, fc]; grind
    rw [e]; have := mul_nn (show 0 ≤ 1 - f s by grind) (lle t1); have := mul_nn l1 (lle t2)
    by_cases c : f s = 0
    · rw [c]; grind
    · have := OrderedRing.mul_pos (show 0 < f s by grind) t2; grind
/-- 3.3 -/
theorem push_field : ∃ ν L, Nu P (-1) 1 ν L := by
  have o := OrderedRing.zero_lt_one (R := α); obtain ⟨δ, d0, T⟩ := trans H h
  exact cousin H (R := fun a b => ∃ ν L, Nu P a b ν L) (show (-1 : α) ≤ 1 by grind) (fun x y z _ a b _ ⟨_, _, h⟩ ⟨_, _, k⟩ => h.join a b k) fun x a b =>
    ⟨δ / 2, half_pos' d0, fun p q p1 p2 q1 q2 l m => Nu.short H h (by grind) ⟨p1, by grind⟩ ⟨by grind, q2⟩ fun y s s' s1 s2 s3 s4 =>
      T y s s' ⟨by grind, by grind⟩ ⟨by grind, by grind⟩ ⟨by grind, by grind⟩⟩
end
/-! ## The local estimate -/
/-- if det(a, b, n) > 0, then x a + y b + β n and (x, y, β) have sizes of the same order -/
theorem lin_low {a b n : Vec α} (h : 0 < dot (cross a b) n) : ∃ K, 0 < K ∧ ∀ x y β,
    nm (v3 x y β) ≤ K * nm (fun c => x * a c + y * b c + β * n c) ∧ nm (fun c => x * a c + y * b c + β * n c) ≤ K * nm (v3 x y β) := by
  have D := inv_pos h; have i := inv1 h
  have := nm_nn (cross b n); have := nm_nn (cross n a); have := nm_nn (cross a b); have := nm_nn a; have := nm_nn b; have := nm_nn n
  let M := nm (cross b n) + nm (cross n a) + nm (cross a b); have M0 := mul_nn (show 0 ≤ M by grind) (lle D)
  refine ⟨3 * (M * (dot (cross a b) n)⁻¹) + (nm a + nm b + nm n) + 1, by grind, fun x y β => ?_⟩
  have S := v3_bd x y β; have s0 := nm_nn (v3 x y β)
  constructor
  · have r0 := nm_nn fun c => x * a c + y * b c + β * n c; have B := nm_bd fun c => x * a c + y * b c + β * n c
    generalize nm (fun c => x * a c + y * b c + β * n c) = r at *
    have key : ∀ (z : α) (w : Vec α), nm w ≤ M → dot (fun c => x * a c + y * b c + β * n c) w = dot (cross a b) n * z → Bd z (3 * (M * (dot (cross a b) n)⁻¹) * r) := fun z w hw e => by
      have k := fun c => (B c).mul (nm_le.1 hw c)
      exact bdt ((((k 0).add (k 1)).add (k 2)).mul (.self (lle D)))
        (show z = dot (fun c => x * a c + y * b c + β * n c) w * (dot (cross a b) n)⁻¹ by rw [e]; clear e k; generalize dot (cross a b) n = d at *; grind) (by grind)
    have l := mul_nn (show 0 ≤ nm a + nm b + nm n + 1 by grind) r0
    refine v3_le.2 ⟨(key x _ (show nm (cross b n) ≤ M by grind) ?_).mono ?_, (key y _ (show nm (cross n a) ≤ M by grind) ?_).mono ?_,
      (key β _ (show nm (cross a b) ≤ M by grind) ?_).mono ?_⟩ <;>
      first | grind | (simp only [Spec.dot, cross]; grind)
  · have l := mul_nn M0 s0
    exact nm_le.2 fun c => (((S.1.mul (nm_bd a c)).add (S.2.1.mul (nm_bd b c))).add (S.2.2.mul (nm_bd n c))).mono (by grind)
/-- if the derivatives of F are within η of a and b near (u, v), then F is nearly linear -/
theorem taylor (H : Complete α) {F : α → α → Vec α} (hF : Sm F) {a b : Vec α} {u v X Y δ η m : α} (hX : Bd X m) (hY : Bd Y m) (l : m ≤ δ)
    (D : ∀ x y, Bd (x - u) δ → Bd (y - v) δ → ds (du F x y) a ≤ η ∧ ds (dv F x y) b ≤ η) (c : Fin 3) :
    Bd (F (u + X) (v + Y) c - F u v c - (X * a c + Y * b c)) (η * m + η * m) := by
  have m0 := hX.nonneg
  have p := mean' H hX (F := fun x => F x (v + Y) c - a c * x) (f := fun x => du F x (v + Y) c - a c) (x := u) (e := η) fun s hs =>
    ⟨((hF.V1 s (v + Y) c).sub ((HasD.id s).smul _)).congr (fun _ => rfl) (by grind), ds_le.1 (D s (v + Y) (hs.mono l) (bdt hY (by grind) l)).1 c⟩
  have q := mean' H hY (F := fun y => F u y c - b c * y) (f := fun y => dv F u y c - b c) (x := v) (e := η) fun s hs =>
    ⟨((hF.V2 u s c).sub ((HasD.id s).smul _)).congr (fun _ => rfl) (by grind), ds_le.1 (D u s (.z (by grind)) (hs.mono l)).2 c⟩
  exact bdt (p.add q) (by grind) (Std.le_refl _)
/-! ## The pushed surfaces F(t, b, z) = P(t, z) + b ν(t, z) -/
def Fs (P ν : α → Surf α) (t b : α) (z : Co α × Co α) : Vec α := fun c => P t z.1 z.2 c + b * ν t z.1 z.2 c
section
variable (H : Complete α) {P : α → Surf α} (h : Hom P) {ν : α → Surf α} {L : α} (n : Nu P (-1) 1 ν L)
include H h n
/-- 3.5 in a chart: for points nearer than δ the changes of u, v and b and the change of P + b ν have the same order; and P is bounded -/
theorem near_inj : ∃ δ, 0 < δ ∧ ∀ (x : Tm α × Pt α) (y : Pt α) β, BP x.2 δ y →
    let s := v3 (y.2.1.1 - x.2.2.1.1) (y.2.2.1 - x.2.2.2.1) β
    let D : Vec α := fun c => at_ (P x.1.1) y c - at_ (P x.1.1) x.2 c + β * at_ (ν x.1.1) x.2 c
    nm s ≤ δ⁻¹ * nm D ∧ nm D ≤ δ⁻¹ * nm s ∧ nm (at_ (P x.1.1) x.2) ≤ δ⁻¹ := by
  refine cptT H (fun _ _ => ∀ _ _, _) (fun x δ δ' d0 l k y β b => ?_) fun ⟨⟨t, ht⟩, ⟨i, ⟨u, hu⟩, ⟨v, hv⟩⟩⟩ => ?_
  · obtain ⟨p, q, r⟩ := k y β (b.mono _ _ _ _ l); have i := (inv_le d0 l).2
    exact ⟨Std.le_trans p (OrderedRing.mul_le_mul_of_nonneg_right i (nm_nn _)), Std.le_trans q (OrderedRing.mul_le_mul_of_nonneg_right i (nm_nn _)), Std.le_trans r i⟩
  have o := OrderedRing.zero_lt_one (R := α)
  have dt : 0 < dot (cross (du (fc (P t) (ix i)) u v) (dv (fc (P t) (ix i)) u v)) (fc (ν t) (ix i) u v) := by
    have p := n.pos (i, ⟨u, hu⟩, ⟨v, hv⟩) t ht.1 ht.2; unfold at_ at p; rw [nf_at H h ht] at p
    refine pos_of (D := wt u v) ?_; simp only [Spec.dot, nc] at p ⊢; grind
  obtain ⟨K, K0, low⟩ := lin_low dt
  obtain ⟨η, e0, hη⟩ := small (show 0 ≤ 6 * K + 3 by grind) o
  obtain ⟨d1, d10, k1⟩ := ct3 (h.cu i) u v ht e0; obtain ⟨d2, d20, k2⟩ := ct3 (h.cv i) u v ht e0
  obtain ⟨d3, d30, k3⟩ := small n.lip.1 e0; obtain ⟨d4, d40, k4⟩ := ct3 (h.ct i) u v ht o
  have A0 := nm_nn (fc (P t) (ix i) u v); have I := inv_pos (show 0 < 2 * K + 2 + nm (fc (P t) (ix i) u v) by grind)
  obtain ⟨a, a0, a1, a2⟩ := min2 (half_pos' d10) (half_pos' d20); obtain ⟨b, b0, b1, b2⟩ := min2 d30 d40
  obtain ⟨g, g0, g1, g2⟩ := min2 a0 b0; obtain ⟨δ, d0, e1, e2⟩ := min2 g0 I
  have iδ := (inv_le d0 e2).2; rw [Field.inv_inv] at iδ
  refine ⟨δ, d0, fun ⟨⟨t', ht'⟩, ⟨_, ⟨x, hx⟩, ⟨y, hy⟩⟩⟩ ⟨bt, e, bu, bv⟩ ⟨_, ⟨u', hu'⟩, ⟨v', hv'⟩⟩ β ⟨e', cu, cv⟩ => ?_⟩
  cases e; cases e'; replace bt : Bd (t' - t) δ := bt; replace bu : Bd (x - u) δ := bu; replace bv : Bd (y - v) δ := bv
  replace cu : Bd (u' - x) δ := cu; replace cv : Bd (v' - y) δ := cv
  let D := fun c => fc (P t') (ix i) u' v' c - fc (P t') (ix i) x y c + β * fc (ν t') (ix i) x y c
  show nm (v3 (u' - x) (v' - y) β) ≤ _ * nm D ∧ nm D ≤ _ * nm (v3 (u' - x) (v' - y) β) ∧ nm (fc (P t') (ix i) x y) ≤ _
  have N : ∀ c, Bd (fc (ν t') (ix i) x y c - fc (ν t) (ix i) u v c) (L * δ) := ds_le.1 (n.lip.2 t t' (i, ⟨u, hu⟩, ⟨v, hv⟩) (i, ⟨x, hx⟩, ⟨y, hy⟩) δ bt ⟨rfl, bu, bv⟩).2
  have Lδ := OrderedRing.mul_le_mul_of_nonneg_left (show δ ≤ d3 by grind) n.lip.1
  have S := v3_bd (u' - x) (v' - y) β; have m0 := nm_nn (v3 (u' - x) (v' - y) β)
  obtain ⟨l1, l2⟩ := low (u' - x) (v' - y) β; generalize nm (v3 (u' - x) (v' - y) β) = m at *
  obtain ⟨m', m1, m2, hX, hY⟩ : ∃ m', m' ≤ δ ∧ m' ≤ m ∧ Bd (u' - x) m' ∧ Bd (v' - y) m' := by
    by_cases c : m ≤ δ
    · exact ⟨m, c, Std.le_refl _, S.1, S.2.1⟩
    · exact ⟨δ, Std.le_refl _, by grind, cu, cv⟩
  have j1 : δ ≤ d1 / 2 := by grind
  have j2 : δ ≤ d2 / 2 := by grind
  have T := taylor H ((h.os t' ht').smooth (ix i)) hX hY m1 fun ξ ζ p q =>
    ⟨k1 t' ξ ζ ht' (tr j1 bt (.z (lle d0))).1 (tr j1 bu p).2 (tr j1 bv q).2, k2 t' ξ ζ ht' (tr j2 bt (.z (lle d0))).1 (tr j2 bu p).2 (tr j2 bv q).2⟩
  rw [show x + (u' - x) = u' by grind, show y + (v' - y) = v' by grind] at T
  have l3 : Bd δ d4 := by constructor <;> grind
  have R := k4 t' x y ht' (bt.mono l3.2) (bu.mono l3.2) (bv.mono l3.2); have R' := nm_tri (fc (P t') (ix i) x y) (fc (P t) (ix i) u v)
  have ηm := OrderedRing.mul_le_mul_of_nonneg_left m2 (lle e0)
  have E := fun c => bdt ((T c).add (S.2.2.mul (N c))) rfl (show _ ≤ 3 * η * m by have := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans Lδ k3) m0; grind)
  let C := fun c => (u' - x) * du (fc (P t) (ix i)) u v c + (v' - y) * dv (fc (P t) (ix i)) u v c + β * fc (ν t) (ix i) u v c
  have F : ds D C ≤ 3 * η * m := ds_le.2 fun c => bdt (E c)
    ((show ∀ p q X a Y b n n' : α, p - q + β * n' - (X * a + Y * b + β * n) = p - q - (X * a + Y * b) + β * (n' - n) by intros; grind) _ _ _ _ _ _ _ _) (Std.le_refl _)
  have q1 := nm_tri D C; have q2 := nm_tri C D; rw [ds_comm] at q2
  replace l1 : m ≤ K * nm C := l1; replace l2 : nm C ≤ K * m := l2
  have D0 := nm_nn D; generalize nm D = e at *; generalize nm C = e' at *; generalize ds D C = f at *
  have r1 := OrderedRing.mul_le_mul_of_nonneg_left (show e' ≤ e + 3 * η * m by grind) (lle K0)
  have r2 := mul_nn m0 (show 0 ≤ 1 - (6 * K + 3) * η by grind)
  have r3 := mul_nn D0 (show 0 ≤ δ⁻¹ - 2 * K by grind); have r4 := mul_nn m0 (show 0 ≤ δ⁻¹ - K - 1 by grind); have r5 := mul_nn (lle e0) m0; have r6 := mul_nn (lle K0) r5
  clear T E N D C k1 k2 k4 low; exact ⟨by grind, by grind, by grind⟩
/-- 3.5, lower half -/
theorem F_low : ∃ ρ C, 0 < ρ ∧ 0 < C ∧ ∀ t b b' z z' r, Bd t 1 → Bd b ρ → Bd b' ρ → IsPoint z → IsPoint z' → ds (uv z) (uv z') ≤ ρ →
    ds (Fs P ν t b z) (Fs P ν t b' z') ≤ r → ds (uv z) (uv z') ≤ C * r ∧ Bd (b - b') (C * r) := by
  have o := OrderedRing.zero_lt_one (R := α)
  obtain ⟨δ, d0, N⟩ := near_inj H h n
  obtain ⟨S, hS⟩ := lipS H (G := fun i => fc sph (ix i)) fun i => h.e1 ▸ (h.os 1 (.self (lle o))).smooth (ix i)
  have I := inv_pos d0; have B0 := mul_nn (lle I) n.lip.1; have S0 := hS.1
  obtain ⟨e, e0, e1, e2⟩ := min2 d0 o
  obtain ⟨a, a0, ha⟩ := small (show 0 ≤ 12 + 2 * (δ⁻¹ * L) by grind) e0
  obtain ⟨ρ, p0, p1, p2⟩ := min2 a0 (show (0:α) < 1/10 by grind)
  have hρ := OrderedRing.mul_le_mul_of_nonneg_left p1 (show 0 ≤ 12 + 2 * (δ⁻¹ * L) by grind); have q1 := mul_nn B0 (lle p0)
  refine ⟨ρ, 2 * δ⁻¹ * (S + 1), p0, OrderedRing.mul_pos (by grind) (by grind), fun t b b' z z' r ht hb hb' hz hz' d hF => ?_⟩
  obtain ⟨x, y, xy, e1, e2⟩ := pts hz hz' d p2; have hg : Hg (P t) := (h.os t ht).point
  unfold Fs at hF; rw [e1 _ hg, e2 _ hg, e1 _ (n.hg t), e2 _ (n.hg t)] at hF; unfold uv; rw [e1 _ sph_hg, e2 _ sph_hg]
  obtain ⟨k1, _⟩ := N (⟨t, ht⟩, x) y (b' - b) (xy.mono _ _ _ _ (by grind))
  have M := v3_bd (y.2.1.1 - x.2.1.1) (y.2.2.1 - x.2.2.1) (b' - b); have m0 := nm_nn (v3 (y.2.1.1 - x.2.1.1) (y.2.2.1 - x.2.2.1) (b' - b))
  dsimp only at k1; generalize nm (v3 (y.2.1.1 - x.2.1.1) (y.2.2.1 - x.2.2.1) (b' - b)) = m at *
  have V := ds_le.1 (n.lip.2 t t x y m (.z m0) ⟨xy.1, M.1, M.2.1⟩).2; have W := (hS.2 0 0 x y m (.z m0) ⟨xy.1, M.1, M.2.1⟩).2
  have k2 := Std.le_trans k1 (OrderedRing.mul_le_mul_of_nonneg_left (show nm _ ≤ r + ρ * (L * m) from nm_le.2 fun c =>
    bdt ((ds_le.1 hF c).neg.add (hb'.mul (V c)).neg) (by grind) (Std.le_refl _)) (lle I))
  have k3 := mul_nn (show 0 ≤ 1 - 2 * (δ⁻¹ * L) * ρ by grind) m0
  have k4 : m ≤ 2 * δ⁻¹ * r := by grind
  have k5 := OrderedRing.mul_le_mul_of_nonneg_left k4 S0; have k6 := mul_nn S0 m0
  rw [ds_comm]; exact ⟨Std.le_trans W (by grind), bdt M.2.2.neg (by grind) (by grind)⟩
/-- 3.5, upper half -/
theorem F_up : ∃ C, 0 < C ∧ ∀ t b b' z z' r, Bd t 1 → Bd b 1 → Bd b' 1 → IsPoint z → IsPoint z' → Bd (b - b') r →
    ds (Fs P ν t b z) (Fs P ν t b' z') ≤ C * (ds (uv z) (uv z') + r) := by
  have o := OrderedRing.zero_lt_one (R := α); have L0 := n.lip.1
  obtain ⟨δ, d0, N⟩ := near_inj H h n; have I := inv_pos d0
  obtain ⟨e, e0, e1, e2⟩ := min2 (show 0 < δ / 12 by grind) (show (0:α) < 1/10 by grind); have J := mul_nn (show 0 ≤ δ⁻¹ + L by grind) (lle (inv_pos e0))
  refine ⟨12 * (δ⁻¹ + L) + 2 * ((δ⁻¹ + L) * e⁻¹), by grind, fun t b b' z z' r ht hb hb' hz hz' hr => ?_⟩
  have hg : Hg (P t) := (h.os t ht).point; have r0 := hr.nonneg; have D0 := ds_nn (uv z) (uv z')
  have j1 := mul_nn J r0; have j2 := mul_nn J D0; have j3 := mul_nn (show 0 ≤ δ⁻¹ + L by grind) r0; have j4 := mul_nn L0 r0; have j5 := mul_nn (show 0 ≤ δ⁻¹ + L by grind) D0
  unfold Fs; by_cases l : ds (uv z) (uv z') ≤ e
  · obtain ⟨x, y, xy, e1, e2⟩ := pts hz hz' (Std.le_refl _) (Std.le_trans l e2)
    rw [e1 _ hg, e2 _ hg, e1 _ (n.hg t), e2 _ (n.hg t)]; generalize ds (uv z) (uv z') = d at *
    obtain ⟨_, k, _⟩ := N (⟨t, ht⟩, x) y (b' - b) (xy.mono _ _ _ _ (by grind))
    have k := Std.le_trans k (OrderedRing.mul_le_mul_of_nonneg_left (v3_le.2 ⟨.mono xy.2.1 (show _ ≤ 12 * d + r by grind), .mono xy.2.2 (by grind), bdt hr.neg (by grind) (by grind)⟩) (lle I))
    have V := ds_le.1 (n.lip.2 t t x y _ (.z (by grind)) xy).2
    exact ds_le.2 fun c => bdt ((nm_le.1 k c).neg.add (hb'.mul (V c)).neg) (by grind) (by grind)
  · obtain ⟨x, hx⟩ := pt4 hz; obtain ⟨y, hy⟩ := pt4 hz'; rw [hx _ hg, hy _ hg, hx _ (n.hg t), hy _ (n.hg t)]
    have B := fun x => (N (⟨t, ht⟩, x) x 0 (.rfl (lle d0))).2.2; have V := n.lip.bd t
    have j := mul_nn J (show 0 ≤ ds (uv z) (uv z') - e by grind); have i := inv1 e0
    exact ds_le.2 fun c => bdt (((nm_le.1 (B x) c).add (hb.mul (nm_le.1 (V x) c))).add ((nm_le.1 (B y) c).add (hb'.mul (nm_le.1 (V y) c))).neg) (by grind)
      (by rw [show (δ⁻¹ + L) * e⁻¹ * (ds (uv z) (uv z') - e) = (δ⁻¹ + L) * e⁻¹ * ds (uv z) (uv z') - (δ⁻¹ + L) * (e * e⁻¹) by grind, i] at j; grind)
/-- F is uniformly continuous in t -/
theorem F_tm {η : α} (h0 : 0 < η) : ∃ δ, 0 < δ ∧ ∀ t t' b z, Bd t 1 → Bd t' 1 → Bd (t - t') δ → Bd b 1 → IsPoint z → ds (Fs P ν t b z) (Fs P ν t' b z) ≤ η := by
  obtain ⟨a, a0, ha⟩ := unif H h.ct (half_pos' h0); obtain ⟨b, b0, hb⟩ := small n.lip.1 (half_pos' h0); obtain ⟨d, d0, d1, d2⟩ := min2 a0 b0
  refine ⟨d, d0, fun t t' s z ht ht' k hs hz => ds_le.2 fun c => ?_⟩
  obtain ⟨x, hx⟩ := pt4 hz; unfold Fs; rw [hx _ (h.os t ht).point, hx _ (h.os t' ht').point, hx _ (n.hg t), hx _ (n.hg t')]
  have p := ds_le.1 (ha (⟨t', ht'⟩, x) (⟨t, ht⟩, x) ⟨k.mono d1, .rfl (lle a0)⟩) c
  have q := ds_le.1 (n.lip.2 t' t x x b (k.mono d2) (.rfl (lle b0))).2 c
  exact bdt (p.add (hs.mul q)) (by grind) (show η / 2 + 1 * (L * b) ≤ η by grind)
end
/-! ## No quadruple point -/
/-- the pairs of four indices -/
def prs : List (Fin 4 × Fin 4) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
section
variable (H : Complete α) {P : α → Surf α} (h : Hom P)
include H h
/-- the distance of two values is continuous -/
theorem stay {η : α} (e0 : 0 < η) : ∃ δ, 0 < δ ∧ ∀ x y x' y' : Tm α × Pt α, BT x δ y → BT x' δ y' →
    ds (at_ (P x.1.1) x.2) (at_ (P x'.1.1) x'.2) ≤ ds (at_ (P y.1.1) y.2) (at_ (P y'.1.1) y'.2) + η ∧
    ds (at_ (P y.1.1) y.2) (at_ (P y'.1.1) y'.2) ≤ ds (at_ (P x.1.1) x.2) (at_ (P x'.1.1) x'.2) + η := by
  obtain ⟨δ, d0, k⟩ := unif H h.ct (half_pos' e0)
  refine ⟨δ, d0, fun x y x' y' a b => ?_⟩
  have p := k _ _ a; have q := k _ _ b
  generalize at_ (P x.1.1) x.2 = X at *; generalize at_ (P y.1.1) y.2 = Y at *; generalize at_ (P x'.1.1) x'.2 = X' at *; generalize at_ (P y'.1.1) y'.2 = Y' at *
  have := ds_tri X Y X'; have := ds_tri Y Y' X'; have := ds_tri Y X Y'; have := ds_tri X X' Y'; have := ds_comm X Y; have := ds_comm X' Y'; grind
/-- 3.7: if P(t) never sends four different points to one, then four points at distances ≥ ρ are not sent to four points at distances ≤ κ -/
theorem quad (no : ∀ s, Bd s 1 → ¬FourSheets (P s)) (ρ : α) (r0 : 0 < ρ) : ∃ κ, 0 < κ ∧ ∀ t (z : Fin 4 → Co α × Co α), Bd t 1 → (∀ i, IsPoint (z i)) →
    (∀ p ∈ prs, ρ ≤ ds (uv (z p.1)) (uv (z p.2))) → ¬∀ i, ds (P t (z 0).1 (z 0).2) (P t (z i).1 (z i).2) ≤ κ := by
  have o := OrderedRing.zero_lt_one (R := α)
  have c2 := (cptP H).prod (cptP H) BP.mono
  have c4 := (cptT H).prod ((cptP H).prod c2 BP.mono) BT.mono
  let g : (Tm α × Pt α) × Pt α × Pt α × Pt α → Fin 4 → Pt α := fun X => fun | 0 => X.1.2 | 1 => X.2.1 | 2 => X.2.2.1 | 3 => X.2.2.2
  obtain ⟨κ, k0, k⟩ := c4 (fun X κ => (∀ p ∈ prs, ρ ≤ ds (at_ sph (g X p.1)) (at_ sph (g X p.2))) → ¬∀ i, ds (at_ (P X.1.1.1) (g X 0)) (at_ (P X.1.1.1) (g X i)) ≤ κ)
    (fun X δ δ' _ l k h m => k h fun i => Std.le_trans (m i) l) fun X => by
    have B : ∀ δ Y, (BT X.1 δ Y.1 ∧ BP X.2.1 δ Y.2.1 ∧ BP X.2.2.1 δ Y.2.2.1 ∧ BP X.2.2.2 δ Y.2.2.2) → ∀ i, BP (g X i) δ (g Y i) :=
      fun δ Y ⟨a, b, c, d⟩ i => match i with | 0 => a.2 | 1 => b | 2 => c | 3 => d
    by_cases far : ∀ p ∈ prs, ρ ≤ ds (at_ sph (g X p.1)) (at_ sph (g X p.2))
    · obtain ⟨i, s⟩ : ∃ i, at_ (P X.1.1.1) (g X 0) ≠ at_ (P X.1.1.1) (g X i) := Classical.byContradiction fun k => by
        have e := fun i => Classical.byContradiction fun l => k ⟨i, l⟩
        have D := fun (p : Fin 4 × Fin 4) (hp : p ∈ prs) => differ (at_pt (g X p.1)) (at_pt (g X p.2)) fun e => by
          have l := far p hp; rw [show at_ sph (g X p.1) = at_ sph (g X p.2) from e, ds_self] at l; grind
        exact no _ X.1.1.2 ⟨_, _, _, _, D (0, 1) (by decide), D (0, 2) (by decide), D (0, 3) (by decide), D (1, 2) (by decide), D (1, 3) (by decide), D (2, 3) (by decide),
          e 1, e 2, e 3⟩
      have m0 : 0 < ds (at_ (P X.1.1.1) (g X 0)) (at_ (P X.1.1.1) (g X i)) := Classical.byContradiction fun k => s (ds_eq (by grind))
      obtain ⟨δ, d0, k⟩ := stay H h (half_pos' m0); obtain ⟨d, d1, d2, d3⟩ := min2 d0 (show 0 < ds (at_ (P X.1.1.1) (g X 0)) (at_ (P X.1.1.1) (g X i)) / 4 by grind)
      refine ⟨d, d1, fun Y b _ l => ?_⟩
      have := (k (X.1.1, g X 0) (Y.1.1, g Y 0) (X.1.1, g X i) (Y.1.1, g Y i) ⟨Bd.mono b.1.1 d2, (B d Y b 0).mono _ _ _ _ d2⟩ ⟨Bd.mono b.1.1 d2, (B d Y b i).mono _ _ _ _ d2⟩).1
      have := l i; grind
    · obtain ⟨p, far⟩ := Classical.not_forall.1 far; obtain ⟨hp, far⟩ := Classical.not_forall.1 far
      obtain ⟨δ, d0, k⟩ := stay H h (show 0 < (ρ - ds (at_ sph (g X p.1)) (at_ sph (g X p.2))) / 2 by grind)
      refine ⟨δ, d0, fun Y b far' _ => ?_⟩
      have t1 : Tm α := ⟨1, .self (lle o)⟩
      have := (k (⟨1, .self (lle o)⟩, g X p.1) (⟨1, .self (lle o)⟩, g Y p.1) (⟨1, .self (lle o)⟩, g X p.2) (⟨1, .self (lle o)⟩, g Y p.2)
        ⟨.z (lle d0), B δ Y b _⟩ ⟨.z (lle d0), B δ Y b _⟩).2
      have := far' p hp; rw [← h.e1] at *; grind
  refine ⟨κ, k0, fun t z ht hz far l => ?_⟩
  obtain ⟨x, hx⟩ := Classical.axiomOfChoice fun i => pt4 (hz i)
  have G : ∀ i, g ((⟨t, ht⟩, x 0), x 1, x 2, x 3) i = x i := fun i => match i with | 0 | 1 | 2 | 3 => rfl
  refine k ((⟨t, ht⟩, x 0), x 1, x 2, x 3) (fun p hp => ?_) fun i => ?_
  · rw [G, G, ← hx _ _ sph_hg, ← hx _ _ sph_hg]; exact far p hp
  · rw [G]; have hg : Hg (P t) := (h.os t ht).point; show ds (at_ (P t) (x 0)) (at_ (P t) (x i)) ≤ κ; rw [← hx _ _ hg, ← hx _ _ hg]; exact l i
end
/-! ## What the later sections use -/
/-- F(t, b, x) = P(t, x) + b ν(t, x), x = (k, p) -/
def pF (P ν : α → α × α → Vec α) (t b : α) (x : α × α) : Vec α := fun c => P t x c + b * ν t x c
/-- The path P and the push field ν as functions of t and of the parameters x = (k, p) of the sphere, and the constants ρ, ε, η (all small) and C.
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
  obtain ⟨C2, c2, up⟩ := F_up H h n
  obtain ⟨ρ, r0, l1, l2⟩ := min2 r1 (show (0:α) < 1/10 by grind)
  obtain ⟨κ, k0, quad⟩ := quad H h (fun s hs ⟨z1, z2, z3, z4, d1, d2, d3, d4, d5, d6, e1, e2, e3⟩ => no s hs.1 hs.2
    ⟨z1, z2, z3, z4, d1, d2, d3, d4, d5, d6, back _ _ _ _ _ e1, back _ _ _ _ _ e2, back _ _ _ _ _ e3⟩) (ρ / 4) (by grind)
  have L0 := n.lip.1
  obtain ⟨e1, e10, m1⟩ := small (show 0 ≤ 16 * L + 4 by grind) k0
  obtain ⟨e2, e20, m2, m3⟩ := min2 e10 (show 0 < ρ / 10 by grind)
  have h0 : 0 < κ / 200 := by grind
  have m8 := OrderedRing.mul_le_mul_of_nonneg_left m2 (show 0 ≤ 16 * L + 4 by grind)
  have pt := fun x : α × α => sp_pt H x
  have W : ∀ {r : α}, 0 ≤ r → C1 * r ≤ (C1 + C2 + 1) * r ∧ C2 * r ≤ (C1 + C2 + 1) * r := fun {r} r0 => by
    have := mul_nn (lle c1) r0; have := mul_nn (lle c2) r0; grind
  have nb : ∀ t (x : α × α) c, Bd t 1 → Bd (ν t (sp x).1 (sp x).2 c) L := fun t x c ht => by
    obtain ⟨y, e⟩ := pt4 (pt x); rw [e _ (n.hg t)]; exact nm_le.1 (n.lip.bd t y) c
  refine ⟨{
    P := fun t x => P t (sp x).1 (sp x).2, ν := fun t x => ν t (sp x).1 (sp x).2, ρ := ρ, ε := e2, η := κ / 200, C := C1 + C2 + 1, ρ0 := r0, ρ1 := l2, ε0 := e20, ε1 := (by grind),
    η0 := h0, C1 := (by grind), P1 := (by rw [h.e1]; rfl), P0 := fun x c => h.e0 _ _ c, n1 := ?_, n0 := ?_, per := fun t x y ht e => ?_, low := ?_, up := ?_,
    slow := ?_, quad := ?_ }⟩
  · funext x; rw [n.eb 1 (Std.le_refl _)]; exact nf_sph (σ := 1) (by grind) (fun a b c => by rw [h.e1]; grind) (pt x)
  · funext x; rw [n.ea (-1) (Std.le_refl _)]; exact nf_sph (σ := -1) (by grind) (fun a b c => by rw [h.e0]; grind) (pt x)
  · exact ⟨Hg.eq (h.os t ht).point (pt x) (pt y) e, (n.hg t).eq (pt x) (pt y) e⟩
  · intro t b b' x y r ht hb hb' d f
    obtain ⟨a, b⟩ := low t b b' (sp x) (sp y) r ht (hb.mono (by grind)) (hb'.mono (by grind)) (pt x) (pt y) (Std.le_trans d l1) f
    have w := (W (Std.le_trans (ds_nn _ _) f)).1; exact ⟨Std.le_trans a w, b.mono w⟩
  · intro t b b' x y r ht hb hb' hr
    have a := up t b b' (sp x) (sp y) r ht hb hb' (pt x) (pt y) hr
    exact Std.le_trans a (W (show 0 ≤ ds (uv (sp x)) (uv (sp y)) + r by have := ds_nn (uv (sp x)) (uv (sp y)); have := hr.nonneg; grind)).2
  · intro e e0
    obtain ⟨a, a0, ha⟩ := F_tm H h n (half_pos' e0)
    obtain ⟨S, S0, ul⟩ := U_lip H; have sc := mul_nn S0 (lle c2)
    obtain ⟨b, b0, hb⟩ := small (show 0 ≤ (S + 1) * C2 + S by grind) (half_pos' e0)
    obtain ⟨d, d0, d1, d2⟩ := min2 a0 b0
    refine ⟨d, d0, fun t t' s s' x y ht ht' hs hs' hx hy q1 q2 q3 q4 => ?_⟩
    have u := ul x y d hx hy q3 q4
    have A := ha t t' s (sp x) ht ht' (q1.mono d1) hs (pt x)
    have B := up t' s s' (sp x) (sp y) d ht' hs hs' (pt x) (pt y) q2
    have T := ds_tri (Fs P ν t s (sp x)) (Fs P ν t' s (sp x)) (Fs P ν t' s' (sp y))
    have m := OrderedRing.mul_le_mul_of_nonneg_left (show ds (uv (sp x)) (uv (sp y)) + d ≤ (S + 1) * d by have : ds (uv (sp x)) (uv (sp y)) ≤ S * d := u; grind) (lle c2)
    have m' := OrderedRing.mul_le_mul_of_nonneg_left d2 (show 0 ≤ (S + 1) * C2 + S by grind); have := mul_nn S0 (lle d0); have := mul_nn sc (lle d0); have := mul_nn (lle c2) (lle d0)
    exact ⟨show ds (Fs P ν t s (sp x)) (Fs P ν t' s' (sp y)) ≤ e by grind, by grind⟩
  · intro t b1 b2 b3 b4 x1 x2 x3 x4 ht h1 h2 h3 h4 g1 g2 g3 g4 g5 g6 ⟨f1, f2, f3⟩
    have K : ∀ b b' x y, Bd b (4 * e2) → Bd b' (4 * e2) → ds (pF (fun t x => P t (sp x).1 (sp x).2) (fun t x => ν t (sp x).1 (sp x).2) t b x)
        (pF (fun t x => P t (sp x).1 (sp x).2) (fun t x => ν t (sp x).1 (sp x).2) t b' y) ≤ 100 * (κ / 200) → ds (P t (sp x).1 (sp x).2) (P t (sp y).1 (sp y).2) ≤ κ :=
      fun b b' x y hb hb' f => ds_le.2 fun c => by
        have f := ds_le.1 f c; unfold pF at f
        exact bdt ((f.add (hb.mul (nb t x c ht)).neg).add (hb'.mul (nb t y c ht))) (by grind) (show 100 * (κ / 200) + 4 * e2 * L + 4 * e2 * L ≤ κ by grind)
    refine quad t (fun | 0 => sp x1 | 1 => sp x2 | 2 => sp x3 | 3 => sp x4) ht (fun i => match i with | 0 | 1 | 2 | 3 => pt _)
      (by simp only [prs, List.forall_mem_cons]; exact ⟨g1, g2, g3, g4, g5, g6, nofun⟩) fun i => ?_
    match i with | 0 => rw [ds_self]; exact lle k0 | 1 => exact K _ _ _ _ h1 h2 f1 | 2 => exact K _ _ _ _ h1 h3 f2 | 3 => exact K _ _ _ _ h1 h4 f3
namespace Data
variable (D : Data α)
/-- the pushed surface -/
def F (t b : α) (x : α × α) : Vec α := pF D.P D.ν t b x
/-- the ends are concentric round spheres -/
theorem F_1 (b : α) (x : α × α) (c : Fin 3) : D.F 1 b x c = (1 + b) * U x c := by unfold F pF; rw [D.P1, D.n1]; grind
theorem F_0 (b : α) (x : α × α) (c : Fin 3) : D.F (-1) b x c = -((1 - b) * U x c) := by unfold F pF; rw [D.P0, D.n0]; grind
end Data
end Sheets
