/- The energy of the path on the six faces: it is the total over the four rectangles, it is the same at (p, q) and (p, -q), and it is 16π at (1, 0). -/
import Energy
import Half16
open Lean Lean.Grind Std Spec Geo
open Cert hiding dot
universe w
namespace Energy
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local instance] arA
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-! ## the surfaces on the faces -/
/-- the coordinates on rectangle k (for k = 0, 1 on the whole square, twice as large) and their determinant -/
def lx (k : Fin 4) (u : α) : J α := match k with | 0 | 1 => (bx u).sc 1 1 | 2 | 3 => (J.cst 1 + bx u).sc 1 1
def ly (k : Fin 4) (v : α) : J α := match k with | 0 | 1 => (by' v).sc 1 1 | 2 | 3 => by' v
def dz (k : Fin 4) : α := match k with | 0 | 1 => 1/4 | 2 | 3 => 1/2
/-- g and the density in these coordinates -/
def K (r p q : α) (k : Fin 4) (u v : α) : α := g (SP r p q k (lx k u).v (ly k v).v)
noncomputable def F (r p q : α) (k : Fin 4) (u v : α) : α := dz k * h (SP r p q k (lx k u).v (ly k v).v) pow52
/-- finds the jets of formulas in u and v -/
macro "jJ1" : tactic => `(tactic| repeat' (first
  | exact JD.cst _ | exact bxD (HasD.id _) | exact bxD (HasD.cst _ _) | exact byD (HasD.id _) | exact byD (HasD.cst _ _)
  | apply JD.add | apply JD.sub | apply JD.neg | apply JD.mul | apply JD.sc))
macro "jJ" : tactic => `(tactic| (constructor <;> with_reducible jJ1))
theorem path_neg (r p q : α) (a b : Co α) : Path r p q (neg a) b = rot 2 (Path r p q a b) := funext fun c => by
  rw [path_half]; match c with | 0 | 1 | 2 => simp only [rot, quart, Geo.turn]; grind
/-- the surface at (p, -q) at a/b is the surface at (p, q) at i/conj(a/b), turned -/
theorem path_mir (r p q : α) (c a b : Co α) {a' b' : Co α} (hc : c.re ≠ 0 ∨ c.im ≠ 0) (e1 : imul (conj b) = c * a') (e2 : conj a = c * b') :
    Path r p (-q) a' b' = rot 1 (Path r p q a b) := by
  rw [← path_depends_on_z r p (-q) c a' b' hc, ← e1, ← e2]; exact funext fun c => path_mirror r p q a b c
theorem path_mir' (r p q : α) (c a b : Co α) {a' b' : Co α} (hc : c.re ≠ 0 ∨ c.im ≠ 0) (e1 : imul (conj b) = c * neg a') (e2 : conj a = c * b') :
    Path r p (-q) a' b' = rot 3 (Path r p q a b) := by
  have := path_neg r p (-q) (neg a') b'
  rw [path_mir r p q c a b hc e1 e2, show neg (neg a') = a' by apply ce <;> simp only [neg] <;> grind] at this; exact this
/-- the rectangle that belongs to a face -/
def kof (i : Fin 6) : Fin 4 := match i with | 0 => 0 | 1 => 1 | 2 | 4 => 2 | 3 | 5 => 3
variable (H : Complete α) {r : α} (h3 : r ^ 2 = 3) (p q : α)
include H h3
theorem face_pos (i : Fin 6) (u v : α) : g (on (Path r p q) i u v) = dz (kof i) ^ 2 * K r p q (kof i) u v ∧ h (on (Path r p q) i u v) pow52 = F r p q (kof i) u v := by
  refine density_sub H h3 p q (kof i) (match i with | 4 | 5 => 2 | _ => 0) (X := fun u _ => lx (kof i) u) (Y := fun _ v => ly (kof i) v) (Box.all (fun u v => ?_) u v) ?_ (.inl ?_)
  · constructor
    · match i with | 0 | 1 | 2 | 3 | 4 | 5 => simp only [kof, lx, ly]; constructor <;> jJ
    · match i with
      | 0 | 1 | 2 | 3 => show _ = Path r p q _ _; congr 1 <;> apply ce <;> simp only [face, kof, za, zb, lx, ly, bx, by'] <;> jets <;> grind
      | 4 | 5 => refine Eq.trans ?_ (path_neg ..); congr 1 <;> apply ce <;> simp only [face, kof, za, zb, lx, ly, bx, by', neg] <;> jets <;> grind
  · match i with | 0 | 1 | 2 | 3 | 4 | 5 => simp only [kof, dz]; grind
  · match i with | 0 | 1 | 2 | 3 | 4 | 5 => simp only [kof, dz, lx, ly, bx, by']; jets; try grind
/-- on the faces 0 and 1, z and -z give the same density -/
theorem K_even (k : Fin 4) (hk : k = 0 ∨ k = 1) (u v : α) : K r p q k (-u) (-v) = K r p q k u v ∧ F r p q k (-u) (-v) = F r p q k u v := by
  refine (fun ⟨a, b⟩ => ?_) (density_sub H h3 p q k 2 (P := fun u v => Path r p q (za k (1/2 * -u) (1/2 * -v)) (zb k (1/2 * -u) (1/2 * -v))) (X := fun u _ => lx k u) (Y := fun _ v => ly k v) (u := u) (v := v) (D := 1/4)
    (Box.all (fun u v => ?_) u v) (by grind) (.inl ?_))
  · constructor
    · rcases hk with rfl | rfl <;> simp only [lx, ly] <;> constructor <;> jJ
    · rcases hk with rfl | rfl
      · refine Eq.trans ?_ (path_neg ..); congr 1 <;> apply ce <;> simp only [za, zb, lx, ly, bx, by', neg] <;> jets <;> grind
      · refine Eq.trans ?_ (path_neg ..); rw [← path_depends_on_z r p q ⟨-1, 0⟩ (za _ _ _) _ (by grind)]; congr 1 <;> apply ce <;> simp only [za, zb, lx, ly, bx, by', neg, mre, mim] <;> jets <;> grind
  · rcases hk with rfl | rfl <;> simp only [lx, ly, bx, by'] <;> jets <;> try grind
  · refine (fun ⟨c, d⟩ => ?_) (density_sub H h3 p q k 0 (P := fun u v => Path r p q (za k (1/2 * -u) (1/2 * -v)) (zb k (1/2 * -u) (1/2 * -v))) (X := fun u _ => (-bx u).sc 1 1) (Y := fun _ v => (-by' v).sc 1 1) (u := u) (v := v) (D := 1/4)
      (Box.all (fun u v => ?_) u v) (by grind) (.inl ?_))
    · refine ⟨⟨by jJ, by jJ⟩, ?_⟩
      dsimp only [rot]; congr 1 <;> congr 1 <;> simp only [bx, by'] <;> jets <;> grind
    · simp only [bx, by']; jets; try grind
    · rw [a] at c; rw [b] at d
      have e1 : (lx k (-u)).v = ((-bx u).sc 1 1).v := by rcases hk with rfl | rfl <;> simp only [lx, bx] <;> jets <;> grind
      have e2 : (ly k (-v)).v = ((-by' v).sc 1 1).v := by rcases hk with rfl | rfl <;> simp only [ly, by'] <;> jets <;> grind
      unfold K F; rw [e1, e2]; exact ⟨by grind, by grind⟩
/-- no crease at any point of the faces -/
def Pos (r p q : α) : Prop := ∀ k u v, Bd u 1 → Bd v 1 → 0 < K r p q k u v
/-! ## negative times: z ↦ i/conj z exchanges the faces 0 and 1, and goes from one of the other faces to the next, turning u around -/
/-- the smooth function X(u, v) with q(X) q(u) = 1 + v² -/
def ej (v : α) : J α := (J.cst 1 + by' v * by' v).sc 1 2
def Qj (u v : α) : J α := J.cst 1 + bx u + (J.cst 1 - bx u) * ej v
def Xj (u v : α) : J α := (ej v * (J.cst 1 - bx u)).div (Qj u v) (rI (Qj u v))
def ph (u v : α) : α := 2 * (Xj u v).v - 1
def dm (u v : α) : α := (1 + v ^ 2) * ((Qj u v).v⁻¹ * (Qj u v).v⁻¹)
omit H h3 in
theorem Q_pos {u v a b : α} (hu : Bd u 1) (hv : Bd v 1) (a1 : -(1/8) < a) (a2 : a < 1/8) (b1 : -(1/8) < b) (b2 : b < 1/8) : 0 < (Qj (u + a) (v + b)).v := by
  have V : Bd (v + b) (9/8) := by constructor <;> grind [Bd]
  have U : Bd (u + a) (9/8) := by constructor <;> grind [Bd]
  have V := (V.mul V).2; generalize u + a = u at *; generalize v + b = v at *; have := sqs v
  have := mul_nn (show 0 ≤ u + 9/8 by grind [Bd]) (show 0 ≤ 1 - (1 + v*v)/4 by grind)
  simp only [Qj, ej, bx, by']; jets; grind
omit H h3 in
theorem Xj_v {u v : α} (h1 : 0 < (Qj u v).v) : let I := (Qj u v).v⁻¹; (Xj u v).x = -(1/2 * dm u v) ∧
    (Xj u v).v = (1 + v ^ 2) / 4 * I * (1 - u) ∧ 1 - (Xj u v).v = I * (1 + u) ∧ I * (1 + u + (1 - u) * (1 + v ^ 2) / 4) = 1 := by
  have i := inv1 h1
  unfold Xj dm rI; dsimp only
  generalize (Qj u v).v⁻¹ = I at *
  simp only [Qj, ej, bx, by'] at *; revert i h1; jets; intros; and_intros <;> grind
omit H h3 in
theorem Q0 {u v : α} (hu : Bd u 1) (hv : Bd v 1) : 0 < (Qj u v).v := by
  have z : (0:α) < 1/8 := by grind
  have := Q_pos hu hv (a := 0) (b := 0) (by grind) z (by grind) z; rwa [show u + 0 = u by grind, show v + 0 = v by grind] at this
omit H h3 in
theorem ph_end {v : α} (hv : Bd v 1) : ph (-1) v = 1 ∧ ph 1 v = -1 := by
  obtain ⟨_, _, x, _⟩ := Xj_v (Q0 (u := -1) ⟨by grind, by grind⟩ hv); obtain ⟨_, y, _, _⟩ := Xj_v (Q0 (u := 1) ⟨by grind, by grind⟩ hv)
  unfold ph; constructor <;> grind
omit H h3 in
theorem ph_eq (u v : α) : ph u v = 2 * ((1 + v ^ 2) * (1/4) * (1 - u) * (Qj u v).v⁻¹) - 1 := by
  unfold ph Xj rI; simp only [ej, bx, by']; jets; grind
omit H h3 in
theorem ph_ok {u v : α} (hu : Bd u 1) (hv : Bd v 1) (q : 0 < (Qj u v).v) : Bd (ph u v) 1 := by
  have i := lle (inv_pos q); obtain ⟨_, x, y, _⟩ := Xj_v q; unfold ph
  generalize (Qj u v).v⁻¹ = I at *; generalize (Xj u v).v = X at *
  have := mul_nn i (show 0 ≤ 1 + u by grind [Bd]); have := mul_nn (mul_nn (show 0 ≤ (1 + v^2)/4 by have := sqs v; grind) i) (show 0 ≤ 1 - u by grind [Bd])
  rw [← x] at this; clear q x hv; constructor <;> grind
omit H h3 in
theorem Xj_jet {u v : α} (h : 0 < (Qj u v).v) : Jet Xj u v := by
  have h : (Qj u v).v ≠ 0 := by grind
  constructor <;> refine JD.div ?_ ?_ h <;> first | (unfold ej; jJ1; done) | (unfold Qj ej; jJ1)
omit H h3 in
theorem dm_pos {u v : α} (hu : Bd u 1) (hv : Bd v 1) : 0 < dm u v := by
  have := inv_pos (Q0 hu hv); exact OrderedRing.mul_pos (by have := sqs v; grind) (OrderedRing.mul_pos this this)
omit H h3 in
theorem Xq {u v : α} (h : 0 < (Qj u v).v) : (1 + u + (1 - u) * (1 + v ^ 2) / 4) * (Qj u v).v⁻¹ = 1 ∧
    2 * (Xj u v).v + (1 - (Xj u v).v) * (1 + v ^ 2) / 2 = (1 + v ^ 2) * (Qj u v).v⁻¹ ∧ (Qj u v).v⁻¹ ≠ 0 := by
  obtain ⟨_, a, b, c⟩ := Xj_v h; have := inv_pos h; exact ⟨by grind, by rw [b, a]; grind, by grind⟩
/-- identities of complex numbers for the maps between the faces -/
macro "cc" : tactic => `(tactic| (apply ce <;> simp only [face, za, zb, imul, conj, neg, mre, mim, bx, by'] <;> jets <;> grind))
/-- the same for the faces 2 to 5 -/
macro "cq" h:term:max u:term:max v:term:max : tactic => `(tactic| (obtain ⟨a, b, c⟩ := Xq $h; generalize (Qj $u $v).v⁻¹ = I at *; generalize (Xj $u $v).v = X at *; apply ce <;>
  simp only [face, za, zb, imul, conj, neg, mre, mim] <;> grind))
/-- the point z' of a face and the point X + iv of the next rectangle: z' = i/conj z, or minus that -/
theorem face_neg (i : Fin 6) {u v : α} (hu : Bd u 1) (hv : Bd v 1) : (Pos r p q → 0 < g (on (Path r p (-q)) i u v)) ∧ h (on (Path r p (-q)) i u v) pow52 = match i with
    | 0 => F r p q 1 v u | 1 => F r p q 0 (-v) (-u) | 2 | 4 => dm u v * F r p q 3 (ph u v) v | 3 | 5 => dm u v * F r p q 2 (ph u v) v := by
  have o := OrderedRing.zero_lt_one (R := α)
  -- faces 0 and 1
  have A : ∀ (i : Fin 6) (k : Fin 4) (X Y : α → α → J α), (∀ u v, Jet X u v ∧ Jet Y u v) →
      (∀ u v, Path r p (-q) (face i u v).1 (face i u v).2 = rot 1 (Path r p q (za k (X u v).v (Y u v).v) (zb k (X u v).v (Y u v).v))) →
      -(1/4) = (X u v).x * (Y u v).y - (X u v).y * (Y u v).x → _ := fun i k X Y a b c =>
    density_sub H h3 p q k 1 (P := fun u v => Path r p (-q) (face i u v).1 (face i u v).2) (u := u) (v := v) (Box.all (fun u v => ⟨a u v, b u v⟩) u v) (D := 1/4) (by grind) (.inr c)
  -- the others, next to rectangle k
  have B : ∀ (i : Fin 6) (k : Fin 4) (n : Nat), (∀ u v, 0 < (Qj u v).v → Path r p (-q) (face i u v).1 (face i u v).2 = rot n (Path r p q (za k (Xj u v).v v) (zb k (Xj u v).v v))) → _ := fun i k n a =>
    density_sub H h3 p q k n (P := fun u v => Path r p (-q) (face i u v).1 (face i u v).2) (X := Xj) (Y := fun _ v => by' v) (u := u) (v := v) (D := 1/2 * dm u v)
      ⟨1/8, by grind, fun s t s1 s2 t1 t2 => by
        have q := Q_pos hu hv s1 s2 t1 t2
        exact ⟨⟨Xj_jet q, by jJ⟩, a _ _ q⟩⟩
      (OrderedRing.mul_pos (by grind) (dm_pos hu hv)) (.inr (by rw [(Xj_v (Q0 hu hv)).1]; simp only [by']; jets; try grind))
  have D := dm_pos hu hv
  have E : ∀ k, k = 2 ∨ k = 3 → (lx k (ph u v)).v = (Xj u v).v ∧ (ly k v).v = v ∧ dz k = (1/2 : α) := fun k hk => by
    rcases hk with rfl | rfl <;> simp only [lx, ly, dz, bx, by', ph] <;> jets <;> grind
  have B' : ∀ (i : Fin 6) (k : Fin 4) (n : Nat) (hk : k = 2 ∨ k = 3), (∀ u v, 0 < (Qj u v).v → Path r p (-q) (face i u v).1 (face i u v).2 =
      rot n (Path r p q (za k (Xj u v).v v) (zb k (Xj u v).v v))) → (Pos r p q → 0 < g (on (Path r p (-q)) i u v)) ∧ h (on (Path r p (-q)) i u v) pow52 = dm u v * F r p q k (ph u v) v :=
    fun i k n hk a => by
      obtain ⟨a, b⟩ := B i k n a; obtain ⟨e1, e2, e3⟩ := E k hk
      refine ⟨fun P => ?_, ?_⟩
      · have := P k _ _ (ph_ok hu hv (Q0 hu hv)) hv; unfold K at this; rw [e1, e2] at this
        exact a ▸ OrderedRing.mul_pos (pow_ps (OrderedRing.mul_pos (by grind) D) 2) this
      · refine b.trans ?_; unfold F; rw [e1, e2, e3]; dsimp only [by']; grind
  match i with
  | 0 =>
    obtain ⟨a, b⟩ := A 0 1 (fun _ v => (by' v).sc 1 1) (fun u _ => (bx u).sc 1 1) (fun _ _ => ⟨by jJ, by jJ⟩)
      (fun u v => path_mir r p q ⟨1, 0⟩ _ _ (by grind) (by cc) (by cc)) (by simp only [bx, by']; jets; try grind)
    exact ⟨fun P => a ▸ OrderedRing.mul_pos (pow_ps (by grind) 2) (P 1 v u hv hu), b⟩
  | 1 =>
    obtain ⟨a, b⟩ := A 1 0 (fun _ v => (-by' v).sc 1 1) (fun u _ => (-bx u).sc 1 1) (fun _ _ => ⟨by jJ, by jJ⟩)
      (fun u v => path_mir r p q ⟨0, 1⟩ _ _ (by grind) (by cc) (by cc)) (by simp only [bx, by']; jets; try grind)
    exact ⟨fun P => a ▸ OrderedRing.mul_pos (pow_ps (by grind) 2) (P 0 (-v) (-u) hv.neg hu.neg), b⟩
  | 2 => exact B' 2 3 3 (.inr rfl) fun u v h => path_mir' r p q ⟨v * (Qj u v).v⁻¹, -(Qj u v).v⁻¹⟩ _ _ (by have := (Xq h).2.2; grind) (by cq h u v) (by cq h u v)
  | 3 => exact B' 3 2 1 (.inl rfl) fun u v h => path_mir r p q ⟨(Qj u v).v⁻¹, v * (Qj u v).v⁻¹⟩ _ _ (by have := (Xq h).2.2; grind) (by cq h u v) (by cq h u v)
  | 4 => exact B' 4 3 1 (.inr rfl) fun u v h => path_mir r p q ⟨v * (Qj u v).v⁻¹, -(Qj u v).v⁻¹⟩ _ _ (by have := (Xq h).2.2; grind) (by cq h u v) (by cq h u v)
  | 5 => exact B' 5 2 3 (.inl rfl) fun u v h => path_mir' r p q ⟨(Qj u v).v⁻¹, v * (Qj u v).v⁻¹⟩ _ _ (by have := (Xq h).2.2; grind) (by cq h u v) (by cq h u v)
/-! ## the halfway surface -/
def Tj (u v : α) : J α := (J.cst 1).sc 1 1 + ((J.cst 1 + bx u) * (((J.cst 1).sc 2 0).div (J.cst 1 + by' v * by' v) (rI (J.cst 1 + by' v * by' v)) - (J.cst 1).sc 1 1)).sc 1 1
omit H h3 in
theorem Tj_v (u v : α) : (Tj u v).v = Half.T u v ∧ (Tj u v).x = 1/2 * Half.wd v ∧ Half.T u v * (1 + v ^ 2) = 1 + u + (1 - u) * (1 + v ^ 2) / 4 := by
  have i := inv1 (show 0 < 1 + v ^ 2 by have := sqs v; grind)
  have e : 1 + v * v = 1 + v ^ 2 := by grind
  refine ⟨?_, ?_, by unfold Half.T Half.wd Half.iv; grind⟩
  · unfold Tj Half.T Half.wd Half.iv rI; simp only [bx, by']; jets; rw [e]; clear e; generalize (1 + v ^ 2)⁻¹ = I at *; grind
  · unfold Tj Half.wd Half.iv rI; simp only [bx, by']; jets; rw [e]; clear e; generalize (1 + v ^ 2)⁻¹ = I at *; grind
omit H h3 in
/-- q/(1 - iv) = T(1 + iv), and the same times i -/
theorem T_eq (r : α) {T v q : α} (e : T * (1 + v ^ 2) = q) : Path r 1 0 ⟨q, 0⟩ ⟨1, -v⟩ = Path r 1 0 ⟨T, T * v⟩ ⟨1, 0⟩ ∧ Path r 1 0 ⟨0, q⟩ ⟨1, -v⟩ = Path r 1 0 ⟨-(T * v), T⟩ ⟨1, 0⟩ := by
  constructor <;> rw [← path_depends_on_z r 1 0 ⟨1, -v⟩ (⟨_, _⟩ : Co α) ⟨1, 0⟩ (by grind), ← e] <;> congr 1 <;> apply ce <;> simp only [mre, mim] <;> grind
omit H h3 in
theorem T_pos {u v : α} (hu : Bd u 1) (hv : Bd v 1) : 0 < Half.T u v ∧ 0 < Half.wd v := by
  have p : 0 < 1 + v ^ 2 := by have := sqs v; grind
  have i := inv1 p; have ip := inv_pos p; have V := (hv.mul hv).2
  have w : 0 < Half.wd v := by
    unfold Half.wd Half.iv; have := OrderedRing.mul_pos ip (show 0 < 4 - (1 + v ^ 2) by grind); grind
  have := mul_nn (lle w) (show 0 ≤ 1 + u by grind [Bd])
  exact ⟨by unfold Half.T; grind, w⟩
omit H h3 in
theorem Tj_jet (u v : α) : Jet Tj u v := by
  have h : (J.cst 1 + by' v * by' v : J α).v ≠ 0 := by have := sqs v; simp only [by']; jets; grind
  constructor <;> unfold Tj <;> with_reducible jJ1 <;> refine JD.div ?_ ?_ h <;> with_reducible jJ1
omit H h3 in
/-- C(iz) is C(z) with √3 changed to -√3 -/
theorem Lap_turn (r x y : α) : Half.Lap r (-y) x = Half.Lap (-r) x y := by
  have : (Half.Cn r (-y) x).v = (Half.Cn (-r) x y).v ∧ (Half.Cn r (-y) x).x = -(Half.Cn (-r) x y).y ∧ (Half.Cn r (-y) x).y = (Half.Cn (-r) x y).x ∧
      (Half.Cn r (-y) x).xx = (Half.Cn (-r) x y).yy ∧ (Half.Cn r (-y) x).yy = (Half.Cn (-r) x y).xx := by
    simp only [Half.Cn, Half.nz, ch, bx, by']; jets; and_intros <;> grind (ringSteps := 10000000)
  obtain ⟨a, b, c, d, e⟩ := this; unfold Half.Lap; rw [a, b, c, d, e]; congr 1; grind
omit H in
theorem h0_eq (H : Complete α) (x y : α) : h (SP r 1 0 0 x y) pow52 = Half.Lap r x y := (Half.density r x y h3 pow52 (pow52_ok H)).2
omit H h3 in
theorem Tdet (t : J α) (v : α) : t.x * t.v = t.x * (t * by' v).y - t.y * (t * by' v).x ∧ t.x * t.v = (-(t * by' v)).x * t.y - (-(t * by' v)).y * t.x := by
  simp only [by']; jets; constructor <;> grind
theorem face_half (i : Fin 6) {u v : α} (hu : Bd u 1) (hv : Bd v 1) : h (on (Path r 1 0) i u v) pow52 =
    let I := fun r => 1/2 * Half.wd v * Half.T u v * Half.Lap r (Half.T u v) (Half.T u v * v)
    match i with | 0 => 1/4 * Half.Lap r (1/2 * u) (1/2 * v) | 1 => F r 1 0 1 u v | 2 | 4 => I r | 3 | 5 => I (-r) := by
  obtain ⟨T0, w0⟩ := T_pos hu hv; obtain ⟨e1, e2, _⟩ := Tj_v u v
  have B : ∀ (i : Fin 6) (n : Nat) (X Y : α → α → J α), (∀ u v, (Jet X u v ∧ Jet Y u v) ∧ Path r 1 0 (face i u v).1 (face i u v).2 = rot n (Path r 1 0 (za 0 (X u v).v (Y u v).v) (zb 0 (X u v).v (Y u v).v))) →
      1/2 * Half.wd v * Half.T u v = (X u v).x * (Y u v).y - (X u v).y * (Y u v).x → h (on (Path r 1 0) i u v) pow52 = 1/2 * Half.wd v * Half.T u v * Half.Lap r (X u v).v (Y u v).v :=
    fun i n X Y a b => by
      rw [← h0_eq h3 H]
      exact (density_sub H h3 1 0 0 n (P := fun u v => Path r 1 0 (face i u v).1 (face i u v).2) (Box.all a u v) (OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) w0) T0) (.inl b)).2
  have Y : ∀ u v : α, Jet (fun u v => Tj u v * by' v) u v := fun u v => ⟨(Tj_jet u v).1.mul (byD (.cst v u)), (Tj_jet u v).2.mul (byD (.id v))⟩
  have C2 := B 2 0 Tj (fun u v => Tj u v * by' v) (fun u v => ⟨⟨Tj_jet u v, Y u v⟩, by
    obtain ⟨a, _, b⟩ := Tj_v u v; refine (T_eq r b).1.trans ?_; rw [← a]; rfl⟩) (by rw [← e1, ← e2]; exact (Tdet _ v).1)
  have C3 := B 3 0 (fun u v => -(Tj u v * by' v)) Tj (fun u v => ⟨⟨⟨(Y u v).1.neg, (Y u v).2.neg⟩, Tj_jet u v⟩, by
    obtain ⟨a, _, b⟩ := Tj_v u v; refine (T_eq r b).2.trans ?_; rw [← a]; rfl⟩) (by rw [← e1, ← e2]; exact (Tdet _ v).2)
  have E : (Tj u v * by' v).v = Half.T u v * v := by rw [← e1]; rfl
  have E' : (-(Tj u v * by' v)).v = -(Half.T u v * v) := by rw [← E]; rfl
  rw [E, e1] at C2; rw [E', e1, Lap_turn] at C3
  have p := fun i => (face_pos H h3 1 0 i u v).2
  match i with
  | 0 => refine (p 0).trans ?_; unfold F; dsimp only [kof]; rw [h0_eq h3 H]; simp only [dz, lx, ly, bx, by']; jets; clear B C2 C3 E E' e1 e2 p Y; congr 2 <;> grind
  | 1 => exact p 1
  | 2 => exact C2
  | 3 => exact C3
  | 4 => exact (p 4).trans ((p 2).symm.trans C2)
  | 5 => exact (p 5).trans ((p 3).symm.trans C3)
/-! ## the energy -/
omit H h3 in
/-- a function of the square after a map of the square to itself -/
theorem Sq.comp {f φ : α → α → α} (h : Sq f) (k : Sq φ) (b : ∀ u v, Bd u 1 → Bd v 1 → Bd (φ u v) 1) : Sq fun u v => f (φ u v) v := by
  refine Near.both (P := fun _ => Sq fun u v => f (φ u v) v) h k fun δ K K' d0 ⟨a, h⟩ ⟨b', k⟩ => ⟨δ, K * (1 + K'), d0, mul_nn a (by grind), fun p q r t => ?_⟩
  have r0 := t.d1.nonneg; have := mul_nn a b'; have := mul_nn b' r0
  have ⟨x, y, z⟩ := h (p.1, φ p.2.1 p.2.2, p.2.2) (q.1, φ q.2.1 q.2.2, q.2.2) ((1 + K') * r) ⟨t.p1, b _ _ t.p2 t.p3, t.p3, t.q1, b _ _ t.q2 t.q3, t.q3,
    t.d1.mono (by grind), (k p q r t).2.2.mono (by grind), t.d3.mono (by grind)⟩
  exact ⟨x.mono (by grind), y.mono (by grind), z.mono (by grind)⟩
omit H h3 in
theorem int2_congr {f f' : α → α → α} (e : ∀ u v, Bd u 1 → Bd v 1 → f u v = f' u v) : integral2 f = integral2 f' :=
  int_congr fun u a b => int_congr fun v c d => e u v ⟨a, b⟩ ⟨c, d⟩
theorem energy_pos : energy (Path r p q) = integral2 (F r p q 0) + integral2 (F r p q 1) + 2 * (integral2 (F r p q 2) + integral2 (F r p q 3)) := by
  have e : ∀ i, part (Path r p q) i = integral2 (F r p q (kof i)) := fun i => int2_congr fun u v _ _ => (face_pos H h3 p q i u v).2
  unfold energy; simp only [e, kof]; grind
omit h3 in
/-- the substitution u ↦ ph u v -/
theorem int2_ph {f : α → α → α} (sq : Sq f) : integral2 (fun u v => dm u v * f (ph u v) v) = integral2 f := by
  have x := fun {u v : α} (a : Bd u 1) (b : Bd v 1) => Xj_v (Q0 a b)
  have b := fun (u v : α) (a : Bd u 1) (b : Bd v 1) => ph_ok a b (Q0 a b)
  have nQ : Near 0 fun p : X3 α => (Qj p.2.1 p.2.2).v := by simp only [Qj, ej, bx, by']; jets; near
  have iQ := nQ.inv H fun u v a b => Q0 a b
  have np : Sq (ph (α := α)) := by unfold Sq; simp only [ph_eq]; near
  refine int2_sub H sq (Near.mul (by unfold dm; near) (Sq.comp sq np b)) (fun v hv => ?_) fun u v hu hv => ⟨b u v hu hv, ?_⟩
  · exact ph_end hv
  · have X := (Xj_jet (Q0 hu hv)).1
    exact ((X.v.smul 2).sub (.cst 1 u)).congr (fun _ => rfl) (by rw [(x hu hv).1]; clear x b iQ np X; grind)
/-- the energy at (p, -q) is the energy at (p, q) -/
theorem energy_neg (sq : ∀ k, Sq (F r p q k)) : energy (Path r p (-q)) = energy (Path r p q) := by
  have e := fun i => (show part (Path r p (-q)) i = _ from int2_congr fun u v a b => (face_neg H h3 p q i a b).2)
  have s := fun k => int2_ph H (sq k)
  rw [energy_pos H h3 p q]; unfold energy; rw [e, e, e, e, e, e]; dsimp only
  rw [s, s, int2_swap H (sq 1), int2_refl H (f := fun u v => F r p q 0 v u) (sq 0).swap, int2_swap H (sq 0)]; clear e s; grind
theorem energy_half (sq : Sq (F r 1 0 0)) : energy (Path r 1 0) = 16 * pi := by
  have e := fun i => (show part (Path r 1 0) i = _ from int2_congr fun u v a b => face_half H h3 i a b)
  have one : part (Path r 1 0) 1 = part (Path r 1 0) 0 := by
    have n := fun u v (a : Bd u 1) (b : Bd v 1) => (face_neg H h3 1 0 1 a b).2
    rw [show -(0:α) = 0 by grind] at n
    unfold part; rw [int2_congr n, int2_congr fun u v _ _ => (face_pos H h3 1 0 0 u v).2]; dsimp only [kof]
    rw [int2_refl H (f := fun u v => F r 1 0 0 v u) sq.swap, int2_swap H sq]
  unfold energy; rw [one, e, e, e, e, e]; have := Half.half16 H h3; dsimp only at *; grind
/-- the energy is the total over the four rectangles -/
theorem energy_total (sq : ∀ k, Sq (F r p q k)) : energy (Path r p q) = total fun k x y => h (SP r p q k x y) pow52 := by
  rw [energy_pos H h3 p q, ← int2_half H (sq 0) fun u v => (K_even H h3 p q 0 (.inl rfl) u v).2, ← int2_half H (sq 1) fun u v => (K_even H h3 p q 1 (.inr rfl) u v).2]
  have m := fun c {f : α → α → α} (h : Sq f) => ((rules H).smul c f h).2
  have a : ∀ k, k = 0 ∨ k = 1 → integral2 (pull k fun x y => h (SP r p q k x y) pow52) = 4 * integral2 fun u v => F r p q k ((1 + u) / 2) v := fun k hk => by
    rw [← m 4 (Sq.comp (sq k) (φ := fun u _ => (1 + u) / 2) (by simp only [Field.div_eq_mul_inv]; unfold Sq; near) fun u v a _ => by constructor <;> grind [Bd])]
    congr; funext u v
    rcases hk with rfl | rfl <;> simp only [pull, F, dz, lx, ly, bx, by', cx, hx, hy] <;> jets <;> rw [show ∀ x : α, 4 * (1/4 * x) = x by intros; grind] <;> congr 2 <;> grind
  have b : ∀ k, k = 2 ∨ k = 3 → integral2 (pull k fun x y => h (SP r p q k x y) pow52) = 2 * integral2 (F r p q k) := fun k hk => by
    rw [← m 2 (sq k)]
    congr; funext u v
    rcases hk with rfl | rfl <;> simp only [pull, F, dz, lx, ly, bx, by', cx, hx, hy] <;> jets <;> rw [show ∀ x : α, 2 * (1/2 * x) = x by intros; grind] <;> congr 2 <;> grind
  unfold total; rw [a 0 (.inl rfl), a 1 (.inr rfl), b 2 (.inl rfl), b 3 (.inr rfl)]; simp only [hx, hy]; grind
/-! ## what the check of the four rectangles gives -/
omit h3 in
/-- the densities are bounded with the Lipschitz condition -/
theorem F_sq (j : Nat) (s : α) (P : Pos r (if j = 1 then s else 1) (if j = 1 then 1 else s)) (k : Fin 4) (h3 : r ^ 2 = 3) :
    Sq (F r (if j = 1 then s else 1) (if j = 1 then 1 else s) k) := by
  have X : Near s (fun p : X3 α => (lx k p.2.1).v) ∧ Near s fun p : X3 α => (ly k p.2.2).v := by
    match k with | 0 | 1 | 2 | 3 => constructor <;> simp only [lx, ly, bx, by'] <;> (try jets) <;> near
  have := ((Near.cst (dz k)).mul (((Wx_near H h3 X.1 X.2 k fun u v a b => ⟨C_ne h3 k _ _, P k u v a b⟩).2 (pow52_ok H) 0).mul (.cst (1/4)))).sq
  refine cast (congrArg Sq (funext fun u => funext fun v => ?_)) this
  unfold F; rw [h_eq]; dsimp only; grind
/-- no crease on the four rectangles: no crease on the faces -/
theorem all_pos {j : Nat} {s : α} (imm : Imm r j s) : Pos r (if j = 1 then s else 1) (if j = 1 then 1 else s) := by
  intro k u v hu hv
  have R : ∀ u, 0 ≤ u → Bd u 1 → k = 0 ∨ k = 1 → ∀ v, Bd v 1 → 0 < K r _ _ k u v := fun u u0 hu hk v hv => (imm k _ _ (by
    rcases hk with rfl | rfl <;> simp only [InRect, cx, hx, hy, lx, ly, bx, by'] <;> jets <;> grind [Bd])).2
  match k with
  | 0 | 1 =>
    by_cases c : 0 ≤ u
    · exact R u c hu (by simp) v hv
    · have := R (-u) (by grind) hu.neg (by simp) (-v) hv.neg; rwa [(K_even H h3 _ _ _ (by simp) u v).1] at this
  | 2 | 3 => exact (imm _ _ _ (by simp only [InRect, cx, hx, hy, lx, ly, bx, by']; jets; grind [Bd])).2
/-- a surface of the path without a crease on the four rectangles has none on the faces, and the same holds at -s -/
theorem all_faces {j : Nat} {s : α} (imm : Imm r j s) : let p := if j = 1 then s else 1; let q := if j = 1 then 1 else s;
    (Immersed (Path r p q) ∧ Immersed (Path r p (-q))) ∧ energy (Path r p q) = (total fun k x y => h (pj r j k s x y) pow52) ∧ energy (Path r p (-q)) = energy (Path r p q) := by
  intro p q
  have P : Pos r p q := all_pos H h3 imm
  have sq := fun k => F_sq H j s P k h3
  refine ⟨⟨fun i u v a b c d => ?_, fun i u v a b c d => (face_neg H h3 p q i ⟨a, b⟩ ⟨c, d⟩).1 P⟩, energy_total H h3 p q sq, energy_neg H h3 p q sq⟩
  rw [(face_pos H h3 p q i u v).1]
  exact OrderedRing.mul_pos (pow_ps (by match i with | 0 | 1 | 2 | 3 | 4 | 5 => simp only [kof, dz]; grind) 2) (P _ u v ⟨a, b⟩ ⟨c, d⟩)
end Energy
