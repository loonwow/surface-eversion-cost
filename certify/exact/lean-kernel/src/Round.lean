/- The round sphere at the end of the path costs 4π. Its density is Δ log(1 + x² + y²), and the divergence theorem on the faces gives the integral. -/
import Faces
open Lean Lean.Grind Std Spec Geo
open Cert hiding dot
universe w
namespace Energy
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local instance] arA
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- 1/(1 + x² + y²) -/
def rd (x y : α) : α := (1 + x ^ 2 + y ^ 2)⁻¹
theorem rd_pos (x y : α) : 0 < 1 + x ^ 2 + y ^ 2 := by have := sqs x; have := sqs y; have := OrderedRing.zero_lt_one (R := α); grind
theorem rd_inv (x y : α) : (1 + x ^ 2 + y ^ 2) * rd x y = 1 := inv1 (rd_pos x y)
theorem rd_neg (x y : α) : rd (-x) y = rd y x := by unfold rd; congr 1; grind
/-- the last of the four surfaces is the round sphere (Y, X, -Z) -/
theorem lj_U3 (k : Nat) (x y : α) (c : Fin 3) : lj (c.val + 6) k x y = let q := quot (me k x y); pc c (q.2.1, q.1, -q.2.2) := by
  unfold lj; generalize quot (me k x y) = q; obtain ⟨⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩⟩ := q
  match c with
  | 0 | 1 | 2 =>
    simp only [corrM, pc, List.getD_cons_zero, List.getD_cons_succ, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd,
      monos, linJ, linD, J.d5, lin, lin0, ath, List.map, cond, decide, Int.reduceEq, Int.reduceNeg]
    jets; try simp only [Ring.intCast_neg, Ring.intCast_ofNat]
    congr 1 <;> grind
/-- the coordinates on the rectangles 0 and 1: with I = 1/(1 + x² + y²) they are 2xI, 2yI, (1 - x² - y²)I, or 2xI, -2yI, -(1 - x² - y²)I -/
theorem round_h (H : Complete α) (r : α) {k : Fin 4} (hk : k = 0 ∨ k = 1) (x y : α) : h (SP r 0 1 k x y) pow52 = 4 * (rd x y * rd x y) := by
  have i := rd_inv x y
  have i0 : 0 < rd x y := inv_pos (rd_pos x y)
  have c : ∀ a b c d : α, cub3 0 1 a b c d = d := by intros; unfold cub3; grind
  have R := Geo.rt_sq (pow52_ok H) (OrderedRing.mul_pos (show (0:α) < 4 by grind) (OrderedRing.mul_pos i0 i0))
  have D : rI (me k.val x y).2 = rd x y := by
    unfold rI rd; congr 1
    rcases hk with rfl | rfl <;> simp only [me, ch, bx, by', Fin.isValue, Fin.val_zero, Fin.val_one] <;> jets <;> grind
  have X : g (SP r 0 1 k x y) = (4 * (rd x y * rd x y)) ^ 2 ∧ M (SP r 0 1 k x y) ^ 2 = (128 * rd x y ^ 6) ^ 2 := by
    have E : E1 (SP r 0 1 k x y) = 4 * (rd x y * rd x y) ∧ G1 (SP r 0 1 k x y) = 4 * (rd x y * rd x y) ∧ F1 (SP r 0 1 k x y) = 0 ∧
        dot (SP r 0 1 k x y).xx (normal (SP r 0 1 k x y)) = dot (SP r 0 1 k x y).yy (normal (SP r 0 1 k x y)) ∧
        dot (SP r 0 1 k x y).xx (normal (SP r 0 1 k x y)) ^ 2 = (16 * rd x y ^ 4) ^ 2 := by
      simp only [E1, F1, G1, normal, SP, SJ, totJ, c, lj_U3, quot, D]; generalize rd x y = I at *; clear D R i0 c
      rcases hk with rfl | rfl <;> simp only [me, ch, bx, by', Fin.isValue, Fin.val_zero, Fin.val_one, Spec.dot, pc, cross] <;> jets <;> and_intros <;> grind (ringSteps := 10000000)
    obtain ⟨e, f, j, l, m⟩ := E
    unfold g M; rw [e, f, j, ← l]; generalize dot (SP r 0 1 k x y).xx _ = t at *; clear D R i0 c e f j l; constructor <;> grind
  unfold h; rw [X.1, X.2]; clear X D c; generalize rd x y = I at *; grind
/-- the same for the round sphere as `T_eq` -/
theorem T_eq' (r : α) {T v q : α} (e : T * (1 + v ^ 2) = q) : Path r 0 1 ⟨q, 0⟩ ⟨1, -v⟩ = Path r 0 1 ⟨T, T * v⟩ ⟨1, 0⟩ ∧ Path r 0 1 ⟨0, q⟩ ⟨1, -v⟩ = Path r 0 1 ⟨-(T * v), T⟩ ⟨1, 0⟩ := by
  constructor <;> rw [← path_depends_on_z r 0 1 ⟨1, -v⟩ (⟨_, _⟩ : Co α) ⟨1, 0⟩ (by grind), ← e] <;> congr 1 <;> apply ce <;> simp only [mre, mim] <;> grind
/-- the density of the round sphere on the faces -/
theorem face_round (H : Complete α) {r : α} (h3 : r ^ 2 = 3) (i : Fin 6) {u v : α} (hu : Bd u 1) (hv : Bd v 1) : h (on (Path r 0 1) i u v) pow52 = match i with
    | 0 | 1 => rd (1/2 * u) (1/2 * v) * rd (1/2 * u) (1/2 * v)
    | _ => 2 * (Half.wd v * Half.T u v * (rd (Half.T u v) (Half.T u v * v) * rd (Half.T u v) (Half.T u v * v))) := by
  have q : ∀ a b c : α, 1/2 * a * b * (4 * c) = 2 * (a * b * c) := by intros; grind
  have p := fun i => (face_pos H h3 0 1 i u v).2
  have A : ∀ i, kof i = 0 ∨ kof i = 1 → h (on (Path r 0 1) i u v) pow52 = rd (1/2 * u) (1/2 * v) * rd (1/2 * u) (1/2 * v) := fun i k => by
    rw [p i]; unfold F; rw [round_h H r k]
    rcases k with k | k <;> rw [k] <;> simp only [dz, lx, ly, bx, by'] <;> jets <;> rw [show u * (1/2) = 1/2 * u by grind, show v * (1/2) = 1/2 * v by grind] <;> grind
  obtain ⟨T0, w0⟩ := T_pos hu hv; obtain ⟨e1, e2, _⟩ := Tj_v u v
  have Y : ∀ u v : α, Jet (fun u v => Tj u v * by' v) u v := fun u v => ⟨(Tj_jet u v).1.mul (byD (.cst v u)), (Tj_jet u v).2.mul (byD (.id v))⟩
  have B : ∀ (i : Fin 6) (X Y : α → α → J α), (∀ u v, (Jet X u v ∧ Jet Y u v) ∧ Path r 0 1 (face i u v).1 (face i u v).2 = Path r 0 1 (za 0 (X u v).v (Y u v).v) (zb 0 (X u v).v (Y u v).v)) →
      1/2 * Half.wd v * Half.T u v = (X u v).x * (Y u v).y - (X u v).y * (Y u v).x → h (on (Path r 0 1) i u v) pow52 = 1/2 * Half.wd v * Half.T u v * (4 * (rd (X u v).v (Y u v).v * rd (X u v).v (Y u v).v)) :=
    fun i X Y a b => by
      rw [← round_h H r (.inl rfl)]
      exact (density_sub H h3 0 1 0 0 (P := fun u v => Path r 0 1 (face i u v).1 (face i u v).2) (Box.all a u v) (OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) w0) T0) (.inl b)).2
  have C2 := B 2 Tj (fun u v => Tj u v * by' v) (fun u v => ⟨⟨Tj_jet u v, Y u v⟩, by
    obtain ⟨a, _, b⟩ := Tj_v u v; refine (T_eq' r b).1.trans ?_; rw [← a]; rfl⟩) (by rw [← e1, ← e2]; exact (Tdet _ v).1)
  have C3 := B 3 (fun u v => -(Tj u v * by' v)) Tj (fun u v => ⟨⟨⟨(Y u v).1.neg, (Y u v).2.neg⟩, Tj_jet u v⟩, by
    obtain ⟨a, _, b⟩ := Tj_v u v; refine (T_eq' r b).2.trans ?_; rw [← a]; rfl⟩) (by rw [← e1, ← e2]; exact (Tdet _ v).2)
  have E : (Tj u v * by' v).v = Half.T u v * v := by rw [← e1]; rfl
  have E' : rd (-(Tj u v * by' v)).v (Half.T u v) = rd (Half.T u v) (Half.T u v * v) := by
    rw [show (-(Tj u v * by' v)).v = -(Half.T u v * v) by rw [← E]; rfl, rd_neg]
  rw [E, e1] at C2; rw [e1, E'] at C3
  match i with
  | 0 => exact A 0 (.inl rfl)
  | 1 => exact A 1 (.inr rfl)
  | 2 => exact C2.trans (q _ _ _)
  | 3 => exact C3.trans (q _ _ _)
  | 4 => exact (p 4).trans ((p 2).symm.trans (C2.trans (q _ _ _)))
  | 5 => exact (p 5).trans ((p 3).symm.trans (C3.trans (q _ _ _)))
theorem rd_near (H : Complete α) {s : α} {X Y : X3 α → α} (a : Near s X) (b : Near s Y) : Near s fun p => rd (X p) (Y p) :=
  (((Near.cst 1).add (a.pow 2)).add (b.pow 2)).inv H fun _ _ _ _ => rd_pos _ _
theorem rd_D {X Y : α → α} {p q s : α} (a : HasD X p s) (b : HasD Y q s) :
    HasD (fun t => rd (X t) (Y t)) (-(2 * (X s * p + Y s * q) * (rd (X s) (Y s) * rd (X s) (Y s)))) s :=
  ((((HasD.cst 1 s).add (a.mul a)).add (b.mul b)).congr (g := fun t => 1 + X t ^ 2 + Y t ^ 2) (fun t => by grind) rfl).inv (by have := rd_pos (X s) (Y s); grind)
    |>.congr (fun _ => rfl) (by unfold rd; grind)
/-- the flux of 2(x, y)/(1 + x² + y²) through an edge of the inner square -/
def ed (v : α) : α := 1/2 * rd (1/2) (1/2 * v)
theorem ed_prm (H : Complete α) : Prm (-1) 1 (ed (α := α)) := ((Near.cst (1/2)).mul (rd_near H (.cst (1/2)) ((Near.cst (1/2)).mul .v))).prm (s0 := 0) H
/-- the divergence theorem for this field on the inner square -/
theorem sq_round (H : Complete α) : integral2 (fun u v : α => rd (1/2 * u) (1/2 * v) * rd (1/2 * u) (1/2 * v)) = 4 * integral (-1) 1 (ed (α := α)) := by
  have ab : (-1 : α) ≤ 1 := by grind
  have N := fun {s : α} {U V : X3 α → α} (a : Near s U) (b : Near s V) => rd_near H ((Near.cst (1/2)).mul a) ((Near.cst (1/2)).mul b)
  have h := fun u : α => (HasD.id u).smul (1/2)
  have g := Half.green H (F := fun u v : α => 1/2 * u * rd (1/2 * u) (1/2 * v)) (G := fun u v => 1/2 * v * rd (1/2 * u) (1/2 * v))
    (fun s => ((Near.cst (1/2)).mul .s).mul (N .s .v)) (fun s => ?_) (fun s => ((Near.cst (1/2)).mul .s).mul (N .v .s))
    (fun u v => (h u).mul (rd_D (h u) (.cst (1/2 * v) u))) fun u v => (h v).mul (rd_D (.cst (1/2 * u) v) (h v))
  · have e : ∀ v : α, rd (1/2 * v) (1/2 * 1) = rd (1/2) (1/2 * v) ∧ rd (1/2 * v) (1/2 * -1) = rd (1/2) (1/2 * v) ∧ rd (1/2 * 1) (1/2 * v) = rd (1/2) (1/2 * v) ∧
        rd (1/2 * -1) (1/2 * v) = rd (1/2) (1/2 * v) := fun v => by unfold rd; and_intros <;> congr 1 <;> grind
    have l := fun (k : α → α) (e : ∀ v, k v = 1 * ed v + 1 * ed v) => int_lin H ab (ed_prm H) (ed_prm H) 1 1 (k := k) fun v _ _ => e v
    have g := g.trans (congr (congrArg _ (l _ fun v => by simp only [e, ed]; grind)) (l _ fun v => by simp only [e, ed]; grind))
    rw [show (fun u v : α => rd (1/2 * u) (1/2 * v) * rd (1/2 * u) (1/2 * v)) = _ from funext fun u => funext fun v => ?_, g]
    · grind
    · have := rd_inv (1/2 * u) (1/2 * v); clear g l e N h; grind
  · have := N (s := s) .s .v; near
/-- the flux through the outer edge of a strip -/
theorem edge_round (v : α) : 2 * (Half.T 1 v * Half.T 1 v * rd (Half.T 1 v) (Half.T 1 v * v)) = 2 / (1 + v ^ 2) - ed v := by
  have i := (inv_u v).1
  have a := rd_inv (Half.T 1 v) (Half.T 1 v * v); have b := rd_inv (1/2) (1/2 * v)
  have e : Half.T 1 v = 2 * (1 + v ^ 2)⁻¹ := by unfold Half.T Half.wd Half.iv; grind
  unfold ed; rw [e] at a ⊢; rw [Field.div_eq_mul_inv 2]; clear e
  generalize rd (2 * (1 + v ^ 2)⁻¹) _ = A at *; generalize rd (1/2) (1/2 * v) = B at *; generalize (1 + v ^ 2)⁻¹ = I at *
  have : B = 4 * I * A := by grind
  grind
/-- and on a strip -/
theorem strip_round (H : Complete α) : integral2 (fun u v : α => 2 * (Half.wd v * Half.T u v * (rd (Half.T u v) (Half.T u v * v) * rd (Half.T u v) (Half.T u v * v)))) =
    pi - 2 * integral (-1) 1 (ed (α := α)) := by
  have ab : (-1 : α) ≤ 1 := by grind
  have n := fun {s : α} {U V : X3 α → α} (a : Near s U) (b : Near s V) => (show Near s (fun p => Half.wd (V p)) ∧ Near s (fun p => Half.T (U p) (V p)) ∧ Near s fun p => rd (Half.T (U p) (V p)) (Half.T (U p) (V p) * V p) by
    have i : Near s fun p => Half.iv (V p) := ((Near.cst 1).add (b.pow 2)).inv H fun u v _ _ => by have := OrderedRing.sq_nonneg (a := V (s, u, v)); grind
    have T : Near s fun p => Half.T (U p) (V p) := by simp only [Half.T, Half.wd]; near
    exact ⟨by simp only [Half.wd]; near, T, rd_near H T (T.mul b)⟩)
  have h := fun u v : α => (Half.strip.dX u v).1
  have g := Half.green H (F := fun u v : α => 2 * (Half.T u v * Half.T u v * rd (Half.T u v) (Half.T u v * v))) (G := fun _ _ => 0) (G1 := fun _ _ => 0)
    (fun s => ?_) (fun s => ?_) (fun s => .cst 0) (fun u v => (((h u v).mul (h u v)).mul (rd_D (h u v) ((h u v).mul (.cst v u)))).smul 2) fun u v => .cst 0 v
  · rw [int_lin H ab ((pi_prm H).lin (ed_prm H) 1 (-1)) (ed_prm H) 1 (-1) fun v _ _ => ?_, int_lin H ab (pi_prm H) (ed_prm H) 1 (-1) fun _ _ _ => rfl,
      int_lin H ab (ed_prm H) (ed_prm H) 0 0 fun _ _ _ => (by grind : (0:α) - 0 = 0 * _ + 0 * _)] at g
    · rw [show (fun u v : α => 2 * (Half.wd v * Half.T u v * (rd (Half.T u v) (Half.T u v * v) * rd (Half.T u v) (Half.T u v * v)))) = _ from funext fun u => funext fun v => ?_, g]
      · unfold pi; grind
      · have := rd_inv (Half.T u v) (Half.T u v * v); simp only [Half.strip]; generalize rd (Half.T u v) _ = I at *; generalize Half.T u v = T at *; clear g n h; grind
    · have e2 : Half.T (-1) v = 1/2 := by unfold Half.T; grind
      rw [edge_round, e2]; unfold ed; grind
  · obtain ⟨_, _, _⟩ := n (s := s) .s .v; near
  · obtain ⟨_, _, _⟩ := n (s := s) .s .v; simp only [Half.strip]; near
/-- the round sphere costs 4π -/
theorem energy_round (H : Complete α) {r : α} (h3 : r ^ 2 = 3) : energy (Path r 0 1) = 4 * pi := by
  have e := fun i => (show part (Path r 0 1) i = _ from int2_congr fun u v a b => face_round H h3 i a b)
  have a := (e 0).trans (sq_round H); have b := (e 1).trans (sq_round H)
  unfold energy; rw [a, b, (e 2).trans (strip_round H), (e 3).trans (strip_round H), (e 4).trans (strip_round H), (e 5).trans (strip_round H)]; grind
/-- a surface and its mirror image -P have the same energy; so the path has the same energy at (-p, q) and at (p, -q) -/
theorem energy_minus (r p q : α) : energy (Path r (-p) q) = energy (Path r p (-q)) := by
  have e : Path r (-p) q = fun a b c => -Path r p (-q) a b c := by funext a b c; simp only [Path]; grind
  have m : ∀ d : Parts α, h (⟨fun c => -d.x c, fun c => -d.y c, fun c => -d.xx c, fun c => -d.xy c, fun c => -d.yy c⟩) pow52 = h d pow52 := fun d => by
    have a : ∀ u v : Vec α, dot (fun c => -u c) (fun c => -v c) = dot u v ∧ dot (fun c => -u c) v = -dot u v := fun u v => by simp only [Spec.dot]; grind
    have b : cross (fun c => -d.x c) (fun c => -d.y c) = cross d.x d.y := by funext c; match c with | 0 | 1 | 2 => simp only [cross]; grind
    unfold h g M E1 F1 G1 normal; dsimp only; rw [b]; simp only [a]; congr 2; grind
  have k : ∀ (P : α → α → Vec α) x y, h (parts (fun x y c => -P x y c) x y) pow52 = h (parts P x y) pow52 := fun P x y => by
    rw [← m (parts P x y)]; simp only [parts, deriv_neg]
  rw [e]; unfold energy part on; simp only [k]
end Energy
