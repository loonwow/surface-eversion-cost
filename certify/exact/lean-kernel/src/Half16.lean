/- The halfway surface costs 16π, by the divergence theorem on the faces. -/
import Halfway
import Pi
import Density
import Change
open Lean Lean.Grind Std Spec
open Cert hiding dot
universe w
namespace Half
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
/-! ## C and its derivatives in homogeneous coordinates: z = (x + iy)/t -/
def chA {A} [Ar A] (r t x y : A) : J A := (psiND r (⟨⟨x, Ar.cst 1 0, zr, zr, zr, zr⟩, ⟨y, zr, Ar.cst 1 0, zr, zr, zr⟩⟩, ⟨J.cst t, J.cst zr⟩)).2
abbrev Ch (r t x y : α) : J α := @chA α arA r t x y
/-- C at a moving point (X, Y) -/
theorem Ch_curve (r t : α) {X Y : α → α} {p q s : α} (hX : HasD X p s) (hY : HasD Y q s) : JD (fun s => Ch r t (X s) (Y s)) p q s :=
  (psiD r (ab := fun s => letI := arA (α := α); (⟨bx (X s), by' (Y s)⟩, ⟨J.cst t, J.cst zr⟩)) ⟨bxD hX, byD hY⟩ ⟨JD.cst _, JD.cst _⟩).2
/-- the integral of ∂F/∂x + ∂G/∂y over the square is the integral of F and G over the edges -/
theorem green (H : Complete α) {F F1 G G1 : α → α → α} (hF : ∀ s, Near s fun p => F p.1 p.2.2) (hF1 : ∀ s, Near s fun p => F1 p.1 p.2.2) (hG : ∀ s, Near s fun p => G p.2.2 p.1)
    (DF : ∀ x y, HasD (fun t => F t y) (F1 x y) x) (DG : ∀ x y, HasD (fun t => G x t) (G1 x y) y) :
    integral2 (fun x y => F1 x y + G1 x y) = integral (-1) 1 (fun y => F 1 y - F (-1) y) + integral (-1) 1 fun x => G x 1 - G x (-1) := by
  have ab : (-1 : α) ≤ 1 := by grind
  obtain ⟨Φ, hΦ⟩ := ((hG 1).prm H).lin ((hG (-1)).prm H) 1 (-1)
  unfold integral2
  rw [integral_eq H ab (F := fun x => integral (-1) 1 (F x) + Φ x) fun x h k => ?_,
    int_lin H ab (k := fun y => F 1 y - F (-1) y) ((hF 1).prm H) ((hF (-1)).prm H) 1 (-1) fun _ _ _ => by grind,
    integral_eq H ab fun x h k => (hΦ x h k).congr (b := G x 1 - G x (-1)) (fun _ => rfl) (by grind)]
  · grind
  obtain ⟨P, hP⟩ := (hF1 x).prm H
  rw [integral_eq H ab fun y h k => (hP y h k).add (DG x y), show ∀ a b c d : α, a + b - (c + d) = a - c + (1 * b + -1 * d) by intros; grind, ← integral_eq H ab hP]
  refine HasD.add ?_ (hΦ x h k)
  exact (hF x).both (P := fun _ => _) (hF1 x) fun δ K K' d0 a b => On.int_D H (a.le (show K ≤ K + K' by have := b.1; grind)) (b.le (by have := a.1; grind)) d0
    (fun s _ v _ _ _ => DF s v) (u := 0) (Bd.zero.mono (by grind)) (.z (by grind))
/-- writes them out as polynomials -/
macro "poly" : tactic => `(tactic| (simp only [Ch, chA, Cn, nd, ch, bx, by']; jets))
/-- t = 1 is the plane -/
theorem Ch_one (r x y : α) : Cn r x y = Ch r 1 x y := by poly
/-- C is homogeneous of degree 8 -/
theorem Ch_hom (r q t x y : α) : (Ch r (q*t) (q*x) (q*y)).v = q^8 * (Ch r t x y).v ∧ (Ch r (q*t) (q*x) (q*y)).x = q^7 * (Ch r t x y).x ∧
    (Ch r (q*t) (q*x) (q*y)).y = q^7 * (Ch r t x y).y := by poly; and_intros <;> grind (ringSteps := 10000000)
/-- turning the plane by a right angle changes the sign of √3 -/
theorem Ch_turn (r t x y : α) : (Ch r t x y).v = (Ch (-r) t (-y) x).v ∧ (Ch r t x y).y = -(Ch (-r) t (-y) x).x ∧ (Ch r t x y).x = (Ch (-r) t (-y) x).y := by poly; and_intros <;> grind (ringSteps := 10000000)
/-- C and its derivatives are bounded with the Lipschitz condition, as polynomials -/
theorem Ch_near (r t : α) {s : α} {X Y : X3 α → α} (hX : Near s X) (hY : Near s Y) : let c := fun p => Ch r t (X p) (Y p)
    Near s (fun p => (c p).v) ∧ Near s (fun p => (c p).x) ∧ Near s (fun p => (c p).y) ∧ Near s (fun p => (c p).xx) ∧ Near s (fun p => (c p).xy) ∧ Near s fun p => (c p).yy := by
  let c := letI := arN s; chA (⟨_, .cst r⟩ : Fn s) ⟨_, .cst t⟩ ⟨X, hX⟩ ⟨Y, hY⟩
  exact ⟨cast (congrArg _ (by krfl)) c.v.2, cast (congrArg _ (by krfl)) c.x.2, cast (congrArg _ (by krfl)) c.y.2, cast (congrArg _ (by krfl)) c.xx.2,
    cast (congrArg _ (by krfl)) c.xy.2, cast (congrArg _ (by krfl)) c.yy.2⟩
/-- C_x/C and C_y/C -/
abbrev Lx (r x y : α) : α := (Ch r 1 x y).x * (Ch r 1 x y).v⁻¹
abbrev Ly (r x y : α) : α := (Ch r 1 x y).y * (Ch r 1 x y).v⁻¹
/-- Δ log C -/
def Lap (r x y : α) : α := ((Cn r x y).v * ((Cn r x y).xx + (Cn r x y).yy) - (Cn r x y).x ^ 2 - (Cn r x y).y ^ 2) / (Cn r x y).v ^ 2
/-- a smooth map (X, Y) of the square, with the partial derivatives that are used -/
structure Map (α : Type w) [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] where
  (X Y Xu Xv Yu Yv Xw Yw : α → α → α)
  dX : ∀ u v, HasD (fun t => X t v) (Xu u v) u ∧ HasD (X u) (Xv u v) v ∧ HasD (fun t => Xv t v) (Xw u v) u ∧ HasD (Xu u) (Xw u v) v
  dY : ∀ u v, HasD (fun t => Y t v) (Yu u v) u ∧ HasD (Y u) (Yv u v) v ∧ HasD (fun t => Yv t v) (Yw u v) u ∧ HasD (Yu u) (Yw u v) v
  n : Complete α → ∀ s U V, Near s U → Near s V → ∀ f ∈ [X, Y, Xu, Xv, Yu, Yv, Xw, Yw], Near s fun p => f (U p) (V p)
/-- the flux of ∇ log C through the lines u = const and v = const -/
def Map.F (m : Map α) (r u v : α) : α := Lx r (m.X u v) (m.Y u v) * m.Yv u v - Ly r (m.X u v) (m.Y u v) * m.Xv u v
def Map.G (m : Map α) (r u v : α) : α := Ly r (m.X u v) (m.Y u v) * m.Xu u v - Lx r (m.X u v) (m.Y u v) * m.Yu u v
/-- the integral of Δ log C over the image of the square is the flux through the edges -/
theorem pull (H : Complete α) {r : α} (h : r ^ 2 = 3) (m : Map α) : (∀ {s U V}, Near s U → Near s V → Near s (fun p => m.F r (U p) (V p)) ∧ Near s fun p => m.G r (U p) (V p)) ∧
    integral2 (fun u v => (m.Xu u v * m.Yv u v - m.Xv u v * m.Yu u v) * Lap r (m.X u v) (m.Y u v)) =
    integral (-1) 1 (fun v => m.F r 1 v - m.F r (-1) v) + integral (-1) 1 fun u => m.G r u 1 - m.G r u (-1) := by
  have c0 := fun x y => (show (Ch r 1 x y).v ≠ 0 by have := Cpos r x y h; rw [← Ch_one]; grind)
  -- the derivatives of C_x/C and C_y/C along a curve
  let Dx := fun x y p q : α => let c := Ch r 1 x y; (c.xx * p + c.xy * q) * c.v⁻¹ + c.x * -((c.x * p + c.y * q) * (c.v⁻¹ * c.v⁻¹))
  let Dy := fun x y p q : α => let c := Ch r 1 x y; (c.xy * p + c.yy * q) * c.v⁻¹ + c.y * -((c.x * p + c.y * q) * (c.v⁻¹ * c.v⁻¹))
  have D : ∀ {X Y : α → α} {p q s : α}, HasD X p s → HasD Y q s →
      HasD (fun s => Lx r (X s) (Y s)) (Dx (X s) (Y s) p q) s ∧ HasD (fun s => Ly r (X s) (Y s)) (Dy (X s) (Y s) p q) s := fun a b => by
    have c := Ch_curve r 1 a b; exact ⟨c.x.mul (c.v.inv (c0 _ _)), c.y.mul (c.v.inv (c0 _ _))⟩
  have N : ∀ {s} {X Y p q : X3 α → α}, Near s X → Near s Y → Near s p → Near s q → Near s (fun t => Lx r (X t) (Y t)) ∧ Near s (fun t => Ly r (X t) (Y t)) ∧
      Near s (fun t => Dx (X t) (Y t) (p t) (q t)) ∧ Near s fun t => Dy (X t) (Y t) (p t) (q t) := fun a b c d => by
    obtain ⟨a, b, _, _, _, _⟩ := Ch_near r 1 a b
    have i := a.inv' H fun u v _ _ => c0 _ _
    and_intros <;> near
  let F1 := fun u v => Dx (m.X u v) (m.Y u v) (m.Xu u v) (m.Yu u v) * m.Yv u v + Lx r (m.X u v) (m.Y u v) * m.Yw u v
    - (Dy (m.X u v) (m.Y u v) (m.Xu u v) (m.Yu u v) * m.Xv u v + Ly r (m.X u v) (m.Y u v) * m.Xw u v)
  let G1 := fun u v => Dy (m.X u v) (m.Y u v) (m.Xv u v) (m.Yv u v) * m.Xu u v + Ly r (m.X u v) (m.Y u v) * m.Xw u v
    - (Dx (m.X u v) (m.Y u v) (m.Xv u v) (m.Yv u v) * m.Yu u v + Lx r (m.X u v) (m.Y u v) * m.Yw u v)
  have n := fun {s U V} (a : Near s U) (b : Near s V) => (show Near s (fun p => m.F r (U p) (V p)) ∧ Near s (fun p => m.G r (U p) (V p)) ∧ Near s fun p => F1 (U p) (V p) by
    have n := m.n H s U V a b
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at n
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := n
    obtain ⟨_, _, _, _⟩ := N n1 n2 n3 n5
    unfold Map.F Map.G F1; and_intros <;> near)
  refine ⟨fun a b => ⟨(n a b).1, (n a b).2.1⟩, ?_⟩
  rw [← green H (F1 := F1) (G1 := G1) (fun s => (n .s .v).1) (fun s => (n .s .v).2.2) (fun s => (n .v .s).2.1) (fun u v => ?_) fun u v => ?_]
  · congr; funext u v
    have i := Field.mul_inv_cancel (c0 (m.X u v) (m.Y u v))
    have e : ((Ch r 1 (m.X u v) (m.Y u v)).v ^ 2)⁻¹ = (Ch r 1 (m.X u v) (m.Y u v)).v⁻¹ ^ 2 := inv_eq (by grind)
    unfold Lap; simp only [Ch_one]; rw [Field.div_eq_mul_inv, e]; unfold F1 G1 Dx Dy Lx Ly; dsimp only; clear n N D c0
    generalize (Ch r 1 (m.X u v) (m.Y u v)).v⁻¹ = I at *; grind
  · have x := m.dX u v; have y := m.dY u v; have d := D x.1 y.1
    exact (d.1.mul y.2.2.1).sub (d.2.mul x.2.2.1)
  · have x := m.dX u v; have y := m.dY u v; have d := D x.2.1 y.2.1
    exact (d.2.mul x.2.2.2).sub (d.1.mul y.2.2.2)
/-- the inner square -/
def sq : Map α where
  X u _ := 1/2 * u; Y _ v := 1/2 * v; Xu _ _ := 1/2; Xv _ _ := 0; Yu _ _ := 0; Yv _ _ := 1/2; Xw _ _ := 0; Yw _ _ := 0
  dX u v := ⟨((HasD.id u).smul (1/2)).congr (fun _ => rfl) (by grind), .cst _ _, .cst _ _, .cst _ _⟩
  dY u v := ⟨.cst _ _, ((HasD.id v).smul (1/2)).congr (fun _ => rfl) (by grind), .cst _ _, .cst _ _⟩
  n H s U V a b f h := by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h | h | h | h | h | h <;> subst h <;> near
/-- 1/(1+v²), the width of the strip at v, and T = q/(1+v²), which runs from 1/2 to 2/(1+v²) -/
def iv (v : α) : α := (1 + v ^ 2)⁻¹
def wd (v : α) : α := 2 * iv v - 1/2
def T (u v : α) : α := 1/2 + 1/2 * (1 + u) * wd v
theorem iv_D (v : α) : HasD iv (-(2 * v * (iv v * iv v))) v :=
  ((((HasD.cst 1 v).add ((HasD.id v).mul (HasD.id v))).congr (fun t => show 1 + t ^ 2 = 1 + t * t by grind) (show 2 * v = _ by grind)).inv (by have := OrderedRing.sq_nonneg (a := v); grind))
theorem wd_D (v : α) : HasD wd (-(4 * v * (iv v * iv v))) v := (((iv_D v).smul 2).sub (.cst (1/2) v)).congr (fun _ => rfl) (by grind)
/-- z = T(1 + iv), the strip next to the right edge of the inner square -/
def strip : Map α where
  X := T; Xu _ v := 1/2 * wd v; Xv u v := 1/2 * (1 + u) * (-(4 * v * (iv v * iv v))); Xw _ v := 1/2 * (-(4 * v * (iv v * iv v)))
  Y u v := T u v * v; Yu _ v := 1/2 * wd v * v; Yv u v := 1/2 * (1 + u) * (-(4 * v * (iv v * iv v))) * v + T u v; Yw _ v := 1/2 * (-(4 * v * (iv v * iv v))) * v + 1/2 * wd v
  dX u v := ⟨(((HasD.cst 1 u).add (HasD.id u)).smul (1/2 * wd v)).add (.cst (1/2) u) |>.congr (fun _ => by unfold T; grind) (by grind),
    ((wd_D v).smul (1/2 * (1 + u))).add (.cst (1/2) v) |>.congr (fun _ => by unfold T; grind) (by grind),
    (((HasD.cst 1 u).add (HasD.id u)).smul (1/2 * (-(4 * v * (iv v * iv v))))).congr (fun _ => by grind) (by grind), (wd_D v).smul (1/2)⟩
  dY u v := ⟨(((HasD.cst 1 u).add (HasD.id u)).smul (1/2 * wd v * v)).add (.cst (1/2 * v) u) |>.congr (fun _ => by unfold T; grind) (by grind),
    ((((wd_D v).smul (1/2 * (1 + u))).add (.cst (1/2) v)).mul (HasD.id v)).congr (fun _ => by unfold T; grind) (by unfold T; grind),
    (((HasD.cst 1 u).add (HasD.id u)).smul (1/2 * (-(4 * v * (iv v * iv v))) * v + 1/2 * wd v)).add (.cst (1/2) u) |>.congr (fun _ => by unfold T; grind) (by grind),
    (((wd_D v).smul (1/2)).mul (HasD.id v)).congr (fun _ => rfl) (by grind)⟩
  n H s U V a b f h := by
    have i : Near s fun p => iv (V p) := ((Near.cst 1).add (b.pow 2)).inv H fun u v _ _ => by have := OrderedRing.sq_nonneg (a := V (s, u, v)); grind
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h | h | h | h | h | h <;> subst h <;> simp only [T, wd] <;> near
/-- the edge x = 1/2 of the inner square, for r and for -r -/
theorem edge_in (r v : α) : strip.F r (-1) v = sq.F r 1 v := by
  simp only [Map.F, strip, sq, T]; rw [show (1:α) + -1 = 0 by grind, show (1/2 : α) + 1/2 * 0 * wd v = 1/2 by grind, show (1/2 : α) * 1 = 1/2 by grind]; grind
/-- the outer edge: the map z ↦ i/conj z takes it to the edge x = 1/2 for -r, and C(z) = |z|⁸ C(i/conj z) -/
theorem out_id (r v : α) (h : r ^ 2 = 3) : let c := Ch r ((1 + v ^ 2) / 2) 1 v; let d := Ch (-r) 2 1 v
    16 * c.v = ((1 + v ^ 2) / 2) ^ 4 * d.v ∧ 2 * (1 - v ^ 2) * c.x + 4 * v * c.y = 16 * c.v - ((1 + v ^ 2) / 2) ^ 5 / 4 * d.x := by
  poly; constructor <;> grind (ringSteps := 10000000)
/-- C_x/C and C_y/C at (X, Y) = q (x, y) are 1/q times those at (x, y) with t = 1/q -/
theorem L_hom {r q t x y : α} (h : q * t = 1) : let c := Ch r t x y
    Lx r (q * x) (q * y) = t * (c.x * c.v⁻¹) ∧ Ly r (q * x) (q * y) = t * (c.y * c.v⁻¹) := by
  obtain ⟨a, b, c⟩ := Ch_hom r q t x y
  rw [h] at a b c; unfold Lx Ly; rw [a, b, c]; dsimp only
  rw [Field.inv_mul, Field.inv_pow, inv_eq h]; have k : ∀ X I : α, q ^ 7 * X * (t ^ 8 * I) = t * (X * I) := fun X I => by
    rw [show q ^ 7 * X * (t ^ 8 * I) = (q * t) ^ 7 * (t * (X * I)) by grind, h]; grind
  exact ⟨k _ _, k _ _⟩
theorem edge_out {r v : α} (h : r ^ 2 = 3) : strip.F r 1 v = 4 * (2 / (1 + v ^ 2)) - sq.F (-r) 1 v := by
  have p : 0 < 1 + v ^ 2 := by have := OrderedRing.sq_nonneg (a := v); grind
  have i := inv1 p
  obtain ⟨a, b⟩ := out_id r v h
  obtain ⟨X, Y⟩ := L_hom (r := r) (q := 2 * iv v) (t := (1 + v ^ 2) / 2) (x := 1) (y := v) (by unfold iv; grind)
  obtain ⟨Z, _⟩ := L_hom (r := -r) (q := 1/2) (t := 2) (x := 1) (y := v) (by grind)
  have e : T 1 v = 2 * iv v * 1 := by unfold T wd; grind
  simp only [Map.F, strip, sq]
  rw [show T 1 v * v = 2 * iv v * v by grind, e, X, Y, Z, Field.div_eq_mul_inv 2]
  have c0 : (Ch (-r) 2 1 v).v ≠ 0 := by
    have := Cpos (-r) (1/2 * 1) (1/2 * v) (by grind); rw [Ch_one, show Ch (-r) 1 = Ch (-r) (1/2 * 2) by congr; grind, (Ch_hom ..).1] at this; grind
  have j := Field.mul_inv_cancel c0
  have k : (Ch r ((1 + v ^ 2) / 2) 1 v).v⁻¹ = 256 * iv v ^ 4 * (Ch (-r) 2 1 v).v⁻¹ := inv_eq (by unfold iv; grind)
  have i : (1 + v ^ 2) * iv v = 1 := i
  rw [k]; change _ = 4 * (2 * iv v) - _; clear k c0 X Y Z e
  generalize (Ch (-r) 2 1 v).v⁻¹ = D at *; generalize iv v = I at *; generalize (Ch r ((1 + v ^ 2) / 2) 1 v) = c at *; generalize (Ch (-r) 2 1 v) = d at *
  have e : 128 * I ^ 5 * D * (2 * (1 - v ^ 2) * c.x + 4 * v * c.y) = 8 * I * (d.v * D) - d.x * D := by rw [b, a]; clear a b j; grind
  rw [j] at e; clear a b j; grind
/-- C(iz) = C(z) with √3 changed to -√3; so C(-z) = C(z) -/
theorem L_turn (r x y : α) : Lx r x y = Ly (-r) (-y) x ∧ Ly r x y = -Lx (-r) (-y) x := by
  obtain ⟨a, b, c⟩ := Ch_turn r 1 x y; unfold Lx Ly; rw [a, b, c]; grind
theorem L_odd (r x y : α) : Lx r (-x) (-y) = -Lx r x y ∧ Ly r (-x) (-y) = -Ly r x y := by
  have := L_turn r x y; have := L_turn (-r) (-y) x; grind
/-- the edges v = 1 for r and v = -1 for -r cancel -/
theorem edge_side (r u : α) : strip.G r u 1 = strip.G (-r) u (-1) := by
  have e : wd (-1 : α) = wd 1 := by unfold wd iv; congr 4; grind
  simp only [Map.G, strip, T, e]; generalize 1/2 + 1/2 * (1 + u) * wd 1 = t
  have := L_turn r t t; have := L_odd (-r) t (-t); rw [show - -t = t by grind] at this; rw [show t * 1 = t by grind, show t * -1 = -t by grind]; grind
theorem sq_side (r u : α) : sq.G r u 1 - sq.G r u (-1) = sq.F (-r) 1 u - sq.F (-r) (-1) u ∧ sq.F r (-1) u = -sq.F r 1 (-u) := by
  simp only [Map.G, Map.F, sq]
  have := L_turn r (1/2 * u) (1/2 * 1); have := L_turn r (1/2 * u) (1/2 * -1); have := L_odd r (1/2 * 1) (1/2 * -u)
  simp only [show (-(1/2 * 1) : α) = 1/2 * -1 by grind, show (-(1/2 * -1) : α) = 1/2 * 1 by grind, show -(1/2 * -u) = 1/2 * u by grind] at *; grind
/-- the integral of Δ log C over the inner square and the two strips -/
theorem half16 (H : Complete α) {r : α} (h : r ^ 2 = 3) : let I := fun r => integral2 fun u v => 1/2 * wd v * T u v * Lap r (T u v) (T u v * v)
    2 * integral2 (fun u v => 1/4 * Lap r (1/2 * u) (1/2 * v)) + 2 * (I r + I (-r)) = 16 * pi := by
  have ab : (-1 : α) ≤ 1 := by grind
  let S := fun r : α => integral (-1) 1 (sq.F r 1); let Γ := fun r : α => integral (-1) 1 fun u => strip.G r u 1
  have P : ∀ {r : α}, r ^ 2 = 3 → Prm (-1) 1 (sq.F r 1) ∧ Prm (-1) 1 fun u => strip.G r u 1 := fun h =>
    ⟨((pull H h sq).1 (s := 0) (.cst 1) .v).1.prm H, ((pull H h strip).1 (s := 0) .v (.cst 1)).2.prm H⟩
  have A : ∀ {r : α}, r ^ 2 = 3 → integral (-1) 1 (fun v => sq.F r 1 v - sq.F r (-1) v) = 2 * S r := fun h => by
    have q := int_neg H (P h).1
    rw [int_lin H ab (P h).1 q.1 1 1 fun v _ _ => by rw [(sq_side _ v).2]; grind, q.2]; grind
  have B : ∀ {r : α}, r ^ 2 = 3 → integral2 (fun u v => 1/2 * wd v * T u v * Lap r (T u v) (T u v * v)) = 4 * pi - S (-r) - S r + (Γ r - Γ (-r)) := fun {r} h => by
    have h' : (-r) ^ 2 = 3 := by grind
    have a := (pull H h strip).2
    rw [int_lin H ab ((pi_prm H).lin (P h').1 4 (-1)) (P h).1 1 (-1) fun v _ _ => by rw [edge_out h, edge_in]; grind,
      int_lin H ab (pi_prm H) (P h').1 4 (-1) fun _ _ _ => rfl,
      int_lin H ab (P h).2 (P h').2 1 (-1) (k := fun u => strip.G r u 1 - strip.G r u (-1)) fun u _ _ => by have := edge_side (-r) u; rw [show - -r = r by grind] at this; rw [this]; grind] at a
    rw [show (fun u v => 1/2 * wd v * T u v * Lap r (T u v) (T u v * v)) = _ from funext fun u => funext fun v => ?_, a]
    · unfold S Γ pi; grind
    · simp only [strip]; grind
  have h' : (-r) ^ 2 = 3 := by grind
  have a := (pull H h sq).2
  simp only [fun u => (sq_side r u).1] at a
  rw [A h, A h', show (fun u v => (sq.Xu u v * sq.Yv u v - sq.Xv u v * sq.Yu u v) * Lap r (sq.X u v) (sq.Y u v)) = fun u v => 1/4 * Lap r (1/2 * u) (1/2 * v) from
    funext fun u => funext fun v => by simp only [sq]; grind] at a
  intro I; unfold I; rw [a, B h, B h', show - -r = r by grind]; grind
end Half
