/- The integral of a smooth density on the sphere does not change under z ↦ r z, r > 0. For r → ∞ this brings every finite point into the inside of face 0,
   while ∞ stays the centre of face 1. The density is m0 dx dy in the coordinate z = x + iy, and m1 dx dy in 1/z = x + iy. -/
import Simon
open Lean Lean.Grind Std Spec Energy
open Cert hiding dot
universe w
namespace Plane
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- the integral of m over the square |x|, |y| ≤ r -/
noncomputable def box (m : α → α → α) (r : α) : α := integral2 fun u v => r ^ 2 * m (r * u) (r * v)
/-- the integral of m over the band z = r (c + is)(1 + iv) q/(1 + v²) -/
noncomputable def ring (m : α → α → α) (c s r : α) : α :=
  integral2 fun u v => mu v * mm u v * r ^ 2 * m (r * ((c - s * v) * mm u v)) (r * ((s + c * v) * mm u v))
/-- r times the integral of m over the edge r (c + is)(1 + iv) -/
noncomputable def side (m : α → α → α) (c s r : α) : α := integral (-1) 1 fun v => r * m (r * (c - s * v)) (r * (s + c * v))
/-- the density is the same in both coordinates -/
def Same2 (m0 m1 : α → α → α) : Prop := ∀ x y : α, x ≠ 0 ∨ y ≠ 0 → m0 x y = (x ^ 2 + y ^ 2)⁻¹ ^ 2 * m1 (x * (x ^ 2 + y ^ 2)⁻¹) (-y * (x ^ 2 + y ^ 2)⁻¹)
theorem Near.mm {s : α} (H : Complete α) {U V : X3 α → α} (a : Near s U) (b : Near s V) : Near s (fun p => Plane.mm (U p) (V p)) ∧ Near s fun p => mu (V p) := by
  have i : Near s fun p => (1 + V p ^ 2)⁻¹ := ((Near.cst 1).add (b.pow 2)).inv H fun u v _ _ => by
    have := OrderedRing.sq_nonneg (a := V (s, u, v)); have := OrderedRing.zero_lt_one (R := α); grind
  constructor
  · unfold Plane.mm qq; simp only [Field.div_eq_mul_inv]; near
  · unfold mu; simp only [Field.div_eq_mul_inv]; near
section
variable (H : Complete α) {m : α → α → α} (hm : Smooth m)
include H hm
theorem side_prm (c s r : α) : Prm (-1) 1 fun v => r * m (r * (c - s * v)) (r * (s + c * v)) := by
  have : Near r fun p => p.1 * m (p.1 * (c - s * p.2.2)) (p.1 * (s + c * p.2.2)) :=
      by have := hm.near H (s := r) (U := fun p => p.1 * (c - s * p.2.2)) (V := fun p => p.1 * (s + c * p.2.2)) (by near) (by near); near
  exact this.prm H
/-- the growth of a square is the sum of the integrals over its edges -/
theorem box_D (r : α) : HasD (box m) (side m 1 0 r + side m 0 1 r + side m (-1) 0 r + side m 0 (-1) r) r := by
  obtain ⟨a, b, d⟩ := hm.d
  have N : ∀ {s} {A B : X3 α → α}, Near s A → Near s B → Near s (fun p => m (A p) (B p)) ∧ Near s (fun p => d1 m (A p) (B p)) ∧ Near s fun p => d2 m (A p) (B p) :=
    fun p q => ⟨hm.near H p q, a.near H p q, b.near H p q⟩
  obtain ⟨n0, n1, n2⟩ := N (s := r) (A := fun p => p.1 * p.2.1) (B := fun p => p.1 * p.2.2) (by near) (by near)
  have D := int2_D H (s0 := r) (f := fun p => p.1 ^ 2 * m (p.1 * p.2.1) (p.1 * p.2.2))
    (f1 := fun p => 2 * p.1 * m (p.1 * p.2.1) (p.1 * p.2.2) + p.1 ^ 2 * (d1 m (p.1 * p.2.1) (p.1 * p.2.2) * p.2.1 + d2 m (p.1 * p.2.1) (p.1 * p.2.2) * p.2.2))
        (by near) (by near)
    ⟨1, OrderedRing.zero_lt_one, fun s u v _ _ _ => (((HasD.id s).mul (HasD.id s)).mul (hm.chain H (mulr u (HasD.id s)) (mulr v (HasD.id s)))).congr (fun _ =>
        by grind) (by dsimp only; grind)⟩
  refine D.congr (fun _ => rfl) ?_
  have G := green H (F := fun x y => r * x * m (r * x) (r * y)) (F1 := fun x y => r * m (r * x) (r * y) + r * x * (d1 m (r * x) (r * y) * r))
    (G := fun x y => r * y * m (r * x) (r * y)) (G1 := fun x y => r * m (r * x) (r * y) + r * y * (d2 m (r * x) (r * y) * r))
    (fun s _ => by have := (N (s := s) (A := fun p => r * p.1) (B := fun p => r * p.2.2) (by near) (by near)).1; near)
    (fun s _ => by obtain ⟨_, _, _⟩ := N (s := s) (A := fun p => r * p.1) (B := fun p => r * p.2.2) (by near) (by near); near)
    (fun s _ => by have := (N (s := s) (A := fun p => r * p.2.2) (B := fun p => r * p.1) (by near) (by near)).1; near)
    (fun x _ => ⟨1, OrderedRing.zero_lt_one, fun s y _ _ => (((HasD.id s).smul r).mul (hm.chain H ((HasD.id s).smul r) (.cst (r * y) s))).congr (fun _ => rfl) (by grind)⟩)
    (fun x y _ _ => (((HasD.id y).smul r).mul (hm.chain H (.cst (r * x) y) ((HasD.id y).smul r))).congr (fun _ => rfl) (by grind))
  rw [show (fun u v => 2 * r * m (r * u) (r * v) + r ^ 2 * (d1 m (r * u) (r * v) * u + d2 m (r * u) (r * v) * v)) =
    fun u v => r * m (r * u) (r * v) + r * u * (d1 m (r * u) (r * v) * r) + (r * m (r * u) (r * v) + r * v * (d2 m (r * u) (r * v) * r)) by funext u v; grind, G]
  have P := side_prm H hm
  have e1 := (edge H (q := fun y => r * 1 * m (r * 1) (r * y)) (P 1 0 r) 1).1 fun v _ => by
    rw [show 1 - 0 * v = 1 by grind, show 0 + 1 * v = v by grind]; grind
  have e2 := (edge H (q := fun y => r * -1 * m (r * -1) (r * y)) (P (-1) 0 r) (-1)).2 fun v _ => by
    rw [show -1 - 0 * -v = -1 by grind, show 0 + -1 * -v = v by grind]; grind
  have e3 := (edge H (q := fun x => r * 1 * m (r * x) (r * 1)) (P 0 1 r) 1).2 fun v _ => by
    rw [show 0 - 1 * -v = v by grind, show 1 + 0 * -v = 1 by grind]; grind
  have e4 := (edge H (q := fun x => r * -1 * m (r * x) (r * -1)) (P 0 (-1) r) (-1)).1 fun v _ => by
    rw [show 0 - -1 * v = v by grind, show -1 + 0 * v = -1 by grind]; grind
  rw [e1, e2, e3, e4]; unfold side; clear e1 e2 e3 e4 G P D n0 n1 n2 N a b d hm H; grind
omit H hm in
/-- the density at the outer edge in the coordinate 1/z -/
theorem ring_out {m m1 : α → α → α} (e : Same2 m m1) {c s r v : α} (h : c ^ 2 + s ^ 2 = 1) (r0 : 0 < r) :
    mm 1 v ^ 2 * r * m (r * ((c - s * v) * mm 1 v)) (r * ((s + c * v) * mm 1 v)) =
    1 / (2 * r ^ 2) * (1 / (2 * r) * m1 (1 / (2 * r) * (c - s * v)) (1 / (2 * r) * -(s + c * v))) := by
  have i := ne1 v; have j := inv1 r0; have o := OrderedRing.zero_lt_one (R := α)
  have q : mm 1 v = 2 * (1 + v ^ 2)⁻¹ := by unfold mm qq; grind
  have p := inv_pos (show 0 < 1 + v ^ 2 by have := OrderedRing.sq_nonneg (a := v); grind)
  have r1 : (1 : α) / (2 * r) = r⁻¹ / 2 := by rw [Field.div_eq_mul_inv, inv_eq (show 2 * r * (r⁻¹ / 2) = 1 by grind)]; grind
  have r2 : (1 : α) / (2 * r ^ 2) = r⁻¹ ^ 2 / 2 := by rw [Field.div_eq_mul_inv, inv_eq (show 2 * r ^ 2 * (r⁻¹ ^ 2 / 2) = 1 by grind)]; grind
  rw [r1, r2, q]; clear q r1 r2
  have P := OrderedRing.mul_pos (pow_ps r0 2) p
  generalize (1 + v ^ 2)⁻¹ = I at *; generalize r⁻¹ = J at *
  -- |z|² = 4 r²/(1 + v²)
  have w : (c - s * v) ^ 2 + (s + c * v) ^ 2 = 1 + v ^ 2 := by grind
  generalize c - s * v = x at *; generalize s + c * v = y at *
  have n : (r * (x * (2 * I))) ^ 2 + (r * (y * (2 * I))) ^ 2 = 4 * r ^ 2 * I := by
    rw [show (r * (x * (2 * I))) ^ 2 + (r * (y * (2 * I))) ^ 2 = 4 * r ^ 2 * I * ((x ^ 2 + y ^ 2) * I) by grind, w, i]; grind
  have k : 4 * r ^ 2 * I * (J ^ 2 * (1 + v ^ 2) / 4) = 1 := by
    rw [show 4 * r ^ 2 * I * (J ^ 2 * (1 + v ^ 2) / 4) = (r * J) ^ 2 * ((1 + v ^ 2) * I) by grind, i, j]; grind
  have l : ∀ t, r * (t * (2 * I)) * (J ^ 2 * (1 + v ^ 2) / 4) = J / 2 * t := fun t => by
    rw [show r * (t * (2 * I)) * (J ^ 2 * (1 + v ^ 2) / 4) = (r * J) * ((1 + v ^ 2) * I) * (J / 2 * t) by grind, i, j]; grind
  rw [e _ _ (Classical.byContradiction fun k => ?_), n, inv_eq k, l, show -(r * (y * (2 * I))) = r * (-y * (2 * I)) by grind, l]
  · generalize m1 _ _ = f
    rw [show (2 * I) ^ 2 * r * ((J ^ 2 * (1 + v ^ 2) / 4) ^ 2 * f) = (r * J) * ((1 + v ^ 2) * I) ^ 2 * (J ^ 3 / 4 * f) by grind, i, j]; grind
  · have a : r * (x * (2 * I)) = 0 := by grind
    have b : r * (y * (2 * I)) = 0 := by grind
    rw [a, b] at n; grind
/-- the growth of a band is the difference of the integrals over its outer and its inner edge -/
theorem ring_D {m1 : α → α → α} (hm1 : Smooth m1) (e : Same2 m m1) {c s r : α} (h : c ^ 2 + s ^ 2 = 1) (r0 : 0 < r) :
    HasD (ring m c s) (1 / (2 * r ^ 2) * side m1 c (-s) (1 / (2 * r)) - 1/2 * side m c s (1/2 * r)) r := by
  obtain ⟨a, b, d⟩ := hm.d
  have N : ∀ {s} {A B : X3 α → α}, Near s A → Near s B → Near s (fun p => m (A p) (B p)) ∧ Near s (fun p => d1 m (A p) (B p)) ∧ Near s fun p => d2 m (A p) (B p) :=
    fun p q => ⟨hm.near H p q, a.near H p q, b.near H p q⟩
  obtain ⟨M, M'⟩ := Near.mm H (s := r) .u .v
  obtain ⟨n0, n1, n2⟩ := N (s := r) (A := fun p => p.1 * ((c - s * p.2.2) * mm p.2.1 p.2.2)) (B := fun p => p.1 * ((s + c * p.2.2) * mm p.2.1 p.2.2)) (by near) (by near)
  have D := int2_D H (s0 := r) (f := fun p => mu p.2.2 * mm p.2.1 p.2.2 * p.1 ^ 2 * m (p.1 * ((c - s * p.2.2) * mm p.2.1 p.2.2)) (p.1 * ((s + c * p.2.2) * mm p.2.1 p.2.2)))
    (f1 := fun p => mu p.2.2 * mm p.2.1 p.2.2 * (2 * p.1 * m (p.1 * ((c - s * p.2.2) * mm p.2.1 p.2.2)) (p.1 * ((s + c * p.2.2) * mm p.2.1 p.2.2)) +
      p.1 ^ 2 * (d1 m (p.1 * ((c - s * p.2.2) * mm p.2.1 p.2.2)) (p.1 * ((s + c * p.2.2) * mm p.2.1 p.2.2)) * ((c - s * p.2.2) * mm p.2.1 p.2.2) +
        d2 m (p.1 * ((c - s * p.2.2) * mm p.2.1 p.2.2)) (p.1 * ((s + c * p.2.2) * mm p.2.1 p.2.2)) * ((s + c * p.2.2) * mm p.2.1 p.2.2)))) (by near) (by near)
    ⟨1, OrderedRing.zero_lt_one, fun s' u v _ _ _ => ((((HasD.id s').mul (HasD.id s')).mul (hm.chain H (mulr ((c - s * v) * mm u v) (HasD.id s')) (mulr ((s + c * v)
        * mm u v) (HasD.id s')))).smul (mu v * mm u v)).congr
      (fun _ => by grind) (by dsimp only; grind)⟩
  refine D.congr (fun _ => rfl) ?_
  let F := fun u v => mm u v ^ 2 * r * m (r * ((c - s * v) * mm u v)) (r * ((s + c * v) * mm u v))
  let F1 := fun u v => 2 * mm u v * mu v * r * m (r * ((c - s * v) * mm u v)) (r * ((s + c * v) * mm u v)) + mm u v ^ 2 * r *
    (d1 m (r * ((c - s * v) * mm u v)) (r * ((s + c * v) * mm u v)) * (r * ((c - s * v) * mu v)) + d2 m (r * ((c - s * v) * mm u v)) (r * ((s + c * v) * mm u v))
        * (r * ((s + c * v) * mu v)))
  have G := green H (F := F) (F1 := F1) (G := fun _ _ => 0) (G1 := fun _ _ => 0)
    (fun t _ => by
      obtain ⟨M, M'⟩ := Near.mm H (s := t) .s .v
      have := (N (s := t) (A := fun p => r * ((c - s * p.2.2) * mm p.1 p.2.2)) (B := fun p => r * ((s + c * p.2.2) * mm p.1 p.2.2)) (by near) (by near)).1; unfold F; near)
    (fun t _ => by
      obtain ⟨M, M'⟩ := Near.mm H (s := t) .s .v
      obtain ⟨_, _, _⟩ := N (s := t) (A := fun p => r * ((c - s * p.2.2) * mm p.1 p.2.2)) (B := fun p =>
          r * ((s + c * p.2.2) * mm p.1 p.2.2)) (by near) (by near); unfold F1; near)
    (fun _ _ => .cst 0)
    (fun x _ => ⟨1, OrderedRing.zero_lt_one, fun t v _ _ => by
      have q := (mm_D t v).1
      exact ((mulr r (q.mul q)).mul (hm.chain H ((q.smul (c - s * v)).smul r) ((q.smul (s + c * v)).smul r))).congr (fun _ => by unfold F; grind) (by unfold F1; grind)⟩)
    fun _ y _ _ => .cst 0 y
  rw [show (fun u v => mu v * mm u v * (2 * r * m (r * ((c - s * v) * mm u v)) (r * ((s + c * v) * mm u v)) +
      r ^ 2 * (d1 m (r * ((c - s * v) * mm u v)) (r * ((s + c * v) * mm u v)) * ((c - s * v) * mm u v) + d2 m (r * ((c - s * v) * mm u v)) (r * ((s + c * v) * mm u v))
          * ((s + c * v) * mm u v)))) =
    fun u v => F1 u v + 0 by funext u v; unfold F1; grind, G]
  have e1 := (edge H (q := F (-1)) (side_prm H hm c s (1/2 * r)) (1/2)).1 fun v _ => by
    have i := ne1 v
    unfold F; rw [show mm (-1) v = 1/2 by unfold mm qq; generalize (1 + v ^ 2)⁻¹ = I at *; grind, show r * ((c - s * v) * (1/2)) = 1/2 * r * (c - s * v) by grind,
      show r * ((s + c * v) * (1/2)) = 1/2 * r * (s + c * v) by grind]; grind
  have e2 := (edge H (q := F 1) (side_prm H hm1 c (-s) (1 / (2 * r))) (1 / (2 * r ^ 2))).2 fun v _ => by
    unfold F; rw [ring_out e h r0, show c - -s * -v = c - s * v by grind, show -s + c * -v = -(s + c * v) by grind]
  have z : integral (-1) 1 (fun _ : α => 0) = 0 := by rw [integral_eq H (by grind) fun x _ _ => .cst 0 x]; grind
  rw [z, e1, e2]; unfold side; clear e1 e2 z G D F F1 n0 n1 n2 N M M' a b d hm hm1 e H; grind
end
/-- the integral over the six faces of the density at the point r z -/
noncomputable def mass (m0 m1 : α → α → α) (r : α) : α :=
  box m0 (1/2 * r) + box m1 (1 / (2 * r)) + ring m0 1 0 r + ring m0 0 1 r + ring m0 (-1) 0 r + ring m0 0 (-1) r
/-- it does not depend on r -/
theorem mass_eq (H : Complete α) {m0 m1 : α → α → α} (h0 : Smooth m0) (h1 : Smooth m1) (e : Same2 m0 m1) {r : α} (hr : 1 ≤ r) : mass m0 m1 r = mass m0 m1 1 := by
  have o := OrderedRing.zero_lt_one (R := α)
  have D : ∀ t, 1 ≤ t → t ≤ r → HasD (mass m0 m1) 0 t ∧ Bd (0 : α) 0 := fun t a _ => by
    have t0 : 0 < t := by grind
    have i := inv1 t0
    have I : ∀ t : α, 1 / (2 * t) = 1/2 * t⁻¹ := fun t => by
      by_cases c : t = 0
      · subst c; rw [Semiring.mul_zero, Field.div_eq_mul_inv, Field.inv_zero]; grind
      · have := Field.mul_inv_cancel c; rw [Field.div_eq_mul_inv, inv_eq (show 2 * t * (1/2 * t⁻¹) = 1 by grind)]; grind
    have J : HasD (fun t : α => 1 / (2 * t)) (-(1 / (2 * t ^ 2))) t := (((HasD.id t).inv (by grind)).smul (1/2)).congr I (by
      rw [Field.div_eq_mul_inv, inv_eq (show 2 * t ^ 2 * (1/2 * (t⁻¹ * t⁻¹)) = 1 by grind)]; grind)
    have a0 := (box_D H h0 (1/2 * t)).comp ((HasD.id t).smul (1/2)); have a1 := HasD.comp (φ := fun t => 1 / (2 * t)) (box_D H h1 (1 / (2 * t))) J
    have b := fun {c s : α} (h : c ^ 2 + s ^ 2 = 1) => ring_D H h0 h1 e h t0
    refine ⟨((((((a0.add a1).add (b (c := 1) (s := 0) (by grind))).add (b (c := 0) (s := 1) (by grind))).add (b (c := -1) (s := 0) (by grind)))).add
      (b (c := 0) (s := -1) (by grind))).congr (fun _ => rfl) ?_, by constructor <;> grind⟩
    rw [show -(0 : α) = 0 by grind, show - -(1 : α) = 1 by grind]; clear a0 a1 b J I i e h0 h1 H; generalize 1 / (2 * t ^ 2) = q; grind
  have := mean H hr D; grind [Bd]
/-! ## The density of a surface -/
/-- ε/(|P - c|² + ε)² dA -/
noncomputable def dens (P : α → α → Vec α) (c : Vec α) (ε x y : α) : α := ε * ker c ε (P x y) ^ 2 * sqrt (gg (du P x y) (dv P x y))
/-- P has no crease -/
def Imm (P : α → α → Vec α) : Prop := ∀ x y, 0 < gg (du P x y) (dv P x y)
theorem sqrt_hom (H : Complete α) {D t : α} (d0 : 0 < D) (t0 : 0 < t) : sqrt (D ^ 2 * t) = D * sqrt t := by
  obtain ⟨a, b⟩ := sqrt_ok H t0; obtain ⟨c, d⟩ := sqrt_ok H (OrderedRing.mul_pos (pow_ps d0 2) t0)
  have := OrderedRing.mul_pos d0 a
  generalize sqrt (D ^ 2 * t) = p at *; generalize sqrt t = q at *
  have := Field.of_mul_eq_zero (show (p - D * q) * (p + D * q) = 0 by grind); grind
theorem pos_of {D t : α} (h : 0 < D ^ 2 * t) : 0 < t := Classical.byContradiction fun n => by
  have := mul_nn (OrderedRing.sq_nonneg (a := D)) (show 0 ≤ -t by grind); grind
/-- the density in another chart -/
theorem dens_sub {H : Complete α} {P Q : α → α → Vec α} {c : Vec α} {ε u v x y D : α} (e : Q u v = P x y) (h : gg (du Q u v) (dv Q u v) = D ^ 2 * gg (du P x y) (dv P x y))
    (d0 : 0 < D) (p : 0 < gg (du P x y) (dv P x y)) : dens Q c ε u v = D * dens P c ε x y := by
  unfold dens; rw [h, sqrt_hom H d0 p, e]; grind
section
variable (H : Complete α)
include H
theorem area_sm {P : α → α → Vec α} (hP : Sm P) (p : Imm P) : Smooth fun x y => sqrt (gg (du P x y) (dv P x y)) := by
  have dot : ∀ {P Q : α → α → Vec α}, Sm P → Sm Q → Smooth fun x y => Spec.dot (P x y) (Q x y) := fun p q =>
    (((p 0).mul H (q 0)).add H ((p 1).mul H (q 1))).add H ((p 2).mul H (q 2))
  have a := hP.d.1; have b := hP.d.2
  exact (((dot a a).mul H (dot b b)).sub H ((dot a b).pow H 2)).sqrt H p
theorem dens_sm {P : α → α → Vec α} (hP : Sm P) (p : Imm P) (c : Vec α) {ε : α} (e0 : 0 < ε) : Smooth (dens P c ε) := by
  have k : ∀ i, Smooth fun x y => P x y i - c i := fun i => (hP i).sub H (.cst H _)
  have q := (((((k 0).mul H (k 0)).add H ((k 1).mul H (k 1))).add H ((k 2).mul H (k 2))).add H (.cst H ε)).inv H fun u v => ker_ok c e0 _
  exact ((Smooth.cst H ε).mul H (q.pow H 2)).mul H (area_sm H hP p)
/-- the two coordinates z and 1/z -/
theorem inv_gg {P Q : α → α → Vec α} (hP : Sm P) (e : ∀ x y, x ≠ 0 ∨ y ≠ 0 → Q x y = P (x * (x ^ 2 + y ^ 2)⁻¹) (-y * (x ^ 2 + y ^ 2)⁻¹)) {x y : α} (n : x ≠ 0 ∨ y ≠ 0) :
    0 < (x ^ 2 + y ^ 2)⁻¹ ^ 2 ∧ gg (du Q x y) (dv Q x y) = ((x ^ 2 + y ^ 2)⁻¹ ^ 2) ^ 2 *
      gg (du P (x * (x ^ 2 + y ^ 2)⁻¹) (-y * (x ^ 2 + y ^ 2)⁻¹)) (dv P (x * (x ^ 2 + y ^ 2)⁻¹) (-y * (x ^ 2 + y ^ 2)⁻¹)) := by
  have o := OrderedRing.zero_lt_one (R := α)
  have r0 : 0 < x ^ 2 + y ^ 2 := by have := Geo.rc_pos ⟨x, y⟩ n; unfold Co.reConj at this; grind
  have i := inv1 r0; have ip := inv_pos r0
  have X : HasD (fun t => (t ^ 2 + y ^ 2)⁻¹) (-(2 * x * ((x ^ 2 + y ^ 2)⁻¹ * (x ^ 2 + y ^ 2)⁻¹))) x :=
    ((((HasD.id x).mul (HasD.id x)).add (.cst (y ^ 2) x)).congr (g := fun t => t ^ 2 + y ^ 2) (fun t => by grind) (show 2 * x = _ by grind)).inv (by grind)
  have Y : HasD (fun t => (x ^ 2 + t ^ 2)⁻¹) (-(2 * y * ((x ^ 2 + y ^ 2)⁻¹ * (x ^ 2 + y ^ 2)⁻¹))) y :=
    (((HasD.cst (x ^ 2) y).add ((HasD.id y).mul (HasD.id y))).congr (g := fun t => x ^ 2 + t ^ 2) (fun t => by grind) (show 2 * y = _ by grind)).inv (by grind)
  have B : Box (fun x y => Q x y = P (x * (x ^ 2 + y ^ 2)⁻¹) (-y * (x ^ 2 + y ^ 2)⁻¹)) x y := by
    have k : ∀ z : α, z ≠ 0 → ∃ d, 0 < d ∧ ∀ t, -d < t → t < d → z + t ≠ 0 := fun z hz => by
      obtain ⟨d, hd, k⟩ := abs_ex z; have := hd.nonneg; exact ⟨d, by grind, fun t _ _ => by grind⟩
    rcases n with n | n
    · obtain ⟨d, d0, k⟩ := k x n; exact ⟨d, d0, fun s t a b _ _ => e _ _ (.inl (k s a b))⟩
    · obtain ⟨d, d0, k⟩ := k y n; exact ⟨d, d0, fun s t _ _ a b => e _ _ (.inr (k t a b))⟩
  obtain ⟨a, b⟩ := tangent H hP (X := fun x y => x * (x ^ 2 + y ^ 2)⁻¹) (Y := fun x y =>
      -y * (x ^ 2 + y ^ 2)⁻¹) B ⟨(HasD.id x).mul X, Y.smul x⟩ ⟨X.smul (-y), (HasD.id y).neg.mul Y⟩
  refine ⟨pow_ps ip 2, ?_⟩
  rw [a, b, gg_cmb]; generalize (gg _ _ : α) = g; clear a b B X Y e hP H n; generalize (x ^ 2 + y ^ 2)⁻¹ = I at *
  congr 2; rw [show (1 * I + x * -(2 * x * (I * I))) * (-1 * I + -y * -(2 * y * (I * I))) - x * -(2 * y * (I * I)) * (-y * -(2 * x * (I * I))) =
    2 * ((x ^ 2 + y ^ 2) * I) * I ^ 2 - I ^ 2 by grind, i]; grind
variable {f : Surf α} (hf : OnSphere f)
include hf
omit H in
theorem ch_inv : (∀ x y, x ≠ 0 ∨ y ≠ 0 → ch0 f x y = ch1 f (x * (x ^ 2 + y ^ 2)⁻¹) (-y * (x ^ 2 + y ^ 2)⁻¹)) ∧
    ∀ x y, x ≠ 0 ∨ y ≠ 0 → ch1 f x y = ch0 f (x * (x ^ 2 + y ^ 2)⁻¹) (-y * (x ^ 2 + y ^ 2)⁻¹) := by
  have k : ∀ x y : α, x ≠ 0 ∨ y ≠ 0 → (⟨x, y⟩ : Co α) = ⟨x, y⟩ * ⟨1, 0⟩ ∧ (⟨1, 0⟩ : Co α) = ⟨x, y⟩ * ⟨x * (x ^ 2 + y ^ 2)⁻¹, -y * (x ^ 2 + y ^ 2)⁻¹⟩ := fun x y n => by
    have i := inv1 (show 0 < x ^ 2 + y ^ 2 by have := Geo.rc_pos ⟨x, y⟩ n; unfold Co.reConj at this; grind)
    generalize (x ^ 2 + y ^ 2)⁻¹ = I at *; constructor <;> apply ce <;> simp only [mre, mim] <;> grind
  constructor <;> intro x y n <;> obtain ⟨a, b⟩ := k x y n <;> unfold ch0 ch1
  · exact (congr (congrArg f a) b).trans (hf.point ⟨x, y⟩ _ _ n)
  · exact (congr (congrArg f b) a).trans (hf.point ⟨x, y⟩ _ _ n)
/-- the area elements on the faces -/
theorem face_gg (u v : α) : gg (du (fc f 0) u v) (dv (fc f 0) u v) = (1/2 * (1/2)) ^ 2 * gg (du (ch0 f) (1/2 * u) (1/2 * v)) (dv (ch0 f) (1/2 * u) (1/2 * v)) ∧
    gg (du (fc f 1) u v) (dv (fc f 1) u v) = (1/2 * (1/2)) ^ 2 * gg (du (ch1 f) (1/2 * u) (1/2 * v)) (dv (ch1 f) (1/2 * u) (1/2 * v)) ∧
    ∀ c s, c ^ 2 + s ^ 2 = 1 → gg (du (band f c s) u v) (dv (band f c s) u v) =
      (mu v * mm u v) ^ 2 * gg (du (ch0 f) ((c - s * v) * mm u v) ((s + c * v) * mm u v)) (dv (ch0 f) ((c - s * v) * mm u v) ((s + c * v) * mm u v)) := by
  have X : HasD (fun t => (fun u _ => 1/2 * u : α → α → α) t v) (1/2) u ∧ HasD ((fun u _ => 1/2 * u : α → α → α) u) 0 v := ⟨((HasD.id u).smul (1/2)).congr (fun _ =>
      rfl) (by grind), .cst _ _⟩
  have Y : HasD (fun t => (fun _ v => 1/2 * v : α → α → α) t v) 0 u ∧ HasD ((fun _ v => 1/2 * v : α → α → α) u) (1/2) v :=
      ⟨.cst _ _, ((HasD.id v).smul (1/2)).congr (fun _ => rfl) (by grind)⟩
  refine ⟨?_, ?_, fun c s h => ?_⟩
  · obtain ⟨a, b⟩ := tangent H (hf.ch H).1 (Q := fc f 0) (.all (fun _ _ => rfl) u v) X Y
    rw [a, b, gg_cmb]; grind
  · obtain ⟨a, b⟩ := tangent H (hf.ch H).2 (Q := fc f 1) (.all (fun _ _ => rfl) u v) X Y
    rw [a, b, gg_cmb]; grind
  · obtain ⟨X, Y, d⟩ := band_D h u v
    obtain ⟨a, b⟩ := tangent H (hf.ch H).1 (Q := band f c s) (X := fun u v => (c - s * v) * mm u v) (Y := fun u v => (s + c * v) * mm u v) (.all (fun _ _ =>
        band0 hf ..) u v) X Y
    rw [a, b, gg_cmb, d]
/-- without creases on the faces there are none in the two coordinates, because the faces cover the sphere -/
theorem ch_imm (im : Immersed f) : Imm (ch0 f) ∧ Imm (ch1 f) := by
  have pos : ∀ i u v, Bd u 1 → Bd v 1 → 0 < gg (du (fc f i) u v) (dv (fc f i) u v) := fun i u v a b => im i u v a.1 a.2 b.1 b.2
  obtain ⟨f2, f3, f4, f5⟩ := fc_band f
  have o := OrderedRing.zero_lt_one (R := α)
  have A : Imm (ch0 f) := fun x y => by
    obtain ⟨i, u, v, hu, hv, h⟩ := Geo.cov x y
    have p := pos i u v hu hv; have i1 := ne1 v
    have B : ∀ c s : α, c ^ 2 + s ^ 2 = 1 → fc f i = band f c s → Co.mul ⟨x, y⟩ ⟨1, -v⟩ = ⟨c * qq u v, s * qq u v⟩ → 0 < gg (du (ch0 f) x y) (dv (ch0 f) x y) :=
        fun c s q e h => by
      rw [e, (face_gg H hf u v).2.2 c s q] at p
      have := pos_of p
      simp only [Co.mul, Co.mk.injEq] at h
      rwa [show (c - s * v) * mm u v = x by unfold mm; generalize (1 + v ^ 2)⁻¹ = I at *; clear p this; grind,
        show (s + c * v) * mm u v = y by unfold mm; generalize (1 + v ^ 2)⁻¹ = I at *; clear p this; grind] at this
    match i with
    | 0 =>
      rw [(face_gg H hf u v).1] at p; have := pos_of p
      simp only [Co.mul, face, Co.mk.injEq] at h; rwa [show 1/2 * u = x by grind, show 1/2 * v = y by grind] at this
    | 1 =>
      rw [(face_gg H hf u v).2.1] at p; have := pos_of p
      simp only [Co.mul, face, Co.mk.injEq] at h
      have n : x ≠ 0 ∨ y ≠ 0 := by grind
      have r0 : 0 < x ^ 2 + y ^ 2 := by have := Geo.rc_pos ⟨x, y⟩ n; unfold Co.reConj at this; grind
      have i := inv1 r0
      obtain ⟨a, b⟩ := inv_gg H (hf.ch H).2 (ch_inv hf).1 n
      rw [b, show x * (x ^ 2 + y ^ 2)⁻¹ = 1/2 * u by generalize (x ^ 2 + y ^ 2)⁻¹ = I at *; clear a b p this pos; grind,
        show -y * (x ^ 2 + y ^ 2)⁻¹ = 1/2 * v by generalize (x ^ 2 + y ^ 2)⁻¹ = I at *; clear a b p this pos; grind]
      exact OrderedRing.mul_pos (pow_ps a 2) this
    | 2 => exact B 1 0 (by grind) f2 (h.trans (by simp only [face, Co.mk.injEq]; unfold qq; grind))
    | 3 => exact B 0 1 (by grind) f3 (h.trans (by simp only [face, Co.mk.injEq]; unfold qq; grind))
    | 4 => exact B (-1) 0 (by grind) f4 (h.trans (by simp only [face, Co.mk.injEq]; unfold qq; grind))
    | 5 => exact B 0 (-1) (by grind) f5 (h.trans (by simp only [face, Co.mk.injEq]; unfold qq; grind))
  refine ⟨A, fun x y => ?_⟩
  by_cases n : x ≠ 0 ∨ y ≠ 0
  · obtain ⟨a, b⟩ := inv_gg H (hf.ch H).1 (ch_inv hf).2 n
    rw [b]; exact OrderedRing.mul_pos (pow_ps a 2) (A _ _)
  · have o' : Bd (0 : α) 1 := Bd.zero.mono (lle o)
    have p := pos 1 0 0 o' o'
    rw [(face_gg H hf 0 0).2.1] at p; have := pos_of p
    rwa [show x = 1/2 * (0 : α) by grind, show y = 1/2 * (0 : α) by grind]
/-- PART B: the bound of `simon` for the density at the points r z, r ≥ 1. The four bands are left out. -/
theorem simon_turn (im : Immersed f) (c : Vec α) {ε r : α} (e0 : 0 < ε) (hr : 1 ≤ r) :
    4 * (box (dens (ch0 f) c ε) (1/2 * r) + box (dens (ch1 f) c ε) (1 / (2 * r))) ≤ energy f := by
  obtain ⟨_, S⟩ := simon H hf c e0 im
  obtain ⟨p0, p1⟩ := ch_imm H hf im; obtain ⟨s0, s1⟩ := hf.ch H
  have h0 := dens_sm H s0 p0 c e0; have h1 := dens_sm H s1 p1 c e0
  have o := OrderedRing.zero_lt_one (R := α)
  have E := mass_eq H h0 h1 (fun x y n => by
    obtain ⟨a, b⟩ := inv_gg H s1 (ch_inv hf).1 n
    exact dens_sub (H := H) ((ch_inv hf).1 x y n) b a (p1 _ _)) hr
  obtain ⟨f2, f3, f4, f5⟩ := fc_band f
  have K : ∀ i, (integral2 fun u v => ε * ker c ε (f (face i u v).1 (face i u v).2) ^ 2 * sqrt (g (on f i u v))) = integral2 (dens (fc f i) c ε) := fun _ => rfl
  have C : ∀ {F G : α → α → α}, (∀ u v, Bd u 1 → Bd v 1 → F u v = G u v) → integral2 F = integral2 G := fun h =>
    int_congr fun u a b => int_congr fun v a' b' => h u v ⟨a, b⟩ ⟨a', b'⟩
  have k0 : integral2 (dens (fc f 0) c ε) = box (dens (ch0 f) c ε) (1/2 * 1) := by
    unfold box; refine C fun u v _ _ => ?_
    rw [dens_sub (H := H) (P := ch0 f) (Q := fc f 0) (D := 1/2 * (1/2)) (u := u) (v := v) (x := 1/2 * u) (y :=
        1/2 * v) rfl (face_gg H hf u v).1 (by grind) (p0 _ _), show 1/2 * (1 : α) = 1/2 by grind]; grind
  have k1 : integral2 (dens (fc f 1) c ε) = box (dens (ch1 f) c ε) (1 / (2 * 1)) := by
    unfold box; refine C fun u v _ _ => ?_
    rw [dens_sub (H := H) (P := ch1 f) (Q := fc f 1) (D := 1/2 * (1/2)) (u := u) (v := v) (x := 1/2 * u) (y :=
        1/2 * v) rfl (face_gg H hf u v).2.1 (by grind) (p1 _ _), show 1 / (2 * (1 : α)) = 1/2 by grind]; grind
  have kb : ∀ c' s' : α, c' ^ 2 + s' ^ 2 = 1 → integral2 (dens (band f c' s') c ε) = ring (dens (ch0 f) c ε) c' s' 1 := fun c' s' h => by
    unfold ring; refine C fun u v a b => ?_
    have p := mm_pos a b
    rw [dens_sub (H := H) (band0 hf ..) ((face_gg H hf u v).2.2 c' s' h) (OrderedRing.mul_pos p.1 p.2) (p0 _ _), show ∀ x : α, 1 * x = x by intros; grind,
        show ∀ x : α, 1 * x = x by intros; grind]; grind
  have nn : ∀ c' s' : α, 0 ≤ ring (dens (ch0 f) c ε) c' s' r := fun c' s' => by
    obtain ⟨M, M'⟩ := Near.mm H (s := (0 : α)) .u .v
    have n := h0.near H (s := 0) (U := fun p => r * ((c' - s' * p.2.2) * mm p.2.1 p.2.2)) (V := fun p => r * ((s' + c' * p.2.2) * mm p.2.1 p.2.2)) (by near) (by near)
    have := (rules H).mono (fun _ _ => 0 * (0 * 0)) (fun u v => mu v * mm u v * r ^ 2 * dens (ch0 f) c ε (r * ((c' - s' * v) * mm u v)) (r * ((s' + c' * v) * mm u v)))
      (.cst _) (by unfold Sq; near) fun u v a b a' b' => by
        have p := mm_pos ⟨a, b⟩ ⟨a', b'⟩
        have := mul_nn (mul_nn (lle (OrderedRing.mul_pos p.1 p.2)) (OrderedRing.sq_nonneg (a :=
            r))) (show 0 ≤ dens (ch0 f) c ε (r * ((c' - s' * v) * mm u v)) (r * ((s' + c' * v) * mm u v)) from
          mul_nn (mul_nn (lle e0) (OrderedRing.sq_nonneg)) (lle (sqrt_ok H (p0 _ _)).1))
        rw [show (0 : α) * (0 * 0) = 0 by grind]; exact this
    rwa [((rules H).smul 0 (fun _ _ => 0 * 0) (Near.cst (s0 := 0) (0 * 0))).2, Semiring.zero_mul] at this
  simp only [K] at S
  rw [k0, k1, f2, f3, f4, f5, kb _ _ (by grind), kb _ _ (by grind), kb _ _ (by grind), kb _ _ (by grind)] at S
  have := nn 1 0; have := nn 0 1; have := nn (-1) 0; have := nn 0 (-1)
  unfold mass at E; clear K C k0 k1 kb nn h0 h1 p0 p1 s0 s1 f2 f3 f4 f5; grind
end
end Plane
