/- The energy of the surfaces of the path, on the six faces. A change of coordinates (X, Y) multiplies the density by its determinant. -/
import Density
import Halfway
import Change
open Lean Lean.Grind Std Spec Geo
open Cert hiding dot
universe w
namespace Energy
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- a function has only one derivative -/
theorem HasD_unique {f : α → α} {a b x : α} (h : HasD f a x) (k : HasD f b x) : a = b := by
  have h := h.sub k; obtain ⟨r, hr, c⟩ := abs_ex (a - b); by_cases z : a - b = 0
  · grind
  obtain ⟨δ, d0, h⟩ := h (r / 2) (by have := hr.nonneg; grind)
  have := h (δ / 2) (δ / 2) (by grind) (by grind) (by grind) (by grind)
  have := OrderedRing.mul_pos d0 (show 0 < r by have := hr.nonneg; grind)
  clear h hr k; rcases c with rfl | rfl <;> grind
theorem deriv_eq {f : α → α} {a x : α} (h : HasD f a x) : deriv f x = a := by
  have k : ∃ d, HasD f d x := ⟨a, h⟩; unfold deriv; rw [dite_eq_left k]; exact HasD_unique k.choose_spec h
theorem deriv_near {f f' : α → α} {x : α} (e : Nr fun t => f (x + t) = f' (x + t)) : deriv f x = deriv f' x :=
  congrArg (fun P : α → Prop => open Classical in if h : ∃ d, P d then h.choose else 0) (funext fun _ => propext ⟨fun h => h.near (e.imp fun _ h => h.symm), fun h => h.near e⟩)
theorem deriv_neg (f : α → α) (x : α) : deriv (fun t => -f t) x = -deriv f x := by
  by_cases k : ∃ d, HasD f d x
  · obtain ⟨a, h⟩ := k; rw [deriv_eq h, deriv_eq h.neg]
  · unfold deriv; rw [dite_eq_right k, dite_eq_right fun ⟨a, h⟩ => k ⟨-a, h.neg.congr (fun _ => by grind) rfl⟩]; grind
/-- g and h are the same for a surface and for the surface turned by a quarter -/
def Same (d e : Parts α) : Prop := g d = g e ∧ ∀ rt, h d rt = h e rt
theorem same_quart (P : α → α → Vec α) (x y : α) : Same (parts (fun x y => Geo.quart (P x y)) x y) (parts P x y) := by
  have e : ∀ (f : α → Vec α) x c, deriv (fun t => Geo.quart (f t) c) x = Geo.quart (fun c => deriv (fun t => f t c) x) c := fun f x c => by
    match c with | 0 => exact deriv_neg _ _ | 1 | 2 => rfl
  have a : ∀ u v : Vec α, dot (Geo.quart u) (Geo.quart v) = dot u v := fun u v => by simp only [Spec.dot, Geo.quart]; grind
  have b : ∀ u v : Vec α, cross (Geo.quart u) (Geo.quart v) = Geo.quart (cross u v) := fun u v => by
    funext c; match c with | 0 | 1 | 2 => simp only [cross, Geo.quart]; grind
  constructor <;> (try intro rt) <;> simp only [parts, e, h, g, M, E1, F1, G1, normal, a, b]
/-- n quarter turns -/
def rot : Nat → Vec α → Vec α
  | 0, p => p | n + 1, p => Geo.quart (rot n p)
theorem same_rot (n : Nat) (P : α → α → Vec α) (x y : α) : Same (parts (fun x y => rot n (P x y)) x y) (parts P x y) := by
  induction n with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ n i => have a := same_quart (fun x y => rot n (P x y)) x y; exact ⟨a.1.trans i.1, fun rt => (a.2 rt).trans (i.2 rt)⟩
/-- p holds near (u, v) -/
def Box (p : α → α → Prop) (u v : α) : Prop := ∃ δ, 0 < δ ∧ ∀ a b, -δ < a → a < δ → -δ < b → b < δ → p (u + a) (v + b)
theorem Box.all {p : α → α → Prop} (h : ∀ u v, p u v) (u v : α) : Box p u v := ⟨1, OrderedRing.zero_lt_one, fun _ _ _ _ _ _ => h _ _⟩
/-- the partial derivatives at (u, v) depend on the surface near (u, v) only -/
theorem parts_near {P Q : α → α → Vec α} {u v : α} (e : Box (fun u v => P u v = Q u v) u v) : parts P u v = parts Q u v := by
  obtain ⟨δ, d0, e⟩ := e; obtain ⟨d, k, k'⟩ : ∃ d, 0 < d ∧ d + d ≤ δ := ⟨δ / 2, by grind, by grind⟩
  have X : ∀ a b c, -d < a → a < d → -d < b → b < d → deriv (fun t => P t (v + b) c) (u + a) = deriv (fun t => Q t (v + b) c) (u + a) := fun a b c _ _ _ _ =>
    deriv_near ⟨d, k, fun t _ _ => by dsimp only at *; rw [show u + a + t = u + (a + t) by grind, e _ _ (by grind) (by grind) (by grind) (by grind)]⟩
  have Y : ∀ b c, -d < b → b < d → deriv (fun t => P u t c) (v + b) = deriv (fun t => Q u t c) (v + b) := fun b c _ _ =>
    deriv_near ⟨d, k, fun t _ _ => by have := e 0 (b + t) (by grind) (by grind) (by grind) (by grind); dsimp only at *; rw [show u + 0 = u by grind] at this; rw [show v + b + t = v + (b + t) by grind, this]⟩
  have z : ∀ x : α, x + 0 = x := fun x => by grind
  simp only [parts]; congr <;> funext c
  · have := X 0 0 c; simp only [z] at this; exact this (by grind) k (by grind) k
  · have := Y 0 c; simp only [z] at this; exact this (by grind) k
  · exact deriv_near ⟨d, k, fun t a b => by have := X t 0 c a b (by grind) k; simp only [z] at this; exact this⟩
  · exact deriv_near ⟨d, k, fun t a b => by have := X 0 t c (by grind) k a b; simp only [z] at this; exact this⟩
  · exact deriv_near ⟨d, k, fun t a b => Y t c a b⟩
/-! ## change of coordinates -/
/-- the partial derivatives of P(X(u,v), Y(u,v)), from those of P and of X, Y -/
def _root_.Spec.Parts.sub (d : Parts α) (Xu Xv Yu Yv a b c a' b' c' : α) : Parts α where
  x i := d.x i * Xu + d.y i * Yu
  y i := d.x i * Xv + d.y i * Yv
  xx i := d.xx i * Xu^2 + 2 * d.xy i * Xu * Yu + d.yy i * Yu^2 + d.x i * a + d.y i * a'
  xy i := d.xx i * (Xu * Xv) + d.xy i * (Xu * Yv + Xv * Yu) + d.yy i * (Yu * Yv) + d.x i * b + d.y i * b'
  yy i := d.xx i * Xv^2 + 2 * d.xy i * Xv * Yv + d.yy i * Yv^2 + d.x i * c + d.y i * c'
theorem sub_gM (d : Parts α) (Xu Xv Yu Yv a b c a' b' c' : α) : let e := d.sub Xu Xv Yu Yv a b c a' b' c'; let D := Xu * Yv - Xv * Yu
    g e = D^2 * g d ∧ M e = D^3 * M d := by
  have n : normal (d.sub Xu Xv Yu Yv a b c a' b' c') = fun i => (Xu * Yv - Xv * Yu) * normal d i := by
    funext i; match i with | 0 | 1 | 2 => simp only [normal, cross, Parts.sub]; grind
  have o1 : dot d.x (normal d) = 0 := by simp only [Spec.dot, normal, cross]; grind
  have o2 : dot d.y (normal d) = 0 := by simp only [Spec.dot, normal, cross]; grind
  have E : E1 (d.sub Xu Xv Yu Yv a b c a' b' c') = E1 d * Xu^2 + 2 * F1 d * (Xu * Yu) + G1 d * Yu^2 := by simp only [E1, F1, G1, Spec.dot, Parts.sub]; grind
  have F : F1 (d.sub Xu Xv Yu Yv a b c a' b' c') = E1 d * (Xu * Xv) + F1 d * (Xu * Yv + Xv * Yu) + G1 d * (Yu * Yv) := by simp only [E1, F1, G1, Spec.dot, Parts.sub]; grind
  have G : G1 (d.sub Xu Xv Yu Yv a b c a' b' c') = E1 d * Xv^2 + 2 * F1 d * (Xv * Yv) + G1 d * Yv^2 := by simp only [E1, F1, G1, Spec.dot, Parts.sub]; grind
  refine ⟨by unfold g; rw [E, F, G]; grind, ?_⟩
  have xx : dot (d.sub Xu Xv Yu Yv a b c a' b' c').xx (normal d) = dot d.xx (normal d) * Xu^2 + 2 * dot d.xy (normal d) * (Xu * Yu) + dot d.yy (normal d) * Yu^2 +
    (dot d.x (normal d) * a + dot d.y (normal d) * a') := by simp only [Spec.dot, Parts.sub]; grind
  have xy : dot (d.sub Xu Xv Yu Yv a b c a' b' c').xy (normal d) = dot d.xx (normal d) * (Xu * Xv) + dot d.xy (normal d) * (Xu * Yv + Xv * Yu) + dot d.yy (normal d) * (Yu * Yv) +
    (dot d.x (normal d) * b + dot d.y (normal d) * b') := by simp only [Spec.dot, Parts.sub]; grind
  have yy : dot (d.sub Xu Xv Yu Yv a b c a' b' c').yy (normal d) = dot d.xx (normal d) * Xv^2 + 2 * dot d.xy (normal d) * (Xv * Yv) + dot d.yy (normal d) * Yv^2 +
    (dot d.x (normal d) * c + dot d.y (normal d) * c') := by simp only [Spec.dot, Parts.sub]; grind
  have s : ∀ (D : α) u v, dot u (fun i => D * v i) = D * dot u v := fun D u v => by simp only [Spec.dot]; grind
  unfold M; rw [n, E, F, G, s, s, s, xx, xy, yy, o1, o2]; clear n E F G s xx xy yy o1 o2
  generalize E1 d = E; generalize F1 d = F; generalize G1 d = G; generalize dot d.xx (normal d) = p; generalize dot d.xy (normal d) = q; generalize dot d.yy (normal d) = r; grind
/-- pow52 (D² t) D⁵ = pow52 t -/
theorem pow52_hom (H : Complete α) {D : α} (t : α) (d0 : 0 < D) : pow52 (D^2 * t) * D^5 = pow52 t := by
  by_cases t0 : 0 < t
  · obtain ⟨a, b⟩ := pow52_ok H t t0
    obtain ⟨c, d⟩ := pow52_ok H (D^2 * t) (OrderedRing.mul_pos (pow_ps d0 2) t0)
    have := OrderedRing.mul_pos c (pow_ps d0 5); have t5 := pow_ps t0 5
    generalize pow52 (D^2 * t) = p at *; generalize pow52 t = q at *
    have := Field.of_mul_eq_zero (show ((p * D^5 - q) * (p * D^5 + q)) * t^5 = 0 by grind)
    have := @Field.of_mul_eq_zero _ _ (p * D^5 - q) (p * D^5 + q); grind
  · have z : ∀ t : α, ¬0 < t → pow52 t = 0 := fun t h => by
      have : ¬0 < t^5 := fun k => by have := mul_nn (sqs (t^2)) (show 0 ≤ -t by grind); grind
      unfold pow52 sqrt; rw [dite_eq_right fun ⟨y, y0, e⟩ => by have := OrderedRing.mul_pos y0 y0; grind, Field.inv_zero]
    rw [z t t0, z _ fun k => t0 (Classical.byContradiction fun _ => by have := mul_nn (lle (pow_ps d0 2)) (show 0 ≤ -t by grind); grind)]; grind
/-- C is positive -/
theorem C_pos {r : α} (h3 : r ^ 2 = 3) (a b : Co α) (hb : b.re ≠ 0 ∨ b.im ≠ 0) : 0 < C r a b := by
  obtain ⟨⟨x, y⟩, rfl⟩ := Geo.div_ex a b hb
  have := Geo.C_scale r b ⟨x, y⟩ ⟨1, 0⟩
  rw [show b * (⟨1, 0⟩ : Co α) = b by apply ce <;> simp only [mre, mim] <;> grind, show b * ⟨x, y⟩ = Co.mul ⟨x, y⟩ b by apply ce <;> simp only [mre, mim, Co.mul] <;> grind,
    Half.C_eq] at this
  rw [this]; exact OrderedRing.mul_pos (pow_ps (Geo.rc_pos b hb) 4) (Half.Cpos r x y h3)
theorem C_ne {r : α} (h3 : r ^ 2 = 3) (k : Fin 4) (x y : α) : C r (za k x y) (zb k x y) ≠ 0 := by
  by_cases n : (zb k x y).re ≠ 0 ∨ (zb k x y).im ≠ 0
  · have := C_pos h3 (za k x y) _ n; grind
  match k with
  | 0 | 2 | 3 => simp only [zb] at n; grind
  | 1 =>
    simp only [zb] at n; rw [show C r (za 1 x y) (zb 1 x y) = C r ⟨0, 0⟩ ⟨0, 1⟩ by simp only [za, zb]; coords]
    have := C_pos h3 ⟨0, 0⟩ ⟨0, 1⟩ (by grind); grind
section
attribute [local instance] arA
/-- j(u, v) is the jet of a function -/
def Jet (j : α → α → J α) (u v : α) : Prop := JD (fun u => j u v) 1 0 u ∧ JD (j u) 0 1 v
/-- If, near (u, v), P(u, v) is the surface of the path in the coordinates x = X(u, v), y = Y(u, v), up to quarter turns of space, then the density of P is that
    in (x, y) times |D|, D the determinant -/
theorem density_sub (H : Complete α) {r : α} (h3 : r ^ 2 = 3) (p q : α) (k : Fin 4) (n : Nat) {P : α → α → Vec α} {X Y : α → α → J α} {u v : α}
    (B : Box (fun u v => (Jet X u v ∧ Jet Y u v) ∧ P u v = rot n (Path r p q (za k (X u v).v (Y u v).v) (zb k (X u v).v (Y u v).v))) u v) {D : α}
    (d0 : 0 < D) (hD : D = (X u v).x * (Y u v).y - (X u v).y * (Y u v).x ∨ -D = (X u v).x * (Y u v).y - (X u v).y * (Y u v).x) :
    let d := parts P u v; let e := SP r p q k (X u v).v (Y u v).v; g d = D^2 * g e ∧ h d pow52 = D * h e pow52 := by
  have o := same_rot n (fun u v => Path r p q (za k (X u v).v (Y u v).v) (zb k (X u v).v (Y u v).v)) u v
  rw [← parts_near (P := P) (by obtain ⟨δ, d0, h⟩ := B; exact ⟨δ, d0, fun a b h1 h2 h3 h4 => (h a b h1 h2 h3 h4).2⟩)] at o
  intro d; rw [o.1, o.2]; clear o; revert d; dsimp only
  have w : ∀ x : α, x + 0 = x := fun x => by grind
  obtain ⟨δ, d1, B⟩ := B
  have hX : Nr (fun t => JD (fun u => X u v) 1 0 (u + t)) ∧ Nr (fun t => JD (fun u => X u (v + t)) 1 0 u) ∧ Nr fun t => JD (X u) 0 1 (v + t) :=
    ⟨⟨δ, d1, fun t a b => w v ▸ (B t 0 a b (by grind) d1).1.1.1⟩, ⟨δ, d1, fun t a b => w u ▸ (B 0 t (by grind) d1 a b).1.1.1⟩, ⟨δ, d1, fun t a b => by have := (B 0 t (by grind) d1 a b).1.1.2; rw [w u] at this; exact this⟩⟩
  have hY : Nr (fun t => JD (fun u => Y u v) 1 0 (u + t)) ∧ Nr (fun t => JD (fun u => Y u (v + t)) 1 0 u) ∧ Nr fun t => JD (Y u) 0 1 (v + t) :=
    ⟨⟨δ, d1, fun t a b => w v ▸ (B t 0 a b (by grind) d1).1.2.1⟩, ⟨δ, d1, fun t a b => w u ▸ (B 0 t (by grind) d1 a b).1.2.1⟩, ⟨δ, d1, fun t a b => by have := (B 0 t (by grind) d1 a b).1.2.2; rw [w u] at this; exact this⟩⟩
  have S := fun {γ δ : α → J α} {a b s} (hx : JD γ a b s) (hy : JD δ a b s) c => SJ_D r k p q c hx.v hy.v (C_ne h3 k _ _)
  have E := fun {γ δ : α → J α} {a b s} (hx : JD γ a b s) (hy : JD δ a b s) c =>
    deriv_eq ((S hx hy c).v.congr (fun t => (SJ_v r k p q c _ _).symm) rfl)
  have z : ∀ {p : α → Prop} {x : α}, Nr (fun t => p (x + t)) → p x := fun ⟨δ, d0, h⟩ => cast (by congr 1; grind) (h 0 (by grind) d0)
  -- the first derivatives near (u, v)
  have x1 := hX.1.and hY.1 fun t h k => E h k
  have x2 := hX.2.1.and hY.2.1 fun t h k => E h k
  have y2 := hX.2.2.and hY.2.2 fun t h k => E h k
  have U := S (z hX.1) (z hY.1); have V := S (z hX.2.2) (z hY.2.2)
  have Xu := (z hX.1); have Yu := (z hY.1); have Xv := (z hX.2.2); have Yv := (z hY.2.2)
  have e : parts (fun u v => Path r p q (za k (X u v).v (Y u v).v) (zb k (X u v).v (Y u v).v)) u v = (SP r p q k (X u v).v (Y u v).v).sub (X u v).x (X u v).y (Y u v).x (Y u v).y
      (X u v).xx (X u v).xy (X u v).yy (Y u v).xx (Y u v).xy (Y u v).yy := by
    simp only [parts, Parts.sub, SP]
    congr <;> funext i
    · rw [E Xu Yu]; grind
    · rw [E Xv Yv]; grind
    · exact deriv_eq (((((U i).x.mul Xu.x).add ((U i).y.mul Yu.x)).near (x1.imp fun t h => by rw [h i]; grind)).congr (fun _ => rfl) (by grind))
    · exact deriv_eq (((((V i).x.mul Xv.x).add ((V i).y.mul Yv.x)).near (x2.imp fun t h => by rw [h i]; grind)).congr (fun _ => rfl) (by grind))
    · exact deriv_eq (((((V i).x.mul Xv.y).add ((V i).y.mul Yv.y)).near (y2.imp fun t h => by rw [h i]; grind)).congr (fun _ => rfl) (by grind))
  obtain ⟨G, N⟩ := sub_gM (SP r p q k (X u v).v (Y u v).v) (X u v).x (X u v).y (Y u v).x (Y u v).y (X u v).xx (X u v).xy (X u v).yy (Y u v).xx (Y u v).xy (Y u v).yy
  rw [e]; clear e B x1 x2 y2 U V S E z Xu Yu Xv Yv hX hY
  generalize SP r p q k (X u v).v (Y u v).v = d at *; generalize d.sub _ _ _ _ _ _ _ _ _ _ = e at *
  have G : g e = D^2 * g d := by rw [G]; rcases hD with h | h <;> rw [← h]; grind
  have N : M e ^ 2 = D^6 * M d ^ 2 := by rw [N]; rcases hD with h | h <;> rw [← h] <;> grind
  have R := pow52_hom H (g d) d0
  refine ⟨G, ?_⟩
  unfold h; rw [G, N, ← R]; grind
end
end Energy
