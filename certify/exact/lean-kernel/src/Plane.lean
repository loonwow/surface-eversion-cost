/- Smooth functions of two variables: `Smooth` is closed under +, *, 1/f, √f, composition and gluing; the chain rule; f_xy = f_yx; bounds on squares. -/
import Energy
open Lean Lean.Grind Std Spec Energy
open Cert hiding dot
universe w
namespace Plane
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-! ## Continuity, by curves -/
/-- f is continuous: f(X(t), Y(t)) → f(u, v) whenever X(t) → u and Y(t) → v -/
def C0 (f : α → α → α) : Prop := ∀ (X Y : α → α) u v, Lim X u → Lim Y v → Lim (fun t => f (X t) (Y t)) (f u v)
/-- a limit goes through a function that has a derivative -/
theorem Lim.app {F E : α → α} {a d : α} (h : HasD F d a) (k : Lim E a) : Lim (fun t => F (E t)) (F a) := fun ε he => by
  obtain ⟨δ, d0, h⟩ := h.cont ε he
  exact (k _ (half_pos' d0)).imp fun t c => by have := h (E t - a) (by grind [Bd]) (by grind [Bd]); dsimp only at this; rwa [show a + (E t - a) = E t by grind] at this
/-- continuity with ε and δ -/
theorem C0.box {f : α → α → α} (h : C0 f) (u v : α) {ε : α} (he : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ x y, Bd (x - u) δ → Bd (y - v) δ → Bd (f x y - f u v) ε := by
  refine Classical.byContradiction fun n => ?_
  have B : ∀ t, ∃ q : α × α, (∀ r, Bd t r → Bd (q.1 - u) r ∧ Bd (q.2 - v) r) ∧ (t ≠ 0 → ¬Bd (f q.1 q.2 - f u v) ε) := fun t => by
    by_cases c : t = 0
    · exact ⟨(u, v), fun r k => ⟨.z k.nonneg, .z k.nonneg⟩, fun k => (k c).elim⟩
    obtain ⟨r, hr, e⟩ := abs_ex t
    refine Classical.byContradiction fun m => n ⟨r, by have := hr.nonneg; grind, fun x y a b => Classical.byContradiction fun k => m ⟨(x, y), fun s hs => ?_, fun _ => k⟩⟩
    have : r ≤ s := by grind [Bd]
    exact ⟨a.mono this, b.mono this⟩
  obtain ⟨q, hq⟩ := Classical.skolem.1 B
  have L := fun (P : α × α → α) (c : α) (g : ∀ t r, Bd t r → Bd (P (q t) - c) r) => (show Lim (fun t => P (q t)) c from fun e he => ⟨e, he, fun t _ _ =>
      g t e ⟨by grind, by grind⟩⟩)
  obtain ⟨δ, d0, k⟩ := h _ _ u v (L Prod.fst u fun t r a => ((hq t).1 r a).1) (L Prod.snd v fun t r a => ((hq t).1 r a).2) ε he
  exact (hq (δ / 2)).2 (by grind) (k _ (by grind) (by grind))
theorem C0.of_box {f : α → α → α} (h : ∀ u v ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x y, Bd (x - u) δ → Bd (y - v) δ → Bd (f x y - f u v) ε) : C0 f := fun X Y u v a b ε he => by
  obtain ⟨δ, d0, h⟩ := h u v ε he; exact (a δ d0).and (b δ d0) fun t => h _ _
/-- `Cont` of Spec.lean is the same for functions that do not depend on s -/
theorem C0_iff {f : α → α → α} : Cont (fun _ => f) ↔ C0 f := by
  have o := OrderedRing.zero_lt_one (R := α)
  refine ⟨fun h => .of_box fun u v ε he => ?_, fun h s u v ε _ _ he => ?_⟩
  · obtain ⟨δ, d0, h⟩ := h 0 u v ε (by grind) (by grind) he
    refine ⟨δ / 2, half_pos' d0, fun x y a b => ?_⟩
    have := h 0 x y (by grind) (by grind) (by grind) (by grind) (by grind [Bd]) (by grind [Bd]) (by grind [Bd]) (by grind [Bd]); exact ⟨lle this.1, lle this.2⟩
  · obtain ⟨δ, d0, h⟩ := h.box u v (half_pos' he)
    refine ⟨δ, d0, fun _ x y _ _ _ _ _ _ _ _ => ?_⟩
    have := h x y ⟨by grind, by grind⟩ ⟨by grind, by grind⟩; grind [Bd]
/-- a continuous function is bounded on squares -/
theorem C0.bdd (H : Complete α) {f : α → α → α} (h : C0 f) (K : α) : ∃ B, 0 ≤ B ∧ ∀ x y, Bd x K → Bd y K → Bd (f x y) B := by
  by_cases k0 : 0 ≤ K
  case neg => exact ⟨0, Std.le_refl _, fun x y a _ => by have := a.nonneg; grind⟩
  have ab : -K ≤ K := by grind
  have Mx : ∀ a b : α, ∃ c, a ≤ c ∧ b ≤ c := fun a b => by by_cases c : a ≤ b; exact ⟨b, c, by grind⟩; exact ⟨a, by grind, by grind⟩
  obtain ⟨B, b⟩ := cousin H (R := fun p q => ∃ B, ∀ x y, p ≤ x → x ≤ q → Bd y K → Bd (f x y) B) ab (fun x y z _ _ _ _ ⟨B, a⟩ ⟨B', b⟩ => by
    obtain ⟨C, c, c'⟩ := Mx B B'
    exact ⟨C, fun s t p q r => by by_cases l : s ≤ y; exact (a s t p l r).mono c; exact (b s t (by grind) q r).mono c'⟩) fun x _ _ => by
    obtain ⟨δ, B, d0, b⟩ := cousin H (R := fun p q => ∃ δ B, 0 < δ ∧ ∀ s y, Bd (s - x) δ → p ≤ y → y ≤ q → Bd (f s y) B) ab (fun u y z _ _ _ _ ⟨δ, B, d0, a⟩ ⟨δ', B',
        d0', b⟩ => by
      obtain ⟨C, c, c'⟩ := Mx B B'; obtain ⟨d, e, e1, e2⟩ := min2 d0 d0'
      exact ⟨d, C, e, fun s t p q r => by by_cases l : t ≤ y; exact (a s t (p.mono e1) q l).mono c; exact (b s t (p.mono e2) (by grind) r).mono c'⟩) fun y _ _ => by
      obtain ⟨δ, d0, b⟩ := h.box x y (OrderedRing.zero_lt_one (R := α)); obtain ⟨A, a, _⟩ := abs_ex (f x y)
      exact ⟨δ, d0, fun p q _ _ _ _ _ _ => ⟨δ, 1 + A, d0, fun s t c _ _ => cast (by congr 1; grind) ((b s t c ⟨by grind, by grind⟩).add a)⟩⟩
    exact ⟨δ, d0, fun p q _ _ _ _ _ _ => ⟨B, fun s y _ _ c => b s y ⟨by grind, by grind⟩ c.1 c.2⟩⟩
  exact ⟨B, (b 0 0 (by grind) k0 ⟨by grind, by grind⟩).nonneg, fun x y a c => b x y a.1 a.2 c⟩
/-! ## The chain rule -/
/-- the partial derivatives -/
noncomputable def d1 (f : α → α → α) (x y : α) : α := deriv (fun t => f t y) x
noncomputable def d2 (f : α → α → α) (x y : α) : α := deriv (fun t => f x t) y
/-- fu and fv are the partial derivatives of f -/
def Pd (f fu fv : α → α → α) : Prop := ∀ u v, HasD (fun t => f t v) (fu u v) u ∧ HasD (f u) (fv u v) v
/-- the chain rule: the derivative of f(X(t), Y(t)) -/
theorem chain (H : Complete α) {f fu fv : α → α → α} (h : Pd f fu fv) (cu : C0 fu) {X Y : α → α} {p q s : α} (hX : HasD X p s) (hY : HasD Y q s) :
    HasD (fun t => f (X t) (Y t)) (fu (X s) (Y s) * p + fv (X s) (Y s) * q) s := by
  have A : HasD (fun t => f (X t) (Y t) - f (X s) (Y t)) (fu (X s) (Y s) * p) s := by
    have E : HasD (fun t => f (X t) (Y t) - f (X s) (Y t) - fu (X s) (Y s) * (X t - X s)) 0 s := fun ε he => by
      obtain ⟨P, hP, _⟩ := abs_ex p; have P0 := hP.nonneg; have o := OrderedRing.zero_lt_one (R := α)
      obtain ⟨e, e0, l⟩ := small (show 0 ≤ P + 1 by grind) he
      obtain ⟨δ, d0, c⟩ := cu.box (X s) (Y s) e0
      obtain ⟨a, a0, ha⟩ := (hX.cont δ d0).and (hY.cont δ d0) fun t => And.intro
      obtain ⟨b, b0, hb⟩ := hX 1 o
      obtain ⟨d, k0, k1, k2⟩ := min2 a0 b0
      refine ⟨d, k0, fun t r t1 t2 c1 c2 => ?_⟩
      obtain ⟨x, y⟩ := ha t (by grind) (by grind)
      have z := hb t r (by grind) (by grind) c1 c2
      have r0 : 0 ≤ r := by grind
      have m := (show Bd t r from ⟨c1, c2⟩).mul hP
      have w : Bd (X (s + t) - X s) ((P + 1) * r) := by constructor <;> grind [Bd]
      have w' : Bd (X (s + t) - X s) δ := x
      -- the mean value inequality between X(s) and X(s+t)
      obtain ⟨ρ, hρ, eρ⟩ := abs_ex (X (s + t) - X s)
      have ρ1 : ρ ≤ (P + 1) * r := by rcases eρ with rfl | rfl <;> grind [Bd]
      have ρ2 : ρ ≤ δ := by rcases eρ with rfl | rfl <;> grind [Bd]
      have M := mean' H hρ (F := fun ξ => f ξ (Y (s + t)) - fu (X s) (Y s) * ξ) (f := fun ξ => fu ξ (Y (s + t)) - fu (X s) (Y s)) (e := e) fun ξ hξ =>
        ⟨((h ξ _).1.sub ((HasD.id ξ).smul _)).congr (fun _ => rfl) (by grind), c ξ _ (hξ.mono ρ2) y⟩
      rw [show X s + (X (s + t) - X s) = X (s + t) by grind] at M
      have : e * ρ ≤ ε * r := by
        have := OrderedRing.mul_le_mul_of_nonneg_left ρ1 (lle e0); have := OrderedRing.mul_le_mul_of_nonneg_right l r0; grind
      have M := M.mono this
      exact cast (by show Bd _ _ = Bd _ _; congr 1; grind) M
    exact (E.add ((hX.sub (.cst (X s) s)).smul (fu (X s) (Y s)))).congr (fun _ => by grind) (by grind)
  exact (A.add ((h (X s) (Y s)).2.comp hY)).congr (fun _ => by grind) rfl
/-! ## The class of smooth functions -/
/-- what is made from smooth functions -/
inductive Cl : (α → α → α) → Prop
  | of {f} : Smooth f → Cl f
  | cst (c : α) : Cl fun _ _ => c
  | u : Cl fun u _ => u
  | v : Cl fun _ v => v
  | add {f g} : Cl f → Cl g → Cl fun u v => f u v + g u v
  | mul {f g} : Cl f → Cl g → Cl fun u v => f u v * g u v
  | inv {f} : Cl f → (∀ u v, f u v ≠ 0) → Cl fun u v => (f u v)⁻¹
  | rt {f} : Cl f → (∀ u v, 0 < f u v) → Cl fun u v => pow52 (f u v)
  | comp {f X Y} : Cl f → Cl X → Cl Y → Cl fun u v => f (X u v) (Y u v)
theorem _root_.Spec.Smooth.pd {f : α → α → α} (h : Smooth f) : C0 f ∧ ∃ fu fv, Smooth fu ∧ Smooth fv ∧ Pd f fu fv := by
  obtain ⟨S, s, h⟩ := h; obtain ⟨c, fu, fv, a, b, d⟩ := h f s; exact ⟨C0_iff.1 c, fu, fv, ⟨S, a, h⟩, ⟨S, b, h⟩, d⟩
theorem halves {δ s r : α} (a : -(δ / 2) < s) (b : s < δ / 2) (c : -(δ / 2) < r) (d : r < δ / 2) : -δ < s + r ∧ s + r < δ := by constructor <;> grind
variable (H : Complete α)
include H
theorem Cl.c0 {f : α → α → α} (h : Cl f) : C0 f := by
  induction h with
  | of h => exact h.pd.1
  | cst c => exact fun _ _ _ _ _ _ => .cst c
  | u => exact fun _ _ _ _ a _ => a
  | v => exact fun _ _ _ _ _ b => b
  | add _ _ i j => exact fun X Y u v a b => (i X Y u v a b).add (j X Y u v a b)
  | mul _ _ i j => exact fun X Y u v a b => (i X Y u v a b).mul (j X Y u v a b)
  | inv _ n i => exact fun X Y u v a b => Lim.app ((HasD.id _).inv (n u v)) (i X Y u v a b)
  | rt _ n i => exact fun X Y u v a b => Lim.app ((HasD.id _).rt (pow52_ok H) (n u v)) (i X Y u v a b)
  | comp _ _ _ i j k => exact fun X Y u v a b => i _ _ _ _ (j X Y u v a b) (k X Y u v a b)
theorem Cl.der {f : α → α → α} (h : Cl f) : ∃ fu fv, Cl fu ∧ Cl fv ∧ Pd f fu fv := by
  induction h with
  | of h => obtain ⟨_, _, _, a, b, d⟩ := h.pd; exact ⟨_, _, .of a, .of b, d⟩
  | cst c => exact ⟨_, _, .cst 0, .cst 0, fun _ _ => ⟨.cst _ _, .cst _ _⟩⟩
  | u => exact ⟨_, _, .cst 1, .cst 0, fun _ _ => ⟨.id _, .cst _ _⟩⟩
  | v => exact ⟨_, _, .cst 0, .cst 1, fun _ _ => ⟨.cst _ _, .id _⟩⟩
  | add _ _ a b =>
    obtain ⟨_, _, a1, a2, a⟩ := a; obtain ⟨_, _, b1, b2, b⟩ := b
    exact ⟨_, _, a1.add b1, a2.add b2, fun u v => ⟨(a u v).1.add (b u v).1, (a u v).2.add (b u v).2⟩⟩
  | mul f g a b =>
    obtain ⟨_, _, a1, a2, a⟩ := a; obtain ⟨_, _, b1, b2, b⟩ := b
    exact ⟨_, _, (a1.mul g).add (f.mul b1), (a2.mul g).add (f.mul b2), fun u v => ⟨(a u v).1.mul (b u v).1, (a u v).2.mul (b u v).2⟩⟩
  | inv f n a =>
    obtain ⟨_, _, a1, a2, a⟩ := a; have i := (f.inv n).mul (f.inv n)
    exact ⟨_, _, (a1.mul i).mul (.cst (-1)), (a2.mul i).mul (.cst (-1)),
      fun u v => ⟨((a u v).1.inv (n u v)).congr (fun _ => rfl) (by grind), ((a u v).2.inv (n u v)).congr (fun _ => rfl) (by grind)⟩⟩
  | rt f n a =>
    obtain ⟨_, _, a1, a2, a⟩ := a; have i := ((f.rt n).mul (f.inv fun u v => by have := n u v; grind)).mul (.cst (-5/2))
    exact ⟨_, _, a1.mul i, a2.mul i, fun u v => ⟨((a u v).1.rt (pow52_ok H) (n u v)).congr (fun _ =>
        rfl) (by grind), ((a u v).2.rt (pow52_ok H) (n u v)).congr (fun _ => rfl) (by grind)⟩⟩
  | comp _ X Y a b c =>
    obtain ⟨_, _, a1, a2, a⟩ := a; obtain ⟨_, _, b1, b2, b⟩ := b; obtain ⟨_, _, c1, c2, c⟩ := c
    exact ⟨_, _, ((a1.comp X Y).mul b1).add ((a2.comp X Y).mul c1), ((a1.comp X Y).mul b2).add ((a2.comp X Y).mul c2),
      fun u v => ⟨chain H a (a1.c0 H) (b u v).1 (c u v).1, chain H a (a1.c0 H) (b u v).2 (c u v).2⟩⟩
theorem Cl.smooth {f : α → α → α} (h : Cl f) : Smooth f := ⟨Cl, h, fun _ h => ⟨C0_iff.2 (h.c0 H), h.der H⟩⟩
/-! ## The rules for `Smooth` -/
section
variable (H : Complete α) {f g X Y : α → α → α}
include H
theorem _root_.Spec.Smooth.cst (c : α) : Smooth fun _ _ => c := (Cl.cst c).smooth H
theorem _root_.Spec.Smooth.u : Smooth fun u _ : α => u := Cl.u.smooth H
theorem _root_.Spec.Smooth.v : Smooth fun _ v : α => v := Cl.v.smooth H
theorem _root_.Spec.Smooth.add (h : Smooth f) (k : Smooth g) : Smooth fun u v => f u v + g u v := ((Cl.of h).add (.of k)).smooth H
theorem _root_.Spec.Smooth.mul (h : Smooth f) (k : Smooth g) : Smooth fun u v => f u v * g u v := ((Cl.of h).mul (.of k)).smooth H
theorem _root_.Spec.Smooth.neg (h : Smooth f) : Smooth fun u v => -f u v := by
  have := (Smooth.cst H (-1)).mul H h; simpa only [show ∀ a : α, -1 * a = -a by intros; grind] using this
theorem _root_.Spec.Smooth.sub (h : Smooth f) (k : Smooth g) : Smooth fun u v => f u v - g u v := by simp only [Ring.sub_eq_add_neg]; exact h.add H (k.neg H)
theorem _root_.Spec.Smooth.pow (h : Smooth f) (n : Nat) : Smooth fun u v => f u v ^ n := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; exact .cst H 1
  | succ n i => simp only [Semiring.pow_succ]; exact i.mul H h
/-- 1/f for f without zeros -/
theorem _root_.Spec.Smooth.inv (h : Smooth f) (n : ∀ u v, f u v ≠ 0) : Smooth fun u v => (f u v)⁻¹ := ((Cl.of h).inv n).smooth H
theorem _root_.Spec.Smooth.div (h : Smooth f) (k : Smooth g) (n : ∀ u v, g u v ≠ 0) : Smooth fun u v => f u v / g u v := by
  simp only [Field.div_eq_mul_inv]; exact h.mul H (k.inv H n)
/-- the square root, from t^(-5/2) -/
theorem sqrt_52 {t : α} (h : 0 < t) : sqrt t = t ^ 3 * pow52 t := by
  obtain ⟨a, b⟩ := sqrt_ok H h; obtain ⟨c, d⟩ := pow52_ok H t h
  have := OrderedRing.mul_pos (pow_ps h 3) c
  generalize sqrt t = x at *; generalize pow52 t = y at *
  have : (x - t ^ 3 * y) * (x + t ^ 3 * y) = 0 := by grind
  have := Field.of_mul_eq_zero this; grind
/-- √f for f > 0 -/
theorem _root_.Spec.Smooth.sqrt (h : Smooth f) (n : ∀ u v, 0 < f u v) : Smooth fun u v => sqrt (f u v) := by
  rw [show (fun u v => Spec.sqrt (f u v)) = fun u v => f u v ^ 3 * pow52 (f u v) from funext fun u => funext fun v => sqrt_52 H (n u v)]
  exact (h.pow H 3).mul H (((Cl.of h).rt n).smooth H)
/-- f(X(u,v), Y(u,v)) -/
theorem _root_.Spec.Smooth.comp (h : Smooth f) (hX : Smooth X) (hY : Smooth Y) : Smooth fun u v => f (X u v) (Y u v) := ((Cl.of h).comp (.of hX) (.of hY)).smooth H
omit H in
/-- the partial derivatives -/
theorem _root_.Spec.Smooth.d (h : Smooth f) : Smooth (d1 f) ∧ Smooth (d2 f) ∧ Pd f (d1 f) (d2 f) := by
  obtain ⟨_, fu, fv, a, b, d⟩ := h.pd
  have e1 : fu = d1 f := funext fun u => funext fun v => (deriv_eq (d u v).1).symm
  have e2 : fv = d2 f := funext fun u => funext fun v => (deriv_eq (d u v).2).symm
  subst e1 e2; exact ⟨a, b, d⟩
omit H in
theorem Pd.eq {fu fv : α → α → α} (h : Pd f fu fv) (u v : α) : d1 f u v = fu u v ∧ d2 f u v = fv u v := ⟨deriv_eq (h u v).1, deriv_eq (h u v).2⟩
/-- the chain rule along a curve -/
theorem _root_.Spec.Smooth.chain (h : Smooth f) {X Y : α → α} {p q s : α} (hX : HasD X p s) (hY : HasD Y q s) :
    HasD (fun t => f (X t) (Y t)) (d1 f (X s) (Y s) * p + d2 f (X s) (Y s) * q) s := Plane.chain H h.d.2.2 h.d.1.pd.1 hX hY
/-- the Lipschitz condition on squares -/
theorem _root_.Spec.Smooth.lip (h : Smooth f) (K : α) : ∃ L, 0 ≤ L ∧ ∀ x y x' y' r, Bd x K → Bd y K → Bd x' K → Bd y' K → Bd (x' - x) r → Bd (y' - y) r →
    Bd (f x y) L ∧ Bd (f x' y' - f x y) (L * r) := by
  obtain ⟨a, b, d⟩ := h.d
  obtain ⟨B, B0, hB⟩ := h.pd.1.bdd H K; obtain ⟨P, P0, hP⟩ := a.pd.1.bdd H K; obtain ⟨Q, Q0, hQ⟩ := b.pd.1.bdd H K
  -- one variable at a time
  have M : ∀ {F f : α → α} {e x x' r : α}, (∀ x, HasD F (f x) x) → (∀ x, Bd x K → Bd (f x) e) → 0 ≤ e → Bd x K → Bd x' K → Bd (x' - x) r → Bd (F x' - F x) (e * r) :=
    fun {F f e x x' r} D b e0 hx hx' hr => by
      by_cases c : x ≤ x'
      · exact (mean H c fun s _ _ => ⟨D s, b s (by grind [Bd])⟩).mono (OrderedRing.mul_le_mul_of_nonneg_left hr.2 e0)
      · exact cast (by congr 1; grind) ((mean H (show x' ≤ x by grind) fun s _ _ =>
          ⟨D s, b s (by grind [Bd])⟩).mono (OrderedRing.mul_le_mul_of_nonneg_left (show x - x' ≤ r by grind [Bd]) e0)).neg
  refine ⟨B + P + Q, by grind, fun x y x' y' r hx hy hx' hy' h1 h2 => ⟨(hB x y hx hy).mono (by grind), ?_⟩⟩
  have := (M (fun x => (d x y').1) (fun x h => hP x y' h hy') P0 hx hx' h1).add (M (fun y => (d x y).2) (fun y h => hQ x y hx h) Q0 hy hy' h2)
  exact Bd.mono (cast (by congr 1; grind) this) (show P * r + Q * r ≤ _ by have := mul_nn B0 h1.nonneg; grind)
/-- f(U, V) satisfies the conditions for integrals if U and V do -/
theorem _root_.Spec.Smooth.near (h : Smooth f) {s : α} {U V : X3 α → α} (a : Near s U) (b : Near s V) : Near s fun p => f (U p) (V p) :=
  a.both (P := fun _ => _) b fun δ K K' d0 a b => by
    obtain ⟨a, b⟩ := And.intro (a.le (show K ≤ K + K' by have := b.1; grind)) (b.le (show K' ≤ K + K' by have := a.1; grind))
    obtain ⟨L, L0, h⟩ := h.lip H (K + K')
    have := mul_nn L0 a.1
    exact ⟨δ, L + L * (K + K'), d0, by grind, fun p q r t => by
      obtain ⟨a1, a2, a3⟩ := a.2 p q r t; obtain ⟨b1, b2, b3⟩ := b.2 p q r t
      have r0 := t.d1.nonneg
      have e := h _ _ _ _ _ a1 b1 a2 b2 a3 b3
      exact ⟨e.1.mono (by grind), (h _ _ _ _ _ a2 b2 a2 b2 (.z a3.nonneg) (.z a3.nonneg)).1.mono (by grind), e.2.mono (by have := mul_nn L0 r0; grind)⟩⟩
/-- a smooth function may be integrated over the square -/
theorem _root_.Spec.Smooth.sq (h : Smooth f) : Sq f := h.near H .u .v
/-- f_xy = f_yx: both are the limit of (f(x+r,y+r) - f(x+r,y) - f(x,y+r) + f(x,y))/r² -/
theorem _root_.Spec.Smooth.symm (h : Smooth f) (x y : α) : d2 (d1 f) x y = d1 (d2 f) x y := by
  obtain ⟨a, b, d⟩ := h.d; obtain ⟨_, ab, da⟩ := a.d; obtain ⟨ba, _, db⟩ := b.d
  obtain ⟨X, hX, _⟩ := abs_ex x; obtain ⟨Y, hY, _⟩ := abs_ex y
  have o := OrderedRing.zero_lt_one (R := α); have X0 := hX.nonneg; have Y0 := hY.nonneg
  obtain ⟨L, L0, hL⟩ := ab.lip H (X + Y + 1); obtain ⟨M, M0, hM⟩ := ba.lip H (X + Y + 1)
  have B : ∀ s r, Bd (s - x) r → r ≤ 1 → Bd s (X + Y + 1) := fun s r _ _ => by grind [Bd]
  have B' : ∀ s r, Bd (s - y) r → r ≤ 1 → Bd s (X + Y + 1) := fun s r _ _ => by grind [Bd]
  have E : ∀ r, 0 < r → r ≤ 1 → Bd (d2 (d1 f) x y - d1 (d2 f) x y) ((L + M) * r) := fun r r0 r1 => by
    have hr := Bd.self (lle r0)
    have e1 := mean' H hr (F := fun s => f s (y + r) - f s y - r * d2 (d1 f) x y * s) (f := fun s => d1 f s (y + r) - d1 f s y - r * d2 (d1 f) x y) (x := x) (e :=
        L * r * r) fun s hs =>
      ⟨(((d s _).1.sub (d s _).1).sub ((HasD.id s).smul _)).congr (fun _ => rfl) (by grind),
        cast (by congr 1; grind) (mean' H hr (F := fun t => d1 f s t - d2 (d1 f) x y * t) (f := fun t => d2 (d1 f) s t - d2 (d1 f) x y) (x := y) (e := L * r) fun t ht =>
          ⟨((da s t).2.sub ((HasD.id t).smul _)).congr (fun _ => rfl) (by grind), (hL x y s t r (B _ 0 (.z (by grind)) (by grind)) (B' _ 0 (.z (by grind)) (by grind))
              (B _ _ hs r1) (B' _ _ ht r1) hs ht).2⟩)⟩
    have e2 := mean' H hr (F := fun t => f (x + r) t - f x t - r * d1 (d2 f) x y * t) (f := fun t => d2 f (x + r) t - d2 f x t - r * d1 (d2 f) x y) (x := y) (e :=
        M * r * r) fun t ht =>
      ⟨(((d _ t).2.sub (d _ t).2).sub ((HasD.id t).smul _)).congr (fun _ => rfl) (by grind),
        cast (by congr 1; grind) (mean' H hr (F := fun s => d2 f s t - d1 (d2 f) x y * s) (f := fun s => d1 (d2 f) s t - d1 (d2 f) x y) (x := x) (e := M * r) fun s hs =>
          ⟨((db s t).1.sub ((HasD.id s).smul _)).congr (fun _ => rfl) (by grind), (hM x y s t r (B _ 0 (.z (by grind)) (by grind)) (B' _ 0 (.z (by grind)) (by grind))
              (B _ _ hs r1) (B' _ _ ht r1) hs ht).2⟩)⟩
    have i := inv1 r0; have ip := Bd.self (lle (inv_pos r0))
    have := e2.sub e1; clear hL hM B B' e1 e2 a b d ab ba da db hr
    have := (((show Bd ((d2 (d1 f) x y - d1 (d2 f) x y) * r * r) ((L + M) * r * r * r) from cast (by congr 1 <;> grind) this).mul ip).mul ip)
    generalize r⁻¹ = I at *; generalize d2 (d1 f) x y - d1 (d2 f) x y = D at *; clear X0 Y0 L0 M0 ip r1 o hX hY
    exact cast (by show Bd _ _ = Bd _ _; congr 1 <;> grind) this
  refine Classical.byContradiction fun n => ?_
  obtain ⟨R, hR, e⟩ := abs_ex (d2 (d1 f) x y - d1 (d2 f) x y)
  have R0 : 0 < R := by have := hR.nonneg; grind
  obtain ⟨r, r0, l⟩ := small (show 0 ≤ L + M by grind) (half_pos' R0)
  obtain ⟨t, t0, t1, t2⟩ := min2 r0 o
  have := E t t0 t2; have := OrderedRing.mul_le_mul_of_nonneg_left t1 (show 0 ≤ L + M by grind); grind [Bd]
end
end Plane
