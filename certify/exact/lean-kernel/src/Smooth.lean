/- The flip is a regular homotopy: its coordinates on the faces are rational functions of u and v, with denominators without zeros. -/
import Energy
open Lean Lean.Grind Std Spec Geo Energy
open Cert hiding dot
universe w
namespace Smooth
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- rational functions of u and v whose coefficients c are Lipschitz functions of s -/
inductive R : (α → α → α → α) → Prop
  | par {c : α → α} (h : ∀ s0, Near s0 fun p => c p.1) : R fun s _ _ => c s
  | u : R fun _ u _ => u
  | v : R fun _ _ v => v
  | add {f g} : R f → R g → R fun s u v => f s u v + g s u v
  | mul {f g} : R f → R g → R fun s u v => f s u v * g s u v
  | inv {f} : R f → (∀ s u v, f s u v ≠ 0) → R fun s u v => (f s u v)⁻¹
theorem R.cst (c : α) : R fun _ _ _ => c := .par fun _ => .cst c
variable {f g : α → α → α → α}
theorem R.neg (h : R f) : R fun s u v => -f s u v := by
  have := (R.cst (-1)).mul h; simpa only [show ∀ a : α, -1 * a = -a by intros; grind] using this
theorem R.sub (h : R f) (k : R g) : R fun s u v => f s u v - g s u v := by
  simp only [Ring.sub_eq_add_neg]; exact h.add k.neg
theorem R.pow (h : R f) (n : Nat) : R fun s u v => f s u v ^ n := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; exact .cst 1
  | succ n i => simp only [Semiring.pow_succ]; exact i.mul h
theorem R.div (h : R f) (k : R g) (n : ∀ s u v, g s u v ≠ 0) : R fun s u v => f s u v / g s u v := by simp only [Field.div_eq_mul_inv]; exact h.mul (k.inv n)
/-- the partial derivatives are such functions again -/
theorem R.der (h : R f) : ∃ fu fv, R fu ∧ R fv ∧ ∀ s u v, HasD (fun t => f s t v) (fu s u v) u ∧ HasD (f s u) (fv s u v) v := by
  induction h with
  | par _ => exact ⟨_, _, .cst 0, .cst 0, fun _ _ _ => ⟨.cst _ _, .cst _ _⟩⟩
  | u => exact ⟨_, _, .cst 1, .cst 0, fun _ _ _ => ⟨.id _, .cst _ _⟩⟩
  | v => exact ⟨_, _, .cst 0, .cst 1, fun _ _ _ => ⟨.cst _ _, .id _⟩⟩
  | add _ _ a b =>
    obtain ⟨_, _, a1, a2, a⟩ := a; obtain ⟨_, _, b1, b2, b⟩ := b
    exact ⟨_, _, a1.add b1, a2.add b2, fun s u v => ⟨(a s u v).1.add (b s u v).1, (a s u v).2.add (b s u v).2⟩⟩
  | mul f g a b =>
    obtain ⟨_, _, a1, a2, a⟩ := a; obtain ⟨_, _, b1, b2, b⟩ := b
    exact ⟨_, _, (a1.mul g).add (f.mul b1), (a2.mul g).add (f.mul b2), fun s u v => ⟨(a s u v).1.mul (b s u v).1, (a s u v).2.mul (b s u v).2⟩⟩
  | inv f n a =>
    obtain ⟨_, _, a1, a2, a⟩ := a; have i := (f.inv n).mul (f.inv n)
    exact ⟨_, _, (a1.mul i).neg, (a2.mul i).neg, fun s u v => ⟨(a s u v).1.inv (n s u v), (a s u v).2.inv (n s u v)⟩⟩
variable (H : Complete α)
include H
theorem R.near (h : R f) (s0 u0 v0 : α) : Near s0 fun p => f p.1 (u0 + p.2.1) (v0 + p.2.2) := by
  induction h with
  | par h => exact h s0
  | u => near
  | v => near
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | inv _ n a => exact a.inv' H fun _ _ _ _ => n _ _ _
theorem R.cont (h : R f) : Cont f := fun s u v ε _ _ he => by
  obtain ⟨δ, K, d0, h⟩ := h.near H s u v; obtain ⟨d, a, b⟩ := small h.1 (half_pos' he)
  obtain ⟨d', a', b1, b2⟩ := min2 a d0; obtain ⟨d, e0, e1, e2⟩ := min2 a' (OrderedRing.zero_lt_one (R := α))
  refine ⟨d, e0, fun s' u' v' _ _ s1 s2 u1 u2 v1 v2 => ?_⟩
  have o : Bd (0 : α) 1 := Bd.zero.mono (by grind)
  have := (h.2 (s, 0, 0) (s', u' - u, v' - v) d ⟨.z (lle d0), o, o, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩).2.2
  dsimp only at this; rw [show u + (u' - u) = u' by grind, show v + (v' - v) = v' by grind, show u + 0 = u by grind, show v + 0 = v by grind] at this
  have := this.mono (show K * d ≤ ε / 2 by have := OrderedRing.mul_le_mul_of_nonneg_left (show d ≤ _ from Std.le_trans e1 b1) h.1; grind)
  constructor <;> grind [Bd]
theorem R.smooth (h : R f) {s : α} (h0 : -1 ≤ s) (h1 : s ≤ 1) : Smooth (f s) := ⟨fun g => ∃ f, R f ∧ g = f s, ⟨f, h, rfl⟩, fun g ⟨f, h, e⟩ => by
  subst e; obtain ⟨a, b, ha, hb, d⟩ := h.der
  refine ⟨fun s' u v ε _ _ he => ?_, a s, b s, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, d s⟩
  obtain ⟨δ, d0, h⟩ := h.cont H s u v ε h0 h1 he
  exact ⟨δ, d0, fun _ u' v' _ _ _ _ => h s u' v' h0 h1 (by grind) (by grind)⟩⟩
omit H
/-- the same for complex values -/
def Rc (f : α → α → α → Co α) : Prop := R (fun s u v => (f s u v).re) ∧ R fun s u v => (f s u v).im
section
variable {a b : α → α → α → Co α} (h : Rc a) (k : Rc b)
include h k
theorem Rc.add : Rc fun s u v => a s u v + b s u v := ⟨h.1.add k.1, h.2.add k.2⟩
theorem Rc.sub : Rc fun s u v => a s u v - b s u v := ⟨h.1.sub k.1, h.2.sub k.2⟩
theorem Rc.mul : Rc fun s u v => a s u v * b s u v := ⟨(h.1.mul k.1).sub (h.2.mul k.2), (h.1.mul k.2).add (h.2.mul k.1)⟩
theorem R.conj : R fun s u v => Co.reConj (a s u v) (b s u v) := (h.1.mul k.1).add (h.2.mul k.2)
end
theorem Rc.cst (c : Co α) : Rc fun _ _ _ => c := ⟨.cst _, .cst _⟩
macro "rat" : tactic => `(tactic| repeat' first
  | assumption | exact .cst _ | exact .u | exact .v | exact R.cst _ | exact Rc.cst _ | apply R.conj | apply Rc.add | apply Rc.sub | apply Rc.mul
  | apply R.add | apply R.sub | apply R.neg | apply R.pow | apply R.div | apply R.mul | (intros; grind))
theorem path_rat {r : α} {x y : α → α → α → α} {a b : α → α → α → Co α} (hx : R x) (hy : R y) (ha : Rc a) (hb : Rc b) (n : ∀ s u v, C r (a s u v) (b s u v) ≠ 0)
    (m : ∀ s u v, Co.reConj (a s u v) (a s u v) + Co.reConj (b s u v) (b s u v) ≠ 0) (c : Fin 3) : R fun s u v => Path r (x s u v) (y s u v) (a s u v) (b s u v) c := by
  have hD : Rc fun s u v => D r (a s u v) (b s u v) := by unfold D; rat
  have hN : ∀ c, Rc fun s u v => N (a s u v) (b s u v) c := fun c => by match c with | 0 | 1 | 2 => simp only [N]; rat
  have h0 := hN 0; have h1 := hN 1; have h2 := hN 2
  have hA : R fun s u v => A r (a s u v) (b s u v) c := by match c with | 0 | 1 | 2 => simp only [A]; rat
  have hC : R fun s u v => C r (a s u v) (b s u v) := by unfold C Dst; rat
  have hp : ∀ c, R fun s u v => sph (a s u v) (b s u v) c := fun c => by
    have a1 := ha.1; have a2 := ha.2; have b1 := hb.1; have b2 := hb.2
    match c with | 0 | 1 | 2 => simp only [sph]; refine .div ?_ (by rat) m; rat
  have p0 := hp 0; have p1 := hp 1; have p2 := hp 2
  have hP := hA.div hC n
  unfold Path Psi
  match c with | 0 | 1 | 2 => simp only [U1, U2, U3]; rat
theorem face_rat (i : Fin 6) : Rc (fun _ u v => (face (α := α) i u v).1) ∧ Rc fun _ u v => (face (α := α) i u v).2 := by
  match i with | 0 | 1 | 2 | 3 | 4 | 5 => simp only [Spec.face]; constructor <;> constructor <;> dsimp only <;> rat
theorem face_ne {r : α} (h3 : r ^ 2 = 3) (i : Fin 6) (u v : α) : C r (face i u v).1 (face i u v).2 ≠ 0 ∧
    Co.reConj (face i u v).1 (face i u v).1 + Co.reConj (face i u v).2 (face i u v).2 ≠ 0 := by
  have o := OrderedRing.zero_lt_one (R := α); have a := sqs (1/2 * u); have b := sqs (1/2 * v); have c := sqs v
  match i with
  | 1 => exact ⟨C_ne h3 1 (1/2 * u) (1/2 * v), by simp only [Spec.face, Co.reConj]; grind⟩
  | 0 | 2 | 3 | 4 | 5 =>
    refine ⟨Ne.symm (Std.ne_of_lt (C_pos h3 _ _ (.inl ?_))), ?_⟩
    · simp only [Spec.face]; grind
    · simp only [Spec.face, Co.reConj]; generalize 1 + u + (1 - u) * (1 + v ^ 2) / 4 = q; have := sqs q; grind
/-- a path in the form `Path`, whose coefficients are Lipschitz functions of s, is a regular homotopy if it has no crease at any time -/
theorem regular (H : Complete α) {r : α} (h3 : r ^ 2 = 3) {x y : α → α} (hx : ∀ s0, Near s0 fun p => x p.1) (hy : ∀ s0, Near s0 fun p => y p.1)
    (h : ∀ s, -1 ≤ s → s ≤ 1 → Immersed (Path r (x s) (y s))) : Regular fun s => Path r (x s) (y s) := by
  have P := fun i => path_rat (.par hx) (.par hy) (face_rat i).1 (face_rat i).2 (fun _ u v => (face_ne h3 i u v).1) fun _ u v => (face_ne h3 i u v).2
  refine ⟨fun s c a b _ _ h => path_depends_on_z r _ _ c a b h, fun s i c a b => (P i c).smooth H a b, h, fun i c => ⟨(P i c).cont H, ?_⟩⟩
  obtain ⟨_, _, a, b, d⟩ := (P i c).der
  constructor
  · exact cast (congrArg Cont (funext fun s => funext fun u => funext fun v => (deriv_eq (d s u v).1).symm)) (a.cont H)
  · exact cast (congrArg Cont (funext fun s => funext fun u => funext fun v => (deriv_eq (d s u v).2).symm)) (b.cont H)
end Smooth
