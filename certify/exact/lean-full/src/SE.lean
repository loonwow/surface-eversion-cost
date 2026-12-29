/- Exact meaning of the sigma polynomials. -/
import SP
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-- Σ l_k σ^k -/
def evL (σ : α) : List α → α
  | [] => 0
  | x :: xs => x + σ * evL σ xs
section
variable (σ : α)
theorem evl_add : ∀ a b : List α, evL σ (@addL α arA a b) = evL σ a + evL σ b
  | [], b => by unfold addL; show evL σ b = 0 + evL σ b; grind
  | x :: a, [] => by unfold addL; show evL σ (x :: a) = evL σ (x :: a) + 0; grind
  | x :: a, y :: b => by
    unfold addL; have := evl_add a b
    show (x + y) + σ * evL σ (@addL α arA a b) = (x + σ * evL σ a) + (y + σ * evL σ b); rw [this]; grind
theorem ev_neg' : ∀ b : List α, evL σ (b.map (@Neg.neg α (@Ar.toNeg α arA))) = - evL σ b
  | [] => by show (0:α) = -0; grind
  | y :: b => by have := ev_neg' b; show (-y) + σ * evL σ (b.map (@Neg.neg α (@Ar.toNeg α arA))) = -(y + σ * evL σ b); rw [this]; grind
theorem ev_sub : ∀ a b : List α, evL σ (@subL α arA a b) = evL σ a - evL σ b
  | [], b => by unfold subL; rw [ev_neg']; show _ = 0 - evL σ b; grind
  | x :: a, [] => by unfold subL; show evL σ (x :: a) = evL σ (x :: a) - 0; grind
  | x :: a, y :: b => by
    unfold subL; have := ev_sub a b
    show (x - y) + σ * evL σ (@subL α arA a b) = (x + σ * evL σ a) - (y + σ * evL σ b); rw [this]; grind
theorem ev_sc (k j : Int) : ∀ b : List α, evL σ (@scL α arA b k j) = evL σ b * (k : α) * P j
  | [] => by show (0:α) = 0 * _ * _; grind
  | y :: b => by have := ev_sc k j b; show y * (k:α) * P j + σ * evL σ (@scL α arA b k j) = (y + σ * evL σ b) * (k : α) * P j; rw [this]; grind
theorem mulD_eq (k : Nat) (x y : α) : @mulD α arA k x y = x * y := by unfold mulD; split <;> rfl
theorem ev_mulx (x : α) : ∀ (k : Nat) (b : List α), evL σ (@mulx α arA x k b) = x * evL σ b
  | _, [] => by unfold mulx; show (0:α) = x * 0; grind
  | k, y :: b => by unfold mulx; rw [mulD_eq]; have := ev_mulx x (k + 1) b
                    show x * y + σ * evL σ (@mulx α arA x (k + 1) b) = x * (y + σ * evL σ b); rw [this]; grind
theorem mulx_nil (x : α) (k : Nat) (b : List α) (h : @mulx α arA x k b = []) : b = [] := by
  cases b with
  | nil => rfl
  | cons y b => unfold mulx at h; cases h
theorem ev_mul : ∀ (k : Nat) (a b : List α), evL σ (@mulL α arA k a b) = evL σ a * evL σ b
  | _, [], b => by unfold mulL; show (0:α) = 0 * _; grind
  | k, x :: a, b => by
    unfold mulL
    have h := ev_mulx σ x k b
    have ih := ev_mul (k + 1) a b
    split
    · rename_i h0; rw [mulx_nil _ _ _ h0]; show (0:α) = _ * 0; grind
    · rename_i y t h0; rw [h0] at h
      show y + σ * evL σ (@addL α arA t (@mulL α arA (k + 1) a b)) = (x + σ * evL σ a) * evL σ b
      rw [evl_add, ih]
      have h : y + σ * evL σ t = x * evL σ b := h
      grind
theorem ev_sq : ∀ (k : Nat) (a : List α), evL σ (@sqL α arA k a) = evL σ a * evL σ a
  | _, [] => by unfold sqL; show (0:α) = 0 * 0; grind
  | k, x :: a => by
    unfold sqL; rw [mulD_eq]
    have ih := ev_sq (k + 2) a
    have m := ev_mulx σ (@Ar.sc α arA x 2 0) (k + 1) a
    have e2 : @Ar.sc α arA x 2 0 = 2 * x := dbl0 x
    show x * x + σ * evL σ (@addL α arA _ _) = (x + σ * evL σ a) * (x + σ * evL σ a)
    rw [evl_add, m, e2]
    cases a with
    | nil => show x * x + σ * (2 * x * 0 + 0) = (x + σ * 0) * (x + σ * 0); grind
    | cons y a =>
      simp only
      have : evL σ (@zr α arA :: @sqL α arA (k + 2) (y :: a)) = 0 + σ * evL σ (@sqL α arA (k + 2) (y :: a)) := by
        show @zr α arA + _ = _; rw [zr0]
      rw [this, ih]; generalize evL σ (y :: a) = A; grind
theorem ev_horn : ∀ l : List α, @hornB α arA σ l = evL σ l
  | [] => by unfold hornB; exact zr0
  | x :: a => by unfold hornB; have := ev_horn a; show x + σ * @hornB α arA σ a = x + σ * evL σ a; rw [this]
theorem ev_fold : ∀ (n : Nat) (l : List α), evL σ (@fold α arA σ n l) = evL σ l
  | 0, [] => by unfold fold; rfl
  | n + 1, [] => by unfold fold; rfl
  | 0, x :: a => by unfold fold; rw [ev_horn]; show evL σ (x :: a) + σ * 0 = _; grind
  | n + 1, x :: a => by unfold fold; have := ev_fold n a; show x + σ * evL σ (@fold α arA σ n a) = x + σ * evL σ a; rw [this]
theorem ev_fo (l : List α) : evL σ (@fo α arA σ l) = evL σ l := ev_fold σ _ l
theorem dfrom_succ : ∀ (k : Nat) (l : List α), evL σ (@dfrom α arA (k + 1) l) = evL σ l + evL σ (@dfrom α arA k l)
  | k, [] => by unfold dfrom; show (0:α) = 0 + 0; grind
  | k, x :: a => by
    unfold dfrom; have := dfrom_succ (k + 1) a
    show x * (((k + 1 : Nat) : Int) : α) * P 0 + σ * evL σ (@dfrom α arA (k + 1 + 1) a) = (x + σ * evL σ a) + (x * (((k : Nat) : Int) : α) * P 0 + σ * evL σ (@dfrom α arA (k + 1) a))
    rw [this, P_zero, Int.natCast_add, Ring.intCast_add, show (((1:Nat):Int):α) = 1 from Ring.intCast_one]; grind
theorem ev_dL (x : α) (a : List α) : evL σ (@dL α arA (x :: a)) = evL σ a + σ * evL σ (@dL α arA a) := by
  show evL σ (@dfrom α arA (0 + 1) a) = _
  rw [dfrom_succ]
  cases a with
  | nil => show (0:α) + 0 = 0 + σ * 0; grind
  | cons y a =>
    show _ + (y * (((0 : Nat) : Int) : α) * P 0 + σ * evL σ (@dfrom α arA (0 + 1) a)) = _ + σ * evL σ (@dfrom α arA 1 a)
    rw [show (((0 : Nat) : Int) : α) = 0 from Ring.intCast_zero]; grind
/-- dL is the derivative -/
theorem dL_D : ∀ l : List α, HasD (fun t => evL t l) (evL σ (@dL α arA l)) σ
  | [] => HasD.cst 0 σ
  | x :: a => by
    have h := (HasD.cst x σ).add ((HasD.id σ).mul (dL_D a))
    rw [ev_dL]; exact h.congr (fun _ => rfl) (by grind)
end

/-! ## the surface at s = (m + σ h)/2^20 -/
def sOf (m h : Int) (σ : α) : α := ((m : α) + σ * (h : α)) * P 20
section
variable (m h : Int) (σ : α)
theorem recen_ev (f : D5 α → α) (q : Cub α) : evL σ (@recen α arA m h f q) = ev5 (sOf m h σ) f q := by
  unfold recen ev5 cub3 sOf
  generalize f q.q0 = a; generalize f q.q1 = b; generalize f q.q2 = c; generalize f q.q3 = d
  show (a + (b + (c + d * (m:α) * P 20) * (m:α) * P 20) * (m:α) * P 20) + σ * ((b + (c * ((2:Int):α) * P 0 + d * ((3 * m : Int):α) * P 20) * (m:α) * P 20) * (h:α) * P 20
    + σ * ((c + d * ((3 * m : Int):α) * P 20) * (h:α) * P 20 * (h:α) * P 20 + σ * (d * (h:α) * P 20 * (h:α) * P 20 * (h:α) * P 20 + σ * 0))) = _
  rw [dbl0, Ring.intCast_mul, show ((3:Int):α) = 3 from Ring.intCast_ofNat 3]
  grind
def vecL (v : V3 α) (σ : α) : Vec α := fun c => match c with | 0 => evL σ v.x | 1 => evL σ v.y | 2 => evL σ v.z
theorem dot_ev (a b : V3 α) : evL σ (@V3.dot α arA a b) = Spec.dot (vecL a σ) (vecL b σ) := by
  unfold V3.dot; rw [evl_add, evl_add, ev_mul, ev_mul, ev_mul]; rfl
theorem sq_ev (a : V3 α) : evL σ (@V3.sq α arA a) = Spec.dot (vecL a σ) (vecL a σ) := by
  unfold V3.sq; rw [evl_add, evl_add, ev_sq, ev_sq, ev_sq]; rfl
theorem cross_ev (a b : V3 α) : vecL (@V3.cross α arA a b) σ = Spec.cross (vecL a σ) (vecL b σ) := by
  funext c
  match c with
  | 0 => show evL σ (@subL α arA _ _) = _; rw [ev_sub, ev_mul, ev_mul]; rfl
  | 1 => show evL σ (@subL α arA _ _) = _; rw [ev_sub, ev_mul, ev_mul]; rfl
  | 2 => show evL σ (@subL α arA _ _) = _; rw [ev_sub, ev_mul, ev_mul]; rfl
/-- the derivative vectors computed from the cubics -/
def dvec (f : D5 α → α) (q : Cub α × Cub α × Cub α) (s : α) : Vec α := fun c => ev5 s f (cq c q)
theorem lag (a b : Vec α) : Spec.dot (Spec.cross a b) (Spec.cross a b) = Spec.dot a a * Spec.dot b b - Spec.dot a b ^ 2 := by
  simp only [Spec.dot, Spec.cross]; grind
def gS (q : Cub α × Cub α × Cub α) (s : α) : α :=
  let px := dvec D5.x q s; let py := dvec D5.y q s
  Spec.dot px px * Spec.dot py py - Spec.dot px py ^ 2
def MS (q : Cub α × Cub α × Cub α) (s : α) : α :=
  let px := dvec D5.x q s; let py := dvec D5.y q s; let n := Spec.cross px py
  Spec.dot px px * Spec.dot (dvec D5.yy q s) n - 2 * Spec.dot px py * Spec.dot (dvec D5.xy q s) n + Spec.dot py py * Spec.dot (dvec D5.xx q s) n
theorem gM_ev (q : Cub α × Cub α × Cub α) :
    evL σ (@gM α arA m h q).1 = gS q (sOf m h σ) ∧ evL σ (@gM α arA m h q).2 = MS q (sOf m h σ) := by
  have V : ∀ f, vecL ⟨@recen α arA m h f q.1, @recen α arA m h f q.2.1, @recen α arA m h f q.2.2⟩ σ = dvec f q (sOf m h σ) := by
    intro f; funext c
    match c with
    | 0 => exact recen_ev m h σ f _
    | 1 => exact recen_ev m h σ f _
    | 2 => exact recen_ev m h σ f _
  unfold gM; simp only
  constructor
  · rw [sq_ev, cross_ev, V, V, lag]; rfl
  · rw [evl_add, ev_sub, ev_sc, ev_mul, ev_mul, ev_mul, sq_ev, sq_ev, dot_ev, dot_ev, dot_ev, dot_ev, cross_ev, V, V, V, V, V]
    show _ - _ * ((2:Int):α) * P 0 + _ = _
    rw [dbl0]; unfold MS; simp only; grind
theorem defect_ev (g p2 : List α) : evL σ (@defect α arA g p2) = 1 - evL σ g * evL σ p2 := by
  unfold defect; rw [ev_sub, ev_mul]
  have : evL σ [@Ar.cst α arA 1 0] = 1 := by show @Ar.cst α arA 1 0 + σ * 0 = 1; rw [cst1]; grind
  rw [this]
end
end Cert
