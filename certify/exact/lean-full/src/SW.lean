/- Cells: soundness of `cellCub`, subdivision, sums over the cells. -/
import IN
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {σ : α}

/-- the point of cell c with local coordinates u, v in [-1,1] -/
def cX (c : Cell) (u : α) : α := ((c.x : α) + u) * P c.kx
def cY (c : Cell) (v : α) : α := ((c.y : α) + v) * P c.ky
section
attribute [local irreducible] F.add F.sub F.mul F.mulB F.neg F.sc F.cst F.crush En F.affu F.affv inverse
theorem cellCub_sound {u v r : α} (hu : Bd u 1) (hv : Bd v 1) (hr : 0 ≤ r) (hr2 : r ^ 2 = 3) {c : Cell} {q : Cub F × Cub F × Cub F}
    (h : cellCub c = some q) : (nd r c.ch (cX c u) (cY c v)).2.v ≠ 0 ∧ QQ u v q (cubA r c.ch (cX c u) (cY c v)) := by
  have c1 : En u v (Ar.cst 1 0 : F) (@Ar.cst α arA 1 0) := Ecst 1 0
  have z1 : En u v (zr : F) (@zr α arA) := Ezr
  have X : JR u v ⟨F.affu c.x c.kx, Ar.cst 1 0, zr, zr, zr, zr⟩ (bx (cX c u)) := ⟨affu_sound hu c.x c.kx, c1, z1, z1, z1, z1⟩
  have Y : JR u v ⟨F.affv c.y c.ky, zr, Ar.cst 1 0, zr, zr, zr⟩ (by' (cY c v)) := ⟨affv_sound hv c.y c.ky, z1, c1, z1, z1, z1⟩
  obtain ⟨a1, a2⟩ := chartR hu hv c.ch X Y
  obtain ⟨p1, p2⟩ := psiR hu hv (r3_sound hr hr2) a1 a2
  obtain ⟨s1, s2⟩ := sphR hu hv a1 a2
  unfold cellCub at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨i, hi, k, hk, h⟩ := h
  have i1 := inverse_sound hu hv p2.e hi
  have k1 := inverse_sound hu hv s2.e hk
  cases h
  refine ⟨i1.1, ?_⟩
  exact cubsR hu hv ⟨p1.h1.div hu hv p2 i1.2, p1.h2.div hu hv p2 i1.2, p1.h3.div hu hv p2 i1.2⟩
    ⟨s1.h1.div hu hv s2 k1.2, s1.h2.div hu hv s2 k1.2, s1.h3.div hu hv s2 k1.2⟩
end
theorem cellOut_ok {i : Nat} {m h tol : Int} {c : Cell} {o : Out} (e : cellOut i m h tol c = .ok o) :
    ∃ q p, cellCub c = some q ∧ cellTail i tol c.kx c.ky (gM m h q).1 (gM m h q).2 p = some o := by
  unfold cellOut at e; split at e
  · cases e
  · rename_i q hq; simp only at e; split at e
    · rename_i o' ho; cases e; exact ⟨q, _, hq, ho⟩
    · cases e

/-! ## subdivision -/
theorem hP (k : Nat) : (P ((k + 1 : Nat) : Int) : α) = P k / 2 := by
  have := P_add (α := α) k 1; rw [P1] at this; rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, this]; grind
theorem dblm (x : Int) : ((2 * x - 1 : Int) : α) = 2 * x - 1 := by rw [Ring.intCast_sub, Ring.intCast_mul, c2, c1']
theorem dblp (x : Int) : ((2 * x + 1 : Int) : α) = 2 * x + 1 := by rw [Ring.intCast_add, Ring.intCast_mul, c2, c1']
theorem split_t (c : Cell) (u v : α) : cX (split c true).1 u = cX c u ∧ cX (split c true).2 u = cX c u ∧
    cY (split c true).1 v = cY c ((v - 1) / 2) ∧ cY (split c true).2 v = cY c ((v + 1) / 2) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · show (((2 * c.y - 1 : Int) : α) + v) * P ((c.ky + 1 : Nat) : Int) = _; rw [dblm, hP]; unfold cY; grind
  · show (((2 * c.y + 1 : Int) : α) + v) * P ((c.ky + 1 : Nat) : Int) = _; rw [dblp, hP]; unfold cY; grind
theorem split_f (c : Cell) (u v : α) : cY (split c false).1 v = cY c v ∧ cY (split c false).2 v = cY c v ∧
    cX (split c false).1 u = cX c ((u - 1) / 2) ∧ cX (split c false).2 u = cX c ((u + 1) / 2) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · show (((2 * c.x - 1 : Int) : α) + u) * P ((c.kx + 1 : Nat) : Int) = _; rw [dblm, hP]; unfold cX; grind
  · show (((2 * c.x + 1 : Int) : α) + u) * P ((c.kx + 1 : Nat) : Int) = _; rw [dblp, hP]; unfold cX; grind
theorem split_ch (c : Cell) (d : Bool) : (split c d).1.ch = c.ch ∧ (split c d).2.ch = c.ch := by cases d <;> exact ⟨rfl, rfl⟩
/-- the cell lies in rectangle k -/
def InR (k : Fin 4) (c : Cell) : Prop := c.ch = k.val ∧ ∀ u v : α, Bd u 1 → Bd v 1 → InRect k (cX c u) (cY c v)
theorem hm {v : α} (h : Bd v 1) : Bd ((v - 1) / 2) 1 := by obtain ⟨a, b⟩ := h; constructor <;> grind
theorem hp' {v : α} (h : Bd v 1) : Bd ((v + 1) / 2) 1 := by obtain ⟨a, b⟩ := h; constructor <;> grind
theorem InR_split {k : Fin 4} {c : Cell} (h : InR (α := α) k c) (d : Bool) : InR (α := α) k (split c d).1 ∧ InR (α := α) k (split c d).2 := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨⟨(split_ch c d).1.trans h1, fun u v hu hv => ?_⟩, ⟨(split_ch c d).2.trans h1, fun u v hu hv => ?_⟩⟩
  · cases d with
    | true => obtain ⟨a, _, b, _⟩ := split_t c u v; rw [a, b]; exact h2 _ _ hu (hm hv)
    | false => obtain ⟨a, _, b, _⟩ := split_f c u v; rw [a, b]; exact h2 _ _ (hm hu) hv
  · cases d with
    | true => obtain ⟨_, a, _, b⟩ := split_t c u v; rw [a, b]; exact h2 _ _ hu (hp' hv)
    | false => obtain ⟨_, a, _, b⟩ := split_f c u v; rw [a, b]; exact h2 _ _ (hp' hu) hv
/-- a property that holds on accepted cells holds on the whole start cell -/
theorem sweep_pt {f : Cell → Except Bool Out} {k : Fin 4} {Q : α → α → Prop}
    (leaf : ∀ c o, InR (α := α) k c → f c = .ok o → ∀ u v, Bd u 1 → Bd v 1 → Q (cX c u) (cY c v)) :
    ∀ n c o, InR (α := α) k c → sweep f n c = some o → ∀ u v, Bd u 1 → Bd v 1 → Q (cX c u) (cY c v) := by
  intro n; induction n with
  | zero => intro c o _ h; cases h
  | succ n ih =>
    intro c o hc h u v hu hv
    unfold sweep at h; split at h
    · rename_i o' ho; exact leaf c o' hc ho u v hu hv
    · rename_i d hd
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, _⟩ := h
      obtain ⟨i1, i2⟩ := InR_split hc d
      have A := ih _ _ i1 hx; have B := ih _ _ i2 hy
      cases d with
      | true =>
        by_cases c0 : v ≤ 0
        · have := A u (2 * v + 1) hu (by obtain ⟨a, b⟩ := hv; constructor <;> grind)
          obtain ⟨a, _, b, _⟩ := split_t c u (2 * v + 1); rw [a, b, show (2 * v + 1 - 1) / 2 = v by grind] at this; exact this
        · have := B u (2 * v - 1) hu (by obtain ⟨a, b⟩ := hv; constructor <;> grind)
          obtain ⟨_, a, _, b⟩ := split_t c u (2 * v - 1); rw [a, b, show (2 * v - 1 + 1) / 2 = v by grind] at this; exact this
      | false =>
        by_cases c0 : u ≤ 0
        · have := A (2 * u + 1) v (by obtain ⟨a, b⟩ := hu; constructor <;> grind) hv
          obtain ⟨a, _, b, _⟩ := split_f c (2 * u + 1) v; rw [a, b, show (2 * u + 1 - 1) / 2 = u by grind] at this; exact this
        · have := B (2 * u - 1) v (by obtain ⟨a, b⟩ := hu; constructor <;> grind) hv
          obtain ⟨_, a, _, b⟩ := split_f c (2 * u - 1) v; rw [a, b, show (2 * u - 1 + 1) / 2 = u by grind] at this; exact this

/-! ## sums -/
theorem Wn_add : ∀ {l h l' h' : List Int} {p p' : List α}, Wn l h p → Wn l' h' p' → ∃ q, Wn (addI l l') (addI h h') q ∧ evL σ q = evL σ p + evL σ p'
  | _, _, _, _, _, _, .nil, k => ⟨_, by unfold addI; exact k, by show _ = 0 + _; grind⟩
  | _, _, _, _, _, _, .cons (p := p) (ps := ps) a b c, .nil => ⟨_, by unfold addI; exact .cons a b c, by show _ = _ + (0:α); grind⟩
  | _, _, _, _, _, _, .cons (p := p) (ps := ps) a b c, .cons (p := p') (ps := ps') a' b' c' => by
    obtain ⟨q, h1, h2⟩ := Wn_add c c'
    refine ⟨(p + p') :: q, ?_, by show p + p' + σ * evL σ q = (p + σ * evL σ ps) + (p' + σ * evL σ ps'); rw [h2]; grind⟩
    unfold addI; refine .cons ?_ ?_ h1 <;> rw [Ring.intCast_add] <;> grind
theorem OutOK.add {a b : Out} {x y : α} (h : OutOK σ a x) (k : OutOK σ b y) : OutOK σ (a.add b) (x + y) := by
  obtain ⟨p, h1, h2⟩ := h; obtain ⟨q, k1, k2⟩ := k
  obtain ⟨s, s1, s2⟩ := Wn_add (σ := σ) h1 k1
  refine ⟨s, s1, ?_⟩
  have := h2.add k2
  rw [show x - evL σ p + (y - evL σ q) = x + y - (evL σ p + evL σ q) by grind, ← s2] at this
  unfold Out.add; simp only; rw [Ring.intCast_add]; exact this.mono (by grind)
section
variable {K : (α → α → α) → Prop} {J : (α → α → α) → α} (hJ : IsInt K J)
include hJ
/-- the integral of f over a cell -/
def cInt (J : (α → α → α) → α) (f : α → α → α) (c : Cell) : α := P ((c.kx : Int) + c.ky) * J (fun u v => f (cX c u) (cY c v))
theorem split_int (f : α → α → α) (c : Cell) (d : Bool) (h : K (fun u v => f (cX c u) (cY c v))) :
    K (fun u v => f (cX (split c d).1 u) (cY (split c d).1 v)) ∧ K (fun u v => f (cX (split c d).2 u) (cY (split c d).2 v)) ∧
      cInt J f c = cInt J f (split c d).1 + cInt J f (split c d).2 := by
  have e2 : ∀ a b : Nat, (P (((a + 1 : Nat) : Int) + b) : α) = P ((a : Int) + b) / 2 := by
    intro a b; rw [P_add, P_add, hP]; grind
  have e3 : ∀ a b : Nat, (P ((a : Int) + ((b + 1 : Nat) : Int)) : α) = P ((a : Int) + b) / 2 := by
    intro a b; rw [P_add, P_add, hP]; grind
  cases d with
  | true =>
    obtain ⟨a, b, e⟩ := hJ.halfv _ h
    have g1 : (fun u v => f (cX (split c true).1 u) (cY (split c true).1 v)) = fun u v => f (cX c u) (cY c ((v - 1) / 2)) := by
      funext u v; obtain ⟨h1, _, h2, _⟩ := split_t c u v; rw [h1, h2]
    have g2 : (fun u v => f (cX (split c true).2 u) (cY (split c true).2 v)) = fun u v => f (cX c u) (cY c ((v + 1) / 2)) := by
      funext u v; obtain ⟨_, h1, _, h2⟩ := split_t c u v; rw [h1, h2]
    unfold cInt; rw [g1, g2, e]
    refine ⟨a, b, ?_⟩
    show _ = P ((c.kx : Int) + ((c.ky + 1 : Nat) : Int)) * _ + P ((c.kx : Int) + ((c.ky + 1 : Nat) : Int)) * _
    rw [e3]; grind
  | false =>
    obtain ⟨a, b, e⟩ := hJ.halfu _ h
    have g1 : (fun u v => f (cX (split c false).1 u) (cY (split c false).1 v)) = fun u v => f (cX c ((u - 1) / 2)) (cY c v) := by
      funext u v; obtain ⟨h1, _, h2, _⟩ := split_f c u v; rw [h1, h2]
    have g2 : (fun u v => f (cX (split c false).2 u) (cY (split c false).2 v)) = fun u v => f (cX c ((u + 1) / 2)) (cY c v) := by
      funext u v; obtain ⟨_, h1, _, h2⟩ := split_f c u v; rw [h1, h2]
    unfold cInt; rw [g1, g2, e]
    refine ⟨a, b, ?_⟩
    show _ = P (((c.kx + 1 : Nat) : Int) + (c.ky : Int)) * _ + P (((c.kx + 1 : Nat) : Int) + (c.ky : Int)) * _
    rw [e2]; grind
theorem sweep_int {f : Cell → Except Bool Out} {k : Fin 4} {F : α → α → α}
    (leaf : ∀ c o, InR (α := α) k c → f c = .ok o → K (fun u v => F (cX c u) (cY c v)) → OutOK σ o (cInt J F c)) :
    ∀ n c o, InR (α := α) k c → sweep f n c = some o → K (fun u v => F (cX c u) (cY c v)) → OutOK σ o (cInt J F c) := by
  intro n; induction n with
  | zero => intro c o _ h; cases h
  | succ n ih =>
    intro c o hc h hK
    unfold sweep at h; split at h
    · rename_i o' ho; cases h; exact leaf c _ hc ho hK
    · rename_i d hd
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, e⟩ := h
      cases e
      obtain ⟨i1, i2⟩ := InR_split hc d
      obtain ⟨k1, k2, e⟩ := split_int hJ F c d hK
      rw [e]; exact (ih _ _ i1 hx k1).add (ih _ _ i2 hy k2)
end
/-- the four start cells are the four rectangles -/
theorem root_eq (k : Fin 4) (u v : α) : cX (roots.getD k.val default) u = cx k + hx k * u ∧ cY (roots.getD k.val default) v = hy k * v ∧
    (P (((roots.getD k.val default).kx : Int) + (roots.getD k.val default).ky) : α) = hx k * hy k ∧ (roots.getD k.val default).ch = k.val := by
  have i1 := c1' (α := α)
  have i0 : ((0:Int):α) = 0 := Ring.intCast_zero
  match k with
  | 0 => refine ⟨?_, ?_, ?_, rfl⟩
         · show (((1:Int):α) + u) * P 2 = 1/4 + 1/4 * u; rw [i1, P2]; grind
         · show (((0:Int):α) + v) * P 1 = 1/2 * v; rw [i0, P1]; grind
         · show P 3 = (1/4 : α) * (1/2); rw [P3]; grind
  | 1 => refine ⟨?_, ?_, ?_, rfl⟩
         · show (((1:Int):α) + u) * P 2 = 1/4 + 1/4 * u; rw [i1, P2]; grind
         · show (((0:Int):α) + v) * P 1 = 1/2 * v; rw [i0, P1]; grind
         · show P 3 = (1/4 : α) * (1/2); rw [P3]; grind
  | 2 => refine ⟨?_, ?_, ?_, rfl⟩
         · show (((1:Int):α) + u) * P 1 = 1/2 + 1/2 * u; rw [i1, P1]; grind
         · show (((0:Int):α) + v) * P 0 = 1 * v; rw [i0, P_zero]; grind
         · show P 1 = (1/2 : α) * 1; rw [P1]; grind
  | 3 => refine ⟨?_, ?_, ?_, rfl⟩
         · show (((1:Int):α) + u) * P 1 = 1/2 + 1/2 * u; rw [i1, P1]; grind
         · show (((0:Int):α) + v) * P 0 = 1 * v; rw [i0, P_zero]; grind
         · show P 1 = (1/2 : α) * 1; rw [P1]; grind
theorem root_in (k : Fin 4) : InR (α := α) k (roots.getD k.val default) := by
  refine ⟨(root_eq (α := α) k 0 0).2.2.2, fun u v hu hv => ?_⟩
  obtain ⟨h1, h2, _⟩ := root_eq k u v
  rw [h1, h2]
  have a := (Bd.self (lle (hx_pos (α := α) k))).mul hu; have b := (Bd.self (lle (hy_pos (α := α) k))).mul hv
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  exact ⟨by grind, by grind, by grind, by grind⟩
/-- every point of rectangle k comes from local coordinates in the start cell -/
theorem root_surj (k : Fin 4) {x y : α} (h : InRect k x y) : ∃ u v : α, Bd u 1 ∧ Bd v 1 ∧ cX (roots.getD k.val default) u = x ∧ cY (roots.getD k.val default) v = y := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have p1 := hx_pos (α := α) k; have p2 := hy_pos (α := α) k
  have i1 : hx k * (hx k : α)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have i2 : hy k * (hy k : α)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have a : Bd (x - cx k) (hx k) := ⟨by grind, by grind⟩
  have b : Bd y (hy k) := ⟨h3, h4⟩
  refine ⟨(x - cx k) * (hx k)⁻¹, y * (hy k)⁻¹, ?_, ?_, ?_, ?_⟩
  · have := a.mul (Bd.self (lle (inv_pos p1))); rwa [i1] at this
  · have := b.mul (Bd.self (lle (inv_pos p2))); rwa [i2] at this
  · rw [(root_eq k _ 0).1]; grind
  · rw [(root_eq k 0 _).2.1]; grind
end Cert
