/- Patches, their subdivision, and one stretch of s. -/
import TL4
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v σ : α}
/-- the four rectangles of Spec -/

def sOf (m h : Int) (σ : α) : α := ((m : α) + σ * (h : α)) * P 20
def hw (h : Int) : α := (h : α) * P 20
theorem hw_pos {h : Int} (hh : 0 < h) : (0:α) < hw h := OrderedRing.mul_pos (OrderedRing.pos_intCast_of_pos _ hh) (P_pos _)
theorem sOf_add (m h : Int) (σ t : α) : sOf m h (σ + t) = sOf m h σ + t * hw h := by unfold sOf hw; grind
theorem chain {f : α → α} {a : α} {m h : Int} (hh : 0 < h) (H : HasD f a (sOf m h σ)) : HasD (fun t => f (sOf m h t)) (a * hw h) σ := by
  have p := hw_pos (α := α) hh
  have i : hw h * (hw h : α)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have ip := inv_pos p
  have H' := HasD_iff.mp H
  refine HasD_iff.mpr (fun ε he => ?_)
  obtain ⟨δ, d0, B⟩ := H' (ε * (hw h)⁻¹) (OrderedRing.mul_pos he ip)
  refine ⟨δ * (hw h)⁻¹, OrderedRing.mul_pos d0 ip, fun t s h1 h2 h3 => ?_⟩
  have q1 := OrderedRing.mul_lt_mul_of_pos_right h1 p; have q2 := OrderedRing.mul_lt_mul_of_pos_right h2 p
  have e1 : δ * (hw h)⁻¹ * hw h = δ := by rw [show δ * (hw h)⁻¹ * hw h = δ * (hw h * (hw h)⁻¹) by grind, i]; grind
  have := B (t * hw h) (s * hw h) (by grind) (by grind) (h3.mul (Bd.self (lle p)))
  try simp only at this
  try simp only
  rw [sOf_add, show t * (a * hw h) = t * hw h * a by grind]
  refine this.mono ?_
  rw [show ε * (hw h)⁻¹ * (s * hw h) = ε * s * (hw h * (hw h)⁻¹) by grind, i]; grind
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
/-- the integral of f over a cell -/
def cInt (J : (α → α → α) → α) (f : α → α → α) (c : Cell) : α := P ((c.kx : Int) + c.ky) * J (fun u v => f (cX c u) (cY c v))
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
section
variable {K : (α → α → α) → Prop} {J : (α → α → α) → α} (hJ : IsInt K J)
include hJ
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
end
theorem one20 : ((2 ^ 20 : Int) : α) * P 20 = 1 := by
  have := P_mul_pow (α := α) 20
  grind
theorem sOf_le {m h : Int} (hh : 0 < h) (hs : Bd σ 1) : sOf m h σ ≤ ((m + h : Int) : α) * P 20 := by
  have := OrderedRing.mul_le_mul_of_nonneg_right hs.2 (lle (hw_pos (α := α) hh))
  rw [Ring.intCast_add]; unfold sOf; unfold hw at this; grind
/-- what an `Out` says about a quantity X: 315·2^60·X is a0 + a1 σ + ... up to er -/
def OutOK (σ : α) (o : Out) (X : α) : Prop :=
  Bd (315 * (QQ * 2 ^ 20) * X - ((o.a0 : α) + σ * (o.a1 : α) + σ ^ 2 * (o.a2 : α) + σ ^ 3 * (o.a3 : α) + σ ^ 4 * (o.a4 : α))) (o.er : α)
theorem OutOK.add {a b : Out} {x y : α} (h : OutOK σ a x) (k : OutOK σ b y) : OutOK σ (a.add b) (x + y) := by
  have := Bd.add h k
  unfold OutOK
  show Bd (_ - (((a.a0 + b.a0 : Int) : α) + σ * ((a.a1 + b.a1 : Int) : α) + σ ^ 2 * ((a.a2 + b.a2 : Int) : α) + σ ^ 3 * ((a.a3 + b.a3 : Int) : α) + σ ^ 4 * ((a.a4 + b.a4 : Int) : α))) ((a.er + b.er : Int) : α)
  rw [Ring.intCast_add, Ring.intCast_add, Ring.intCast_add, Ring.intCast_add, Ring.intCast_add, Ring.intCast_add]
  obtain ⟨h1, h2⟩ := this; constructor <;> grind
/-- everything `cell2` checked, and its result -/
theorem cell3_some {kx ky : Nat} {p : F} {d : Nat} {r : F × F} {o : Out} (h : cell3 kx ky p d r = some o) :
    p.m < 2 ^ 114 ∧ d < 2 ^ 38 ∧ (p.m : Int) < 2 * F.c0 L3 p ∧ r.1.m + r.2.m < 2 ^ 114 ∧ kx + ky ≤ 20 ∧
    ∃ (T : Nat) (z : Int), T = ((F.add r.1 r.2).c + (L3.H : Nat)).toNat ∧ z = 2 ^ (20 - (kx + ky)) ∧
      o = ⟨intK T 0 * z, intK T 169 * z, intK T 338 * z, intK T 507 * z, intK T 676 * z, (upI (F.sup r.1) (kapp d 2) + upI (F.sup r.2) (kapp d 3) + (F.add r.1 r.2).e) * 1260 * z⟩ := by
  have key : ∀ (b : Bool) (x : Out), (bif b then some x else none) = some o → b = true ∧ o = x := by
    intro b x h; cases b with
    | true => cases h; exact ⟨rfl, rfl⟩
    | false => cases h
  unfold cell3 at h
  obtain ⟨a, e⟩ := key _ _ h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := a
  exact ⟨by rw [← Nat.blt_eq]; exact a1, by rw [← Nat.blt_eq]; exact a2, a3, by rw [← Nat.blt_eq]; exact a4, Nat.le_of_ble_eq_true a5, _, _, rfl, rfl, e⟩
theorem bindO_some {β γ : Type} {a : Option β} {f : β → Option γ} {o : γ} (e : bindO a f = some o) : ∃ q, a = some q ∧ f q = some o := by
  cases a with
  | none => cases e
  | some q => exact ⟨q, rfl, e⟩
theorem cellQ_eq (m h : Int) (c : Cell) (q : T3 F) : cellQ m h c q = cellG c.kx c.ky (gm (A := G) (sMod m h) q) := rfl
theorem cellG_eq (kx ky : Nat) (t : GM G) : cellG kx ky t = cell3 kx ky (guessP t.g) (F.sup (dfc (A := G) t.g (guessP t.g))) (parts (A := G) t (guessP t.g)) := rfl
/-! ## the model of s -/
theorem zl_pk : ∀ (n : Nat) (l : List Int), pk (zs n ++ l) = 2 ^ (128 * n) * pk l
  | 0, l => by show pk l = 1 * pk l; omega
  | n + 1, l => by
    show 0 + 340282366920938463463374607431768211456 * pk (zs n ++ l) = _
    rw [zl_pk n l, show 128 * (n + 1) = 128 + 128 * n by omega, Int.pow_add, show (2:Int) ^ 128 = 340282366920938463463374607431768211456 by decide]; grind
theorem zl_ab : ∀ (n : Nat) (l : List Int), abL (zs n ++ l) = abL l
  | 0, l => rfl
  | n + 1, l => by show 0 + abL (zs n ++ l) = _; rw [zl_ab n l]; omega
theorem zl_ev (w : Nat → α) : ∀ (n k : Nat) (l : List Int), evl w k (zs n ++ l) = evl w (k + n) l
  | 0, k, l => rfl
  | n + 1, k, l => by
    show ((0:Int):α) * w k + evl w (k + 1) (zs n ++ l) = _
    rw [zl_ev w n (k + 1) l, Ring.intCast_zero, show k + 1 + n = k + (n + 1) by omega]; grind
theorem zl_sp (kp : Nat → Bool) : ∀ (n k : Nat) (l : List Int), Sp kp (k + n) l → Sp kp k (zs n ++ l)
  | 0, k, l, h => h
  | n + 1, k, l, h => ⟨fun _ => rfl, zl_sp kp n (k + 1) l (by rw [show k + 1 + n = k + (n + 1) by omega]; exact h)⟩
theorem pk2 (n : Nat) (x y : Int) : pk (x :: (zs n ++ [y])) = x + y * 2 ^ (128 * (n + 1)) := by
  show x + 340282366920938463463374607431768211456 * pk (zs n ++ [y]) = _
  rw [zl_pk, show 128 * (n + 1) = 128 + 128 * n by omega, Int.pow_add, show (2:Int) ^ 128 = 340282366920938463463374607431768211456 by decide]
  show x + _ * (_ * (y + _ * (0:Int))) = _; grind
theorem ab2 (n : Nat) (x y : Int) : abL (x :: (zs n ++ [y])) = x.natAbs + y.natAbs := by
  show x.natAbs + abL (zs n ++ [y]) = _; rw [zl_ab]; rfl
theorem sMod_ok (m h : Int) (hs : Bd σ 1) (u v : α) : E3 u v σ (sMod m h) (sOf m h σ) := by
  intro _
  refine ⟨(m * 2 ^ 20) :: (zs 168 ++ [h * 2 ^ 20]), ⟨by unfold zs; rw [List.length_cons, List.length_append, List.length_replicate]; show 168 + 1 + 1 ≤ 755; decide, ⟨fun q => absurd q (by decide), zl_sp kp3 168 1 _ ⟨fun q => absurd q (by decide), trivial⟩⟩, ?_, ?_⟩, ?_⟩
  · rw [pk2, show (128 * (168 + 1)) = 21632 by decide]; rfl
  · rw [ab2]; show _ ≤ (m.natAbs + h.natAbs) * 2 ^ 20; omega
  · show Bd (QQ * sOf m h σ - (((m * 2 ^ 20 : Int) : α) * mo u v σ 0 + evl (mo u v σ) 1 (zs 168 ++ [h * 2 ^ 20]))) (nc 0)
    rw [zl_ev, mo_0, nc_zero]
    have e : (P 20 : α) * QQ = 2 ^ 20 := by unfold QQ; rw [nc_pow, ← P_neg_nat, ← P_neg_nat, ← P_add]; congr 1
    have m1 : mo u v σ (1 + 168) = σ := by unfold mo; show u ^ 0 * v ^ 0 * σ ^ 1 = σ; rw [Semiring.pow_zero, Semiring.pow_zero]; grind
    show Bd (_ - (_ + (((h * 2 ^ 20 : Int) : α) * mo u v σ (1 + 168) + 0))) 0
    unfold sOf
    rw [m1, Ring.intCast_mul, Ring.intCast_mul, cast_two_pow, ← e]; constructor <;> grind
/-! ## one accepted patch -/
/-- 4 (h_w) dh/dσ-free form: what is integrated, 4 dh/ds at the point (x, y) of rectangle k, in terms of the exact formulas -/
def W4 (rt : α → α) (r : α) (k : Nat) (s x y : α) : α :=
  let t := @gm α arA s (cubO r k x y)
  Wi 1 t.M t.M' 0 t.g' 0 (rt t.g) t.g⁻¹
section
variable {r : α} (hr : 0 ≤ r) (hr2 : r ^ 2 = 3) (hs : Bd σ 1)
include hr hr2 hs
theorem cell1_pt {m h : Int} {c : Cell} {o : Out} (e : cell1 m h c = some o) (u v : α) (hu : Bd u 1) (hv : Bd v 1) :
    (nd r c.ch (cX c u) (cY c v)).2.v ≠ 0 ∧ 0 < gSO (cubO r c.ch (cX c u) (cY c v)) (sOf m h σ) := by
  obtain ⟨q, a, b⟩ := bindO_some e
  rw [cellQ_eq] at b
  obtain ⟨n0, T⟩ := cellCubO_sound hu hv hr hr2 a
  have R := gmR hu hv hs (sMod_ok m h hs u v) T
  refine ⟨n0, ?_⟩
  rw [← gm_g _ (cubO_six ..)]
  generalize gm (A := G) (sMod m h) q = t at *
  rw [cellG_eq] at b
  obtain ⟨p, hp⟩ := guess_ex hu hv hs R.h1
  obtain ⟨c1, c2, c3, c4, c5, _⟩ := cell3_some b
  exact (cell_pt3 hu hv hs R hp rfl c1 c2 c3 c4).1
end
end Cert
