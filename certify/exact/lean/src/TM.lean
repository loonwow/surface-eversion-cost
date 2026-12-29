/- Integer Taylor models in two variables: executable definitions that follow tm.rs, and soundness. -/
import Basic0
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
namespace Cert

/-! ## Executable definitions (Int is unbounded here; the Rust code panics instead of overflowing) -/
abbrev Row := List Int            -- row d = [c_{d,0},...,c_{d,d}], c_{d,j} multiplies u^(d-j) v^j
abbrev Poly := List Row           -- rows of degree 0,1,2,...
structure T where
  c : Poly
  e : Int
  s : Int
deriving Repr, DecidableEq

def sabs : Row → Int
  | [] => 0
  | c :: cs => (c.natAbs : Int) + sabs cs
def pabs : Poly → Int
  | [] => 0
  | r :: rs => sabs r + pabs rs
def ncoef : Poly → Nat
  | [] => 0
  | r :: rs => r.length + ncoef rs
def addR (a b : Row) : Row := List.zipWith (· + ·) a b
def subR (a b : Row) : Row := List.zipWith (· - ·) a b
def negP (a : Poly) : Poly := a.map (·.map (- ·))
def addP : Poly → Poly → Poly
  | [], b => b
  | a, [] => a
  | r :: a, t :: b => addR r t :: addP a b
def mulK (k : Int) (a : Poly) : Poly := a.map (·.map (k * ·))
def shr (k : Nat) (a : Poly) : Poly := a.map (·.map (· / 2 ^ k))     -- Int `/` by a positive number is floor
def conv : Row → Row → Row
  | [], _ => []
  | [x], ys => ys.map (x * ·)
  | x :: x' :: xs, ys => addR (ys.map (x * ·) ++ List.replicate (xs.length + 1) 0) (0 :: conv (x' :: xs) ys)
/-- product, keeping only total degree < m (m = n+1) -/
def mulT : Nat → Poly → Poly → Poly
  | _, [], _ => []
  | m, r :: rs, Q =>
    match (Q.take m).map (conv r) with
    | [] => []
    | h :: t => h :: addP t (mulT (m - 1) rs Q)
/-- bound of the dropped part: sum over p+q ≥ m of (row sum p)(row sum q) -/
def errT : Nat → Poly → Poly → Int
  | _, [], _ => 0
  | m, r :: rs, Q => sabs r * pabs (Q.drop m) + errT (m - 1) rs Q

def blen (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1
def rmax : Row → Nat
  | [] => 0
  | c :: cs => max c.natAbs (rmax cs)
def pmax : Poly → Nat
  | [] => 0
  | r :: rs => max (rmax r) (pmax rs)
def T.zero : T := ⟨[[0]], 0, 0⟩
def T.cst (n s : Int) : T := ⟨[[n]], 0, s⟩
/-- shift right by k with outward rounding -/
def normK (k : Nat) (acc : Poly) (e s : Int) : T :=
  ⟨shr k acc, e / 2 ^ k + (if 0 < k then 1 + (ncoef acc : Int) else 0), s - k⟩
def norm (acc : Poly) (e s : Int) : T :=
  let m := max (pmax acc) e.natAbs
  if m = 0 then T.zero else normK (blen m - 54) acc e s
def T.isZero (t : T) : Bool := t.e == 0 && pmax t.c == 0
def T.neg (t : T) : T := ⟨negP t.c, t.e, t.s⟩
def T.mul (a b : T) (n : Nat) : T :=
  if a.isZero || b.isZero then T.zero else
    norm (mulT (n + 1) a.c b.c)
      (pabs a.c * b.e + pabs b.c * a.e + a.e * b.e + errT (n + 1) a.c b.c) (a.s + b.s)
/-- bring to scale s: exact left shift or floors, returns (coefficients, error) -/
def align (t : T) (s : Int) : Poly × Int :=
  if t.s ≤ s then (mulK (2 ^ (s - t.s).toNat) t.c, t.e * 2 ^ (s - t.s).toNat)
  else (shr (t.s - s).toNat t.c, t.e / 2 ^ (t.s - s).toNat + 1 + ncoef t.c)
def commonScale (a b : T) : Int := min (max a.s b.s) (min a.s b.s + 64)
def T.add (a b : T) : T :=
  if b.isZero then a else if a.isZero then b else
    let s := commonScale a b
    norm (addP (align a s).1 (align b s).1) ((align a s).2 + (align b s).2) s
def T.sub (a b : T) : T :=
  if b.isZero then a else if a.isZero then b.neg else
    let s := commonScale a b
    norm (addP (align a s).1 (negP (align b s).1)) ((align a s).2 + (align b s).2) s
def T.scale (t : T) (k j : Int) : T :=
  if k = 0 then T.zero else norm (mulK k t.c) (t.e * k.natAbs) (t.s + j)
def T.sup (t : T) : Int := pabs t.c + t.e
/-- ceil-like: a number ≥ x*2^k -/
def shiftUp (x k : Int) : Option Int :=
  if x = 0 then some 0
  else if 0 ≤ k then (if (blen x.natAbs : Int) + k > 100 then none else some (x * 2 ^ k.toNat))
  else some (x / 2 ^ (-k).toNat + 1)
def shiftDn (x k : Int) : Option Int :=
  if 0 ≤ k then (if x ≠ 0 ∧ (blen x.natAbs : Int) + k > 100 then none else some (x * 2 ^ k.toNat))
  else some (x / 2 ^ (-k).toNat)
def T.supQ (t : T) (q : Int) : Option Int := shiftUp t.sup (q - t.s)
def T.widen (t : T) (x sx : Int) : T :=
  if x = 0 then t else
    let k := blen x.natAbs - 54
    t.add ⟨[[0]], x / 2 ^ k + (if 0 < k then 1 else 0), sx - k⟩
/-- model of 1/f from an arbitrary guess q; `none` = no proof -/
def inverseFrom (f q : T) (n : Nat) : Option T :=
  match (T.sub (T.cst 1 0) (f.mul q n)).supQ 40 with
  | none => none
  | some d =>
    if d ≥ 2 ^ 38 then none
    else some (q.widen (q.sup * (d * 2 ^ 40 / (2 ^ 40 - d) + 1)) (q.s + 40))

/-! ## Meaning -/
universe w
attribute [local instance] Semiring.natCast Ring.intCast
section eval
variable {α : Type w} [Field α]
def H (u v : α) : Row → α
  | [] => 0
  | c :: cs => (c : α) * u ^ cs.length + v * H u v cs
def ev (u v : α) : Poly → α
  | [] => 0
  | r :: rs => H u v r + ev u v rs
/-- row i has i+p+1 entries -/
def Wf : Nat → Poly → Prop
  | _, [] => True
  | p, r :: rs => r.length = p + 1 ∧ Wf (p + 1) rs
end eval
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- The model t encloses the value f at the point (u,v): |f - 2^-s Σ c_ij u^i v^j| ≤ e 2^-s. -/
def Enc (u v : α) (t : T) (f : α) : Prop :=
  Bd (f - P t.s * ev u v t.c) (P t.s * (t.e : α))

/-! ## Algebra of coefficient lists -/
theorem addR_len {a b : Row} (h : a.length = b.length) : (addR a b).length = a.length := by
  simp [addR, h]
theorem H_add (u v : α) : ∀ {a b : Row}, a.length = b.length → H u v (addR a b) = H u v a + H u v b
  | [], [], _ => by simp [addR, H]; grind
  | x :: xs, y :: ys, h => by
    have h' : xs.length = ys.length := by simpa using h
    have ih := H_add u v h'
    have hl := addR_len h'
    simp only [addR, List.zipWith_cons_cons, H] at *
    rw [ih, hl, ← h', Ring.intCast_add]; grind
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
theorem H_smul (u v : α) (k : Int) : ∀ a : Row, H u v (a.map (k * ·)) = (k : α) * H u v a
  | [] => by simp [H]; grind
  | x :: xs => by simp only [List.map_cons, H, List.length_map, H_smul u v k xs, Ring.intCast_mul]; grind
theorem H_neg (u v : α) : ∀ a : Row, H u v (a.map (- ·)) = - H u v a
  | [] => by simp [H]; grind
  | x :: xs => by simp only [List.map_cons, H, List.length_map, H_neg u v xs, Ring.intCast_neg]; grind
theorem H_zeros (u v : α) : ∀ n, H u v (List.replicate n 0) = 0
  | 0 => rfl
  | n+1 => by simp only [List.replicate_succ, H, H_zeros u v n, Ring.intCast_zero]; grind
theorem H_pad (u v : α) (n : Nat) : ∀ a : Row, H u v (a ++ List.replicate n 0) = u ^ n * H u v a
  | [] => by simp only [List.nil_append, H_zeros, H]; grind
  | x :: xs => by
    simp only [List.cons_append, H, H_pad u v n xs, List.length_append, List.length_replicate, Semiring.pow_add]; grind
theorem conv_len : ∀ (a b : Row), a ≠ [] → (conv a b).length = a.length - 1 + b.length
  | [], _, h => absurd rfl h
  | [x], ys, _ => by simp [conv]
  | x :: x' :: xs, ys, _ => by
    have ih := conv_len (x' :: xs) ys (by simp)
    simp only [List.length_cons] at ih
    simp only [conv, addR, List.length_zipWith, List.length_append, List.length_map, List.length_replicate, List.length_cons, ih]
    omega
theorem H_conv (u v : α) : ∀ (a b : Row), H u v (conv a b) = H u v a * H u v b
  | [], _ => by simp only [conv, H]; grind
  | [x], ys => by simp only [conv, H_smul, H, List.length_nil, Semiring.pow_zero]; grind
  | x :: x' :: xs, ys => by
    have hl := conv_len (x' :: xs) ys (by simp)
    have ih := H_conv u v (x' :: xs) ys
    simp only [conv]
    rw [H_add u v (by simp only [List.length_append, List.length_map, List.length_replicate, List.length_cons, hl]; omega),
      H_pad, H_smul, H, ih, Ring.intCast_zero]
    simp only [H, List.length_cons]; grind

theorem Wf_add : ∀ {p : Nat} {A B : Poly}, Wf p A → Wf p B → Wf p (addP A B)
  | _, [], _, _, h => by simpa [addP] using h
  | _, _ :: _, [], h, _ => by simpa [addP] using h
  | _, r :: A, t :: B, h, k => by
    simp only [addP, Wf] at *
    exact ⟨by rw [addR_len (by omega)]; exact h.1, Wf_add h.2 k.2⟩
theorem ev_add (u v : α) : ∀ {p : Nat} {A B : Poly}, Wf p A → Wf p B → ev u v (addP A B) = ev u v A + ev u v B
  | _, [], _, _, h => by simp only [addP, ev]; grind
  | _, _ :: _, [], h, _ => by simp only [addP, ev]; grind
  | _, r :: A, t :: B, h, k => by
    simp only [addP, Wf, ev] at *
    rw [H_add u v (by omega), ev_add u v h.2 k.2]; grind
theorem Wf_map {f : Int → Int} : ∀ {p : Nat} {A : Poly}, Wf p A → Wf p (A.map (·.map f))
  | _, [], _ => trivial
  | _, _ :: _, h => by
    simp only [List.map_cons, Wf, List.length_map] at *; exact ⟨h.1, Wf_map h.2⟩
theorem ev_neg (u v : α) : ∀ A : Poly, ev u v (negP A) = - ev u v A
  | [] => by simp only [negP, List.map_nil, ev]; grind
  | r :: A => by have := ev_neg u v A; simp only [negP, List.map_cons, ev, H_neg] at *; rw [this]; grind
theorem ev_mulK (u v : α) (k : Int) : ∀ A : Poly, ev u v (mulK k A) = (k : α) * ev u v A
  | [] => by simp only [mulK, List.map_nil, ev]; grind
  | r :: A => by have := ev_mulK u v k A; simp only [mulK, List.map_cons, ev, H_smul] at *; rw [this]; grind
theorem ev_conv (u v : α) (r : Row) : ∀ A : Poly, ev u v (A.map (conv r)) = H u v r * ev u v A
  | [] => by simp only [List.map_nil, ev]; grind
  | t :: A => by simp only [List.map_cons, ev, H_conv, ev_conv u v r A]; grind
theorem Wf_conv {r : Row} {p : Nat} (hr : r.length = p + 1) : ∀ {q : Nat} {A : Poly}, Wf q A → Wf (p + q) (A.map (conv r))
  | _, [], _ => trivial
  | q, t :: A, h => by
    simp only [List.map_cons, Wf] at *
    refine ⟨?_, Wf_conv hr h.2⟩
    rw [conv_len _ _ (by intro h0; simp [h0] at hr)]; omega
theorem Wf_take : ∀ {q m : Nat} {A : Poly}, Wf q A → Wf q (A.take m)
  | _, 0, _, _ => by simp [Wf]
  | _, _+1, [], _ => by simp [Wf]
  | _, m+1, _ :: _, h => by simp only [List.take_succ_cons, Wf] at *; exact ⟨h.1, Wf_take h.2⟩
theorem ev_split (u v : α) : ∀ (m : Nat) (A : Poly), ev u v A = ev u v (A.take m) + ev u v (A.drop m)
  | 0, A => by simp only [List.take_zero, List.drop_zero, ev]; grind
  | _+1, [] => by simp only [List.take_nil, List.drop_nil, ev]; grind
  | m+1, _ :: A => by simp only [List.take_succ_cons, List.drop_succ_cons, ev]; rw [ev_split u v m A]; grind

/-! ## Bounds on |u|,|v| ≤ 1 -/
theorem H_bd {u v : α} (hu : Bd u 1) (hv : Bd v 1) : ∀ a : Row, Bd (H u v a) (sabs a : α)
  | [] => by simp only [H, sabs, Ring.intCast_zero]; exact Bd.zero
  | c :: cs => by
    simp only [H, sabs, Ring.intCast_add]
    have h1 := (cast_abs (α := α) c).mul (hu.pow1 cs.length)
    have h2 := hv.mul (H_bd hu hv cs)
    rw [Semiring.mul_one] at h1; rw [Semiring.one_mul] at h2
    exact h1.add h2
theorem ev_bd {u v : α} (hu : Bd u 1) (hv : Bd v 1) : ∀ a : Poly, Bd (ev u v a) (pabs a : α)
  | [] => by simp only [ev, pabs, Ring.intCast_zero]; exact Bd.zero
  | c :: cs => by
    simp only [ev, pabs, Ring.intCast_add]; exact (H_bd hu hv c).add (ev_bd hu hv cs)

/-- the truncated product differs from the product by at most errT (METHOD A3) -/
theorem mulT_sound {u v : α} (hu : Bd u 1) (hv : Bd v 1) {Q : Poly} (hQ : Wf 0 Q) :
    ∀ (A : Poly) (p m : Nat), Wf p A →
      Wf p (mulT m A Q) ∧ Bd (ev u v A * ev u v Q - ev u v (mulT m A Q)) (errT m A Q : α)
  | [], p, m, _ => by
    simp only [mulT, errT, Wf, ev, Ring.intCast_zero, true_and]
    have : (0:α) * ev u v Q - 0 = 0 := by grind
    rw [this]; exact Bd.zero
  | r :: rs, p, m, h => by
    simp only [Wf] at h
    obtain ⟨w1, b1⟩ := mulT_sound hu hv hQ rs (p + 1) (m - 1) h.2
    have w2 := Wf_conv h.1 (Wf_take (m := m) hQ)
    have e2 := ev_conv u v r (Q.take m)
    have e3 := ev_split u v m Q
    have b2 := (H_bd hu hv r).mul (ev_bd hu hv (Q.drop m))
    simp only [mulT, errT, Ring.intCast_add, Ring.intCast_mul]
    split
    · rename_i hn
      -- nothing is kept: Q.take m = [], hence either Q = [] or m = 0; in both cases mulT (m-1) rs Q = []
      have ht : Q.take m = [] := by simpa using hn
      have h0 : mulT (m - 1) rs Q = [] := by
        cases rs with
        | nil => simp [mulT]
        | cons a as =>
          have : Q.take (m - 1) = [] := by
            cases List.take_eq_nil_iff.mp ht with
            | inl h => simp [h]
            | inr h => simp [h]
          simp [mulT, this]
      rw [h0] at b1; rw [ht] at e3
      refine ⟨trivial, ?_⟩
      have := b2.add b1
      simp only [ev] at *
      have hh : (H u v r + ev u v rs) * ev u v Q - 0 = H u v r * ev u v (Q.drop m) + (ev u v rs * ev u v Q - 0) := by
        rw [e3]; grind
      rw [hh]; exact this
    · rename_i hd tl hn
      rw [hn] at w2 e2
      simp only [Wf, Nat.add_zero, ev] at w2 e2 ⊢
      refine ⟨⟨w2.1, Wf_add w2.2 w1⟩, ?_⟩
      rw [ev_add u v w2.2 w1]
      have := b2.add b1
      have hh : (H u v r + ev u v rs) * ev u v Q - (H u v hd + (ev u v tl + ev u v (mulT (m - 1) rs Q)))
        = H u v r * ev u v (Q.drop m) + (ev u v rs * ev u v Q - ev u v (mulT (m - 1) rs Q)) := by
        have : H u v hd + (ev u v tl + ev u v (mulT (m - 1) rs Q)) = H u v r * ev u v (Q.take m) + ev u v (mulT (m - 1) rs Q) := by
          rw [← e2]; grind
        rw [this]; grind
      rw [hh]; exact this

/-! ## Floors -/
theorem floor_cast (c : Int) (k : Nat) :
    0 ≤ (c : α) - 2 ^ k * ((c / 2 ^ k : Int) : α) ∧ (c : α) - 2 ^ k * ((c / 2 ^ k : Int) : α) ≤ 2 ^ k := by
  have hp : (0:Int) < 2 ^ k := Int.pow_pos (by omega)
  have h1 := cast_le (α := α) (Int.mul_ediv_self_le (x := c) (k := 2 ^ k) (by omega))
  have h2 := cast_le (α := α) (Int.le_of_lt (Int.lt_mul_ediv_self_add (x := c) (k := 2 ^ k) hp))
  rw [Ring.intCast_add] at h2
  rw [Ring.intCast_mul, cast_two_pow] at h1 h2
  constructor <;> grind
theorem H_shr {u v : α} (hu : Bd u 1) (hv : Bd v 1) (k : Nat) : ∀ a : Row,
    Bd (H u v a - 2 ^ k * H u v (a.map (· / 2 ^ k))) (2 ^ k * ((a.length : Int) : α))
  | [] => by
    simp only [H, List.map_nil, List.length_nil]
    have h1 : (0:α) - 2 ^ k * 0 = 0 := by grind
    have h2 : (2:α) ^ k * (((0:Nat):Int):α) = 0 := by
      have : ((0:Nat):Int) = 0 := rfl
      rw [this, Ring.intCast_zero]; grind
    rw [h1, h2]; exact Bd.zero
  | c :: cs => by
    have ih := H_shr hu hv k cs
    obtain ⟨f1, f2⟩ := floor_cast (α := α) c k
    have f3 : Bd ((c : α) - 2 ^ k * ((c / 2 ^ k : Int) : α)) (2 ^ k) := by
      have := pow_ps (two_pos (α := α)) k
      constructor <;> grind
    have b1 := f3.mul (hu.pow1 cs.length)
    have b2 := hv.mul ih
    rw [Semiring.mul_one] at b1; rw [Semiring.one_mul] at b2
    have b := b1.add b2
    simp only [H, List.map_cons, List.length_cons, List.length_map]
    have e1 : (((cs.length + 1 : Nat) : Int) : α) = ((cs.length : Int) : α) + 1 := by
      rw [← Ring.intCast_one, ← Ring.intCast_add]; rfl
    rw [e1]
    have e2 : (2:α) ^ k * (((cs.length : Int) : α) + 1) = 2 ^ k + 2 ^ k * ((cs.length : Int) : α) := by grind
    rw [e2]
    have e3 : ∀ x y z w' s t : α, x * s + v * z - w' * (y * s + v * t) = (x - w' * y) * s + v * (z - w' * t) := by
      intros; grind
    rw [e3]; exact b
theorem ev_shr {u v : α} (hu : Bd u 1) (hv : Bd v 1) (k : Nat) : ∀ a : Poly,
    Bd (ev u v a - 2 ^ k * ev u v (shr k a)) (2 ^ k * ((ncoef a : Int) : α))
  | [] => by
    have := H_shr hu hv k []
    simpa [H, ev, shr, ncoef] using this
  | r :: rs => by
    have b := (H_shr hu hv k r).add (ev_shr hu hv k rs)
    simp only [ev, shr, ncoef, List.map_cons] at *
    have e1 : (((r.length + ncoef rs : Nat) : Int) : α) = ((r.length : Int) : α) + ((ncoef rs : Int) : α) := by
      rw [← Ring.intCast_add]; rfl
    rw [e1]
    have e3 : ∀ x y z s t : α, x + z - s * (y + t) = (x - s * y) + (z - s * t) := by intros; grind
    have e4 : ∀ x s t : α, x * (s + t) = x * s + x * t := by intros; grind
    rw [e3, e4]; exact b

/-- METHOD A2: shifting right by any k with floors, new error floor(e/2^k)+1+nc -/
theorem normK_sound {u v f : α} (hu : Bd u 1) (hv : Bd v 1) {acc : Poly} {e s : Int} (k : Nat)
    (h : Bd (f - P s * ev u v acc) (P s * (e : α))) : Enc u v (normK k acc e s) f := by
  unfold Enc normK
  simp only
  by_cases hk : 0 < k
  · rw [ite_eq_left hk]
    have hP : (P (s - k) : α) = P s * 2 ^ k := by
      rw [Int.sub_eq_add_neg, P_add, P_neg_nat]
    rw [hP]
    have b := ev_shr hu hv k acc
    have b1 := h.add ((Bd.self (lle (P_pos (α := α) s))).mul b)
    have e1 : f - P s * ev u v acc + P s * (ev u v acc - 2 ^ k * ev u v (shr k acc))
      = f - P s * 2 ^ k * ev u v (shr k acc) := by grind
    rw [e1] at b1
    refine b1.mono ?_
    obtain ⟨_, f2⟩ := floor_cast (α := α) e k
    have f3 : (e : α) ≤ 2 ^ k * ((e / 2 ^ k : Int) : α) + 2 ^ k := by grind
    have f4 := OrderedRing.mul_le_mul_of_nonneg_left f3 (lle (P_pos (α := α) s))
    simp only [Ring.intCast_add, Ring.intCast_one]; grind
  · have : k = 0 := by omega
    subst this
    simp only [Nat.lt_irrefl, ite_false, Int.pow_zero, Int.ediv_one, Int.add_zero]
    have h1 : shr 0 acc = acc := by simp [shr]
    rw [h1]; simpa using h

theorem rmax_zero (u v : α) : ∀ {a : Row}, rmax a = 0 → H u v a = 0
  | [], _ => rfl
  | c :: cs, h => by
    simp only [rmax] at h
    have : c = 0 := by omega
    simp only [H, rmax_zero u v (a := cs) (by omega), this, Ring.intCast_zero]; grind
theorem pmax_zero (u v : α) : ∀ {a : Poly}, pmax a = 0 → ev u v a = 0
  | [], _ => rfl
  | c :: cs, h => by
    simp only [pmax] at h
    simp only [ev, pmax_zero u v (a := cs) (by omega), rmax_zero u v (a := c) (by omega)]; grind
theorem zero_enc (u v : α) : Enc u v T.zero 0 := by
  unfold Enc T.zero; simp only [ev, H, List.length_nil, Ring.intCast_zero]
  have : ∀ x : α, 0 - x * (0 * u ^ 0 + v * 0 + 0) = 0 := by intros; grind
  rw [this]; have : ∀ x : α, x * 0 = 0 := by intros; grind
  rw [this]; exact Bd.zero
theorem norm_sound {u v f : α} (hu : Bd u 1) (hv : Bd v 1) {acc : Poly} {e s : Int}
    (h : Bd (f - P s * ev u v acc) (P s * (e : α))) : Enc u v (norm acc e s) f := by
  unfold norm; simp only
  split
  · rename_i h0
    have he : e = 0 := by omega
    rw [he, Ring.intCast_zero, pmax_zero u v (a := acc) (by omega)] at h
    have : ∀ x : α, x * 0 = 0 := by intros; grind
    rw [this] at h; have := h.eq_zero
    have : f = 0 := by grind
    rw [this]; exact zero_enc u v
  · exact normK_sound hu hv _ h
theorem isZero_eq {u v f : α} {t : T} (h : Enc u v t f) (hz : t.isZero = true) : f = 0 := by
  simp only [T.isZero, Bool.and_eq_true, beq_iff_eq] at hz
  unfold Enc at h; rw [hz.1, pmax_zero u v hz.2, Ring.intCast_zero] at h
  have : ∀ x : α, x * 0 = 0 := by intros; grind
  rw [this] at h; have := h.eq_zero; grind

/-- |f| ≤ sup·2^-s (METHOD A5) -/
theorem sup_sound {u v f : α} (hu : Bd u 1) (hv : Bd v 1) {t : T} (h : Enc u v t f) :
    Bd f (P t.s * (t.sup : α)) := by
  have b := h.add ((Bd.self (lle (P_pos (α := α) t.s))).mul (ev_bd hu hv t.c))
  have e1 : f - P t.s * ev u v t.c + P t.s * ev u v t.c = f := by grind
  rw [e1] at b
  have : P t.s * (t.e : α) + P t.s * (pabs t.c : α) = P t.s * (t.sup : α) := by
    simp only [T.sup, Ring.intCast_add]; grind
  rwa [this] at b

theorem neg_sound {u v f : α} {t : T} (h : Enc u v t f) : Enc u v t.neg (-f) := by
  unfold Enc T.neg at *; simp only [ev_neg]
  have := h.neg
  have e : -(f - P t.s * ev u v t.c) = -f - P t.s * -ev u v t.c := by grind
  rwa [e] at this

/-- METHOD A4 -/
theorem scale_sound {u v f : α} (hu : Bd u 1) (hv : Bd v 1) {t : T} (h : Enc u v t f) (k j : Int) :
    Enc u v (t.scale k j) (f * (k : α) * P j) := by
  unfold T.scale
  split
  · rename_i hk
    have : f * (k:α) * P j = 0 := by rw [hk, Ring.intCast_zero]; grind
    rw [this]; exact zero_enc u v
  · apply norm_sound hu hv
    rw [ev_mulK, P_add, Ring.intCast_mul]
    have b := (h.mul (cast_abs (α := α) k)).mul (Bd.self (lle (P_pos (α := α) j)))
    have e1 : ∀ x y z w' p : α, (x - y * z) * w' * p = x * w' * p - y * p * (w' * z) := by intros; grind
    have e2 : ∀ y z w' p : α, y * z * w' * p = y * p * (z * w') := by intros; grind
    rw [e1, e2] at b; exact b

theorem mul_sound {u v f g : α} (hu : Bd u 1) (hv : Bd v 1) {a b : T}
    (wa : Wf 0 a.c) (wb : Wf 0 b.c) (ha : Enc u v a f) (hb : Enc u v b g) (n : Nat) :
    Enc u v (a.mul b n) (f * g) := by
  unfold T.mul
  split
  · rename_i hz
    have : f * g = 0 := by
      cases (Bool.or_eq_true _ _).mp hz with
      | inl h => rw [isZero_eq ha h]; grind
      | inr h => rw [isZero_eq hb h]; grind
    rw [this]; exact zero_enc u v
  · apply norm_sound hu hv
    have pa := lle (P_pos (α := α) a.s)
    have pb := lle (P_pos (α := α) b.s)
    have ea := (Bd.self pa).mul (ev_bd hu hv a.c)
    have eb := (Bd.self pb).mul (ev_bd hu hv b.c)
    have tr := ((Bd.self pa).mul (Bd.self pb)).mul (mulT_sound hu hv wb a.c 0 (n + 1) wa).2
    have s := (((ea.mul hb).add (eb.mul ha)).add (ha.mul hb)).add tr
    rw [P_add]
    simp only [Ring.intCast_add, Ring.intCast_mul]
    have e1 : ∀ x y A B X Y M : α, x * X * (g - y * Y) + y * Y * (f - x * X) + (f - x * X) * (g - y * Y) + x * y * (X * Y - M)
      = f * g - x * y * M := by intros; grind
    have e2 : ∀ x y A B X Y M : α, x * X * (y * B) + y * Y * (x * A) + x * A * (y * B) + x * y * M
      = x * y * (X * B + Y * A + A * B + M) := by intros; grind
    rw [e1 _ _ 0 0, e2] at s
    exact s

theorem align_sound {u v f : α} (hu : Bd u 1) (hv : Bd v 1) {t : T} (wt : Wf 0 t.c) (h : Enc u v t f) (s : Int) :
    Wf 0 (align t s).1 ∧ Bd (f - P s * ev u v (align t s).1) (P s * ((align t s).2 : α)) := by
  unfold align; split
  · rename_i hs
    refine ⟨Wf_map wt, ?_⟩
    have hP : (P t.s : α) = P s * 2 ^ (s - t.s).toNat := by
      rw [← P_neg_nat, ← P_add]; congr 1; omega
    unfold Enc at h
    simp only [ev_mulK, cast_two_pow, Ring.intCast_mul]
    rw [hP] at h
    have e1 : ∀ x y z : α, x * y * z = x * (y * z) := by intros; grind
    have e2 : ∀ x y z : α, x * y * z = x * (z * y) := by intros; grind
    rw [e1 _ _ (ev u v t.c), e2 _ _ (t.e : α)] at h; exact h
  · rename_i hs
    refine ⟨Wf_map wt, ?_⟩
    have h1 : 0 < (t.s - s).toNat := by omega
    have b := normK_sound hu hv (t.s - s).toNat h
    unfold Enc normK at b
    simp only [ite_eq_left h1] at b
    have e : t.s - ((t.s - s).toNat : Int) = s := by omega
    rw [e] at b
    have e' : t.e / 2 ^ (t.s - s).toNat + 1 + (ncoef t.c : Int) = t.e / 2 ^ (t.s - s).toNat + (1 + (ncoef t.c : Int)) := by omega
    simp only [e']; exact b

theorem add_sound {u v f g : α} (hu : Bd u 1) (hv : Bd v 1) {a b : T}
    (wa : Wf 0 a.c) (wb : Wf 0 b.c) (ha : Enc u v a f) (hb : Enc u v b g) : Enc u v (a.add b) (f + g) := by
  unfold T.add
  split
  · rename_i hz; rw [isZero_eq hb hz]; have : f + 0 = f := by grind
    rwa [this]
  · split
    · rename_i _ hz; rw [isZero_eq ha hz]; have : 0 + g = g := by grind
      rwa [this]
    · apply norm_sound hu hv
      obtain ⟨w1, b1⟩ := align_sound hu hv wa ha (commonScale a b)
      obtain ⟨w2, b2⟩ := align_sound hu hv wb hb (commonScale a b)
      rw [ev_add u v w1 w2, Ring.intCast_add]
      have b := b1.add b2
      have e1 : ∀ p x y : α, f - p * x + (g - p * y) = f + g - p * (x + y) := by intros; grind
      have e2 : ∀ p x y : α, p * x + p * y = p * (x + y) := by intros; grind
      rw [e1, e2] at b; exact b
theorem sub_sound {u v f g : α} (hu : Bd u 1) (hv : Bd v 1) {a b : T}
    (wa : Wf 0 a.c) (wb : Wf 0 b.c) (ha : Enc u v a f) (hb : Enc u v b g) : Enc u v (a.sub b) (f - g) := by
  unfold T.sub
  split
  · rename_i hz; rw [isZero_eq hb hz]; have : f - 0 = f := by grind
    rwa [this]
  · split
    · rename_i _ hz; rw [isZero_eq ha hz]; have : 0 - g = -g := by grind
      rw [this]; exact neg_sound hb
    · apply norm_sound hu hv
      obtain ⟨w1, b1⟩ := align_sound hu hv wa ha (commonScale a b)
      obtain ⟨w2, b2⟩ := align_sound hu hv wb hb (commonScale a b)
      have w3 : Wf 0 (negP (align b (commonScale a b)).1) := Wf_map w2
      rw [ev_add u v w1 w3, ev_neg, Ring.intCast_add]
      have b := b1.sub b2
      have e1 : ∀ p x y : α, f - p * x - (g - p * y) = f - g - p * (x + -y) := by intros; grind
      have e2 : ∀ p x y : α, p * x + p * y = p * (x + y) := by intros; grind
      rw [e1, e2] at b; exact b

/-! ## The shape invariant is kept -/
theorem Wf_zero : Wf 0 T.zero.c := by simp [T.zero, Wf]
theorem Wf_norm {acc : Poly} (h : Wf 0 acc) (e s : Int) : Wf 0 (norm acc e s).c := by
  unfold norm; simp only; split
  · exact Wf_zero
  · exact Wf_map h
theorem Wf_mulT {Q : Poly} (hQ : Wf 0 Q) (A : Poly) (m : Nat) (h : Wf 0 A) : Wf 0 (mulT m A Q) :=
  (mulT_sound (α := Rat) (u := 0) (v := 0) (by constructor <;> decide) (by constructor <;> decide) hQ A 0 m h).1
theorem Wf_mul {a b : T} (wa : Wf 0 a.c) (wb : Wf 0 b.c) (n : Nat) : Wf 0 (a.mul b n).c := by
  unfold T.mul; split
  · exact Wf_zero
  · exact Wf_norm (Wf_mulT wb _ _ wa) _ _
theorem Wf_align {t : T} (w : Wf 0 t.c) (s : Int) : Wf 0 (align t s).1 := by
  unfold align; split <;> exact Wf_map w
theorem Wf_neg {t : T} (w : Wf 0 t.c) : Wf 0 t.neg.c := Wf_map w
theorem Wf_tadd {a b : T} (wa : Wf 0 a.c) (wb : Wf 0 b.c) : Wf 0 (a.add b).c := by
  unfold T.add; split
  · exact wa
  · split
    · exact wb
    · exact Wf_norm (Wf_add (Wf_align wa _) (Wf_align wb _)) _ _
theorem Wf_tsub {a b : T} (wa : Wf 0 a.c) (wb : Wf 0 b.c) : Wf 0 (a.sub b).c := by
  unfold T.sub; split
  · exact wa
  · split
    · exact Wf_neg wb
    · exact Wf_norm (Wf_add (Wf_align wa _) (Wf_map (Wf_align wb _))) _ _
theorem Wf_scale {t : T} (w : Wf 0 t.c) (k j : Int) : Wf 0 (t.scale k j).c := by
  unfold T.scale; split
  · exact Wf_zero
  · exact Wf_norm (Wf_map w) _ _

/-! ## Scalars, widening, inverse -/
theorem shiftUp_sound {x k y : Int} (hx : 0 ≤ x) (h : shiftUp x k = some y) :
    (x : α) * P (-k) ≤ (y : α) ∧ 0 ≤ y := by
  unfold shiftUp at h
  split at h
  · rename_i h0; cases h; rw [h0, Ring.intCast_zero]; constructor
    · grind
    · omega
  · split at h
    · split at h
      · cases h
      · rename_i hk _; cases h
        have : (-k) = -((k.toNat : Nat) : Int) := by omega
        rw [this, P_neg_nat, Ring.intCast_mul, cast_two_pow]
        exact ⟨by grind, Int.mul_nonneg hx (Int.le_of_lt (Int.pow_pos (by omega)))⟩
    · rename_i hk; cases h
      obtain ⟨_, f2⟩ := floor_cast (α := α) x (-k).toNat
      have h0 := P_nat_pos (α := α) (-k).toNat
      have h1 := P_mul_pow (α := α) (-k).toNat
      have : ((-k).toNat : Int) = -k := by omega
      rw [this] at h0 h1
      have h3 := OrderedRing.mul_le_mul_of_nonneg_right f2 (lle h0)
      rw [Ring.intCast_add, Ring.intCast_one]
      constructor
      · generalize (P (-k) : α) = p at *
        generalize (2:α) ^ (-k).toNat = N at *
        have e1 : ∀ x y : α, (x - N * y) * p = x * p - (p * N) * y := by intros; grind
        have e2 : N * p = 1 := by grind
        rw [e1, h1, e2] at h3; grind
      · have := Int.ediv_nonneg hx (Int.le_of_lt (Int.pow_pos (n := 2) (m := (-k).toNat) (by omega))); omega
theorem shiftDn_sound {x k y : Int} (h : shiftDn x k = some y) : (y : α) ≤ (x : α) * P (-k) := by
  unfold shiftDn at h
  split at h
  · split at h
    · cases h
    · rename_i hk _; cases h
      have : (-k) = -((k.toNat : Nat) : Int) := by omega
      rw [this, P_neg_nat, Ring.intCast_mul, cast_two_pow]; grind
  · rename_i hk; cases h
    obtain ⟨f1, _⟩ := floor_cast (α := α) x (-k).toNat
    have h0 := P_nat_pos (α := α) (-k).toNat
    have h1 := P_mul_pow (α := α) (-k).toNat
    have : ((-k).toNat : Int) = -k := by omega
    rw [this] at h0 h1
    have h3 := mul_nn f1 (lle h0)
    generalize (P (-k) : α) = p at *
    generalize (2:α) ^ (-k).toNat = N at *
    have e1 : ∀ x y : α, (x - N * y) * p = x * p - (p * N) * y := by intros; grind
    rw [e1, h1] at h3; grind
theorem sabs_nn : ∀ a : Row, 0 ≤ sabs a
  | [] => by simp [sabs]
  | c :: cs => by have := sabs_nn cs; simp only [sabs]; omega
theorem pabs_nn : ∀ a : Poly, 0 ≤ pabs a
  | [] => by simp [pabs]
  | c :: cs => by have := pabs_nn cs; have := sabs_nn c; simp only [pabs]; omega
/-- `sup_q`: |f| ≤ d·2^-q -/
theorem supQ_sound {u v f : α} (hu : Bd u 1) (hv : Bd v 1) {t : T} (he : 0 ≤ t.e) (h : Enc u v t f) {q d : Int}
    (hd : t.supQ q = some d) : Bd f (P q * (d : α)) ∧ 0 ≤ d := by
  have hs : 0 ≤ t.sup := by have := pabs_nn t.c; simp only [T.sup]; omega
  obtain ⟨h1, h2⟩ := shiftUp_sound (α := α) hs hd
  refine ⟨(sup_sound hu hv h).mono ?_, h2⟩
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left h1 (lle (P_pos (α := α) q))
  have h4 : (P t.s : α) = P q * P (-(q - t.s)) := by rw [← P_add]; congr 1; omega
  rw [h4]; grind

theorem widen_sound {u v f g : α} (hu : Bd u 1) (hv : Bd v 1) {t : T} (wt : Wf 0 t.c) (h : Enc u v t f)
    {x sx : Int} (hg : Bd (g - f) (P sx * (x : α))) : Enc u v (t.widen x sx) g := by
  unfold T.widen; split
  · rename_i h0
    rw [h0, Ring.intCast_zero] at hg
    have : ∀ x : α, x * 0 = 0 := by intros; grind
    rw [this] at hg; have := hg.eq_zero; have : g = f := by grind
    rwa [this]
  · simp only
    have key : Enc u v ⟨[[0]], x / 2 ^ (blen x.natAbs - 54) + (if 0 < blen x.natAbs - 54 then 1 else 0), sx - ((blen x.natAbs - 54 : Nat) : Int)⟩ (g - f) := by
      generalize blen x.natAbs - 54 = k
      unfold Enc
      have z : ev u v [[0]] = 0 := pmax_zero u v rfl
      have hP : (P (sx - k) : α) = P sx * 2 ^ k := by rw [Int.sub_eq_add_neg, P_add, P_neg_nat]
      simp only [z]; rw [hP]
      have : g - f - P sx * 2 ^ k * 0 = g - f := by grind
      rw [this]; refine hg.mono ?_
      obtain ⟨_, f2⟩ := floor_cast (α := α) x k
      have hp := lle (P_pos (α := α) sx)
      by_cases hk : 0 < k
      · rw [ite_eq_left hk, Ring.intCast_add, Ring.intCast_one]
        have f3 : (x : α) ≤ 2 ^ k * ((x / 2 ^ k : Int) : α) + 2 ^ k := by grind
        have := OrderedRing.mul_le_mul_of_nonneg_left f3 hp; grind
      · have : k = 0 := by omega
        subst this; rw [ite_eq_right hk, Int.pow_zero, Int.ediv_one, Int.add_zero, Semiring.pow_zero]; grind
    have := add_sound hu hv wt (by simp [Wf]) h key
    have e : f + (g - f) = g := by grind
    rwa [e] at this

/-- METHOD A6, exact statement -/
theorem inverse_bound {f q d a : α} (h : Bd (1 - f * q) d) (hd : d < 1) (hq : Bd q a) :
    f ≠ 0 ∧ Bd (f⁻¹ - q) (a * (d / (1 - d))) := by
  have hf : f ≠ 0 := by
    intro h0; rw [h0] at h; obtain ⟨h1, h2⟩ := h; grind
  refine ⟨hf, ?_⟩
  have hi : f * f⁻¹ = 1 := Field.mul_inv_cancel hf
  -- r = 1/f - q satisfies r (1-t) = q t with t = 1 - f q
  have hd0 := h.nonneg
  have h1d : 0 < 1 - d := by grind
  have i1 : (1 - d) * (1 - d)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have key : (f⁻¹ - q) * (f * q) = q * (1 - f * q) := by grind
  have b := hq.mul h
  rw [← key] at b
  have g1 : 1 - d ≤ f * q := by obtain ⟨h1, h2⟩ := h; grind
  have an := hq.nonneg
  have hE : a * (d / (1 - d)) * (1 - d) = a * d := by rw [Field.div_eq_mul_inv]; grind
  have hE0 : 0 ≤ a * (d / (1 - d)) := by
    rw [Field.div_eq_mul_inv]; exact mul_nn an (mul_nn hd0 (lle (inv_pos h1d)))
  generalize a * (d / (1 - d)) = E at *
  generalize f⁻¹ - q = r at *
  generalize f * q = y at *
  obtain ⟨b1, b2⟩ := b
  have hy : 0 < y := by grind
  have m1 : E * (1 - d) ≤ E * y := OrderedRing.mul_le_mul_of_nonneg_left g1 hE0
  constructor
  · by_cases c : -E ≤ r
    · exact c
    · have := OrderedRing.mul_pos (a := -E - r) (b := y) (by grind) hy; grind
  · by_cases c : r ≤ E
    · exact c
    · have := OrderedRing.mul_pos (a := r - E) (b := y) (by grind) hy; grind
theorem norm_e_nn {acc : Poly} {e s : Int} (h : 0 ≤ e) : 0 ≤ (norm acc e s).e := by
  unfold norm; simp only; split
  · simp [T.zero]
  · simp only [normK]
    have := Int.ediv_nonneg h (Int.le_of_lt (Int.pow_pos (n := 2) (m := blen (max (pmax acc) e.natAbs) - 54) (by omega)))
    split <;> omega
theorem errT_nn : ∀ (m : Nat) (A Q : Poly), 0 ≤ errT m A Q
  | _, [], _ => by simp [errT]
  | m, r :: rs, Q => by
    simp only [errT]; have := Int.mul_nonneg (sabs_nn r) (pabs_nn (Q.drop m)); have := errT_nn (m-1) rs Q; omega
theorem mul_e_nn {a b : T} (ha : 0 ≤ a.e) (hb : 0 ≤ b.e) (n : Nat) : 0 ≤ (a.mul b n).e := by
  unfold T.mul; split
  · simp [T.zero]
  · apply norm_e_nn
    have h1 := Int.mul_nonneg (pabs_nn a.c) hb; have h2 := Int.mul_nonneg (pabs_nn b.c) ha
    have h3 := Int.mul_nonneg ha hb; have := errT_nn (n+1) a.c b.c; omega
theorem align_e_nn {t : T} (h : 0 ≤ t.e) (s : Int) : 0 ≤ (align t s).2 := by
  unfold align; split
  · exact Int.mul_nonneg h (Int.le_of_lt (Int.pow_pos (by omega)))
  · have := Int.ediv_nonneg h (Int.le_of_lt (Int.pow_pos (n := 2) (m := (t.s - s).toNat) (by omega))); simp only; omega
theorem add_e_nn {a b : T} (ha : 0 ≤ a.e) (hb : 0 ≤ b.e) : 0 ≤ (a.add b).e := by
  unfold T.add; split
  · exact ha
  · split
    · exact hb
    · exact norm_e_nn (Int.add_nonneg (align_e_nn ha _) (align_e_nn hb _))
theorem sub_e_nn {a b : T} (ha : 0 ≤ a.e) (hb : 0 ≤ b.e) : 0 ≤ (a.sub b).e := by
  unfold T.sub; split
  · exact ha
  · split
    · exact hb
    · exact norm_e_nn (Int.add_nonneg (align_e_nn ha _) (align_e_nn hb _))
theorem scale_e_nn {t : T} (h : 0 ≤ t.e) (k j : Int) : 0 ≤ (t.scale k j).e := by
  unfold T.scale; split
  · simp [T.zero]
  · exact norm_e_nn (Int.mul_nonneg h (by omega))
theorem cst_sound (u v : α) (n s : Int) : Enc u v (T.cst n s) ((n : α) * P s) := by
  unfold Enc T.cst; simp only [ev, H, List.length_nil, Ring.intCast_zero]
  have e1 : ∀ x p : α, x * p - p * (x * u ^ 0 + v * 0 + 0) = 0 := by intros; grind
  have e2 : ∀ x : α, x * 0 = 0 := by intros; grind
  rw [e1, e2]; exact Bd.zero

/-- The program's `inverse` (for any guess q, stored with error 0): if it returns a model, then f ≠ 0 and the
    model encloses 1/f. -/
theorem inverseFrom_sound {u v f : α} (hu : Bd u 1) (hv : Bd v 1) {F q r : T} {n : Nat}
    (wF : Wf 0 F.c) (eF : 0 ≤ F.e) (wq : Wf 0 q.c) (eq0 : q.e = 0) (hF : Enc u v F f)
    (hr : inverseFrom F q n = some r) : f ≠ 0 ∧ Enc u v r f⁻¹ := by
  unfold inverseFrom at hr
  split at hr
  · cases hr
  · rename_i d hd
    split at hr
    · cases hr
    · rename_i hlt
      cases hr
      have hq : Enc u v q (P q.s * ev u v q.c) := by
        unfold Enc; rw [eq0, Ring.intCast_zero]
        have e1 : ∀ x : α, x - x = 0 := by intros; grind
        have e2 : ∀ x : α, x * 0 = 0 := by intros; grind
        rw [e1, e2]; exact Bd.zero
      have h1 : Enc u v (T.cst 1 0) 1 := by
        have := cst_sound u v 1 0
        rw [P_zero, Ring.intCast_one, Semiring.one_mul] at this; exact this
      have hs := sub_sound hu hv (by simp [T.cst, Wf]) (Wf_mul wF wq n) h1 (mul_sound hu hv wF wq hF hq n)
      obtain ⟨b, hd0⟩ := supQ_sound hu hv (sub_e_nn (by simp [T.cst]) (mul_e_nn eF (by omega) n)) hs hd
      -- d/2^40 < 1/4
      have hp := P_mul_pow (α := α) 40
      have c40 : ((2 ^ 40 : Int) : α) = 2 ^ 40 := cast_two_pow 40
      have P40 : (0:α) < P 40 := P_pos 40
      have hdl : (d : α) < ((2 ^ 40 : Int) : α) := cast_lt (by omega)
      have hlt1 : P 40 * (d : α) < 1 := by
        have := OrderedRing.mul_lt_mul_of_pos_left hdl P40
        rw [c40] at this; have hp' : P 40 * (2:α) ^ 40 = 1 := hp
        grind
      have qb := sup_sound hu hv hq
      obtain ⟨hf, hb⟩ := inverse_bound b hlt1 qb
      refine ⟨hf, widen_sound hu hv wq hq (hb.mono ?_)⟩
      -- the integer rounding of a*rel
      have hN : (0:Int) < 2 ^ 40 - d := by omega
      have fl := Int.le_of_lt (Int.lt_mul_ediv_self_add (x := d * 2 ^ 40) (k := 2 ^ 40 - d) hN)
      have fl' := cast_le (α := α) fl
      generalize hR : d * 2 ^ 40 / (2 ^ 40 - d) = R at *
      have hsup : 0 ≤ q.sup := by have := pabs_nn q.c; simp only [T.sup]; omega
      have hsup' : (0:α) ≤ (q.sup : α) := OrderedRing.nonneg_intCast_of_nonneg _ hsup
      simp only [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_sub, Ring.intCast_one, c40] at fl' ⊢
      rw [P_add]
      have hp' : P 40 * (2:α) ^ 40 = 1 := hp
      have hP40 : (P (40:Int) : α) = P 40 := rfl
      generalize (2:α) ^ 40 = N at *
      generalize (P 40 : α) = p at *
      -- p d/(1 - p d) ≤ p (R+1)
      have hden : 0 < 1 - p * (d:α) := by grind
      have hii : (1 - p * (d:α)) * (1 - p * (d:α))⁻¹ = 1 := Field.mul_inv_cancel (by grind)
      have hin := inv_pos hden
      have k1 : p * (d:α) ≤ p * ((R:α) + 1) * (1 - p * (d:α)) := by
        have f1 : (d:α) * N ≤ (N - (d:α)) * ((R:α) + 1) := by grind
        have f2 := OrderedRing.mul_le_mul_of_nonneg_left f1 (lle (OrderedRing.mul_pos P40 P40))
        have e1 : p * p * ((d:α) * N) = p * (d:α) := by
          have : p * p * ((d:α) * N) = p * (d:α) * (p * N) := by grind
          rw [this, hp', Semiring.mul_one]
        have e2 : p * p * ((N - (d:α)) * ((R:α) + 1)) = p * ((R:α) + 1) * (1 - p * (d:α)) := by
          have : p * p * ((N - (d:α)) * ((R:α) + 1)) = p * ((R:α) + 1) * (p * N - p * (d:α)) := by grind
          rw [this, hp']
        rwa [e1, e2] at f2
      have k2 := OrderedRing.mul_le_mul_of_nonneg_right k1 (lle hin)
      have k3 : p * (d:α) / (1 - p * (d:α)) ≤ p * ((R:α) + 1) := by
        rw [Field.div_eq_mul_inv]
        have : p * ((R:α) + 1) * (1 - p * (d:α)) * (1 - p * (d:α))⁻¹ = p * ((R:α) + 1) := by
          rw [Semiring.mul_assoc, hii, Semiring.mul_one]
        rwa [this] at k2
      have k4 := OrderedRing.mul_le_mul_of_nonneg_left k3 (mul_nn (lle (P_pos (α := α) q.s)) hsup')
      have e5 : P q.s * p * ((q.sup:α) * ((R:α) + 1)) = P q.s * (q.sup:α) * (p * ((R:α) + 1)) := by grind
      rw [e5]; exact k4
end Cert
