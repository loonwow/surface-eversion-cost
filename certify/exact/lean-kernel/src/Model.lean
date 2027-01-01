/- What it means that the program encloses a function, for the shape of a patch. -/
import Numbers
section
open Lean Lean.Grind Std
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v σ : α}
/-- exact arithmetic -/
@[reducible] def arA : Ar α where
  add := fun a b => a + b
  sub := fun a b => a - b
  mul := fun a b => a * b
  neg := fun a => -a
  sc := fun x k j => x * (k : α) * P j
  cst := fun n j => (n : α) * P j
  th := 1 / 3
  d2 := fun a b c d => a * b + c * d
  d3 := fun a b c d e f => a * b + c * d + e * f
  d4 := fun a b c d e f g h => a * b + c * d + e * f + g * h
  d6 := fun a b c d e f g h i j k l => a * b + c * d + e * f + g * h + i * j + k * l
  s1 := fun a b c => a - b * c
  s2 := fun a b c d e => a - b * c - d * e
  s3 := fun a b c d e f g => a - b * c - d * e - f * g
/-- the constant 1 -/
theorem one_v : ((1 : Int) : α) * P 0 = 1 := by rw [Ring.intCast_one, P_zero]; grind
/-- the arithmetic of models: a sum of products is rounded once -/
@[reducible] def arS (l : Lv) : Ar F where
  add := F.add
  sub := F.sub
  mul := fun a b => sop l [(a, b)]
  neg := F.neg
  sc := fun a k j => bif decide (j = 0) then a.zm k else sop l [(a, F.cst k j)]
  cst := F.cst
  th := thF
  d2 := fun a b c d => sop l [(a, b), (c, d)]
  d3 := fun a b c d e f => sop l [(a, b), (c, d), (e, f)]
  d4 := fun a b c d e f g h => sop l [(a, b), (c, d), (e, f), (g, h)]
  d6 := fun a b c d e f g h i j k m => sop l [(a, b), (c, d), (e, f), (g, h), (i, j), (k, m)]
  s1 := fun a b c => sop l [(a, F.one), (b.neg, c)]
  s2 := fun a b c d e => sop l [(a, F.one), (b.neg, c), (d.neg, e)]
  s3 := fun a b c d e f g => sop l [(a, F.one), (b.neg, c), (d.neg, e), (f.neg, g)]
/-- the sums written out in the program are `sop` -/
theorem pr_eq (l : Lv) {H : Nat} {nr : Nat → Nat → Nat → F} (q : ∀ e, Coll l H e (nr e) 0) :
    (pr1 H nr = fun a b => sop l [(a, b)]) ∧ (pr2 H nr = fun a b c d => sop l [(a, b), (c, d)]) ∧
    (pr3 H nr = fun a b c d e f => sop l [(a, b), (c, d), (e, f)]) ∧
    (pr4 H nr = fun a b c d e f g i => sop l [(a, b), (c, d), (e, f), (g, i)]) ∧
    pr6 H nr = fun a b c d e f g i j k m n => sop l [(a, b), (c, d), (e, f), (g, i), (j, k), (m, n)] := by
  have f : ∀ c {x y z : F}, x = y → (bif c then x else z) = bif c then y else z := fun _ _ _ _ h => by rw [h]
  have z := fun {e k r} (h : Coll l H e k r) a b => h.zP a b
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> repeat funext _
  · exact f _ (z (q _) _ _).fin
  · exact f _ (z (z (q _) _ _) _ _).fin
  · exact f _ (z (z (z (q _) _ _) _ _) _ _).fin
  · exact f _ (z (z (z (z (q _) _ _) _ _) _ _) _ _).fin
  · exact f _ (z (z (z (z (z (z (q _) _ _) _ _) _ _) _ _) _ _) _ _).fin
/-- the program uses it -/
theorem arF_eq : instArF = arS L2 ∧ instArG = arS L3 := by
  have a := pr_eq L2 (H := H2) (nr := norm2) fun e P N => by unfold norm2 H2 LM2 KH2 K2 kb2 nk2; exact nr_eq L2 (by omega)
  have b := pr_eq L3 (H := H3) (nr := norm3) fun e P N => by unfold norm3 H3 LM3 KH3 K3 kb3 nk3; exact nr_eq L3 (by omega)
  obtain ⟨a1, a2, a3, a4, a6⟩ := a; obtain ⟨b1, b2, b3, b4, b6⟩ := b
  constructor
  · unfold instArF F.mul F.sc q1 q2 q3 q4 q6; rw [a1, a2, a3, a4, a6]
  · unfold instArG G.sc t1 t2 t3 t4 t6; rw [b1, b2, b3, b4, b6]; rfl
/-- a model together with a value that it encloses -/
abbrev Md (kp : Nat → Bool) (h : Nat) (w : Nat → α) := {p : F × α // Enc kp h w p.1 p.2}
attribute [local instance] arA in
/-- Formulas can be evaluated for such pairs, so the model of a result encloses its exact value. I is the arithmetic of the program (as a variable:
    otherwise the kernel looks into it when it compares formulas). -/
@[reducible] def arM {l : Lv} {kp : Nat → Bool} {h : Nat} {w : Nat → α} (ok : LvOK l kp h) (hw : Wt kp w) (I : Ar F) (e : I = arS l) : Ar (Md kp h w) where
  add := fun a b => ⟨(I.add a.1.1 b.1.1, a.1.2 + b.1.2), e ▸ a.2.add b.2⟩
  sub := fun a b => ⟨(I.sub a.1.1 b.1.1, a.1.2 - b.1.2), e ▸ a.2.sub b.2⟩
  mul := fun a b => ⟨(I.mul a.1.1 b.1.1, a.1.2 * b.1.2), e ▸ so ok hw (.cons a.2 b.2 .nil)⟩
  neg := fun a => ⟨(I.neg a.1.1, -a.1.2), e ▸ a.2.neg⟩
  sc := fun a k j => ⟨(I.sc a.1.1 k j, Ar.sc a.1.2 k j), by
    subst e; show Enc kp h w (bif decide (j = 0) then _ else _) (a.1.2 * (k : α) * P j); by_cases c : j = 0
    · subst c; rw [P_zero, Semiring.mul_one]; exact a.2.zm k
    · rw [decide_eq_false c]; exact so ok hw (.cons a.2 (cst_one ok hw k j) .nil)⟩
  cst := fun n j => ⟨(I.cst n j, Ar.cst n j), e ▸ cst_one ok hw n j⟩
  th := ⟨(I.th, 1 / 3), e ▸ th_one ok hw⟩
  d2 := fun a b c d => ⟨(I.d2 a.1.1 b.1.1 c.1.1 d.1.1, Ar.d2 a.1.2 b.1.2 c.1.2 d.1.2), e ▸ so ok hw (.cons a.2 b.2 (.cons c.2 d.2 .nil))⟩
  d3 := fun a b c d f g => ⟨(I.d3 a.1.1 b.1.1 c.1.1 d.1.1 f.1.1 g.1.1, Ar.d3 a.1.2 b.1.2 c.1.2 d.1.2 f.1.2 g.1.2),
    e ▸ so ok hw (.cons a.2 b.2 (.cons c.2 d.2 (.cons f.2 g.2 .nil)))⟩
  d4 := fun a b c d f g i j => ⟨(I.d4 a.1.1 b.1.1 c.1.1 d.1.1 f.1.1 g.1.1 i.1.1 j.1.1, Ar.d4 a.1.2 b.1.2 c.1.2 d.1.2 f.1.2 g.1.2 i.1.2 j.1.2),
    e ▸ so ok hw (.cons a.2 b.2 (.cons c.2 d.2 (.cons f.2 g.2 (.cons i.2 j.2 .nil))))⟩
  d6 := fun a b c d f g i j k m n o => ⟨(I.d6 a.1.1 b.1.1 c.1.1 d.1.1 f.1.1 g.1.1 i.1.1 j.1.1 k.1.1 m.1.1 n.1.1 o.1.1,
    Ar.d6 a.1.2 b.1.2 c.1.2 d.1.2 f.1.2 g.1.2 i.1.2 j.1.2 k.1.2 m.1.2 n.1.2 o.1.2),
    e ▸ so ok hw (.cons a.2 b.2 (.cons c.2 d.2 (.cons f.2 g.2 (.cons i.2 j.2 (.cons k.2 m.2 (.cons n.2 o.2 .nil))))))⟩
  s1 := fun a b c => ⟨(I.s1 a.1.1 b.1.1 c.1.1, Ar.s1 a.1.2 b.1.2 c.1.2), e ▸ so ok hw (.cons a.2 (one_v (α := α) ▸ cst_one ok hw 1 0) (.cons b.2.neg c.2 .nil))⟩
  s2 := fun a b c d f => ⟨(I.s2 a.1.1 b.1.1 c.1.1 d.1.1 f.1.1, Ar.s2 a.1.2 b.1.2 c.1.2 d.1.2 f.1.2),
    e ▸ so ok hw (.cons a.2 (one_v (α := α) ▸ cst_one ok hw 1 0) (.cons b.2.neg c.2 (.cons d.2.neg f.2 .nil)))⟩
  s3 := fun a b c d f g i => ⟨(I.s3 a.1.1 b.1.1 c.1.1 d.1.1 f.1.1 g.1.1 i.1.1, Ar.s3 a.1.2 b.1.2 c.1.2 d.1.2 f.1.2 g.1.2 i.1.2),
    e ▸ so ok hw (.cons a.2 (one_v (α := α) ▸ cst_one ok hw 1 0) (.cons b.2.neg c.2 (.cons d.2.neg f.2 (.cons g.2.neg i.2 .nil))))⟩
/-! ## the coordinates, the square root of 3 and the inverse -/
/-- (n + x) 2^-k for the coordinate x with the slot 1 + i -/
theorem aff_sound {x : α} (n : Int) (k i : Nat) (h1 : kp2 (1 + i) = true) (hi : i + 2 ≤ 211) (hx : mo u v 0 (1 + i) = x) :
    En u v (bif Nat.ble k 40 then ⟨n * 2 ^ (40 - k) + 2 ^ (40 - k) * 2 ^ (128 * (i + 1)), (n.natAbs + 1) * 2 ^ (40 - k), 0⟩ else bad) (((n : α) + x) * P k) := by
  cases hc : Nat.ble k 40 with
  | false => exact bad_enc _
  | true =>
    have hk : k ≤ 40 := Nat.le_of_ble_eq_true hc
    refine Enc.two i (by decide) h1 hi (mo_0 _ _ _) (by simp [Int.natAbs_mul, Int.natAbs_pow, Nat.add_mul]) ?_
    rw [hx, Ring.intCast_mul, cast_two_pow, ← PQ (j := k) (by omega)]; grind
theorem affu_sound (hu : Bd u 1) (n : Int) (k : Nat) : En u v (F.affu n k) (((n : α) + u) * P k) :=
  aff_sound n k 0 (by decide) (by decide) (by simp only [mo]; grind)
theorem affv_sound (hv : Bd v 1) (n : Int) (k : Nat) : En u v (F.affv n k) (((n : α) + v) * P k) :=
  aff_sound n k 20 (by decide) (by decide) (by simp only [mo]; grind)
theorem r3_sound {r : α} (h0 : 0 ≤ r) (h : r ^ 2 = 3) : En u v r3F r := by
  refine fun _ => ⟨[1904410002820], ⟨by decide, ⟨fun q => absurd q (by decide), trivial⟩, by decide, by decide⟩, ?_⟩
  have q := mul_nn (lle QQ_pos) h0
  have q2 : (QQ * r) * (QQ * r) = ((1208925819614629174706176 * 3 : Int) : α) := by
    rw [show QQ * r * (QQ * r) = QQ * QQ * r ^ 2 by grind, h, QQ, ← nc_mul, Ring.intCast_mul]; congr 1; exact (Ring.intCast_ofNat 3).symm
  have k1 : ((1904410002820 : Int) : α) ≤ QQ * r := sq_le (by rw [q2, ← Ring.intCast_mul]; exact cast_le (by decide)) q
  have k2 : QQ * r ≤ ((1904410002820 + 1 : Int) : α) := sq_le (by rw [q2, ← Ring.intCast_mul]; exact cast_le (by decide)) (castnn (by decide))
  rw [Ring.intCast_add, Ring.intCast_one] at k2
  show Bd _ (nc 1)
  rw [evl, evl, mo_0, nc_one]; grind [Bd]
/-- dropping the error leaves a model of its own polynomial -/
theorem Enc.strip {kp : Nat → Bool} {h : Nat} {w : Nat → α} {t : F} {x : α} (H : Enc kp h w t x) : ∃ y, Enc kp h w t.strip y := by
  by_cases c : t.m < 2 ^ 118
  · obtain ⟨a, r, _⟩ := H c
    have i : (QQ : α) * QQ⁻¹ = 1 := Field.mul_inv_cancel (by have := QQ_pos (α := α); grind)
    refine ⟨QQ⁻¹ * evl w 0 a, fun _ => ⟨a, ⟨r.l, r.s, r.c, r.m⟩, ?_⟩⟩
    show Bd _ (nc 0); rw [nc_zero]; grind [Bd]
  · exact ⟨0, fun q => absurd q c⟩
/-- a step for the guess of 1/f encloses some value -/
theorem nwt_ex (hu : Bd u 1) (hv : Bd v 1) {f q : F} (hf : ∃ y, En u v f y) (hq : ∃ y, En u v q y) : ∃ y, En u v (nwt f q) y := by
  obtain ⟨x, hf⟩ := hf; obtain ⟨y, hq⟩ := hq
  letI := arM ok2 (wt2 hu hv) instArF arF_eq.1
  let q' : Md kp2 211 (mo u v 0) := ⟨(q, y), hq⟩
  exact Enc.strip (q' * Ar.s1 (Ar.cst 2 0) ⟨(f, x), hf⟩ q').2
theorem inverse_sound (hu : Bd u 1) (hv : Bd v 1) {f r : F} {x : α} (H : En u v f x) (hr : inverse f = some r) : x ≠ 0 ∧ En u v r x⁻¹ := by
  have G0 := Enc.strip H
  obtain ⟨y, hq⟩ := nwt_ex hu hv G0 (nwt_ex hu hv G0 (nwt_ex hu hv G0 (nwt_ex hu hv G0 ⟨_, cst_one ok2 (wt2 (α := α) hu hv) (2 ^ 80 / f.c0 L2) 40⟩)))
  unfold inverse at hr
  simp only at hr
  generalize nwt f.strip (nwt f.strip (nwt f.strip (nwt f.strip (F.cst (2 ^ 80 / f.c0 L2) 40)))) = q at *
  have E : En u v (Ar.s1 (Ar.cst 1 0) f q) (((1 : Int) : α) * P 0 - x * y) := letI := arM ok2 (wt2 hu hv) instArF arF_eq.1
    (Ar.s1 (Ar.cst 1 0) ⟨(f, x), H⟩ ⟨(q, y), hq⟩ : Md kp2 211 (mo u v 0)).2
  rw [one_v] at E
  generalize (Ar.s1 (Ar.cst 1 0) f q : F) = d at *
  cases hc : Nat.blt (d.m + d.e) (2 ^ 38) with
  | false => rw [hc] at hr; cases hr
  | true =>
    rw [hc] at hr; cases hr
    have hd : d.m + d.e < 2 ^ 38 := by rw [← Nat.blt_eq]; exact hc
    have B := E.sup (wt2 hu hv).b (by omega)
    generalize d.m + d.e = D at *
    have hD : (nc (2 ^ 40 - D) : α) = QQ - nc D := by
      have := nc_add (α := α) (2 ^ 40 - D) D; rw [show 2 ^ 40 - D + D = 2 ^ 40 by omega] at this; unfold QQ; grind
    have hlt : nc D < (QQ : α) := cast_lt (by omega)
    refine ⟨?_, fun qm => ?_⟩
    · intro h0; subst h0; grind [Bd]
    · have qm : q.m < 2 ^ 118 := qm
      obtain ⟨a, ra, ea⟩ := hq qm
      have m := nc_le (α := α) (Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_succ_self ((q.m + q.e) * D / (2 ^ 40 - D)))))
      rw [nc_mul, nc_mul, hD] at m
      refine ⟨a, ⟨ra.l, ra.s, ra.c, ra.m⟩, ?_⟩
      show Bd _ (nc (q.e + ((q.m + q.e) * D / (2 ^ 40 - D) + 1)))
      have := ea.add (inverse_bound B hlt (hq.sup (wt2 hu hv).b qm) m).2
      rw [nc_add]; grind
end Cert
end
