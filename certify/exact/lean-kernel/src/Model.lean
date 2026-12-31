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
  d2 := fun a b c d => a * b + c * d
  d3 := fun a b c d e f => a * b + c * d + e * f
  d4 := fun a b c d e f g h => a * b + c * d + e * f + g * h
  d6 := fun a b c d e f g h i j k l => a * b + c * d + e * f + g * h + i * j + k * l
  s1 := fun a b c => a - b * c
  s2 := fun a b c d e => a - b * c - d * e
  s3 := fun a b c d e f g => a - b * c - d * e - f * g
theorem En.cst (n j : Int) : En u v (F.cst n j) ((n : α) * P j) := cst_one (by decide) (by decide) (mo_0 _ _ _)
theorem E3.cst (n j : Int) : E3 u v σ (F.cst n j) ((n : α) * P j) := cst_one (by decide) (by decide) (mo_0 _ _ _)
theorem one_v : ((1 : Int) : α) * P 0 = 1 := by rw [Ring.intCast_one, P_zero]; grind
theorem Eone : En u v F.one 1 := one_v (α := α) ▸ En.cst 1 0
theorem Tone : E3 u v σ F.one 1 := one_v (α := α) ▸ E3.cst 1 0
/-- an exact factor k 2^-j; t is the product with the constant -/
theorem sc_sound {l : Lv} {kp : Nat → Bool} {h : Nat} {w : Nat → α} (ok : LvOK l kp h) (hw : Wt kp w) {k j : Int} (hc : Enc kp h w (F.cst k j) ((k : α) * P j))
    {a t : F} {x : α} (h0 : Enc kp h w a x) (ht : t = sop l [(a, F.cst k j)]) : Enc kp h w (bif decide (j = 0) then a.zm k else t) (x * (k : α) * P j) := by
  by_cases c : j = 0
  · subst c; have := h0.zm k; rw [P_zero, Semiring.mul_one]; exact this
  · rw [decide_eq_false c]; exact so ok hw (.cons h0 hc .nil) (ht := ht)
section
variable (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1) {a b c d e f g h i j k l : F} {x y z w p q r t n m x' y' : α}
section
include hu hv
attribute [local instance] arA
theorem Eadd (h0 : En u v a x) (h1 : En u v b y) : En u v (Ar.toAdd.add a b) (Ar.toAdd.add x y) := Enc.add h0 h1
theorem Esub (h0 : En u v a x) (h1 : En u v b y) : En u v (Ar.toSub.sub a b) (Ar.toSub.sub x y) := Enc.sub h0 h1
theorem Eneg (h0 : En u v a x) : En u v (Ar.toNeg.neg a) (Ar.toNeg.neg x) := Enc.neg h0
theorem Emul (h0 : En u v a x) (h1 : En u v b y) : En u v (Ar.toMul.mul a b) (Ar.toMul.mul x y) := so ok2 (wt2 hu hv) (.cons h0 h1 .nil) (AddCommMonoid.add_zero _)
theorem Ed2 (h0 : En u v a x) (h1 : En u v b y) (h2 : En u v c z) (h3 : En u v d w) : En u v (Ar.d2 a b c d) (Ar.d2 x y z w) :=
  so ok2 (wt2 hu hv) (.cons h0 h1 (.cons h2 h3 .nil))
theorem Ed3 (h0 : En u v a x) (h1 : En u v b y) (h2 : En u v c z) (h3 : En u v d w) (h4 : En u v e p) (h5 : En u v f q) :
    En u v (Ar.d3 a b c d e f) (Ar.d3 x y z w p q) := so ok2 (wt2 hu hv) (.cons h0 h1 (.cons h2 h3 (.cons h4 h5 .nil)))
theorem Ed4 (h0 : En u v a x) (h1 : En u v b y) (h2 : En u v c z) (h3 : En u v d w) (h4 : En u v e p) (h5 : En u v f q) (h6 : En u v g r) (h7 : En u v h t) :
    En u v (Ar.d4 a b c d e f g h) (Ar.d4 x y z w p q r t) := so ok2 (wt2 hu hv) (.cons h0 h1 (.cons h2 h3 (.cons h4 h5 (.cons h6 h7 .nil))))
theorem Es1 (h0 : En u v a x) (h1 : En u v b y) (h2 : En u v c z) : En u v (Ar.s1 a b c) (Ar.s1 x y z) :=
  so ok2 (wt2 hu hv) (.cons h0 Eone (.cons h1.neg h2 .nil))
theorem Es2 (h0 : En u v a x) (h1 : En u v b y) (h2 : En u v c z) (h3 : En u v d w) (h4 : En u v e p) : En u v (Ar.s2 a b c d e) (Ar.s2 x y z w p) :=
  so ok2 (wt2 hu hv) (.cons h0 Eone (.cons h1.neg h2 (.cons h3.neg h4 .nil)))
theorem Es3 (h0 : En u v a x) (h1 : En u v b y) (h2 : En u v c z) (h3 : En u v d w) (h4 : En u v e p) (h5 : En u v f q) (h6 : En u v g r) :
    En u v (Ar.s3 a b c d e f g) (Ar.s3 x y z w p q r) := so ok2 (wt2 hu hv) (.cons h0 Eone (.cons h1.neg h2 (.cons h3.neg h4 (.cons h5.neg h6 .nil))))
theorem Esc (h0 : En u v a x) (k j : Int) : En u v (Ar.sc a k j) (Ar.sc x k j) := sc_sound ok2 (wt2 hu hv) (En.cst k j) h0 (by is_sop)
end
include hu hv hs
theorem Tadd (h0 : E3 u v σ a x) (h1 : E3 u v σ b y) : E3 u v σ ((@Ar.toAdd G _).add a b) ((arA (α := α)).toAdd.add x y) := Enc.add h0 h1
theorem Tneg (h0 : E3 u v σ a x) : E3 u v σ ((@Ar.toNeg G _).neg a) ((arA (α := α)).toNeg.neg x) := Enc.neg h0
theorem Tmul (h0 : E3 u v σ a x) (h1 : E3 u v σ b y) : E3 u v σ ((@Ar.toMul G _).mul a b) ((arA (α := α)).toMul.mul x y) :=
  so ok3 (wt3 hu hv hs) (.cons h0 h1 .nil) (AddCommMonoid.add_zero _)
theorem Td2 (h0 : E3 u v σ a x) (h1 : E3 u v σ b y) (h2 : E3 u v σ c z) (h3 : E3 u v σ d w) : E3 u v σ (@Ar.d2 G _ a b c d) (@Ar.d2 α arA x y z w) :=
  so ok3 (wt3 hu hv hs) (.cons h0 h1 (.cons h2 h3 .nil))
theorem Td3 (h0 : E3 u v σ a x) (h1 : E3 u v σ b y) (h2 : E3 u v σ c z) (h3 : E3 u v σ d w) (h4 : E3 u v σ e p) (h5 : E3 u v σ f q) :
    E3 u v σ (@Ar.d3 G _ a b c d e f) (@Ar.d3 α arA x y z w p q) := so ok3 (wt3 hu hv hs) (.cons h0 h1 (.cons h2 h3 (.cons h4 h5 .nil)))
theorem Td4 (h0 : E3 u v σ a x) (h1 : E3 u v σ b y) (h2 : E3 u v σ c z) (h3 : E3 u v σ d w) (h4 : E3 u v σ e p) (h5 : E3 u v σ f q) (h6 : E3 u v σ g r)
    (h7 : E3 u v σ h t) : E3 u v σ (@Ar.d4 G _ a b c d e f g h) (@Ar.d4 α arA x y z w p q r t) :=
  so ok3 (wt3 hu hv hs) (.cons h0 h1 (.cons h2 h3 (.cons h4 h5 (.cons h6 h7 .nil))))
theorem Td6 (h0 : E3 u v σ a x) (h1 : E3 u v σ b y) (h2 : E3 u v σ c z) (h3 : E3 u v σ d w) (h4 : E3 u v σ e p) (h5 : E3 u v σ f q) (h6 : E3 u v σ g r)
    (h7 : E3 u v σ h t) (h8 : E3 u v σ i n) (h9 : E3 u v σ j m) (h10 : E3 u v σ k x') (h11 : E3 u v σ l y') :
    E3 u v σ (@Ar.d6 G _ a b c d e f g h i j k l) (@Ar.d6 α arA x y z w p q r t n m x' y') :=
  so ok3 (wt3 hu hv hs) (.cons h0 h1 (.cons h2 h3 (.cons h4 h5 (.cons h6 h7 (.cons h8 h9 (.cons h10 h11 .nil))))))
theorem Ts1 (h0 : E3 u v σ a x) (h1 : E3 u v σ b y) (h2 : E3 u v σ c z) : E3 u v σ (@Ar.s1 G _ a b c) (@Ar.s1 α arA x y z) :=
  so ok3 (wt3 hu hv hs) (.cons h0 Tone (.cons h1.neg h2 .nil))
theorem Tsc (h0 : E3 u v σ a x) (k j : Int) : E3 u v σ (@Ar.sc G _ a k j) ((arA (α := α)).sc x k j) := sc_sound ok3 (wt3 hu hv hs) (E3.cst k j) h0 (by is_sop)
end
/-! ## the coordinates, the square root of 3 and the inverse -/
/-- (n + x) 2^-k for the coordinate x with the slot 1 + i -/
theorem aff_sound {x : α} (n : Int) (k i : Nat) (h1 : kp2 (1 + i) = true) (hi : i + 2 ≤ 79) (hx : mo u v 0 (1 + i) = x) :
    En u v (bif Nat.ble k 40 then ⟨n * 2 ^ (40 - k) + 2 ^ (40 - k) * 2 ^ (128 * (i + 1)), (n.natAbs + 1) * 2 ^ (40 - k), 0⟩ else bad) (((n : α) + x) * P k) := by
  cases hc : Nat.ble k 40 with
  | false => exact bad_enc _
  | true =>
    have hk : k ≤ 40 := Nat.le_of_ble_eq_true hc
    refine Enc.two i (by decide) h1 hi (mo_0 _ _ _) (by simp [Int.natAbs_mul, Int.natAbs_pow, Nat.add_mul]) ?_
    have e : (P (k:Int) : α) * QQ = 2 ^ (40 - k) := by unfold QQ; rw [nc_pow, ← P_neg_nat, ← P_neg_nat, ← P_add]; congr 1; omega
    rw [hx, Ring.intCast_mul, cast_two_pow, ← e]; grind
theorem affu_sound (hu : Bd u 1) (n : Int) (k : Nat) : En u v (F.affu n k) (((n : α) + u) * P k) :=
  aff_sound n k 0 (by decide) (by decide) (by simp only [mo]; grind)
theorem affv_sound (hv : Bd v 1) (n : Int) (k : Nat) : En u v (F.affv n k) (((n : α) + v) * P k) :=
  aff_sound n k 12 (by decide) (by decide) (by simp only [mo]; grind)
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
  by_cases c : t.m < 2 ^ 114
  · obtain ⟨a, r, _⟩ := H c
    have i : (QQ : α) * QQ⁻¹ = 1 := Field.mul_inv_cancel (by have := QQ_pos (α := α); grind)
    refine ⟨QQ⁻¹ * evl w 0 a, fun _ => ⟨a, ⟨r.l, r.s, r.c, r.m⟩, ?_⟩⟩
    show Bd _ (nc 0); rw [nc_zero]; grind [Bd]
  · exact ⟨0, fun q => absurd q c⟩
theorem nwt_ex (hu : Bd u 1) (hv : Bd v 1) {f q : F} (hf : ∃ y, En u v f y) (hq : ∃ y, En u v q y) : ∃ y, En u v (nwt f q) y := by
  obtain ⟨x, hf⟩ := hf; obtain ⟨y, hq⟩ := hq
  exact Enc.strip (Emul hu hv hq (Es1 hu hv (En.cst 2 0) hf hq))
theorem inverse_sound (hu : Bd u 1) (hv : Bd v 1) {f r : F} {x : α} (H : En u v f x) (hr : inverse f = some r) : x ≠ 0 ∧ En u v r x⁻¹ := by
  have G0 := Enc.strip H
  obtain ⟨y, hq⟩ := nwt_ex hu hv G0 (nwt_ex hu hv G0 (nwt_ex hu hv G0 ⟨_, En.cst (α := α) (2 ^ 80 / f.c0 L2) 40⟩))
  unfold inverse at hr
  simp only at hr
  generalize nwt f.strip (nwt f.strip (nwt f.strip (F.cst (2 ^ 80 / f.c0 L2) 40))) = q at *
  have E := Es1 hu hv (En.cst 1 0) H hq
  rw [one_v] at E
  change En u v (Ar.s1 (Ar.cst 1 0) f q) (1 - x * y) at E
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
    · have qm : q.m < 2 ^ 114 := qm
      obtain ⟨a, ra, ea⟩ := hq qm
      have m := nc_le (α := α) (Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_succ_self ((q.m + q.e) * D / (2 ^ 40 - D)))))
      rw [nc_mul, nc_mul, hD] at m
      refine ⟨a, ⟨ra.l, ra.s, ra.c, ra.m⟩, ?_⟩
      show Bd _ (nc (q.e + ((q.m + q.e) * D / (2 ^ 40 - D) + 1)))
      have := ea.add (inverse_bound B hlt (hq.sup (wt2 hu hv).b qm) m).2
      rw [nc_add]; grind
attribute [local instance] arA
attribute [local irreducible] F.add F.sub F.mul F.neg F.sc F.cst En q1 q2 q3 q4
theorem Ecst (n j : Int) : En u v (Ar.cst n j : F) (Ar.cst n j : α) := En.cst n j
theorem Ezr : En u v (zr : F) (zr : α) := Ecst 0 0
structure JR (u v : α) (a : J F) (b : J α) : Prop where
  e : En u v a.v b.v
  ex : En u v a.x b.x
  ey : En u v a.y b.y
  exx : En u v a.xx b.xx
  exy : En u v a.xy b.xy
  eyy : En u v a.yy b.yy
structure CR (u v : α) (a : C2 F) (b : C2 α) : Prop where
  re : JR u v a.re b.re
  im : JR u v a.im b.im
/-- closes goals built from enclosures in the context -/
macro "rel" : tactic => `(tactic|
  repeat (first | assumption | exact Ezr | apply Ecst | apply Eadd | apply Esub | apply Emul | apply Eneg | apply Esc
                | apply Ed2 | apply Ed3 | apply Ed4 | apply Es1 | apply Es2 | apply Es3))
section
variable (hu : Bd u 1) (hv : Bd v 1)
theorem JR.cst {t : F} {x : α} (h : En u v t x) : JR u v (J.cst t) (J.cst x) := ⟨h, Ezr, Ezr, Ezr, Ezr, Ezr⟩
include hu hv
theorem JR.add {a b : J F} {x y : J α} (h : JR u v a x) (k : JR u v b y) : JR u v (a + b) (x + y) := by cases h; cases k; constructor <;> rel
theorem JR.sub {a b : J F} {x y : J α} (h : JR u v a x) (k : JR u v b y) : JR u v (a - b) (x - y) := by cases h; cases k; constructor <;> rel
theorem JR.neg {a : J F} {x : J α} (h : JR u v a x) : JR u v (-a) (-x) := by cases h; constructor <;> rel
theorem JR.sc {a : J F} {x : J α} (h : JR u v a x) (k j : Int) : JR u v (a.sc k j) (x.sc k j) := by cases h; constructor <;> rel
theorem JR.mul {a b : J F} {x y : J α} (h : JR u v a x) (k : JR u v b y) : JR u v (a * b) (x * y) := by cases h; cases k; constructor <;> rel
theorem JR.div {a b : J F} {x y : J α} {i : F} {t : α} (h : JR u v a x) (k : JR u v b y) (hi : En u v i t) :
    JR u v (a.div b i) (x.div y t) := by cases h; cases k; constructor <;> rel
end
macro "relJ" : tactic => `(tactic|
  repeat (first | assumption | exact JR.cst (by rel) | apply JR.add | apply JR.sub | apply JR.neg | apply JR.mul | apply JR.sc | apply JR.cst))
section
variable (hu : Bd u 1) (hv : Bd v 1)
include hu hv
theorem CR.add {a b : C2 F} {x y : C2 α} (h : CR u v a x) (k : CR u v b y) : CR u v (a + b) (x + y) := by cases h; cases k; constructor <;> relJ
theorem CR.sub {a b : C2 F} {x y : C2 α} (h : CR u v a x) (k : CR u v b y) : CR u v (a - b) (x - y) := by cases h; cases k; constructor <;> relJ
theorem CR.mul {a b : C2 F} {x y : C2 α} (h : CR u v a x) (k : CR u v b y) : CR u v (a * b) (x * y) := by cases h; cases k; constructor <;> relJ
theorem CR.mi {a : C2 F} {x : C2 α} (h : CR u v a x) : CR u v a.mi x.mi := by cases h; constructor <;> relJ
theorem CR.half {a : C2 F} {x : C2 α} (h : CR u v a x) : CR u v a.half x.half := by cases h; constructor <;> relJ
theorem dotR {a b : C2 F} {x y : C2 α} (h : CR u v a x) (k : CR u v b y) : JR u v (dotC a b) (dotC x y) := by cases h; cases k; unfold dotC; relJ
theorem chartR (k : Nat) {a b : J F} {x y : J α} (h : JR u v a x) (h' : JR u v b y) :
    CR u v (chart k a b).1 (chart k x y).1 ∧ CR u v (chart k a b).2 (chart k x y).2 := by
  unfold chart; simp only
  repeat' split
  all_goals refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> relJ
structure R3 (u v : α) (a : J F × J F × J F) (b : J α × J α × J α) : Prop where
  h1 : JR u v a.1 b.1
  h2 : JR u v a.2.1 b.2.1
  h3 : JR u v a.2.2 b.2.2
/-- the same for points of C², whose parts are taken when they are in the context -/
macro "relC" : tactic => `(tactic|
  repeat (first | assumption | exact JR.cst (by rel) | exact CR.re ‹_› | exact CR.im ‹_› | apply dotR | apply CR.mi | apply CR.half | apply CR.mul | apply CR.add
                | apply CR.sub | apply JR.add | apply JR.sub | apply JR.mul | apply JR.sc | apply CR.mk))
theorem psiR {r : F} {ρ : α} (hr : En u v r ρ) {ab : C2 F × C2 F} {xy : C2 α × C2 α} (h1 : CR u v ab.1 xy.1) (h2 : CR u v ab.2 xy.2) :
    R3 u v (psiND r ab).1 (psiND ρ xy).1 ∧ JR u v (psiND r ab).2 (psiND ρ xy).2 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> simp only [psiND] <;> relC
theorem sphR {ab : C2 F × C2 F} {xy : C2 α × C2 α} (h1 : CR u v ab.1 xy.1) (h2 : CR u v ab.2 xy.2) :
    R3 u v (sphND ab).1 (sphND xy).1 ∧ JR u v (sphND ab).2 (sphND xy).2 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> simp only [sphND] <;> relC
end
universe a1 a2
inductive LL {A : Type a1} {B : Type a2} (R : A → B → Prop) : List A → List B → Prop
  | nil : LL R [] []
  | cons {a b as bs} : R a b → LL R as bs → LL R (a :: as) (b :: bs)
structure DR (u v : α) (a : D5 F) (b : D5 α) : Prop where
  ex : En u v a.x b.x
  ey : En u v a.y b.y
  exx : En u v a.xx b.xx
  exy : En u v a.xy b.xy
  eyy : En u v a.yy b.yy
theorem JR.d5 {a : J F} {b : J α} (h : JR u v a b) : DR u v a.d5 b.d5 := ⟨h.ex, h.ey, h.exx, h.exy, h.eyy⟩
/-- a selector of one of the five derivatives -/
def Sel (fF : D5 F → F) (fα : D5 α → α) : Prop := ∀ (u v : α) a b, DR u v a b → En u v (fF a) (fα b)
theorem sx : Sel (α := α) D5.x D5.x := fun _ _ _ _ h => h.ex
theorem sy : Sel (α := α) D5.y D5.y := fun _ _ _ _ h => h.ey
theorem sxx : Sel (α := α) D5.xx D5.xx := fun _ _ _ _ h => h.exx
theorem sxy : Sel (α := α) D5.xy D5.xy := fun _ _ _ _ h => h.exy
theorem syy : Sel (α := α) D5.yy D5.yy := fun _ _ _ _ h => h.eyy
section
variable (hu : Bd u 1) (hv : Bd v 1)
include hu hv
theorem lin0R {fF : D5 F → F} {fα : D5 α → α} (hf : Sel fF fα) : ∀ (cs : List Int) {ms : List (D5 F)} {ns : List (D5 α)},
    LL (DR u v) ms ns → En u v (lin0 fF cs ms) (lin0 fα cs ns)
  | [], _, _, _ | _ :: _, _, _, .nil => by unfold lin0; exact Ezr
  | c :: cs, _, _, .cons h hs => by
    unfold lin0; by_cases c0 : c = 0
    · rw [decide_eq_true c0]; exact lin0R hf cs hs
    · rw [decide_eq_false c0]; exact Eadd hu hv (Esc hu hv (hf _ _ _ _ h) _ _) (lin0R hf cs hs)
theorem linR {fF : D5 F → F} {fα : D5 α → α} (hf : Sel fF fα) (cs : List Int) {ms : List (D5 F)} {ns : List (D5 α)}
    (h : LL (DR u v) ms ns) : En u v (lin fF cs ms) (lin fα cs ns) := Esc hu hv (lin0R hu hv hf cs h) 1 2
theorem linDR (cs : List Int) {ms : List (D5 F)} {ns : List (D5 α)} (h : LL (DR u v) ms ns) : DR u v (linD cs ms) (linD cs ns) :=
  ⟨linR hu hv sx cs h, linR hu hv sy cs h, linR hu hv sxx cs h, linR hu hv sxy cs h, linR hu hv syy cs h⟩
theorem monosR {X Y Z : J F} {x y z : J α} (hx : JR u v X x) (hy : JR u v Y y) (hz : JR u v Z z) :
    LL (JR u v) (monos X Y Z) (monos x y z) := by
  unfold monos; repeat (first | exact .nil | apply LL.cons | assumption | apply JR.mul)
theorem mapD5 : ∀ {a : List (J F)} {b : List (J α)}, LL (JR u v) a b → LL (DR u v) (a.map J.d5) (b.map J.d5)
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h.d5 (mapD5 hs)
end
end Cert
end
