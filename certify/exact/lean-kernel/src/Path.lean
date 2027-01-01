/- From patches to stretches of s, and from stretches to the whole path. -/
import Density
section
open Lean Lean.Grind Std Spec
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v σ s : α}
/-! ## the totals -/
/-- the test `neg` proves X < 0 -/
theorem neg_ok (hs : Bd σ 1) {o : Out} {X : α} (h : o.neg = true) (H : OutOK σ o (2 * X)) : X < 0 := by
  have h := cast_lt (α := α) (of_decide_eq_true h)
  have T : ∀ (n : Nat) (a : Int), σ ^ n * (a : α) ≤ ((a.natAbs : Int) : α) := fun n a => Std.le_trans ((hs.pow1 n).mul (cast_abs a)).2 (by grind)
  have S : ∀ (a : Int) (t : α), 0 ≤ t → t ≤ 1 → t * (a : α) ≤ ((a.toNat : Int) : α) := fun a t h k => by
    have b := castnn (α := α) (a := a.toNat) (by omega); have c := mul_nn h (show (0:α) ≤ ((a.toNat : Int) : α) - a by have := cast_le (α := α) (show a ≤ a.toNat by omega); grind)
    have := mul_nn (show 0 ≤ 1 - t by grind) b; grind
  have q := (hs.mul hs).2; have q0 := sqs σ
  have := T 1 o.a1; have := S o.a2 (σ * σ) q0 (by grind); have := T 3 o.a3
  have := S o.a4 (σ * σ * (σ * σ)) (mul_nn q0 q0) (by have := mul_nn (show 0 ≤ 1 - σ * σ by grind) (show 0 ≤ 1 + σ * σ by grind); grind)
  have := H.2
  rw [Ring.intCast_zero] at h
  simp only [Int.natCast_add, Ring.intCast_add] at h
  by_cases c : X < 0
  · exact c
  · have := mul_nn (mul_nn (lle (QQ_pos (α := α))) (lle (pow_ps two_pos 20))) (show 0 ≤ X by grind); grind
/-- the test `pos` proves X > 0 -/
theorem pos_of (hs : Bd σ 1) {o : Out} {X : α} (h : o.pos = true) (H : OutOK σ o (2 * X)) : 0 < X := by
  have := neg_ok hs (X := -X) h (by obtain ⟨a, b⟩ := H; simp only [OutOK, Ring.intCast_neg]; constructor <;> grind); grind
/-- a point of the stretch given by m, h has a coordinate σ -/
theorem in_job {m h : Int} (hh : 0 < h) (h1 : ((m - h : Int) : α) * P 20 ≤ s) (h2 : s ≤ ((m + h : Int) : α) * P 20) : ∃ σ : α, Bd σ 1 ∧ s = sOf m h σ := by
  have p := OrderedRing.mul_pos (OrderedRing.pos_intCast_of_pos (R := α) _ hh) (P_pos (α := α) 20)
  have i : (h : α) * P 20 * ((h : α) * P 20)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  rw [Ring.intCast_sub] at h1; rw [Ring.intCast_add] at h2
  have b := (show Bd (s - (m : α) * P 20) ((h : α) * P 20) from ⟨by grind, by grind⟩).mul (Bd.self (lle (inv_pos p)))
  rw [i] at b
  exact ⟨_, b, by unfold sOf; grind⟩
/-- every s between a/2^20 and z/2^20 lies in one of the stretches -/
theorem linked_cov {p : Out → Bool} {L : List (Jb × Out)} {a z : Int} (l : linked p L a z = true) (h1 : (a : α) * P 20 ≤ s) (h2 : s ≤ (z : α) * P 20) :
    ∃ b o, (b, o) ∈ L ∧ p o = true ∧ ∃ σ : α, Bd σ 1 ∧ s = sOf b.m b.h σ := by
  fun_induction linked p L a z with
  | case1 => cases l
  | case2 b o a z =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at l
    obtain ⟨⟨⟨rfl, rfl⟩, h3⟩, h4⟩ := l; exact ⟨b, o, .head _, h3, in_job h4 h1 h2⟩
  | case3 b o x L a z ih =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at l
    obtain ⟨⟨⟨rfl, h3⟩, h4⟩, h5⟩ := l
    by_cases c : s ≤ ((b.m + b.h : Int) : α) * P 20
    · exact ⟨b, o, .head _, h3, in_job h4 h1 c⟩
    · obtain ⟨b, o, m, r⟩ := ih h5 (by grind) h2; exact ⟨b, o, .tail _ m, r⟩
/-! ## cells, stretches and chains -/
/-- accepted patches put together -/
inductive AccI (i : Nat) (m h : Int) : Cell → Out → Prop
  | leaf {c q o} : cellCubO c = some q → cQ i m h c q = some o → AccI i m h c o
  | cut {c} (d : Bool) {a b} : AccI i m h (split c d).1 a → AccI i m h (split c d).2 b → AccI i m h c (a.add b)
/-- the four start cells together, on the stretch of s given by m, h -/
def StretchI (i : Nat) (m h : Int) (o : Out) : Prop :=
  ∃ f : Fin 4 → Out, (∀ k : Fin 4, AccI i m h (start k) (f k)) ∧ o = (((f 0).add (f 1)).add (f 2)).add (f 3)
/-- stretches for the i-th derivative that follow each other without a gap from a/2^20 to z/2^20; p holds for each total -/
def Chain (i : Nat) (p : Out → Bool) (a z : Int) : Prop := ∃ L, (∀ b o, (b, o) ∈ L → StretchI i b.m b.h o) ∧ linked p L a z = true
section
variable (H : Complete α) {r : α} (hr : 0 ≤ r ∧ r ^ 2 = 3) {rt : α → α} (hrt : IsRt rt) {i : Nat} {m h : Int} {o : Out}
include H hr hrt
/-- accepted cells are good -/
theorem AccI.ok (hs : Bd σ 1) {k : Fin 4} {c : Cell} (A : AccI i m h c o) : c.ch = k.val → Good r rt σ i m h k c o := by
  induction A with
  | leaf a b => exact cell_ok H hr hs hrt a b
  | @cut c d _ _ _ _ A B =>
    intro hc
    obtain ⟨A, A'⟩ := A (by cases d <;> exact hc); obtain ⟨B, B'⟩ := B (by cases d <;> exact hc)
    refine ⟨?_, fun hK => ?_⟩
    · have half : ∀ {x : α}, Bd x 1 → ∃ y, Bd y 1 ∧ (x = (y - 1) / 2 ∨ x = (y + 1) / 2) := fun {x} ⟨_, _⟩ => by
        by_cases c : x ≤ 0
        · exact ⟨2 * x + 1, ⟨by grind, by grind⟩, .inl (by grind)⟩
        · exact ⟨2 * x - 1, ⟨by grind, by grind⟩, .inr (by grind)⟩
      simp only [split_eq] at A B
      intro u v hu hv; cases d
      · obtain ⟨y, hy, rfl | rfl⟩ := half hu
        · exact A y v hy hv
        · exact B y v hy hv
      · obtain ⟨y, hy, rfl | rfl⟩ := half hv
        · exact A u y hu hy
        · exact B u y hu hy
    · obtain ⟨k1, k2, e⟩ := split_int H d hK
      rw [e]; exact (A' k1).add (B' k2)
/-- on a stretch the surface has no crease, and o encloses twice the i-th derivative of the energy -/
theorem StretchI.ok (hs : Bd σ 1) (S : StretchI i m h o) :
    Imm r (pie i) (sOf m h σ) ∧ OutOK σ o (2 * Eng rt r (pie i) (der i) (sOf m h σ)) := by
  obtain ⟨g, A, rfl⟩ := S
  have A := fun k => (A k).ok H hr hrt hs (root_eq (α := α) k).2.2.2
  have imm : Imm r (pie i) (sOf m h σ) := fun k x y hR => by
    obtain ⟨u, v, hu, hv, rfl, rfl⟩ := root_surj k hR; exact (A k).1 u v hu hv
  refine ⟨imm, ?_⟩
  have R : ∀ k : Fin 4, OutOK σ (g k) (4 * (hx k * hy k * integral2 (pull k fun x y => Wx (der i) rt r (pie i) k.val (sOf m h σ) x y / 4))) := fun k => by
    have q := ((Wx_rect H hr.2 imm k).2 hrt (der i)).sq
    have := (A k).2; simp only [cInt, root_eq] at this
    have e := ((rules H).smul (1 / 4) _ q).2
    simp only [show ∀ x : α, 1 / 4 * x = x / 4 by intros; grind] at e
    exact cast (congrArg _ (by unfold pull; rw [e]; grind)) (this q)
  exact cast (congrArg _ (by unfold Eng total; grind)) ((((R 0).add (R 1)).add (R 2)).add (R 3))
/-- the same at every point of a chain -/
theorem Chain.ok {p : Out → Bool} {a z : Int} (C : Chain i p a z) (h1 : (a : α) * P 20 ≤ s) (h2 : s ≤ (z : α) * P 20) :
    Imm r (pie i) s ∧ ∃ σ o, Bd σ 1 ∧ p o = true ∧ OutOK σ o (2 * Eng rt r (pie i) (der i) s) := by
  obtain ⟨L, S, l⟩ := C
  obtain ⟨b, o, m, q, σ, hs, rfl⟩ := linked_cov l h1 h2
  have := (S b o m).ok H hr hrt hs
  exact ⟨this.1, σ, o, hs, q, this.2⟩
end
/-! ## the run over the tree of cells -/
/-- every entry of the result is a proved enclosure for its stretch -/
def AccR (J : List Jb) (c : Cell) (R : Res) : Prop := ∀ j o, (j, o) ∈ R → ∃ b, J[j]? = some b ∧ AccI b.i b.m b.h c o
/-- the entries computed at one cell are proved -/
theorem leafs_ok {J : List Jb} {c : Cell} {q : T3 F} (e : cellCubO c = some q) (L : List Nat) : AccR J c (leafs J c q L) := by
  intro j o h
  fun_induction leafs J c q L with
  | case4 k L b hb x hx ih =>
    rcases List.mem_cons.1 h with h | h
    · cases h; exact ⟨b, hb, .leaf e hx⟩
    · exact ih h
  | _ => cases h
/-- `ins` adds one entry -/
theorem ins_mem {p x : Nat × Out} (B : Res) : x ∈ ins p B → x = p ∨ x ∈ B := by fun_induction ins p B <;> grind
/-- merged results are proved -/
theorem mrg_ok {J : List Jb} {c : Cell} {A B : Res} (hA : AccR J c A) (hB : AccR J c B) : AccR J c (mrg A B) := by
  have H : ∀ x, x ∈ mrg A B → x ∈ A ∨ x ∈ B := by fun_induction mrg A B <;> grind [ins_mem, AccR]
  exact fun j o h => (H _ h).elim (hA j o) (hB j o)
/-- an entry of `zipA` is the sum of two -/
theorem zipA_mem {j : Nat} {o : Out} {A B : Res} : (j, o) ∈ zipA A B → ∃ a b, (j, a) ∈ A ∧ (j, b) ∈ B ∧ o = a.add b := by
  fun_induction zipA A B <;> grind [→ Nat.eq_of_beq_eq_true]
/-- two halves give the cell -/
theorem zipA_ok {J : List Jb} {c : Cell} (d : Bool) {A B : Res} (hA : AccR J (split c d).1 A) (hB : AccR J (split c d).2 B) : AccR J c (zipA A B) := fun j o h => by
  obtain ⟨a, b, ha, hb, rfl⟩ := zipA_mem h
  obtain ⟨t, k, u⟩ := hA _ _ ha; obtain ⟨t', k', u'⟩ := hB _ _ hb
  rw [k] at k'; cases k'; exact ⟨t, k, .cut d u u'⟩
/-- all entries of the run over a tree are proved -/
theorem runU_ok (J : List Jb) (u : U) (c : Cell) : AccR J c (runU J u c) := by
  fun_induction runU J u c with
  | case1 => exact fun _ _ h => by cases h
  | case2 L r c ih =>
    refine mrg_ok ?_ ih
    split
    · exact fun _ _ h => by cases h
    · exact leafs_ok (by assumption) L
  | case3 a b r c ha hb hr => exact mrg_ok (zipA_ok false ha hb) hr
  | case4 a b r c ha hb hr => exact mrg_ok (zipA_ok true ha hb) hr
/-- the comparisons `beq` prove equality -/
theorem Out.beq_eq {p o : Out} (e : p.beq o = true) : p = o := by
  cases p; cases o; simpa [Out.beq, and_assoc] using e
theorem Res.beq_eq {A B : Res} (e : Res.beq A B = true) : A = B := by
  fun_induction Res.beq A B <;> grind [Out.beq_eq, → Nat.eq_of_beq_eq_true]
/-- the three steps of `join_patches` in Join.lean -/
theorem AccR.run {J : List Jb} {u : U} {c : Cell} {R : Res} (e : Res.beq (runU J u c) R = true) : AccR J c R := Res.beq_eq e ▸ runU_ok J u c
theorem AccR.cut {J : List Jb} {c : Cell} {A B R : Res} (d : Bool) (hA : AccR J (split c d).1 A) (hB : AccR J (split c d).2 B)
    (e : Res.beq (zipA A B) R = true) : AccR J c R := Res.beq_eq e ▸ zipA_ok d hA hB
theorem AccR.mrg {J : List Jb} {c : Cell} {A B R : Res} (hA : AccR J c A) (hB : AccR J c B) (e : Res.beq (Cert.mrg A B) R = true) : AccR J c R :=
  Res.beq_eq e ▸ mrg_ok hA hB
/-- where the entries of `pick` come from -/
theorem pick_mem {J : List Jb} {i : Nat} {b : Jb} {o : Out} {R : Res} : (b, o) ∈ pick J i R → ∃ j, (j, o) ∈ R ∧ J[j]? = some b ∧ b.i = i := by
  fun_induction pick J i R <;> grind [→ Nat.eq_of_beq_eq_true]
/-- the four pieces give a chain of stretches for the i-th derivative from a to z -/
theorem chain_ok {J : List Jb} {R0 R1 R2 R3 : Res} (h0 : AccR J (roots.getD 0 default) R0) (h1 : AccR J (roots.getD 1 default) R1) (h2 : AccR J (roots.getD 2 default) R2)
    (h3 : AccR J (roots.getD 3 default) R3) {i : Nat} {p : Out → Bool} {a z : Int} (e : linked p (pick J i (four R0 R1 R2 R3)) a z = true) : Chain i p a z := by
  refine ⟨_, fun t o h => ?_, e⟩
  obtain ⟨j, m, k, rfl⟩ := pick_mem h
  obtain ⟨_, d, n, hd, rfl⟩ := zipA_mem m
  obtain ⟨_, c, q, hc, rfl⟩ := zipA_mem n
  obtain ⟨a, b, ha, hb, rfl⟩ := zipA_mem q
  have S : ∀ {c R o}, AccR J c R → (j, o) ∈ R → AccI t.i t.m t.h c o := fun H h => by obtain ⟨t', k', A⟩ := H _ _ h; rw [k] at k'; cases k'; exact A
  exact ⟨fun | 0 => a | 1 => b | 2 => c | 3 => d, fun | 0 => S h0 ha | 1 => S h1 hb | 2 => S h2 hc | 3 => S h3 hd, rfl⟩
/-- One side of the flip: the energy W on the piece j of the path, times c = ±1, falls strictly from s = 0 to s = 1. Next to 0, where the slope is 0, the second derivative
    has the sign that is needed; further on the slope has it. -/
theorem side_core {j i1 i2 : Nat} {c : α} {p : Out → Bool} (hp : ∀ {σ : α} {o X}, Bd σ 1 → p o = true → OutOK σ o (2 * X) → c * X < 0) (e1 : pie i1 = j ∧ der i1 = 1)
    (e2 : pie i2 = j ∧ der i2 = 2) {x : Int} (x1 : x ≤ 2 ^ 20) (ca : Chain i2 p 0 x) (cb : Chain i1 p x (2 ^ 20)) (H : Complete α) {r3 : α} (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3)
    {rt : α → α} (hrt : IsRt rt) {W : α → α} (even : ∀ s, Imm r3 j s → W (-s) = W s) (hW : ∀ s, Imm r3 j s → W s = total fun k x y => Spec.h (pj r3 j k s x y) rt) :
    (∀ s, 0 ≤ s → s ≤ 1 → Imm r3 j s) ∧ ∀ s t, 0 ≤ s → s < t → t ≤ 1 → c * W t < c * W s := by
  have z : ((0 : Int) : α) * P 20 = 0 := by rw [Ring.intCast_zero]; grind
  have one : ((2 ^ 20 : Int) : α) * P 20 = 1 := by rw [cast_two_pow]; have : (P 20 : α) * _ = 1 := P_mul_pow 20; grind
  have x1 := OrderedRing.mul_le_mul_of_nonneg_right (cast_le (α := α) x1) (Pn 20); rw [one] at x1
  have ga := fun (s : α) (h0 : 0 ≤ s) h1 => ca.ok H hr3 hrt (by rw [z]; exact h0) h1
  have gb := fun (s : α) h0 (h1 : s ≤ 1) => cb.ok H hr3 hrt h0 (by rw [one]; exact h1)
  rw [e1.1, e1.2] at gb; rw [e2.1, e2.2] at ga
  have imm : ∀ s : α, 0 ≤ s → s ≤ 1 → Imm r3 j s := fun s h0 h1 => by
    by_cases c : s ≤ (x:α) * P 20
    · exact (ga s h0 c).1
    · exact (gb s (by grind) h1).1
  have D : ∀ s, 0 ≤ s → s ≤ 1 → HasD W (Eng rt r3 j 1 s) s ∧ HasD (Eng rt r3 j 1) (Eng rt r3 j 2 s) s := fun s h0 h1 => by
    have m := imm s h0 h1
    obtain ⟨a, b⟩ := energy_D H hr3.2 hrt m
    obtain ⟨δ, d0, h⟩ := imm_near H hr3.2 m
    exact ⟨a.near ⟨δ, d0, fun t _ _ => (hW _ (h _ ⟨by grind, by grind⟩)).trans (Eng_0 ..)⟩, b⟩
  have A : ∀ s : α, 0 ≤ s → s ≤ (x:α) * P 20 → c * Eng rt r3 j 2 s < 0 := fun s h0 h1 => by
    obtain ⟨_, _, _, t, n, o⟩ := ga s h0 h1; exact hp t n o
  have crit := even_0 (by obtain ⟨δ, d0, h⟩ := imm_near H hr3.2 (imm 0 (by grind) (by grind)); exact ⟨δ, d0, fun t _ _ => even t (h t ⟨by grind, by grind⟩)⟩) (D 0 (by grind) (by grind)).1
  have M : ∀ s, 0 < s → s ≤ 1 → c * Eng rt r3 j 1 s < 0 := fun s h0 h1 => by
    by_cases k : s ≤ (x:α) * P 20
    · have := falls H h0 (fun t t0 t1 => ⟨(D t t0 (by grind)).2.smul c, lle (A t t0 (by grind))⟩) (A s (lle h0) k); rw [crit] at this; grind
    · obtain ⟨_, _, _, t, n, o⟩ := gb s (by grind) h1; exact hp t n o
  refine ⟨imm, fun s t s0 st t1 => falls H (f := fun t => c * W t) (f' := fun t => c * Eng rt r3 j 1 t) st (fun u u0 u1 => ⟨(D u (by grind) (by grind)).1.smul c, ?_⟩) (M t (by grind) t1)⟩
  by_cases k : u = 0
  · rw [k, crit]; grind
  · exact lle (M u (by grind) (by grind))
end Cert
end
