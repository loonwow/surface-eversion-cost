/- From patches to stretches of s, and from stretches to the whole path. -/
import Patch
import Reals
section
open Lean Lean.Grind Std Spec
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v σ s : α}
/-- accepted patches put together -/
inductive AccI (i : Nat) (m h : Int) : Cell → Out → Prop
  | leaf {c o} : cellI i m h c = some o → AccI i m h c o
  | cut {c} (d : Bool) {a b} : AccI i m h (split c d).1 a → AccI i m h (split c d).2 b → AccI i m h c (a.add b)
/-- the four start cells together, on the stretch of s given by m, h -/
def StretchI (i : Nat) (m h : Int) (o : Out) : Prop :=
  ∃ f : Fin 4 → Out, (∀ k : Fin 4, AccI i m h (start k) (f k)) ∧ o = (((f 0).add (f 1)).add (f 2)).add (f 3)
section
variable {r : α} (hr : 0 ≤ r ∧ r ^ 2 = 3) (hs : Bd σ 1) {rt : α → α} (hrt : IsRt rt)
  {K : (α → α → α) → Prop} {J : (α → α → α) → α} (hJ : IsInt K J) {i : Nat} {m h : Int} {o : Out}
include hr hs hrt hJ
theorem AccI.ok {k : Fin 4} {Φ : α → α → α} (hF : ∀ x y, InRect k x y → Φ x y = Wx (der i) rt r (pie i) k.val (sOf m h σ) x y) {c : Cell}
    (H : AccI i m h c o) : InR (α := α) k c → (∀ u v, Bd u 1 → Bd v 1 → C r (za k (cX c u) (cY c v)) (zb k (cX c u) (cY c v)) ≠ 0 ∧
      0 < Spec.g (parts r (pie i) k (sOf m h σ)) (cX c u) (cY c v)) ∧
      (K (fun u v => Φ (cX c u) (cY c v)) → OutOK σ o (cInt J Φ c)) := by
  induction H with
  | leaf e =>
    intro hc
    obtain ⟨tot, U, eo, c4, c5, H⟩ := cell_ok hr.1 hr.2 hs hrt e
    rw [hc.1] at H; rw [← eo]
    refine ⟨fun u v hu hv => ?_, fun hK => core_int hJ c4 c5 hK fun u v hu hv => ?_⟩
    · obtain ⟨a, b, _⟩ := H u v hu hv; rw [nd_den] at a; rw [(gm_eq ..).1] at b; exact ⟨a, b⟩
    · rw [hF _ _ (hc.2 u v hu hv)]; exact (H u v hu hv).2.2
  | @cut c d a b _ _ A B =>
    intro hc
    obtain ⟨A, A'⟩ := A (hc.split d).1; obtain ⟨B, B'⟩ := B (hc.split d).2
    refine ⟨?_, fun hK => ?_⟩
    · have hv : ∀ {P : α → Prop}, (∀ x, Bd x 1 → P ((x - 1) / 2)) → (∀ x, Bd x 1 → P ((x + 1) / 2)) → ∀ x, Bd x 1 → P x :=
        fun {P} a b x ⟨h1, h2⟩ => by
        by_cases c : x ≤ 0
        · have := a (2 * x + 1) ⟨by grind, by grind⟩; rwa [show (2 * x + 1 - 1) / 2 = x by grind] at this
        · have := b (2 * x - 1) ⟨by grind, by grind⟩; rwa [show (2 * x - 1 + 1) / 2 = x by grind] at this
      simp only [split_eq] at A B
      intro u v hu h; cases d
      · revert u; exact hv (fun u hu => A u v hu h) (fun u hu => B u v hu h)
      · revert v; exact hv (fun v h => A u v hu h) (fun v h => B u v hu h)
    · obtain ⟨k1, k2, e⟩ := split_int hJ Φ c d hK
      rw [e]; exact (A' k1).add (B' k2)
/-- the surface has no crease at s, and o encloses twice the total of f, where 4 f is the i-th derivative formula -/
theorem StretchI.ok (H : StretchI i m h o) : Immersed (parts r (pie i)) (sOf m h σ) ∧ ∀ f : Fin 4 → α → α → α, (∀ k, K (pull k (f k))) →
    (∀ k x y, InRect k x y → 4 * f k x y = Wx (der i) rt r (pie i) k.val (sOf m h σ) x y) → OutOK σ o (2 * total J f) := by
  obtain ⟨g, A, rfl⟩ := H
  refine ⟨fun k x y hR => ?_, fun f hK hF => ?_⟩
  · obtain ⟨u, v, hu, hv, rfl, rfl⟩ := root_surj k hR
    exact ((A k).ok hr hs hrt hJ (fun _ _ _ => rfl) (root_in k)).1 u v hu hv
  · have R : ∀ k : Fin 4, OutOK σ (g k) (4 * (hx k * hy k * J (pull k (f k)))) := fun k => by
      obtain ⟨k1, k2⟩ := hJ.smul 4 _ (hK k)
      have := ((A k).ok hr hs hrt hJ (hF k) (root_in k)).2
      simp only [cInt, root_eq] at this
      rw [show 4 * (hx k * hy k * J (pull k (f k))) = hx k * hy k * (4 * J (pull k (f k))) by grind, ← k2]; exact this k1
    have := (((R 0).add (R 1)).add (R 2)).add (R 3)
    unfold total; rwa [show ∀ a b c d : α, 2 * (2 * (a + b + c + d)) = 4 * a + 4 * b + 4 * c + 4 * d by intros; grind]
end
/-! ## the totals -/
theorem upper_ok (hs : Bd σ 1) {o : Out} {X : α} (H : OutOK σ o X) :
    315 * (QQ * 2 ^ 20) * X ≤ ((o.a0 + (o.a1.natAbs + o.a2.natAbs + o.a3.natAbs + o.a4.natAbs : Nat) + o.er : Int) : α) := by
  have T : ∀ (n : Nat) (a : Int), σ ^ n * (a : α) ≤ ((a.natAbs : Int) : α) := fun n a => Std.le_trans ((hs.pow1 n).mul (cast_abs a)).2 (by grind)
  have := T 1 o.a1; have := T 2 o.a2; have := T 3 o.a3; have := T 4 o.a4; have := H.2
  simp only [Int.natCast_add, Ring.intCast_add]; grind
theorem neg_ok (hs : Bd σ 1) {o : Out} {X : α} (h : o.neg = true) (H : OutOK σ o (2 * X)) : X < 0 := by
  have h := cast_lt (α := α) (of_decide_eq_true h)
  have A := upper_ok hs H
  rw [Ring.intCast_zero] at h
  by_cases c : X < 0
  · exact c
  · have := mul_nn (mul_nn (lle (QQ_pos (α := α))) (lle (pow_ps two_pos 20))) (show 0 ≤ X by grind); grind
theorem low_ok (hs : Bd σ 1) {o : Out} {W pi : α} (h : o.low = true) (hpi : 314159265 / 100000000 ≤ pi) (H : OutOK σ o (2 * W)) : W ≤ 15999 / 1000 * pi := by
  have E := cast_le (α := α) (of_decide_eq_true h)
  have A := upper_ok hs H
  rw [Ring.intCast_mul] at E
  generalize ((o.a0 + (o.a1.natAbs + o.a2.natAbs + o.a3.natAbs + o.a4.natAbs : Nat) + o.er : Int) : α) = U at *
  rw [show (QQ : α) = 2 ^ 40 by unfold QQ; exact nc_pow 40] at A
  simp at E; grind
/-- stretches for the i-th derivative that follow each other without a gap from a/2^20 to b/2^20; p holds for each total -/
inductive Chain (i : Nat) (p : Out → Bool) : Int → Int → Prop
  | one {m h o} : StretchI i m h o → p o = true → 0 < h → Chain i p (m - h) (m + h)
  | cons {m h o b} : StretchI i m h o → p o = true → 0 < h → Chain i p (m + h) b → Chain i p (m - h) b
theorem in_job {m h : Int} (hh : 0 < h) (h1 : ((m - h : Int) : α) * P 20 ≤ s) (h2 : s ≤ ((m + h : Int) : α) * P 20) : ∃ σ : α, Bd σ 1 ∧ s = sOf m h σ := by
  have p := OrderedRing.mul_pos (OrderedRing.pos_intCast_of_pos (R := α) _ hh) (P_pos (α := α) 20)
  have i : (h : α) * P 20 * ((h : α) * P 20)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  rw [Ring.intCast_sub] at h1; rw [Ring.intCast_add] at h2
  have b := (show Bd (s - (m : α) * P 20) ((h : α) * P 20) from ⟨by grind, by grind⟩).mul (Bd.self (lle (inv_pos p)))
  rw [i] at b
  exact ⟨_, b, by unfold sOf; grind⟩
theorem Chain.cov {i : Nat} {p : Out → Bool} {a b : Int} (H : Chain i p a b) (h1 : (a : α) * P 20 ≤ s) (h2 : s ≤ (b : α) * P 20) :
    ∃ m h o, StretchI i m h o ∧ p o = true ∧ ∃ σ : α, Bd σ 1 ∧ s = sOf m h σ := by
  induction H with
  | one S q hh => exact ⟨_, _, _, S, q, in_job hh h1 h2⟩
  | @cons m h o b S q hh R ih =>
    by_cases c : s ≤ ((m + h : Int) : α) * P 20
    · exact ⟨_, _, _, S, q, in_job hh h1 c⟩
    · exact ih (by grind) h2
/-! ## the run over the tree of cells -/
/-- every entry of the result is a proved enclosure for its stretch -/
def AccR (J : List Jb) (c : Cell) (R : Res) : Prop := ∀ j o, (j, o) ∈ R → ∃ b, J[j]? = some b ∧ AccI b.i b.m b.h c o
theorem cQ_eq {i : Nat} {m h : Int} {c : Cell} {q : T3 F} (e : cellCubO c = some q) : cellI i m h c = cQ i m h c q := by
  have B : ∀ f : T3 F → Option Out, bindO (cellCubO c) f = f q := fun f => by rw [e]; rfl
  match i with
  | 0 | 1 => unfold cellI cQ cellZ; exact B _
  | _ + 2 => unfold cellI cQ cellS; exact B _
theorem leafs_ok {J : List Jb} {c : Cell} {q : T3 F} (e : cellCubO c = some q) (L : List Nat) : AccR J c (leafs J c q L) := by
  intro j o h
  fun_induction leafs J c q L with
  | case4 k L b hb x hx ih =>
    rcases List.mem_cons.1 h with h | h
    · cases h; exact ⟨b, hb, .leaf (cQ_eq e ▸ hx)⟩
    · exact ih h
  | _ => cases h
theorem ins_mem {p x : Nat × Out} (B : Res) : x ∈ ins p B → x = p ∨ x ∈ B := by fun_induction ins p B <;> grind
theorem mrg_ok {J : List Jb} {c : Cell} {A B : Res} (hA : AccR J c A) (hB : AccR J c B) : AccR J c (mrg A B) := by
  have H : ∀ x, x ∈ mrg A B → x ∈ A ∨ x ∈ B := by fun_induction mrg A B <;> grind [ins_mem, AccR]
  exact fun j o h => (H _ h).elim (hA j o) (hB j o)
theorem zipA_mem {j : Nat} {o : Out} {A B : Res} : (j, o) ∈ zipA A B → ∃ a b, (j, a) ∈ A ∧ (j, b) ∈ B ∧ o = a.add b := by
  fun_induction zipA A B <;> grind [→ Nat.eq_of_beq_eq_true]
theorem zipA_ok {J : List Jb} {c : Cell} (d : Bool) {A B : Res} (hA : AccR J (split c d).1 A) (hB : AccR J (split c d).2 B) : AccR J c (zipA A B) := fun j o h => by
  obtain ⟨a, b, ha, hb, rfl⟩ := zipA_mem h
  obtain ⟨t, k, u⟩ := hA _ _ ha; obtain ⟨t', k', u'⟩ := hB _ _ hb
  rw [k] at k'; cases k'; exact ⟨t, k, .cut d u u'⟩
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
theorem Out.beq_eq {p o : Out} (e : p.beq o = true) : p = o := by
  cases p; cases o; simpa [Out.beq, and_assoc] using e
theorem Res.beq_eq {A B : Res} (e : Res.beq A B = true) : A = B := by
  fun_induction Res.beq A B <;> grind [Out.beq_eq, → Nat.eq_of_beq_eq_true]
theorem AccR.run {J : List Jb} {u : U} {c : Cell} {R : Res} (e : Res.beq (runU J u c) R = true) : AccR J c R := Res.beq_eq e ▸ runU_ok J u c
theorem AccR.cut {J : List Jb} {c : Cell} {A B R : Res} (d : Bool) (hA : AccR J (split c d).1 A) (hB : AccR J (split c d).2 B)
    (e : Res.beq (zipA A B) R = true) : AccR J c R := Res.beq_eq e ▸ zipA_ok d hA hB
theorem AccR.mrg {J : List Jb} {c : Cell} {A B R : Res} (hA : AccR J c A) (hB : AccR J c B) (e : Res.beq (Cert.mrg A B) R = true) : AccR J c R :=
  Res.beq_eq e ▸ mrg_ok hA hB
theorem linked_ok {i : Nat} {p : Out → Bool} {L : List (Jb × Out)} {a z : Int} (H : ∀ b o, (b, o) ∈ L → StretchI i b.m b.h o)
    (e : linked p L a z = true) : Chain i p a z := by
  fun_induction linked p L a z with
  | case1 => cases e
  | case2 b o a z =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨⟨rfl, rfl⟩, h3⟩, h4⟩ := e; exact .one (H b o List.mem_cons_self) h3 h4
  | case3 b o x L a z ih =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨⟨rfl, h3⟩, h4⟩, h5⟩ := e
    exact .cons (H b o List.mem_cons_self) h3 h4 (ih (fun b o h => H b o (List.mem_cons_of_mem _ h)) h5)
theorem pick_mem {J : List Jb} {i : Nat} {b : Jb} {o : Out} {R : Res} : (b, o) ∈ pick J i R → ∃ j, (j, o) ∈ R ∧ J[j]? = some b ∧ b.i = i := by
  fun_induction pick J i R <;> grind [→ Nat.eq_of_beq_eq_true]
/-- the four pieces give a chain of stretches for the i-th derivative from a to z -/
theorem chain_ok {J : List Jb} {R0 R1 R2 R3 : Res} (h0 : AccR J (roots.getD 0 default) R0) (h1 : AccR J (roots.getD 1 default) R1) (h2 : AccR J (roots.getD 2 default) R2)
    (h3 : AccR J (roots.getD 3 default) R3) {i : Nat} {p : Out → Bool} {a z : Int} (e : linked p (pick J i (four R0 R1 R2 R3)) a z = true) : Chain i p a z := by
  refine linked_ok (fun t o h => ?_) e
  obtain ⟨j, m, k, rfl⟩ := pick_mem h
  obtain ⟨_, d, n, hd, rfl⟩ := zipA_mem m
  obtain ⟨_, c, q, hc, rfl⟩ := zipA_mem n
  obtain ⟨a, b, ha, hb, rfl⟩ := zipA_mem q
  have S : ∀ {c R o}, AccR J c R → (j, o) ∈ R → AccI t.i t.m t.h c o := fun H h => by obtain ⟨t', k', A⟩ := H _ _ h; rw [k] at k'; cases k'; exact A
  exact ⟨fun | 0 => a | 1 => b | 2 => c | 3 => d, fun | 0 => S h0 ha | 1 => S h1 hb | 2 => S h2 hc | 3 => S h3 hd, rfl⟩
/-- the energy at (1,s) is smaller than at (1,0), or at most 15.999 π; at (s,1) it is at most 15.999 π -/
theorem path_core {x c0 : Int} (ca : Chain 2 Out.neg 0 x) (cb : Chain 0 Out.low c0 (2 ^ 20)) (cc : Chain 1 Out.low 0 (2 ^ 20)) (f0 : 0 ≤ c0) (f1 : c0 ≤ x) (f2 : x ≤ 2 ^ 20)
    (H : Complete α) (r3 pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (W V : α → α) (even : ∀ s, W (-s) = W s)
    (energy : (∀ s, 0 ≤ s → s ≤ 1 → Immersed (parts r3 0) s ∧ Immersed (parts r3 1) s) →
      Energy (parts r3 0) rt J K W ∧ Energy (parts r3 1) rt J K V ∧ UnderIntegral J K W fun k s x y => Spec.h (parts r3 0 k s) x y rt) :
    (∀ s, 0 ≤ s → s ≤ 1 → Immersed (parts r3 0) s ∧ Immersed (parts r3 1) s) ∧ (∀ s, 0 < s → s ≤ 1 → W s < W 0 ∨ W s ≤ 15999 / 1000 * pi) ∧
    (∀ s, 0 ≤ s → s ≤ 1 → V s ≤ 15999 / 1000 * pi) := by
  have z : ((0 : Int) : α) * P 20 = 0 := by rw [Ring.intCast_zero]; grind
  have one : ((2 ^ 20 : Int) : α) * P 20 = 1 := by rw [cast_two_pow]; have : (P 20 : α) * _ = 1 := P_mul_pow 20; grind
  have o01 : (0:α) < 1 := OrderedRing.zero_lt_one
  have x1 := OrderedRing.mul_le_mul_of_nonneg_right (cast_le (α := α) f2) (Pn 20); rw [one] at x1
  have c1 := OrderedRing.mul_le_mul_of_nonneg_right (cast_le (α := α) f1) (Pn 20)
  have ga : ∀ s : α, 0 ≤ s → s ≤ (x:α) * P 20 → _ := fun s h0 h1 => ca.cov (by rw [z]; exact h0) h1
  have gb : ∀ s : α, (c0:α) * P 20 ≤ s → s ≤ 1 → _ := fun s h0 h1 => cb.cov h0 (by rw [one]; exact h1)
  have gc : ∀ s : α, 0 ≤ s → s ≤ 1 → _ := fun s h0 h1 => cc.cov (by rw [z]; exact h0) (by rw [one]; exact h1)
  have imm : ∀ s, 0 ≤ s → s ≤ 1 → Immersed (parts r3 0) s ∧ Immersed (parts r3 1) s := fun s h0 h1 => by
    obtain ⟨_, _, _, C, _, _, t, e⟩ := gc s h0 h1
    refine ⟨?_, e ▸ (C.ok hr3 t hrt hJ).1⟩
    by_cases c : s ≤ (x:α) * P 20
    · obtain ⟨_, _, _, A, _, _, t, e⟩ := ga s h0 c; exact e ▸ (A.ok hr3 t hrt hJ).1
    · obtain ⟨_, _, _, B, _, _, t, e⟩ := gb s (by grind) h1; exact e ▸ (B.ok hr3 t hrt hJ).1
  obtain ⟨Ed, Ee, U⟩ := energy imm
  obtain ⟨W1, W2, A⟩ := U _ _ fun k s x y h0 h1 h => h_D r3 hrt k x y ((imm s h0 h1).1 k x y h).2
  have HA : ∀ s : α, 0 ≤ s → s ≤ (x:α) * P 20 → W2 s < 0 := fun s h0 h1 => by
    obtain ⟨_, _, _, S, n, _, t, e⟩ := ga s h0 h1
    obtain ⟨_, _, k, w⟩ := A s h0 (by grind)
    rw [w]; subst e
    exact neg_ok t n ((S.ok hr3 t hrt hJ).2 _ k fun k x y _ => by simp only [der, pie]; grind)
  have crit := even_0 even (A 0 (by grind) (lle o01)).1
  have M : ∀ s, 0 < s → s ≤ (x:α) * P 20 → W1 s < 0 := fun s h0 h1 => by
    have := falls H h0 (fun t t0 t1 => ⟨(A t t0 (by grind)).2.1, lle (HA t t0 (by grind))⟩) (HA s (lle h0) h1)
    rw [crit] at this; exact this
  refine ⟨imm, fun s h0 h1 => ?_, fun s h0 h1 => ?_⟩
  · by_cases c : s ≤ (x:α) * P 20
    · refine .inl (falls H h0 (fun t t0 t1 => ⟨(A t t0 (by grind)).1, ?_⟩) (M s h0 c))
      by_cases z : t = 0
      · rw [z, crit]; grind
      · exact lle (M t (by grind) (by grind))
    · obtain ⟨_, _, _, S, n, _, t, e⟩ := gb s (by grind) h1
      rw [Ed.W_eq s (lle h0) h1]; have k := fun k => Ed.k0 k s (lle h0) h1; subst e
      exact .inr (low_ok t n hpi ((S.ok hr3 t hrt hJ).2 _ k fun k x y _ => h_eq ..))
  · obtain ⟨_, _, _, S, n, _, t, e⟩ := gc s h0 h1
    rw [Ee.W_eq s h0 h1]; have k := fun k => Ee.k0 k s h0 h1; subst e
    exact low_ok t n hpi ((S.ok hr3 t hrt hJ).2 _ k fun k x y _ => h_eq ..)
end Cert
end
