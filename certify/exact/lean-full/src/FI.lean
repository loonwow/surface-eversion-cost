/- From the Boolean `checkAll` to the claims. -/
import JB
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {σ : α}

theorem runJob_get (n : Nat) (j : Job) : ((runJob n j).1.get, (runJob n j).2.1.get, (runJob n j).2.2.1.get, (runJob n j).2.2.2.get) =
    (sweep (cellOut j.i j.m j.h j.tol) n (roots.getD 0 default), sweep (cellOut j.i j.m j.h j.tol) n (roots.getD 1 default),
     sweep (cellOut j.i j.m j.h j.tol) n (roots.getD 2 default), sweep (cellOut j.i j.m j.h j.tol) n (roots.getD 3 default)) := rfl
theorem total_some {n : Nat} {j : Job} {p : Int → Bool} (H : (Cert.total (runJob n j)).any p = true) :
    ∃ o : Fin 4 → Out, Acc j.i j.m j.h j.tol n o ∧ p ((((o 0).add (o 1)).add (o 2)).add (o 3)).upper = true := by
  have e := runJob_get n j
  simp only [Prod.mk.injEq] at e
  obtain ⟨e0, e1, e2, e3⟩ := e
  unfold Cert.total at H
  rw [e0, e1, e2, e3] at H
  cases h0 : sweep (cellOut j.i j.m j.h j.tol) n (roots.getD 0 default) with
  | none => rw [h0] at H; cases H
  | some a =>
  cases h1 : sweep (cellOut j.i j.m j.h j.tol) n (roots.getD 1 default) with
  | none => rw [h0, h1] at H; cases H
  | some b =>
  cases h2 : sweep (cellOut j.i j.m j.h j.tol) n (roots.getD 2 default) with
  | none => rw [h0, h1, h2] at H; cases H
  | some c =>
  cases h3 : sweep (cellOut j.i j.m j.h j.tol) n (roots.getD 3 default) with
  | none => rw [h0, h1, h2, h3] at H; cases H
  | some d =>
    rw [h0, h1, h2, h3] at H
    refine ⟨fun k => [a, b, c, d].getD k.val a, fun k => ?_, H⟩
    match k with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
    | ⟨3, _⟩ => exact h3

/-! ## the frame of stretches -/
def Cov (js : List Job) (i : Nat) (s : α) : Prop := ∃ j ∈ js, j.i = i ∧ 0 < j.h ∧ ∃ σ : α, Bd σ 1 ∧ s = sOf j.m j.h σ
theorem in_job {m h : Int} (hh : 0 < h) {s : α} (h1 : ((m - h : Int) : α) * P 20 ≤ s) (h2 : s ≤ ((m + h : Int) : α) * P 20) :
    ∃ σ : α, Bd σ 1 ∧ s = sOf m h σ := by
  have p := hw_pos (α := α) hh
  have i : hw h * (hw h : α)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have ip := inv_pos p
  rw [Ring.intCast_sub] at h1; rw [Ring.intCast_add] at h2
  refine ⟨(s - (m : α) * P 20) * (hw h)⁻¹, ?_, ?_⟩
  · have a1 := OrderedRing.mul_le_mul_of_nonneg_right (show -(hw h) ≤ s - (m : α) * P 20 by unfold hw; grind) (lle ip)
    have a2 := OrderedRing.mul_le_mul_of_nonneg_right (show s - (m : α) * P 20 ≤ hw h by unfold hw; grind) (lle ip)
    exact ⟨by grind, by grind⟩
  · have : sOf m h ((s - (m : α) * P 20) * (hw h)⁻¹) = (m : α) * P 20 + (s - (m : α) * P 20) * (hw h * (hw h)⁻¹) := by unfold sOf hw; grind
    rw [this, i]; grind
theorem frame_cons {e : Int} {two : Bool} {j : Job} {js : List Job} (H : frameOK e two (j :: js) = true) :
    0 < j.h ∧ j.m - j.h = e ∧ (j.i = 1 ∨ (j.i = 2 ∧ two = true)) ∧ frameOK (j.m + j.h) (j.i == 2) js = true := by
  unfold frameOK at H
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at H
  exact ⟨H.1.1.1, H.1.1.2, H.1.2, H.2⟩
theorem frame_no2 : ∀ {js : List Job} {e : Int}, frameOK e false js = true → ∀ j ∈ js, j.i ≠ 2
  | [], _, _, j, hj => by cases hj
  | a :: as, e, H, j, hj => by
    obtain ⟨_, _, h3, h4⟩ := frame_cons H
    have h1 : a.i = 1 := by rcases h3 with h | h; exact h; exact absurd h.2 (by decide)
    rcases List.mem_cons.mp hj with rfl | hj
    · omega
    · rw [h1] at h4; exact frame_no2 h4 j hj
theorem Cov.cons {a : Job} {as : List Job} {i : Nat} {s : α} (h : Cov as i s) : Cov (a :: as) i s := by
  obtain ⟨j, h1, h2⟩ := h; exact ⟨j, List.mem_cons_of_mem _ h1, h2⟩
theorem one20 : ((2 ^ 20 : Int) : α) * P 20 = 1 := by
  have := P_mul_pow (α := α) 20
  grind
theorem frame_cov : ∀ {js : List Job} {e : Int} {two : Bool}, frameOK e two js = true → ∀ s : α, (e : α) * P 20 < s → s ≤ 1 → Cov js 1 s ∨ Cov js 2 s
  | [], e, two, H, s, h1, h2 => by
    unfold frameOK at H; rw [beq_iff_eq] at H; rw [H, one20] at h1; grind
  | a :: as, e, two, H, s, h1, h2 => by
    obtain ⟨a1, a2, a3, a4⟩ := frame_cons H
    by_cases c : s ≤ ((a.m + a.h : Int) : α) * P 20
    · have := in_job a1 (by rw [a2]; exact lle h1) c
      rcases a3 with h | h
      · exact .inl ⟨a, List.mem_cons_self .., h, a1, this⟩
      · exact .inr ⟨a, List.mem_cons_self .., h.1, a1, this⟩
    · rcases frame_cov a4 s (by grind) h2 with h | h
      · exact .inl h.cons
      · exact .inr h.cons
theorem sOf_le {m h : Int} (hh : 0 < h) (hs : Bd σ 1) : sOf m h σ ≤ ((m + h : Int) : α) * P 20 := by
  have := OrderedRing.mul_le_mul_of_nonneg_right hs.2 (lle (hw_pos (α := α) hh))
  rw [Ring.intCast_add]; unfold sOf; unfold hw at this; grind
theorem frame_two : ∀ {js : List Job} {e : Int} {two : Bool}, frameOK e two js = true → ∀ {b : α}, Cov js 2 b → ∀ t : α, (e : α) * P 20 < t → t ≤ b → Cov js 2 t
  | [], e, two, H, b, hb, t, h1, h2 => by obtain ⟨j, h, _⟩ := hb; cases h
  | a :: as, e, two, H, b, hb, t, h1, h2 => by
    obtain ⟨a1, a2, a3, a4⟩ := frame_cons H
    obtain ⟨j, j1, j2, j3, τ, j4, j5⟩ := hb
    have ha : a.i = 2 := by
      rcases List.mem_cons.mp j1 with rfl | hj
      · exact j2
      · rcases a3 with h | h
        · rw [h] at a4; exact absurd j2 (frame_no2 a4 j hj)
        · exact h.1
    by_cases c : t ≤ ((a.m + a.h : Int) : α) * P 20
    · exact ⟨a, List.mem_cons_self .., ha, a1, in_job a1 (by rw [a2]; exact lle h1) c⟩
    · rcases List.mem_cons.mp j1 with rfl | hj
      · have := sOf_le (m := j.m) j3 j4; grind
      · exact (frame_two a4 ⟨j, hj, j2, j3, τ, j4, j5⟩ t (by grind) h2).cons
theorem frame_zero {js : List Job} (H : frameOK 0 true js = true) (H2 : js.head?.any (·.i == 2) = true) : Cov js 2 (0:α) := by
  cases js with
  | nil => cases H2
  | cons a as =>
    obtain ⟨a1, a2, _, _⟩ := frame_cons H
    have p := hw_pos (α := α) a1
    have z : ((0 : Int) : α) = 0 := Ring.intCast_zero
    refine ⟨a, List.mem_cons_self .., by simpa using H2, a1, in_job a1 (by rw [a2, z]; grind) ?_⟩
    rw [show a.m + a.h = a.h + a.h by omega, Ring.intCast_add]; unfold hw at p; grind

/-! ## the claims -/
/-- the derivative may vanish at the left end: by continuity there -/
theorem dec_left (mvt : NegDeriv α) {f f' : α → α} {b : α} (hb : 0 < b) (H : ∀ s, 0 ≤ s → s ≤ b → HasD f (f' s) s) (N : ∀ s, 0 < s → s ≤ b → f' s < 0) : f b < f 0 := by
  have D : ∀ x y, 0 < x → x < y → y ≤ b → f y < f x := fun x y h0 h1 h2 => mvt f f' x y h1 fun s s1 s2 => ⟨H s (by grind) (by grind), N s (by grind) (by grind)⟩
  have h2 : (0:α) < 2 := two_pos
  have e2 : (2:α) * (2:α)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have half : ∀ x : α, 0 < x → 0 < x * (2:α)⁻¹ ∧ x * (2:α)⁻¹ < x := fun x hx => by
    have := OrderedRing.mul_pos hx (inv_pos h2); constructor <;> grind
  obtain ⟨c0, cb⟩ := half b hb
  have q := D _ _ c0 cb (by grind)
  by_cases c : f (b * (2:α)⁻¹) ≤ f 0
  · grind
  · obtain ⟨δ, d0, B⟩ := (H 0 (by grind) (lle hb)).cont (f (b * (2:α)⁻¹) - f 0) (by grind)
    have : ∃ t, 0 < t ∧ t < δ ∧ t < b * (2:α)⁻¹ := by
      by_cases k : δ ≤ b * (2:α)⁻¹
      · obtain ⟨a1, a2⟩ := half δ d0; exact ⟨_, a1, a2, by grind⟩
      · obtain ⟨a1, a2⟩ := half _ c0; exact ⟨_, a1, by grind, a2⟩
    obtain ⟨t, t0, t1, t2⟩ := this
    have k1 := D t _ t0 t2 (by grind)
    obtain ⟨_, k2⟩ := B t (by grind) t1
    have k2 : f (0 + t) - f 0 ≤ f (b * (2:α)⁻¹) - f 0 := k2
    rw [show (0:α) + t = t by grind] at k2
    grind
theorem willmore_path'
    (check : Cert.checkAll 30 = true)
    (r3 pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : Partials r3) (W W1 W2 : α → α)
    (mvt : NegDeriv α)
    (paper : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s) → Analysis d rt J K W W1 W2) :
    (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s) ∧ (∀ s, 0 < s → s ≤ 1 → W1 s < 0) ∧
    (∀ a b, 0 ≤ a → a < b → b ≤ 1 → W b < W a) ∧ W 1 ≤ 771 / 100 * pi := by
  unfold checkAll at check
  simp only [Bool.and_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := check
  have z : ((0 : Int) : α) * P 20 = 0 := by rw [Ring.intCast_zero]; grind
  have hjob : ∀ j ∈ jobs, ∃ o : Fin 4 → Out, Acc j.i j.m j.h j.tol 30 o ∧ ((((o 0).add (o 1)).add (o 2)).add (o 3)).upper < 0 := by
    intro j hj
    obtain ⟨o, h1, h2⟩ := total_some (c3 _ (List.mem_map_of_mem hj))
    exact ⟨o, h1, of_decide_eq_true h2⟩
  obtain ⟨oe, he1, he2⟩ := total_some c4
  have cz : Cov jobs 2 (0:α) := frame_zero c1 c2
  have cov : ∀ s : α, 0 ≤ s → s ≤ 1 → Cov jobs 1 s ∨ Cov jobs 2 s := fun s h0 h1 => by
    by_cases h : s = 0
    · rw [h]; exact .inr cz
    · exact frame_cov c1 s (by rw [z]; grind) h1
  have cov2 : ∀ b : α, Cov jobs 2 b → ∀ t, 0 ≤ t → t ≤ b → Cov jobs 2 t := fun b hb t h0 h1 => by
    by_cases h : t = 0
    · rw [h]; exact cz
    · exact frame_two c1 hb t (by rw [z]; grind) h1
  have pt : ∀ {i} {s : α}, i ≤ 2 → Cov jobs i s → ∀ k x y, InRect k x y → C r3 (za k x y) (zb k x y) ≠ 0 ∧ 0 < gS (cubA r3 k.val x y) s := by
    intro i s hi ⟨j, j1, j2, j3, σ, j4, j5⟩ k x y hR
    obtain ⟨o, o1, _⟩ := hjob j j1
    rw [j5]; exact pt_ok hr3.1 hr3.2 (j2 ▸ hi) o1 j4 k x y hR
  have hC : ∀ k x y, InRect k x y → C r3 (za k x y) (zb k x y) ≠ 0 := fun k x y h => (pt (Nat.le_refl 2) cz k x y h).1
  have g0 : ∀ s : α, 0 ≤ s → s ≤ 1 → ∀ k x y, InRect k x y → 0 < gS (cubA r3 k.val x y) s := fun s h0 h1 k x y h => by
    rcases cov s h0 h1 with c | c
    · exact (pt (by decide) c k x y h).2
    · exact (pt (Nat.le_refl 2) c k x y h).2
  have imm : ∀ s, 0 ≤ s → s ≤ 1 → Immersed d s := fun s h0 h1 k x y h => by
    refine ⟨hC k x y h, ?_⟩
    rw [(dvec_eq d k (hC k) s h).1]; exact g0 s h0 h1 k x y h
  have A := paper imm
  have rng : ∀ j ∈ jobs, 0 ≤ j.m - j.h ∧ j.m + j.h ≤ 2 ^ 20 := by decide
  have rngs : ∀ j ∈ jobs, 0 < j.h → ∀ τ : α, Bd τ 1 → 0 ≤ sOf j.m j.h τ ∧ sOf j.m j.h τ ≤ 1 := fun j hj hh τ ht => by
    obtain ⟨r1, r2⟩ := rng j hj
    have u1 := sOf_le (m := j.m) hh ht
    have u2 := OrderedRing.mul_le_mul_of_nonneg_right (cast_le (α := α) r2) (Pn 20)
    have u3 := OrderedRing.mul_le_mul_of_nonneg_right (cast_le (α := α) r1) (Pn 20)
    have u4 := OrderedRing.mul_le_mul_of_nonneg_right ht.1 (lle (hw_pos (α := α) hh))
    rw [one20] at u2; rw [z, Ring.intCast_sub] at u3
    refine ⟨?_, by grind⟩
    unfold sOf; unfold hw at u4; grind
  have neg : ∀ {q X : α} {u : Int}, 0 < q → u < 0 → q * X ≤ P 50 * (2 * (u : α)) → X < 0 := by
    intro q X u hq hu H
    have e0 : (u : α) < 0 := by
      have := OrderedRing.pos_intCast_of_pos (R := α) (-u) (by omega); rw [Ring.intCast_neg] at this; grind
    have e1 := OrderedRing.mul_lt_mul_of_pos_left e0 (P_pos (α := α) 50)
    by_cases h : X < 0
    · exact h
    · have := OrderedRing.mul_nonneg (lle hq) (show 0 ≤ X by grind); grind
  have four : (0:α) < 4 := by have := OrderedRing.zero_lt_one (R := α); grind
  have H1 : ∀ s : α, Cov jobs 1 s → W1 s < 0 := by
    intro s ⟨j, j1, j2, j3, σ, j4, j5⟩
    obtain ⟨o, o1, o2⟩ := hjob j j1
    have R := rngs j j1 j3
    obtain ⟨s0, s1⟩ := R σ j4
    rw [j5, A.W1_eq _ s0 s1]
    rw [j2] at o1
    refine neg (OrderedRing.mul_pos four (hw_pos (α := α) j3)) o2 (job_int hJ hr3.1 hr3.2 hrt (by decide) o1 j4 (fun k => A.k1 k _ s0 s1) fun k x y h => ?_)
    exact w1 d hrt k (hC k) j.m j.h h j3 (g0 _ s0 s1 k x y h) (A.d1 k _ x y s0 s1 h)
  have H2 : ∀ s : α, Cov jobs 2 s → W2 s < 0 := by
    intro s ⟨j, j1, j2, j3, σ, j4, j5⟩
    obtain ⟨o, o1, o2⟩ := hjob j j1
    have R := rngs j j1 j3
    obtain ⟨s0, s1⟩ := R σ j4
    rw [j5, A.W2_eq _ s0 s1]
    rw [j2] at o1
    have p := hw_pos (α := α) j3
    refine neg (OrderedRing.mul_pos four (OrderedRing.mul_pos p p)) o2 (job_int hJ hr3.1 hr3.2 hrt (by decide) o1 j4 (fun k => A.k2 k _ s0 s1) fun k x y h => ?_)
    exact w2 d hrt k (hC k) j.m j.h h j3 (fun τ ht => g0 _ (R τ ht).1 (R τ ht).2 k x y h) (h1 := fun t => A.h1 k t x y)
      (fun τ ht => A.d1 k _ x y (R τ ht).1 (R τ ht).2 h) j4 (A.d2 k _ x y s0 s1 h)
  have M : ∀ s, 0 < s → s ≤ 1 → W1 s < 0 := fun s h0 h1 => by
    rcases cov s (lle h0) h1 with c | c
    · exact H1 s c
    · have := mvt W1 W2 0 s h0 fun t t0 t1 => ⟨A.dW1 t t0 (by grind), H2 t (cov2 s c t t0 t1)⟩
      rw [A.crit] at this; exact this
  refine ⟨imm, M, fun a b a0 ab b1 => ?_, ?_⟩
  · by_cases h : a = 0
    · rw [h] at ab ⊢
      exact dec_left mvt ab (fun s s0 s1 => A.dW s s0 (by grind)) (fun s s0 s1 => M s s0 (by grind))
    · exact mvt W W1 a b ab fun s s0 s1 => ⟨A.dW s (by grind) (by grind), M s (by grind) (by grind)⟩
  · have o1 : (0:α) ≤ 1 := lle OrderedRing.zero_lt_one
    have l1 : (1:α) ≤ 1 := by grind
    have e1 : (1:α) = sOf 1048576 0 0 := by
      have := one20 (α := α)
      unfold sOf; rw [show ((1048576 : Int)) = 2 ^ 20 by decide, Ring.intCast_zero]; grind
    have B := job_int (σ := (0:α)) hJ hr3.1 hr3.2 hrt (i := 0) (by decide) he1 (Bd.zero.mono o1) (f := fun k x y => Spec.h d k 1 x y rt) (q := 4)
      (fun k => A.k0 k 1 o1 l1) (fun k x y h => by
        have := w0 (σ := (0:α)) d hrt k (hC k) 1048576 0 h
        rw [← e1] at this; exact this)
    rw [← A.W_eq 1 o1 l1] at B
    revert he2 B
    generalize ((((oe 0).add (oe 1)).add (oe 2)).add (oe 3)).upper = U
    intro he2 B
    unfold endOK at he2
    have E := cast_le (α := α) (of_decide_eq_true he2)
    have P5 := P_mul_pow (α := α) 50
    have P5p := P_pos (α := α) 50
    have E' := OrderedRing.mul_le_mul_of_nonneg_left E (lle P5p)
    have E2 : P 50 * ((U:α) * 10 ^ 10) ≤ 2 * 771 * 314159265 := by
      simp only [Ring.intCast_mul, Ring.intCast_pow] at E'
      grind
    grind
end Cert
