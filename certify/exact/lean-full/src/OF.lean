/- From the Boolean `checkOne` to the claims about the one-formula path. -/
import OP
import LP
import Cover
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {σ : α}
theorem runOne_get (n : Nat) (j : Job) : ((runOne n j).1.get, (runOne n j).2.1.get, (runOne n j).2.2.1.get, (runOne n j).2.2.2.get) =
    (sweep (cellOutO j.i j.m j.h j.tol) n (roots.getD 0 default), sweep (cellOutO j.i j.m j.h j.tol) n (roots.getD 1 default),
     sweep (cellOutO j.i j.m j.h j.tol) n (roots.getD 2 default), sweep (cellOutO j.i j.m j.h j.tol) n (roots.getD 3 default)) := rfl
theorem totO_some {n : Nat} {j : Job} {p : Out → Bool} (H : (totO (runOne n j)).any p = true) :
    ∃ o : Fin 4 → Out, AccO j.i j.m j.h j.tol n o ∧ p (((o 0).add (o 1)).add (o 2) |>.add (o 3)) = true := by
  have e := runOne_get n j
  simp only [Prod.mk.injEq] at e
  obtain ⟨e0, e1, e2, e3⟩ := e
  unfold totO at H
  rw [e0, e1, e2, e3] at H
  cases h0 : sweep (cellOutO j.i j.m j.h j.tol) n (roots.getD 0 default) with
  | none => rw [h0] at H; cases H
  | some a =>
  cases h1 : sweep (cellOutO j.i j.m j.h j.tol) n (roots.getD 1 default) with
  | none => rw [h0, h1] at H; cases H
  | some b =>
  cases h2 : sweep (cellOutO j.i j.m j.h j.tol) n (roots.getD 2 default) with
  | none => rw [h0, h1, h2] at H; cases H
  | some c =>
  cases h3 : sweep (cellOutO j.i j.m j.h j.tol) n (roots.getD 3 default) with
  | none => rw [h0, h1, h2, h3] at H; cases H
  | some d =>
    rw [h0, h1, h2, h3] at H
    refine ⟨fun k => [a, b, c, d].getD k.val a, fun k => ?_, H⟩
    match k with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
    | ⟨3, _⟩ => exact h3
theorem frameR_le {i : Nat} {b : Int} : ∀ {js : List Job} {e : Int}, frameR i b e js = true → e ≤ b
  | [], e, H => by unfold frameR at H; cases H
  | [j], e, H => by
    unfold frameR at H; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at H; omega
  | j :: k :: js, e, H => by
    unfold frameR at H; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at H
    have := frameR_le H.2; omega
theorem frameR_cov {i : Nat} {b : Int} : ∀ {js : List Job} {e : Int}, frameR i b e js = true → ∀ s : α, (e : α) * P 20 ≤ s → s ≤ (b : α) * P 20 →
    ∃ j ∈ js, j.i = i ∧ 0 < j.h ∧ e ≤ j.m - j.h ∧ j.m + j.h ≤ b ∧ ∃ σ : α, Bd σ 1 ∧ s = sOf j.m j.h σ
  | [], e, H, s, h1, h2 => by unfold frameR at H; cases H
  | [j], e, H, s, h1, h2 => by
    unfold frameR at H; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at H
    exact ⟨j, List.mem_cons_self .., H.1.1.1, H.1.1.2, by omega, by omega, in_job H.1.1.2 (by rw [H.1.2]; exact h1) (by rw [H.2]; exact h2)⟩
  | j :: k :: js, e, H, s, h1, h2 => by
    unfold frameR at H; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at H
    have L := frameR_le H.2
    by_cases c : s ≤ ((j.m + j.h : Int) : α) * P 20
    · exact ⟨j, List.mem_cons_self .., H.1.1.1, H.1.1.2, by omega, L, in_job H.1.1.2 (by rw [H.1.2]; exact h1) c⟩
    · obtain ⟨i, hi, a1, a2, a3, a4, r⟩ := frameR_cov H.2 s (by grind) h2
      exact ⟨i, List.mem_cons_of_mem _ hi, a1, a2, by omega, a4, r⟩
/-- reflection t ↦ 1 - t -/
theorem HasD.refl1 {f : α → α} {a t : α} (H : HasD f a (1 - t)) : HasD (fun u => - f (1 - u)) a t := by
  have H' := HasD_iff.mp H
  refine HasD_iff.mpr (fun ε he => ?_)
  obtain ⟨δ, d0, B⟩ := H' ε he
  refine ⟨δ, d0, fun t' s h1 h2 h3 => ?_⟩
  have := B (-t') s (by grind) (by grind) ⟨by obtain ⟨a, b⟩ := h3; grind, by obtain ⟨a, b⟩ := h3; grind⟩
  try simp only at this
  try simp only
  rw [show 1 - (t + t') = 1 - t + -t' by grind]
  obtain ⟨b1, b2⟩ := this
  exact ⟨by grind, by grind⟩
theorem flip_path'
    (check : Cert.checkOne 30 = true)
    (r3 pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : PartialsOf r3 (O r3)) (W W1 W2 : α → α)
    (mvt : NegDeriv α)
    (paper : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s) → Analysis d rt J K W W1 W2) :
    (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s) ∧ (∀ s, 0 < s → s ≤ 98/100 → W1 s < 0) ∧
    (∀ a b, 0 ≤ a → a < b → b ≤ 98/100 → W b < W a) ∧ (∀ s, 98/100 ≤ s → s ≤ 1 → W s ≤ 771 / 100 * pi) := by
  unfold checkOne at check
  simp only [Bool.and_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨⟨⟨⟨fa, fb⟩, fc⟩, f98⟩, ca⟩, cb⟩, cc⟩ := check
  obtain ⟨f0, f97, f98, f1⟩ := _root_.of_decide_eq_true f98
  generalize startC = c0 at fc f97 f0
  generalize endOf oneA = x at fa fb
  generalize endOf oneB = y at fb f98 f1
  have ox := frameR_le fa; have oy := frameR_le fb; have oz := frameR_le fc
  have z : ((0 : Int) : α) * P 20 = 0 := by rw [Ring.intCast_zero]; grind
  have o01 : (0:α) < 1 := OrderedRing.zero_lt_one
  have ja : ∀ j ∈ oneA, ∃ o : Fin 4 → Out, AccO j.i j.m j.h j.tol 30 o ∧ (((o 0).add (o 1)).add (o 2) |>.add (o 3)).upper < 0 := fun j hj => by
    obtain ⟨o, h1, h2⟩ := totO_some (ca _ (List.mem_map_of_mem hj)); exact ⟨o, h1, of_decide_eq_true h2⟩
  have jb : ∀ j ∈ oneB, ∃ o : Fin 4 → Out, AccO j.i j.m j.h j.tol 30 o ∧ (((o 0).add (o 1)).add (o 2) |>.add (o 3)).upper < 0 := fun j hj => by
    obtain ⟨o, h1, h2⟩ := totO_some (cb _ (List.mem_map_of_mem hj)); exact ⟨o, h1, of_decide_eq_true h2⟩
  have jc : ∀ j ∈ oneC, ∃ o : Fin 4 → Out, AccO j.i j.m j.h j.tol 30 o ∧ endOK (((o 0).add (o 1)).add (o 2) |>.add (o 3)).upper = true := fun j hj => by
    obtain ⟨o, h1, h2⟩ := totO_some (cc _ (List.mem_map_of_mem hj)); exact ⟨o, h1, h2⟩
  -- a point of [0,1] lies in one of the three groups
  let G : List Job → Nat → α → Prop := fun js i s => ∃ j ∈ js, j.i = i ∧ 0 < j.h ∧ 0 ≤ j.m - j.h ∧ j.m + j.h ≤ 2 ^ 20 ∧ ∃ σ : α, Bd σ 1 ∧ s = sOf j.m j.h σ
  have ga : ∀ s : α, 0 ≤ s → s ≤ (x:α) * P 20 → G oneA 2 s := fun s h0 h1 => by
    obtain ⟨j, a1, a2, a3, a4, a5, a6⟩ := frameR_cov fa s (by rw [z]; exact h0) h1
    exact ⟨j, a1, a2, a3, by omega, by omega, a6⟩
  have gb : ∀ s : α, (x:α) * P 20 ≤ s → s ≤ (y:α) * P 20 → G oneB 1 s := fun s h0 h1 => by
    obtain ⟨j, a1, a2, a3, a4, a5, a6⟩ := frameR_cov fb s h0 h1
    exact ⟨j, a1, a2, a3, by omega, by omega, a6⟩
  have gc : ∀ s : α, (c0:α) * P 20 ≤ s → s ≤ 1 → G oneC 0 s := fun s h0 h1 => by
    obtain ⟨j, a1, a2, a3, a4, a5, a6⟩ := frameR_cov fc s h0 (by rw [one20]; exact h1)
    exact ⟨j, a1, a2, a3, by omega, by omega, a6⟩
  have y98 : (98/100 : α) ≤ (y:α) * P 20 := by
    have c := OrderedRing.mul_le_mul_of_nonneg_right (cast_le (α := α) f98) (Pn 20)
    rw [Ring.intCast_mul, Ring.intCast_mul] at c
    have e : (((2 ^ 20 : Int)) : α) * P 20 = 1 := one20
    have e1 : ((98:Int):α) = 98 := by rw [Ring.intCast_ofNat]
    have e2 : ((100:Int):α) = 100 := by rw [Ring.intCast_ofNat]
    rw [e1, e2] at c; grind
  have c98 : (c0:α) * P 20 ≤ 98/100 := by
    have c := OrderedRing.mul_le_mul_of_nonneg_right (cast_le (α := α) f97) (Pn 20)
    rw [Ring.intCast_mul, Ring.intCast_mul] at c
    have e : (((2 ^ 20 : Int)) : α) * P 20 = 1 := one20
    have e1 : ((98:Int):α) = 98 := by rw [Ring.intCast_ofNat]
    have e2 : ((100:Int):α) = 100 := by rw [Ring.intCast_ofNat]
    rw [e1, e2] at c; grind
  have pt0 : ∀ {js : List Job} {i : Nat} {s : α}, i ≤ 2 → (∀ j ∈ js, ∃ o : Fin 4 → Out, AccO j.i j.m j.h j.tol 30 o) → G js i s →
      ∀ k x y, InRect k x y → C r3 (za k x y) (zb k x y) ≠ 0 ∧ 0 < gSO (cubO r3 k.val x y) s := by
    intro js i s hi hj ⟨j, j1, j2, j3, _, _, σ, j4, j5⟩ k x y hR
    obtain ⟨o, o1⟩ := hj j j1
    rw [j5]; exact pt_okO hr3.1 hr3.2 (j2 ▸ hi) o1 j4 k x y hR
  have pt : ∀ s : α, 0 ≤ s → s ≤ 1 → ∀ k x y, InRect k x y → C r3 (za k x y) (zb k x y) ≠ 0 ∧ 0 < gSO (cubO r3 k.val x y) s := by
    intro s h0 h1
    by_cases c1 : s ≤ (x:α) * P 20
    · exact pt0 (Nat.le_refl 2) (fun j hj => by obtain ⟨o, h, _⟩ := ja j hj; exact ⟨o, h⟩) (ga s h0 c1)
    · by_cases c2 : s ≤ (y:α) * P 20
      · exact pt0 (by decide) (fun j hj => by obtain ⟨o, h, _⟩ := jb j hj; exact ⟨o, h⟩) (gb s (by grind) c2)
      · exact pt0 (by decide) (fun j hj => by obtain ⟨o, h, _⟩ := jc j hj; exact ⟨o, h⟩) (gc s (by grind) h1)
  have hC : ∀ k x y, InRect k x y → C r3 (za k x y) (zb k x y) ≠ 0 := fun k x y h => (pt 0 (by grind) (lle o01) k x y h).1
  have g0 : ∀ s : α, 0 ≤ s → s ≤ 1 → ∀ k x y, InRect k x y → 0 < gSO (cubO r3 k.val x y) s := fun s h0 h1 k x y h => (pt s h0 h1 k x y h).2
  have imm : ∀ s, 0 ≤ s → s ≤ 1 → Immersed d s := fun s h0 h1 k x y h => by
    refine ⟨hC k x y h, ?_⟩
    rw [(dvec_eqO d k (hC k) s h).1]; exact g0 s h0 h1 k x y h
  have A := paper imm
  have rngs : ∀ j : Job, 0 ≤ j.m - j.h → j.m + j.h ≤ 2 ^ 20 → 0 < j.h → ∀ τ : α, Bd τ 1 → 0 ≤ sOf j.m j.h τ ∧ sOf j.m j.h τ ≤ 1 := fun j r1 r2 hh τ ht => by
    have u1 := sOf_le (m := j.m) hh ht
    have u2 := OrderedRing.mul_le_mul_of_nonneg_right (cast_le (α := α) r2) (Pn 20)
    have u3 := OrderedRing.mul_le_mul_of_nonneg_right (cast_le (α := α) r1) (Pn 20)
    have u4 := OrderedRing.mul_le_mul_of_nonneg_right ht.1 (lle (hw_pos (α := α) hh))
    rw [one20] at u2; rw [z, Ring.intCast_sub] at u3
    refine ⟨?_, by grind⟩
    unfold sOf; unfold hw at u4; grind
  have cneg : ∀ {u : Int}, u < 0 → (u : α) < 0 := fun {u} hu => by
    have := OrderedRing.pos_intCast_of_pos (R := α) (-u) (by omega); rw [Ring.intCast_neg] at this; grind
  have neg : ∀ {q X : α} {u : Int}, 0 < q → u < 0 → q * X ≤ P 50 * (2 * (u : α)) → X < 0 := by
    intro q X u hq hu H
    have e1 := OrderedRing.mul_lt_mul_of_pos_left (cneg hu) (P_pos (α := α) 50)
    by_cases h : X < 0
    · exact h
    · have := OrderedRing.mul_nonneg (lle hq) (show 0 ≤ X by grind); grind
  have four : (0:α) < 4 := by grind
  have H1 : ∀ s : α, G oneB 1 s → W1 s < 0 := by
    intro s ⟨j, j1, j2, j3, r1, r2, σ, j4, j5⟩
    obtain ⟨o, o1, o2⟩ := jb j j1
    obtain ⟨s0, s1⟩ := rngs j r1 r2 j3 σ j4
    rw [j5, A.W1_eq _ s0 s1]
    rw [j2] at o1
    refine neg (OrderedRing.mul_pos four (hw_pos (α := α) j3)) o2 (job_intO hJ hr3.1 hr3.2 hrt (by decide) o1 j4 (fun k => A.k1 k _ s0 s1) fun k x y h => ?_).1
    exact w1O d hrt k (hC k) j.m j.h h j3 (g0 _ s0 s1 k x y h) (A.d1 k _ x y s0 s1 h)
  have H2 : ∀ (js : List Job) (s : α), ∀ j ∈ js, j.i = 2 → 0 < j.h → 0 ≤ j.m - j.h → j.m + j.h ≤ 2 ^ 20 → ∀ σ : α, Bd σ 1 → s = sOf j.m j.h σ →
      ∀ o, AccO j.i j.m j.h j.tol 30 o → (4 * (hw j.h * hw j.h)) * W2 s ≤ P 50 * (2 * ((((o 0).add (o 1)).add (o 2)).add (o 3)).upper : α) ∧
        P 50 * (2 * ((((o 0).add (o 1)).add (o 2)).add (o 3)).lower : α) ≤ (4 * (hw j.h * hw j.h)) * W2 s := by
    intro js s j j1 j2 j3 r1 r2 σ j4 j5 o o1
    have R := rngs j r1 r2 j3
    obtain ⟨s0, s1⟩ := R σ j4
    rw [j5, A.W2_eq _ s0 s1]
    rw [j2] at o1
    refine job_intO hJ hr3.1 hr3.2 hrt (by decide) o1 j4 (fun k => A.k2 k _ s0 s1) fun k x y h => ?_
    exact w2O d hrt k (hC k) j.m j.h h j3 (fun τ ht => g0 _ (R τ ht).1 (R τ ht).2 k x y h) (h1 := fun t => A.h1 k t x y)
      (fun τ ht => A.d1 k _ x y (R τ ht).1 (R τ ht).2 h) j4 (A.d2 k _ x y s0 s1 h)
  have qp : ∀ j : Job, 0 < j.h → (0:α) < 4 * (hw j.h * hw j.h) := fun j j3 => by
    have p := hw_pos (α := α) j3; exact OrderedRing.mul_pos four (OrderedRing.mul_pos p p)
  have HA : ∀ s : α, G oneA 2 s → W2 s < 0 := by
    intro s ⟨j, j1, j2, j3, r1, r2, σ, j4, j5⟩
    obtain ⟨o, o1, o2⟩ := ja j j1
    exact neg (qp j j3) o2 (H2 oneA s j j1 j2 j3 r1 r2 σ j4 j5 o o1).1
  have HC : ∀ s : α, G oneC 0 s → W s ≤ 771 / 100 * pi := by
    intro s ⟨j, j1, j2, j3, r1, r2, σ, j4, j5⟩
    obtain ⟨o, o1, o2⟩ := jc j j1
    obtain ⟨s0, s1⟩ := rngs j r1 r2 j3 σ j4
    rw [j2] at o1
    refine endOK_sound o2 hpi ?_
    rw [j5, A.W_eq _ s0 s1]
    refine (job_intO hJ hr3.1 hr3.2 hrt (by decide) o1 j4 (fun k => A.k0 k _ s0 s1) fun k x y h => ?_).1
    exact w0O d hrt k (hC k) j.m j.h h
  have M : ∀ s, 0 < s → s ≤ 98/100 → W1 s < 0 := fun s h0 h1 => by
    by_cases c1 : s ≤ (x:α) * P 20
    · have := mvt W1 W2 0 s h0 fun t t0 t1 => ⟨A.dW1 t t0 (by grind), HA t (ga t t0 (by grind))⟩
      rw [A.crit] at this; exact this
    · exact H1 s (gb s (by grind) (by grind))
  have DL : ∀ b, 0 < b → b ≤ 98/100 → W b < W 0 := fun b h0 h1 =>
    dec_left mvt h0 (fun s s0 s1 => A.dW s s0 (by grind)) (fun s s0 s1 => M s s0 (by grind))
  refine ⟨imm, M, fun a b a0 ab b1 => ?_, fun s h0 h1 => HC s (gc s (by grind) h1)⟩
  by_cases ha : a = 0
  · rw [ha] at ab ⊢; exact DL b ab b1
  · exact mvt W W1 a b ab fun s s0 s1 => ⟨A.dW s (by grind) (by grind), M s (by grind) (by grind)⟩

/-! ## the ends and the middle, and the symmetry that gives the other half -/
theorem flip_zero (r3 : α) (a b : Co α) (c : Fin 3) : Flip r3 a b 0 c = Psi r3 a b c := by
  match c with | 0 | 1 | 2 => unfold Flip Spec.P; grind
/-- F_1 = 6 (Y, X, -Z) -/
theorem flip_one (r3 : α) (a b : Co α) : Flip r3 a b 1 0 = 6 * sph a b 1 ∧ Flip r3 a b 1 1 = 6 * sph a b 0 ∧ Flip r3 a b 1 2 = -(6 * sph a b 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Flip] <;> grind
/-- F_{-1} = -F_1: the same round sphere, every point at the opposite place -/
theorem flip_ends (r3 : α) (a b : Co α) (c : Fin 3) : Flip r3 a b (-1) c = - Flip r3 a b 1 c := by
  match c with | 0 | 1 | 2 => simp only [Flip]; grind
def conj (a : Co α) : Co α := ⟨a.re, -a.im⟩
def imul (a : Co α) : Co α := ⟨-a.im, a.re⟩
/-- the quarter turn R(x1,x2,x3) = (-x2, x1, x3) -/
def quart (p : Vec α) : Vec α
  | 0 => - p 1
  | 1 => p 0
  | 2 => p 2
/-- σ(z) = i/z̄ : (a,b) ↦ (i b̄, ā); on the sphere (X,Y,Z) ↦ (-Y, X, -Z) -/
theorem sph_sig (a b : Co α) : sph (imul (conj b)) (conj a) 0 = - sph a b 1 ∧ sph (imul (conj b)) (conj a) 1 = sph a b 0 ∧ sph (imul (conj b)) (conj a) 2 = - sph a b 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [sph, imul, conj, Co.reConj, Field.div_eq_mul_inv]
    rw [show - -b.im * - -b.im + b.re * b.re + (a.re * a.re + -a.im * -a.im) = a.re * a.re + a.im * a.im + (b.re * b.re + b.im * b.im) by grind]; grind
theorem D_sig (r3 : α) (a b : Co α) : D r3 (imul (conj b)) (conj a) = neg (conj (D r3 a b)) := by
  apply co_ext <;> simp only [D, neg, imul, conj, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real] <;> grind
theorem Dst_sig (r3 : α) (a b : Co α) : Dst r3 (imul (conj b)) (conj a) = neg (conj (Dst r3 a b)) := by
  apply co_ext <;> simp only [Dst, neg, imul, conj, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real] <;> grind
theorem N_sig (a b : Co α) : N (imul (conj b)) (conj a) 0 = conj (N a b 1) ∧ N (imul (conj b)) (conj a) 1 = neg (conj (N a b 0)) ∧
    N (imul (conj b)) (conj a) 2 = neg (conj (N a b 2)) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply co_ext <;> simp only [N, neg, imul, conj, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real, Co.i] <;> grind
theorem C_sig (r3 : α) (a b : Co α) : C r3 (imul (conj b)) (conj a) = C r3 a b := by
  obtain ⟨n0, n1, n2⟩ := N_sig a b
  unfold C; rw [n0, n1, n2, D_sig, Dst_sig]; simp only [neg, conj, Co.reConj]; grind
theorem Psi_sig (r3 : α) (a b : Co α) (c : Fin 3) : Psi r3 (imul (conj b)) (conj a) c = quart (Psi r3 a b) c := by
  obtain ⟨n0, n1, n2⟩ := N_sig a b
  match c with
  | 0 => simp only [quart]; unfold Psi; rw [C_sig]; simp only [Field.div_eq_mul_inv, A]; rw [n0, D_sig]; simp only [neg, conj, Co.reConj]; grind
  | 1 => simp only [quart]; unfold Psi; rw [C_sig]; simp only [Field.div_eq_mul_inv, A]; rw [n1, D_sig]; simp only [neg, conj, Co.reConj]; grind
  | 2 => simp only [quart]; unfold Psi; rw [C_sig]; simp only [Field.div_eq_mul_inv, A]; rw [n2, D_sig]; simp only [neg, conj, Co.reConj]; grind
theorem corr_sig {p p' : Vec α} (h0 : p' 0 = - p 1) (h1 : p' 1 = p 0) (h2 : p' 2 = - p 2) :
    (∀ c, corr 1 p' c = - quart (corr 1 p) c) ∧ (∀ c, corr 2 p' c = quart (corr 2 p) c) ∧ (∀ c, corr 3 p' c = - quart (corr 3 p) c) := by
  obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, c0, c1, c2⟩ := corr_v p
  obtain ⟨⟨a0', a1', a2'⟩, ⟨b0', b1', b2'⟩, c0', c1', c2'⟩ := corr_v p'
  have z0 : ((0:Int):α) = 0 := Ring.intCast_zero
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩ <;> match c with
  | 0 | 1 | 2 =>
    simp only [quart, ← a0, ← a1, ← a2, ← b0, ← b1, ← b2, ← c0, ← c1, ← c2, ← a0', ← a1', ← a2', ← b0', ← b1', ← b2', ← c0', ← c1', ← c2', h0, h1, h2]
    simp only [corrM, List.getD_cons_zero, List.getD_cons_succ, monV, linV, z0, Cert.c1', P_zero, P16, reduceIte, Int.reduceEq, Int.reduceNeg, Ring.intCast_neg, Ring.intCast_ofNat]
    generalize p 0 = X; generalize p 1 = Y; generalize p 2 = Z
    grind
/-- F_{-s}(σ z) = R F_s(z): the path for negative s is the mirrored path for positive s -/
theorem flip_sym (r3 : α) (a b : Co α) (s : α) (c : Fin 3) : Flip r3 (imul (conj b)) (conj a) (-s) c = quart (Flip r3 a b s) c := by
  obtain ⟨s0, s1, s2⟩ := sph_sig a b
  obtain ⟨k1, k2, k3⟩ := corr_sig s0 s1 s2
  match c with
  | 0 | 1 | 2 => simp only [quart, Flip, Spec.P]; rw [Psi_sig, k1, k2, k3]; simp only [quart, s0, s1, s2]; grind
end Cert
