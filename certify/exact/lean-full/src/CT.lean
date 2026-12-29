/- What an accepted `cellTail` says at every point of the cell. -/
import HI
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v σ : α}

/-- values of the polynomial parts -/
def selfL (u v : α) (l : List F) : List α := l.map fun f => P f.s * evA u v f.c
theorem selfLR : ∀ l : List F, LR u v l (selfL u v l)
  | [] => .nil
  | f :: fs => .cons (self_sound f) (selfLR fs)
theorem p40i (x : Int) (h : 0 ≤ x) : (0:α) ≤ P 40 * (x : α) := mul_nn (Pn _) (castnn h)
section
variable (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1)
include hu hv hs
theorem sumQL_sound : ∀ {fs : List F} {xs : List α}, LR u v fs xs → Bd (evL σ xs) (P 40 * (sumQL fs : α))
  | _, _, .nil => by unfold sumQL evL; rw [Ring.intCast_zero]; exact Bd.zero.mono (by grind)
  | _, _, .cons h hl => by
    unfold sumQL evL; rw [Ring.intCast_add]
    have a := supQ_sound' hu hv h 40; have b := hs.mul (sumQL_sound hl)
    exact (a.add b).mono (by grind)
theorem posP_sound {p : List F} (h : posP p = true) : 0 < evL σ (selfL u v p) := by
  unfold posP at h; split at h
  · cases h
  rename_i f fs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  have R := hs.mul (sumQL_sound hu hv hs (selfLR (u := u) (v := v) fs))
  have L1 := cast_lt (α := α) h1
  have L2 := OrderedRing.mul_lt_mul_of_pos_left L1 (P_pos (α := α) 40)
  have L3 := dnT_P (α := α) (2 * z (dec f.c[0]!)) f.s 40
  have L4 := upT_P (α := α) (f.supI : Int) f.s 40
  unfold sumQL at L2; rw [Ring.intCast_add] at L2
  unfold F.supQ at L2
  -- the head
  have H : 2 * cf f.c 0 - nc f.supI ≤ evA u v f.c := by
    obtain ⟨n, hn⟩ : ∃ n, f.c.size = n + 1 := ⟨f.c.size - 1, by omega⟩
    unfold evA F.supI asum; rw [nc_add, rowSum_eq, hn, S_head, S_head, nc_zero, mon_0]
    simp only [Nat.zero_add]
    have B := S_bd (α := α) n (f := fun i => cf f.c (i + 1) * mon u v (i + 1)) (g := fun i => nc (ab f.c (i + 1))) (fun i _ => term_bd hu hv (cf_bd _ _) _)
    have B0 := cf_bd (α := α) f.c 0
    have E := nc_nn (α := α) f.e
    obtain ⟨b1, _⟩ := B; obtain ⟨_, b2⟩ := B0; grind
  have H2 := OrderedRing.mul_le_mul_of_nonneg_left H (Pn (α := α) f.s)
  show 0 < P f.s * evA u v f.c + σ * evL σ (selfL u v fs)
  obtain ⟨r1, _⟩ := R
  have e1 : ((2 * z (dec f.c[0]!) : Int) : α) = 2 * cf f.c 0 := by
    have : (((2:Nat):Int):α) = 2 := c2
    rw [Ring.intCast_mul]; first | rw [this]; rfl | rw [c2]; rfl
  have e2 : ((f.supI : Int) : α) = nc f.supI := rfl
  rw [e1] at L3; rw [e2] at L4
  generalize P f.s * evA u v f.c = X at *
  have L2' : P 40 * ((upT ↑f.supI (40 - f.s) : Int) : α) + P 40 * ((sumQL fs : Int) : α) < P f.s * (2 * cf f.c 0) := by
    have : P 40 * ((upT ↑f.supI (40 - f.s) : Int) : α) + P 40 * ((sumQL fs : Int) : α) < P 40 * ((dnT (2 * z (dec f.c[0]!)) (40 - f.s) : Int) : α) := by
      have e : ∀ a b c : α, a * b + a * c = a * (b + c) := by intros; grind
      rw [e]; exact L2
    grind
  grind
end
theorem cp_nn {c : α} (hc : 0 ≤ c) : ∀ n, 0 ≤ cp c n
  | 0 => hc
  | n + 1 => mul_nn (cp_nn hc n) hc
theorem powI_nn {iv : Int} (h : 0 ≤ iv) : ∀ n, 0 ≤ powI iv n
  | 0 => h
  | n + 1 => upI_nn (powI_nn h n) h
theorem powI_sound {iv : Int} (h : 0 ≤ iv) : ∀ n, cp (P 40 * (iv : α)) n ≤ P 40 * (powI iv n : α)
  | 0 => by unfold cp powI; grind
  | n + 1 => by unfold cp powI; exact upI_mul (cp_nn (p40i _ h) n) h (powI_sound h n) (by grind)
theorem kapp_sound {d : Int} (h : 0 ≤ 2 ^ 80 / (2 ^ 40 - d) + 1) (n : Nat) :
    cp (P 40 * ((2 ^ 80 / (2 ^ 40 - d) + 1 : Int) : α)) n - 1 ≤ P 40 * (kapp d n : α) := by
  have := powI_sound (α := α) h n
  have p := p40 (α := α)
  unfold kapp; rw [Ring.intCast_sub]; grind
def sumE (σ : α) : List (List α) → α
  | [] => 0
  | a :: as => evL σ a + sumE σ as
def totA : List (List α) → List α
  | [] => []
  | a :: as => @addL α arA a (totA as)
theorem totA_ev : ∀ as : List (List α), evL σ (totA as) = sumE σ as
  | [] => rfl
  | a :: as => by unfold totA sumE; rw [evl_add, totA_ev as]
section
variable (hu : Bd u 1) (hv : Bd v 1)
include hu hv
theorem totR : ∀ {ps : List (List F)} {as : List (List α)}, L2 (LR u v) ps as → LR u v (totL ps) (totA as)
  | _, _, .nil => .nil
  | _, _, .cons h hs => addLR hu hv h (totR hs)
theorem kSum_sound (hs : Bd σ 1) {d : Int} {θ W : α} (h : 0 ≤ 2 ^ 80 / (2 ^ 40 - d) + 1)
    (H : ∀ j, Bd (wp θ W j - 1) (cp (P 40 * ((2 ^ 80 / (2 ^ 40 - d) + 1 : Int) : α)) (2 + j) - 1)) :
    ∀ {ps : List (List F)} {as : List (List α)} (j : Nat), L2 (LR u v) ps as → Bd (sumP σ θ W j as - sumE σ as) (P 40 * (kSum d j ps : α))
  | _, _, j, .nil => by unfold sumP sumE kSum; rw [Ring.intCast_zero]; constructor <;> grind
  | _, _, j, .cons (as := ps) (bs := as) (a := p) (b := a) hp hps => by
    unfold sumP sumE kSum; rw [Ring.intCast_add]
    have ih := kSum_sound hs h H (j + 1) hps
    have a1 := (sumQL_sound hu hv hs hp).mul ((H j).mono (kapp_sound h (2 + j)))
    have a2 := a1.mono (upI_le (sumQL p) (kapp d (2 + j)))
    have := a2.add ih
    rw [show evL σ a * (wp θ W j - 1) + (sumP σ θ W (j + 1) as - sumE σ as) = evL σ a * wp θ W j + sumP σ θ W (j + 1) as - (evL σ a + sumE σ as) by grind] at this
    exact this.mono (by grind)
end
/-- the output of `cellTail` -/
def outOf (i : Nat) (kx ky : Nat) (g M p : List F) : Int × List F :=
  (kSum (sumQL (defect g (sqL 0 p))) 0 (pieces (F.pure 1 0) i g M p (sqL 0 p)), totL (pieces (F.pure 1 0) i g M p (sqL 0 p)))
theorem cellTail_some {i : Nat} {tol : Int} {kx ky : Nat} {g M p : List F} {o : Out} (h : cellTail i tol kx ky g M p = some o) :
    sumQL (defect g (sqL 0 p)) < 2 ^ 38 ∧ posP p = true ∧
    o = ⟨(outOf i kx ky g M p).2.map (·.ilo ((kx:Int) + ky)), (outOf i kx ky g M p).2.map (·.ihi ((kx:Int) + ky)),
      ierL ((kx:Int) + ky) (outOf i kx ky g M p).2 + upT ((outOf i kx ky g M p).1 * 4) (10 - ((kx:Int) + ky)), 1⟩ := by
  unfold cellTail at h; simp only at h
  split at h
  · cases h
  rename_i hc
  split at h
  · cases h
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    exact ⟨by have := fun q => hc (.inl q); omega, by cases h9 : posP p with | true => rfl | false => exact absurd (.inr h9) hc, rfl⟩
  · cases h
/-- at every point of the cell: g > 0, and 4 d^i h/dσ^i is enclosed -/
theorem cell_pt (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1) {i : Nat} (hi : i ≤ 2) {g M p : List F} {gA MA : List α} (hg : LR u v g gA) (hM : LR u v M MA)
    (h1 : sumQL (defect g (sqL 0 p)) < 2 ^ 38) (h2 : posP p = true) (kx ky : Nat) :
    0 < evL σ gA ∧ ∀ y, 0 < y → y ^ 2 * evL σ gA ^ 5 = 1 → ∃ xs, LR u v (outOf i kx ky g M p).2 xs ∧
      Bd (Wi i (evL σ MA) (evL σ (@dL α arA MA)) (evL σ (@dL α arA (@dL α arA MA))) (evL σ (@dL α arA gA)) (evL σ (@dL α arA (@dL α arA gA))) y (evL σ gA)⁻¹
        - evL σ xs) (P 40 * ((outOf i kx ky g M p).1 : α)) := by
  have hp := selfLR (u := u) (v := v) p
  have hp0 := posP_sound hu hv hs h2
  generalize selfL u v p = pA at *
  have hp2 := sqLR hu hv 0 hp
  have hd := defectR hu hv hg hp2
  have D := sumQL_sound hu hv hs hd
  rw [defect_ev, ev_sq] at D
  have sg : En u v (F.pure 1 0) σ := pure_sound (by rw [nc_one, P_zero]; exact hs.mono (by grind))
  unfold outOf; simp only
  have pr := piecesR hu hv sg i hg hM hp hp2
  generalize sumQL (defect g (sqL 0 p)) = d at *
  have p40' := p40 (α := α)
  have hlt : P 40 * ((d : Int) : α) < 1 := by
    have := cast_lt (α := α) (show d < 2 ^ 40 by omega)
    have := OrderedRing.mul_lt_mul_of_pos_left this (P_pos (α := α) 40); rwa [p40'] at this
  have hc : 1 ≤ P 40 * ((2 ^ 80 / (2 ^ 40 - d) + 1 : Int) : α) * (1 - P 40 * (d : α)) := by
    have := recip (α := α) (m := 2 ^ 40 - d) (by omega)
    rw [Ring.intCast_sub _ d] at this
    rw [show P 40 * (((2 ^ 40 : Int) : α) - (d : α)) = 1 - P 40 * (d : α) by grind] at this; exact this
  have hnn : 0 ≤ 2 ^ 80 / (2 ^ 40 - d) + 1 := by have := Int.ediv_nonneg (a := 2 ^ 80) (b := 2 ^ 40 - d) (by decide) (by omega); omega
  have G := (g_pos D hlt).1
  refine ⟨G, fun y y0 y5 => ?_⟩
  obtain ⟨_, θ, W, e1, e2, b1, b2⟩ := root_rel hp0 D hlt hc y0 y5
  refine ⟨_, totR hu hv pr, ?_⟩
  rw [totA_ev, ← pieces_ev i hi σ gA MA pA _ (ev_sq σ 0 pA) e1 e2]
  exact kSum_sound hu hv hs hnn (wp_bd b1 b2) 0 pr
end Cert
