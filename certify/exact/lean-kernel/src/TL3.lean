/- What an accepted patch says at every point of the patch. -/
import TL2
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v σ : α}
/-! ## reading off coefficients -/
theorem gd_z {z : List Int} (h : ∀ x ∈ z, x = 0) : ∀ (l : List Int) (i : Nat), (l ++ z).getD i 0 = l.getD i 0
  | [], i => by
    show z.getD i 0 = 0
    rw [List.getD_eq_getElem?_getD]
    cases e : z[i]? with
    | none => rfl
    | some x => exact h x (List.mem_of_getElem? e)
  | x :: l, 0 => rfl
  | x :: l, i + 1 => gd_z h l i
theorem gd_map : ∀ (n : Nat) (a : List Int) (i : Nat), i < a.length → ((ixl n a).map dg).getD i 0 = (a.getD i 0 + 20769187434139310514121985316880384).toNat
  | _, [], i, h => absurd h (Nat.not_lt_zero _)
  | _, x :: a, 0, _ => rfl
  | n, x :: a, i + 1, h => gd_map (n + 1) a i (Nat.lt_of_succ_lt_succ h)
theorem gd_ab : ∀ (a : List Int) (i : Nat), (a.getD i 0).natAbs ≤ abL a
  | [], i => Nat.zero_le _
  | x :: a, 0 => Nat.le_add_right _ _
  | x :: a, i + 1 => Nat.le_trans (gd_ab a i) (Nat.le_add_left _ _)
theorem dgt_ok {t : F} {a : List Int} (r : Rp kp3 755 t a) (hm : t.m < 2 ^ 114) {i : Nat} (hi : i < 1521) :
    dgt (t.c + (L3.H : Nat)).toNat i = a.getD i 0 := by
  have Z := zs_all (1521 - a.length)
  have ln : (a ++ zs (1521 - a.length)).length = L3.n := by unfold zs; have := r.l; simp; show _ = 1521; omega
  have hs : abL (a ++ zs (1521 - a.length)) < 20769187434139310514121985316880384 := by rw [ab_z Z]; have := r.m; omega
  have T := T_eq ok3 ln hs
  rw [pk_z Z, r.c] at T
  have D := pn_digit ((ixl 0 (a ++ zs (1521 - a.length))).map dg) i (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := (dg_lt hs y hy).1; omega)
  rw [gd_map 0 _ i (by rw [ln]; exact hi), gd_z Z] at D
  unfold dgt
  rw [T]
  have e : Nat.mod (Nat.shiftRight (pn ((ixl 0 (a ++ zs (1521 - a.length))).map dg)) (Nat.mul 128 i)) (2 ^ 128) = (a.getD i 0 + 20769187434139310514121985316880384).toNat := by
    rw [← D]
    show pn _ >>> (128 * i) % 2 ^ 128 = _
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul, show (2:Nat) ^ 128 = 340282366920938463463374607431768211456 by decide]
  rw [e]
  have b := gd_ab a i; have := r.m
  show ((a.getD i 0 + 20769187434139310514121985316880384).toNat : Int) - 2 ^ 114 = a.getD i 0
  rw [show (2:Int) ^ 114 = 20769187434139310514121985316880384 by decide]; omega
theorem c0_eq (p : F) : F.c0 L3 p = dgt (p.c + (L3.H : Nat)).toNat 0 := by
  unfold F.c0 dgt; show _ = ((Nat.mod (Nat.shiftRight _ (128 * 0)) (2 ^ 128) : Nat) : Int) - 2 ^ 114
  rfl
/-! ## the guess is a model -/
section
variable (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1)
include hu hv hs
theorem nwP_ex {g p : F} (hg : ∃ y, E3 u v σ g y) (hp : ∃ y, E3 u v σ p y) : ∃ y, E3 u v σ (nwP g p) y := by
  obtain ⟨x, hg⟩ := hg; obtain ⟨y, hp⟩ := hp
  exact Enc.strip (Td2 hu hv hs hp (Tcst (α := α) 3 1) (Tneg hu hv hs (Tmul hu hv hs (Tmul hu hv hs hg hp) hp)) hp)
theorem guess_ex {g : F} {x : α} (h : E3 u v σ g x) : ∃ y, E3 u v σ (guessP g) y := by
  obtain ⟨z, hz⟩ := Enc.strip h
  have g2 : ∃ y, E3 u v σ (t1 g.strip (F.cst 1 1)) y := ⟨_, Tmul hu hv hs hz (Tcst (α := α) 1 1)⟩
  exact nwP_ex hu hv hs g2 (nwP_ex hu hv hs g2 (nwP_ex hu hv hs g2 ⟨_, E3.cst (α := α) _ 40⟩))
theorem pos_ok {p : F} {y : α} (h : E3 u v σ p y) (he : p.e = 0) (hm : p.m < 2 ^ 114) (hc : (p.m : Int) < 2 * F.c0 L3 p) : 0 < y := by
  obtain ⟨a, r, b⟩ := h hm
  rw [c0_eq, dgt_ok r hm (by decide)] at hc
  rw [he, nc_zero] at b
  have q0 := QQ_pos (α := α)
  have m := r.m
  cases a with
  | nil => have : (p.m : Int) < 2 * 0 := hc; omega
  | cons z a =>
    have hc : (p.m : Int) < 2 * z := hc
    have m : z.natAbs + abL a ≤ p.m := m
    have R := ev_bd (mo u v σ) (wt3 hu hv hs).b 1 a
    have e : evl (mo u v σ) 0 (z :: a) = (z : α) * mo u v σ 0 + evl (mo u v σ) 1 a := rfl
    rw [e, mo_0] at b
    have c : ((abL a : Int) : α) < (z : α) := cast_lt (by omega)
    change Bd _ ((abL a : Int) : α) at R
    have : 0 < QQ * y := by obtain ⟨b1, b2⟩ := b; obtain ⟨r1, r2⟩ := R; grind
    by_cases c : 0 < y
    · exact c
    · have := OrderedRing.mul_le_mul_of_nonneg_left (show y ≤ 0 by grind) (lle q0); grind
end
theorem q40 : (P 40 : α) * QQ = 1 := p40
/-- at every point: g > 0; 4 dh/ds = X1 θ + X2 θ w with θ, w near 1 -/
theorem cell_pt3 (hu : Bd u 1) (hv : Bd v 1) (hs : Bd σ 1) {t : GM G} {t' : GM α} (R : GMR u v σ t t') {p : F} {q : α} (hp : E3 u v σ p q) (he : p.e = 0)
    (h0 : p.m < 2 ^ 114) (h1 : F.sup (dfc (A := G) t.g p) < 2 ^ 38) (h2 : (p.m : Int) < 2 * F.c0 L3 p)
    (h3 : (parts (A := G) t p).1.m + (parts (A := G) t p).2.m < 2 ^ 114) :
    0 < t'.g ∧ ∀ y, 0 < y → y ^ 2 * t'.g ^ 5 = 1 →
      Bd (Wi 1 t'.M t'.M' 0 t'.g' 0 y t'.g⁻¹ - (@Ar.toAdd α arA).add (@parts α arA t' q).1 (@parts α arA t' q).2)
        (P 40 * ((upI (F.sup (parts (A := G) t p).1) (kapp (F.sup (dfc (A := G) t.g p)) 2) + upI (F.sup (parts (A := G) t p).2) (kapp (F.sup (dfc (A := G) t.g p)) 3) : Int) : α)) := by
  have W3 := (wt3 hu hv hs).b
  have pq := q40 (α := α)
  have up : ∀ {f : F} {x : α}, E3 u v σ f x → f.m < 2 ^ 114 → Bd x (P 40 * ((F.sup f : Int) : α)) := fun {f x} h hm => by
    have := (Enc.sup W3 h hm).scale (Pn (α := α) 40)
    rw [show P 40 * (QQ * x) = (P 40 * QQ) * x by grind, pq, show 1 * x = x by grind] at this; exact this
  have q0 := pos_ok hu hv hs hp he h0 h2
  have D0 := dfcR hu hv hs R.h1 hp
  have PR := partsR hu hv hs R hp
  generalize dfc (A := G) t.g p = df at *
  generalize parts (A := G) t p = X at *
  have D := up D0 (by have : df.m + df.e < 2 ^ 38 := h1; omega)
  have B1 := up PR.1 (by omega); have B2 := up PR.2 (by omega)
  have De : @dfc α arA t'.g q = 1 - t'.g * (q * q) := by
    show ((1:Int):α) * P 0 - _ = _; rw [c1', P_zero]; show (1:α) * 1 - t'.g * (q * q) = _; grind
  rw [De] at D
  generalize F.sup df = d at *
  have hlt : P 40 * (((d : Nat) : Int) : α) < 1 := by
    have := cast_lt (α := α) (show ((d:Nat):Int) < ((2 ^ 40 : Nat) : Int) by omega)
    have := OrderedRing.mul_lt_mul_of_pos_left this (P_pos (α := α) 40)
    change _ < P 40 * QQ at this; rwa [pq] at this
  have hc : 1 ≤ P 40 * ((2 ^ 80 / (2 ^ 40 - (d:Int)) + 1 : Int) : α) * (1 - P 40 * (((d:Nat):Int) : α)) := by
    have := recip (α := α) (m := 2 ^ 40 - (d:Int)) (by omega)
    rw [Ring.intCast_sub _ (d:Int)] at this
    have p40' := p40 (α := α)
    rw [show P 40 * (((2 ^ 40 : Int) : α) - (((d:Nat):Int) : α)) = 1 - P 40 * (((d:Nat):Int) : α) by grind] at this; exact this
  have hnn : 0 ≤ 2 ^ 80 / (2 ^ 40 - (d:Int)) + 1 := by have := Int.ediv_nonneg (a := 2 ^ 80) (b := 2 ^ 40 - (d:Int)) (by decide) (by omega); omega
  refine ⟨(g_pos D hlt).1, fun y y0 y5 => ?_⟩
  obtain ⟨_, θ, W, e1, e2, b1, b2⟩ := root_rel q0 D hlt hc y0 y5
  have w := wp_bd b1 b2
  have a1 := (B1.mul ((w 0).mono (kapp_sound hnn 2))).mono (upI_le _ _)
  have a2 := (B2.mul ((w 1).mono (kapp_sound hnn 3))).mono (upI_le _ _)
  have A := a1.add a2
  have v1 : (@parts α arA t' q).1 = 2 * t'.M * t'.M' * (q * q * (q * q) * q) := by
    show q * (t'.M * (q * q) * (t'.M' * (q * q)) * ((2:Int):α) * P 0) = _; rw [dbl2]; grind
  have v2 : (@parts α arA t' q).2 = -(5 / 2) * (t'.M * t'.M) * t'.g' * (q * q * (q * q) * q) * (q * q) := by
    show q * (t'.M * (q * q) * (t'.M * (q * q)) * (t'.g' * (q * q)) * ((-5:Int):α) * P 1) = _; rw [m52]; grind
  have key : Wi 1 t'.M t'.M' 0 t'.g' 0 y t'.g⁻¹ - ((@parts α arA t' q).1 + (@parts α arA t' q).2) =
      (@parts α arA t' q).1 * (wp θ W 0 - 1) + (@parts α arA t' q).2 * (wp θ W 1 - 1) := by
    rw [Wi1, e1, e2, v1, v2]; unfold wp wp; grind
  show Bd (_ - ((@parts α arA t' q).1 + (@parts α arA t' q).2)) _
  rw [key, Ring.intCast_add]
  exact A.mono (by grind)
end Cert
