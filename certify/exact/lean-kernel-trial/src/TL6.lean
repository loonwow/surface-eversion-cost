/- Adding the patches together: a tree of accepted patches, and what it says about one stretch of s. -/
import TL5
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v σ : α}
theorem ep_ok {n : Nat} (h : n ≤ 20) : (2:α) ^ 20 * P (n : Int) = 2 ^ (20 - n) := by
  rw [show 20 = (20 - n) + n by omega, Semiring.pow_add]
  have := P_mul_pow (α := α) n
  rw [show 20 - n + n - n = 20 - n by omega]
  generalize (2:α) ^ (20 - n) = x; grind
theorem fin_ok {q j V U e z p a b c d g σ : α} (S : Bd (315 * z * (q * j - V)) (315 * z * (4 * (U + e)))) (ep : 2 ^ 20 * p = z)
    (KK : 315 * V = a + σ * b + σ ^ 2 * c + σ ^ 3 * d + σ ^ 4 * g) :
    Bd (315 * (q * 2 ^ 20) * (p * j) - (a * z + σ * (b * z) + σ ^ 2 * (c * z) + σ ^ 3 * (d * z) + σ ^ 4 * (g * z))) ((U + e) * 1260 * z) := by
  rw [show 315 * (q * 2 ^ 20) * (p * j) - (a * z + σ * (b * z) + σ ^ 2 * (c * z) + σ ^ 3 * (d * z) + σ ^ 4 * (g * z)) = 315 * z * (q * j - V) by
    rw [show a * z + σ * (b * z) + σ ^ 2 * (c * z) + σ ^ 3 * (d * z) + σ ^ 4 * (g * z) = (a + σ * b + σ ^ 2 * c + σ ^ 3 * d + σ ^ 4 * g) * z by grind, ← KK, ← ep]; grind]
  exact S.mono (by grind)
theorem rp_uniq {t : F} {a b : List Int} (h : Rp kp3 755 t a) (k : Rp kp3 755 t b) (hm : t.m < 2 ^ 114) (w : Nat → α) : evl w 0 a = evl w 0 b := by
  have Za := zs_all (755 - a.length); have Zb := zs_all (755 - b.length)
  have := h.l; have := k.l; have := h.m; have := k.m
  have e := pk_inj (a := a ++ zs (755 - a.length)) (b := b ++ zs (755 - b.length)) (by unfold zs; simp; omega) (by rw [ab_z Za]; omega) (by rw [ab_z Zb]; omega)
    (by rw [pk_z Za, pk_z Zb, h.c, k.c])
  rw [← ev_z w Za 0 a, e, ev_z w Zb]
section
variable {K : (α → α → α) → Prop} {J : (α → α → α) → α} (hJ : IsInt K J) {r : α} (hr : 0 ≤ r) (hr2 : r ^ 2 = 3) (hs : Bd σ 1)
  {rt : α → α} (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
include hJ hr hr2 hs hrt
theorem cell1_int {m h : Int} {c : Cell} {o : Out} (e : cell1 m h c = some o) {Φ : α → α → α} (hK : K (fun u v => Φ (cX c u) (cY c v)))
    (hF : ∀ u v, Bd u 1 → Bd v 1 → Φ (cX c u) (cY c v) = W4 rt r c.ch (sOf m h σ) (cX c u) (cY c v)) : OutOK σ o (cInt J Φ c) := by
  obtain ⟨q, a, b⟩ := bindO_some e
  rw [cellQ_eq] at b
  have R := fun u v hu hv => gmR (σ := σ) hu hv hs (sMod_ok m h hs u v) (cellCubO_sound (r := r) (u := u) (v := v) hu hv hr hr2 a).2
  generalize gm (A := G) (sMod m h) q = t at *
  rw [cellG_eq] at b
  obtain ⟨c1, c2, c3, c4, c5, T, z, eT, ez, eo⟩ := cell3_some b
  have B : ∀ u v : α, Bd u 1 → Bd v 1 → ∃ Z : α, E3 u v σ (F.add (parts (A := G) t (guessP t.g)).1 (parts (A := G) t (guessP t.g)).2) Z ∧
      Bd (W4 rt r c.ch (sOf m h σ) (cX c u) (cY c v) - Z) (P 40 * ((upI (F.sup (parts (A := G) t (guessP t.g)).1) (kapp (F.sup (dfc (A := G) t.g (guessP t.g))) 2) +
        upI (F.sup (parts (A := G) t (guessP t.g)).2) (kapp (F.sup (dfc (A := G) t.g (guessP t.g))) 3) : Int) : α)) := fun u v hu hv => by
    obtain ⟨p, hp⟩ := guess_ex hu hv hs (R u v hu hv).h1
    obtain ⟨g0, H⟩ := cell_pt3 hu hv hs (R u v hu hv) hp rfl c1 c2 c3 c4
    obtain ⟨y0, y5⟩ := hrt _ g0
    have PR := partsR hu hv hs (R u v hu hv) hp
    have X := Tadd hu hv hs PR.1 PR.2
    have H := H _ y0 y5
    exact ⟨_, X, H⟩
  clear e b
  generalize F.sup (dfc (A := G) t.g (guessP t.g)) = d at *
  generalize parts (A := G) t (guessP t.g) = P2 at *
  have tm : (F.add P2.1 P2.2).m < 2 ^ 114 := c4
  generalize F.add P2.1 P2.2 = tot at *
  generalize upI (F.sup P2.1) (kapp d 2) + upI (F.sup P2.2) (kapp d 3) = U at *
  have b0 : Bd (0:α) 1 := Bd.zero.mono OrderedRing.zero_le_one
  obtain ⟨a0, A0⟩ : ∃ a0, Rp kp3 755 tot a0 := by
    obtain ⟨Z, X, _⟩ := B 0 0 b0 b0; obtain ⟨a0, A0, _⟩ := X tm; exact ⟨a0, A0⟩
  have I := int_bd hJ (σ := σ) hK (a := a0) (E := (U : α) + nc tot.e) (fun u v hu hv => by
    obtain ⟨Z, X, H⟩ := B u v hu hv
    obtain ⟨a1, A1, H1⟩ := X tm
    rw [← hF u v hu hv] at H
    rw [rp_uniq A0 A1 tm]
    have H2 := H.scale (lle (QQ_pos (α := α)))
    have q := q40 (α := α)
    rw [show QQ * (P 40 * (U : α)) = (P 40 * QQ) * (U : α) by grind, q] at H2
    have := H2.add H1
    exact Bd.mono (by rw [show ∀ x y w q : α, q * x - w = q * (x - y) + (q * y - w) by intros; grind]; exact this) (by grind))
  have KK := intK_eq A0 tm σ
  simp only at KK
  rw [← eT] at KK
  rw [eo]
  unfold OutOK cInt; simp only
  have ep : (2:α) ^ 20 * P ((c.kx : Int) + c.ky) = (z : α) := by
    rw [ez, cast_two_pow, ← Int.natCast_add]; exact ep_ok c5
  generalize evl (mm σ) 0 a0 = V at *
  have zn : (0:α) ≤ (z : α) := by rw [ez]; exact castnn (Int.le_of_lt (Int.pow_pos (by decide)))
  have S := I.scale (mul_nn (show (0:α) ≤ 315 by have := OrderedRing.zero_lt_one (R := α); grind) zn)
  simp only [Ring.intCast_mul, Ring.intCast_add]
  rw [show ((1260:Int):α) = 1260 from Ring.intCast_ofNat 1260]
  exact fin_ok S ep KK
end
end Cert
