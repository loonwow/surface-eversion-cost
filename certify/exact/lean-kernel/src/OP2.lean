/- Soundness of the checker for the one-formula path (One.lean): the same steps as SP, SE, SW, JB and FI, with the new surface. -/
import OP2a
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {σ : α}

/-! ## one cell -/
theorem cubF_ok {n m : (J F × J F × J F) × J F} {q : T3 F} (h : cubF n m = some q) : ∃ i k, inverse n.2.v = some i ∧ inverse m.2.v = some k ∧
    q = ocubs (n.1.1.div n.2 i, n.1.2.1.div n.2 i, n.1.2.2.div n.2 i) (m.1.1.div m.2 k, m.1.2.1.div m.2 k, m.1.2.2.div m.2 k) := by
  unfold cubF at h
  cases a : inverse n.2.v with
  | none => rw [a] at h; cases h
  | some i => cases b : inverse m.2.v with
    | none => rw [a, b] at h; cases h
    | some k => rw [a, b] at h; cases h; exact ⟨i, k, rfl, rfl, rfl⟩
theorem cubG_eq (ab : C2 F × C2 F) : cubG ab = cubF (psiND r3F ab) (sphND ab) := rfl
section
attribute [local irreducible] F.add F.sub F.mul F.neg F.sc F.cst En F.affu F.affv inverse q1 q2 q3 q4 q5 q6
theorem cellCubO_sound {u v r : α} (hu : Bd u 1) (hv : Bd v 1) (hr : 0 ≤ r) (hr2 : r ^ 2 = 3) {c : Cell} {q : T3 F}
    (h : cellCubO c = some q) : (nd r c.ch (cX c u) (cY c v)).2.v ≠ 0 ∧ TR u v q (cubO r c.ch (cX c u) (cY c v)) := by
  have c1 : En u v (Ar.cst 1 0 : F) (@Ar.cst α arA 1 0) := Ecst 1 0
  have z1 : En u v (zr : F) (@zr α arA) := Ezr
  have X : JR u v ⟨F.affu c.x c.kx, Ar.cst 1 0, zr, zr, zr, zr⟩ (bx (cX c u)) := ⟨affu_sound hu c.x c.kx, c1, z1, z1, z1, z1⟩
  have Y : JR u v ⟨F.affv c.y c.ky, zr, Ar.cst 1 0, zr, zr, zr⟩ (by' (cY c v)) := ⟨affv_sound hv c.y c.ky, z1, c1, z1, z1, z1⟩
  obtain ⟨a1, a2⟩ := chartR hu hv c.ch X Y
  change CR u v (cellAB c).1 (ch c.ch (cX c u) (cY c v)).1 at a1
  change CR u v (cellAB c).2 (ch c.ch (cX c u) (cY c v)).2 at a2
  unfold cellCubO at h; rw [cubG_eq] at h
  generalize cellAB c = AB at *
  obtain ⟨p1, p2⟩ := psiR hu hv (r3_sound hr hr2) a1 a2
  obtain ⟨s1, s2⟩ := sphR hu hv a1 a2
  obtain ⟨i, k, hi, hk, e⟩ := cubF_ok h
  have i1 := inverse_sound hu hv p2.e hi
  have k1 := inverse_sound hu hv s2.e hk
  rw [e]
  refine ⟨i1.1, ?_⟩
  exact ocubsR hu hv ⟨p1.h1.div hu hv p2 i1.2, p1.h2.div hu hv p2 i1.2, p1.h3.div hu hv p2 i1.2⟩
    ⟨s1.h1.div hu hv s2 k1.2, s1.h2.div hu hv s2 k1.2, s1.h3.div hu hv s2 k1.2⟩
end
end Cert
