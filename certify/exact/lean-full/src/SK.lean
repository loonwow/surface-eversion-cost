/- Values: the first entries of the jets are the formulas of Spec.lean; derivatives of the surface. -/
import SJ
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
attribute [local instance] arA

/-- value of a complex jet -/
def vC (a : C2 α) : Co α := ⟨a.re.v, a.im.v⟩
section noar
attribute [-instance] arA
theorem half1 (x : α) : x * ((1:Int):α) * P 1 = 1 / 2 * x := by rw [c1', P1]; grind
theorem half2 (x : α) : x * ((1:Int):α) * P 2 = 1 / 4 * x := by rw [c1', P2]; grind
theorem half3 (x : α) : x * ((1:Int):α) * P 3 = 1 / 8 * x := by rw [c1', P3]; grind
theorem dbl0 (x : α) : x * ((2:Int):α) * P 0 = 2 * x := by rw [c2, P_zero]; grind
theorem ce {a b : Co α} (h : a.re = b.re) (h' : a.im = b.im) : a = b := by cases a; cases b; simp only at h h'; rw [h, h']
theorem mre (a b : Co α) : (a * b).re = a.re * b.re - a.im * b.im := rfl
theorem mim (a b : Co α) : (a * b).im = a.re * b.im + a.im * b.re := rfl
theorem are (a b : Co α) : (a + b).re = a.re + b.re := rfl
theorem aim (a b : Co α) : (a + b).im = a.im + b.im := rfl
theorem sre (a b : Co α) : (a - b).re = a.re - b.re := rfl
theorem sim (a b : Co α) : (a - b).im = a.im - b.im := rfl
macro "co" : tactic => `(tactic| (apply ce <;> simp only [D, Dst, N, Co.real, Co.i, mre, mim, are, aim, sre, sim] <;> grind))
theorem casc (a b c : Co α) : a * b * c = a * (b * c) := by co
theorem Dv (r : α) (a b : Co α) :
    (a * a) * (a * a) - (b * b) * (b * b) + ⟨((a * b) * (a * b)).re * (2 * r), ((a * b) * (a * b)).im * (2 * r)⟩ = D r a b := by co
theorem Dsv (r : α) (a b : Co α) :
    (a * a) * (a * a) - (b * b) * (b * b) - ⟨((a * b) * (a * b)).re * (2 * r), ((a * b) * (a * b)).im * (2 * r)⟩ = Dst r a b := by co
def mI (a : Co α) : Co α := ⟨-a.im, a.re⟩
theorem N0v (a b : Co α) : mI ((a * b) * (a * a - b * b)) = N a b 0 := by unfold mI; co
theorem N1v (a b : Co α) : (a * b) * (a * a + b * b) = N a b 1 := by co
theorem N2v (a b : Co α) : (⟨1 / 2 * (mI ((a * a) * (a * a) + (b * b) * (b * b))).re, 1 / 2 * (mI ((a * a) * (a * a) + (b * b) * (b * b))).im⟩ : Co α) = N a b 2 := by unfold mI; co
end noar
theorem vmul (a b : C2 α) : vC (a * b) = vC a * vC b := rfl
theorem psi_v (r : α) (ab : C2 α × C2 α) :
    (psiND r ab).1.1.v = A r (vC ab.1) (vC ab.2) 0 ∧ (psiND r ab).1.2.1.v = A r (vC ab.1) (vC ab.2) 1 ∧
    (psiND r ab).1.2.2.v = A r (vC ab.1) (vC ab.2) 2 ∧ (psiND r ab).2.v = C r (vC ab.1) (vC ab.2) := by
  obtain ⟨a, b⟩ := ab
  have hd := Dv r (vC a) (vC b); have hs := Dsv r (vC a) (vC b)
  have h0 := N0v (vC a) (vC b); have h1 := N1v (vC a) (vC b); have h2 := N2v (vC a) (vC b)
  unfold A C
  simp only
  rw [← hd, ← hs, ← h0, ← h1, ← h2, ← half1, ← half1, ← half2, ← half3, ← half1, ← half1, ← dbl0]
  exact ⟨rfl, rfl, rfl, rfl⟩
end Cert
