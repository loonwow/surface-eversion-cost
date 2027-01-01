/- Minimal surfaces from two functions p, q (section 2 of the proof by hand), and Lemma 2.1: when the residues at a simple pole are real, and
   towards which side the end grows. -/
import Cx
open Lean Lean.Grind Std Spec Cert
universe w
namespace Hand
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
open Co
/-! ## Derivatives along curves -/
/-- the curve F in the complex plane has the velocity p at the time s -/
def Vel (F : α → Co α) (p : Co α) (s : α) : Prop := HasD (fun t => (F t).re) p.re s ∧ HasD (fun t => (F t).im) p.im s
/-- f has the complex derivative f' at z: along every curve through z the velocity is multiplied by f' -/
def CD (f : Co α → Co α) (f' z : Co α) : Prop := ∀ (Z : α → Co α) q s, Z s = z → Vel Z q s → Vel (fun t => f (Z t)) (f' * q) s
theorem CD.congr {f g : Co α → Co α} {a b z : Co α} (h : CD f a z) (e : ∀ z, g z = f z) (e' : b = a) : CD g b z := by
  obtain rfl : g = f := funext e; exact e' ▸ h
theorem CD.cst (c z : Co α) : CD (fun _ => c) 0 z := fun Z q s _ _ => by
  rw [show 0 * q = 0 by grind]; exact ⟨(HasD.cst c.re s).congr (fun _ => rfl) re_0, (HasD.cst c.im s).congr (fun _ => rfl) im_0⟩
theorem CD.id (z : Co α) : CD (fun z => z) 1 z := fun Z q s _ h => by rw [show 1 * q = q by grind]; exact h
theorem CD.add {f g : Co α → Co α} {a b z : Co α} (h : CD f a z) (k : CD g b z) : CD (fun z => f z + g z) (a + b) z := fun Z q s e v => by
  have h := h Z q s e v; have k := k Z q s e v
  exact ⟨(h.1.add k.1).congr (fun _ => rfl) (by simp; grind), (h.2.add k.2).congr (fun _ => rfl) (by simp; grind)⟩
theorem CD.mul {f g : Co α → Co α} {a b z : Co α} (h : CD f a z) (k : CD g b z) : CD (fun z => f z * g z) (a * g z + f z * b) z := fun Z q s e v => by
  have H := h Z q s e v; have K := k Z q s e v; subst e
  exact ⟨((H.1.mul K.1).sub (H.2.mul K.2)).congr (fun _ => rfl) (by simp; grind), ((H.1.mul K.2).add (H.2.mul K.1)).congr (fun _ => rfl) (by simp; grind)⟩
theorem CD.smul {f : Co α → Co α} {a z : Co α} (c : Co α) (h : CD f a z) : CD (fun z => c * f z) (c * a) z :=
  ((CD.cst c z).mul h).congr (fun _ => rfl) (by grind)
theorem CD.sub {f g : Co α → Co α} {a b z : Co α} (h : CD f a z) (k : CD g b z) : CD (fun z => f z - g z) (a - b) z :=
  (h.add (k.smul (-1))).congr (fun _ => by grind) (by grind)
theorem CD.inv {f : Co α → Co α} {a z : Co α} (h : CD f a z) (n : f z ≠ 0) : CD (fun z => (f z)⁻¹) (-(a * ((f z)⁻¹ * (f z)⁻¹))) z := fun Z q s e v => by
  have H := h Z q s e v; subst e
  have N := ((H.1.mul H.1).add (H.2.mul H.2)).invP (nsq_pos n)
  have i := inv1 (nsq_pos n)
  refine ⟨(H.1.mul N).congr (fun _ => rfl) ?_, (H.2.neg.mul N).congr (fun _ => rfl) ?_⟩ <;> simp <;>
    (have e : nsq (f (Z s)) = (f (Z s)).re * (f (Z s)).re + (f (Z s)).im * (f (Z s)).im := rfl) <;> rw [← e] <;>
    generalize (nsq (f (Z s)))⁻¹ = I at * <;> rw [e] at i <;> grind
/-! ## The surface -/
/-- Φ = (p² - q², i(p² + q²), 2pq) -/
def Phi (p q : Co α) : Fin 3 → Co α | 0 => p * p - q * q | 1 => i * (p * p + q * q) | 2 => 2 * (p * q)
/-- |u|² times the unit normal for the pair (p, q) -/
def nor (p q : Co α) : Vec α | 0 => 2 * (q * conj p).re | 1 => 2 * (q * conj p).im | 2 => nsq q - nsq p
/-- X = Re ∫ Φ near z, for the functions p, q -/
def Wei (X : Co α → Vec α) (p q : Co α → Co α) (z : Co α) : Prop :=
  ∀ (Z : α → Co α) v s, Z s = z → Vel Z v s → ∀ c, HasD (fun t => X (Z t) c) (Phi (p z) (q z) c * v).re s
/-- the two derivatives Re Φ and Re(iΦ) of X are orthogonal and equally long, and their cross product is (|p|² + |q|²) times `nor p q` -/
theorem conformal (p q : Co α) : let a := fun c => (Phi p q c).re; let b := fun c => (Phi p q c * i).re
    dot a b = 0 ∧ dot a a = (nsq p + nsq q) ^ 2 ∧ dot b b = (nsq p + nsq q) ^ 2 ∧ ∀ c, cross a b c = (nsq p + nsq q) * nor p q c := by
  refine ⟨?_, ?_, ?_, fun c => match c with | 0 => ?_ | 1 => ?_ | 2 => ?_⟩ <;> simp [Spec.dot, cross, Phi, nor, nsq] <;> grind
/-! ## Lemma 2.1, the residues -/
/-- the residues of Φ where (p, q) = u/ζ + v + O(ζ) -/
def Res (u1 u2 v1 v2 : Co α) : Fin 3 → Co α | 0 => 2 * (u1 * v1 - u2 * v2) | 1 => 2 * (i * (u1 * v1 + u2 * v2)) | 2 => 2 * (u1 * v2 + u2 * v1)
theorem nsq_nn (a : Co α) : 0 ≤ nsq a := by have := sqs a.re; have := sqs a.im; unfold nsq; grind
/-- they are real exactly for v = k (-conj u₂, conj u₁) with a real k -/
theorem res_real {u1 u2 v1 v2 : Co α} (n : 0 < nsq u1 + nsq u2) :
    (∀ c, (Res u1 u2 v1 v2 c).im = 0) ↔ ∃ k : α, v1 = real (-k) * conj u2 ∧ v2 = real k * conj u1 := by
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have I := inv1 n
    refine ⟨(v2 * u1 - v1 * u2).re * (nsq u1 + nsq u2)⁻¹, ext ?_ ?_, ext ?_ ?_⟩ <;> simp [Res, nsq] at * <;>
      generalize (_ : α)⁻¹ = J at * <;> grind
  · rintro ⟨k, rfl, rfl⟩ c
    match c with | 0 | 1 | 2 => simp [Res]; grind
/-- and then the residue is -2k|u|² times the normal -/
theorem res_nor (u1 u2 : Co α) (k : α) (c : Fin 3) : Res u1 u2 (real (-k) * conj u2) (real k * conj u1) c = real (-2 * k * nor u1 u2 c) := by
  match c with | 0 | 1 | 2 => apply ext <;> simp [Res, nor, nsq] <;> grind
end Hand
