/- The same operations written with the primitive functions on numbers, which Lean's core evaluates faster. Each is equal to the one in Mdl.lean. -/
import Mdl
namespace Cert
def H2 : Nat := L2.H
def LM2 : Nat := L2.LM
def K2 : Nat := L2.K
def KH2 : Nat := L2.KH
def kb2 : Int := (L2.kb : Nat)
def nk2 : Nat := L2.nk
def BM : Nat := 2 ^ 128 - 1
def E40 : Nat := 2 ^ 40
@[reducible] def absQ (H LM T N : Nat) : Nat := Nat.sub (Nat.add (Nat.land T LM) N) (Nat.mul 2 (Nat.land T (Nat.sub N (Nat.shiftRight N 114))))
@[reducible] def nrA (KH K : Nat) (kb : Int) (nk e T A k : Nat) : F :=
  ⟨Int.sub (Int.ofNat (Nat.shiftRight (Nat.land T KH) 40)) kb, Nat.add (Nat.div k E40) nk, Nat.add (Nat.add (Nat.div (Nat.add e (Nat.sub (Nat.mod A BM) k)) E40) 1) nk⟩
@[reducible] def nrB (KH K : Nat) (kb : Int) (nk e T A : Nat) : F := nrA KH K kb nk e T A (Nat.mod (Nat.land A K) BM)
@[reducible] def nrC (H LM KH K : Nat) (kb : Int) (nk e T : Nat) : F := nrB KH K kb nk e T (absQ H LM T (Nat.sub H (Nat.land T H)))
def norm2 (c : Int) (e : Nat) : F := nrC H2 LM2 KH2 K2 kb2 nk2 e (Int.toNat (Int.add c (Int.ofNat H2)))
theorem norm2_eq (c : Int) (e : Nat) : norm2 c e = norm L2 c e := rfl
def E114 : Nat := 2 ^ 114
@[reducible] def mmp (a b : F) : Nat := Nat.mul (Nat.succ a.m) (Nat.succ b.m)
@[reducible] def eep (a b : F) : Nat := Nat.add (Nat.add (Nat.mul a.m b.e) (Nat.mul b.m a.e)) (Nat.mul a.e b.e)
def q1 (a0 b0 : F) : F := bif Nat.blt (mmp a0 b0) E114 then norm2 (Int.mul a0.c b0.c) (eep a0 b0) else bad
theorem q1_eq (a0 b0 : F) : q1 a0 b0 = sop L2 [(a0, b0)] := by
  unfold q1 sop; rw [norm2_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
def q2 (a0 b0 a1 b1 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (mmp a1 b1)) E114 then norm2 (Int.add (Int.mul a0.c b0.c) (Int.mul a1.c b1.c)) (Nat.add (eep a0 b0) (eep a1 b1)) else bad
theorem q2_eq (a0 b0 a1 b1 : F) : q2 a0 b0 a1 b1 = sop L2 [(a0, b0), (a1, b1)] := by
  unfold q2 sop; rw [norm2_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
def q3 (a0 b0 a1 b1 a2 b2 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (mmp a2 b2))) E114 then norm2 (Int.add (Int.mul a0.c b0.c) (Int.add (Int.mul a1.c b1.c) (Int.mul a2.c b2.c))) (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (eep a2 b2))) else bad
theorem q3_eq (a0 b0 a1 b1 a2 b2 : F) : q3 a0 b0 a1 b1 a2 b2 = sop L2 [(a0, b0), (a1, b1), (a2, b2)] := by
  unfold q3 sop; rw [norm2_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
def q4 (a0 b0 a1 b1 a2 b2 a3 b3 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (Nat.add (mmp a2 b2) (mmp a3 b3)))) E114 then norm2 (Int.add (Int.mul a0.c b0.c) (Int.add (Int.mul a1.c b1.c) (Int.add (Int.mul a2.c b2.c) (Int.mul a3.c b3.c)))) (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (Nat.add (eep a2 b2) (eep a3 b3)))) else bad
theorem q4_eq (a0 b0 a1 b1 a2 b2 a3 b3 : F) : q4 a0 b0 a1 b1 a2 b2 a3 b3 = sop L2 [(a0, b0), (a1, b1), (a2, b2), (a3, b3)] := by
  unfold q4 sop; rw [norm2_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
def q5 (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (Nat.add (mmp a2 b2) (Nat.add (mmp a3 b3) (mmp a4 b4))))) E114 then norm2 (Int.add (Int.mul a0.c b0.c) (Int.add (Int.mul a1.c b1.c) (Int.add (Int.mul a2.c b2.c) (Int.add (Int.mul a3.c b3.c) (Int.mul a4.c b4.c))))) (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (Nat.add (eep a2 b2) (Nat.add (eep a3 b3) (eep a4 b4))))) else bad
theorem q5_eq (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : F) : q5 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 = sop L2 [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4)] := by
  unfold q5 sop; rw [norm2_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
def q6 (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (Nat.add (mmp a2 b2) (Nat.add (mmp a3 b3) (Nat.add (mmp a4 b4) (mmp a5 b5)))))) E114 then norm2 (Int.add (Int.mul a0.c b0.c) (Int.add (Int.mul a1.c b1.c) (Int.add (Int.mul a2.c b2.c) (Int.add (Int.mul a3.c b3.c) (Int.add (Int.mul a4.c b4.c) (Int.mul a5.c b5.c)))))) (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (Nat.add (eep a2 b2) (Nat.add (eep a3 b3) (Nat.add (eep a4 b4) (eep a5 b5)))))) else bad
theorem q6_eq (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : F) : q6 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 = sop L2 [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5)] := by
  unfold q6 sop; rw [norm2_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
def q7 (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (Nat.add (mmp a2 b2) (Nat.add (mmp a3 b3) (Nat.add (mmp a4 b4) (Nat.add (mmp a5 b5) (mmp a6 b6))))))) E114 then norm2 (Int.add (Int.mul a0.c b0.c) (Int.add (Int.mul a1.c b1.c) (Int.add (Int.mul a2.c b2.c) (Int.add (Int.mul a3.c b3.c) (Int.add (Int.mul a4.c b4.c) (Int.add (Int.mul a5.c b5.c) (Int.mul a6.c b6.c))))))) (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (Nat.add (eep a2 b2) (Nat.add (eep a3 b3) (Nat.add (eep a4 b4) (Nat.add (eep a5 b5) (eep a6 b6))))))) else bad
theorem q7_eq (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : F) : q7 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 = sop L2 [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5), (a6, b6)] := by
  unfold q7 sop; rw [norm2_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
def q8 (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (Nat.add (mmp a2 b2) (Nat.add (mmp a3 b3) (Nat.add (mmp a4 b4) (Nat.add (mmp a5 b5) (Nat.add (mmp a6 b6) (mmp a7 b7)))))))) E114 then norm2 (Int.add (Int.mul a0.c b0.c) (Int.add (Int.mul a1.c b1.c) (Int.add (Int.mul a2.c b2.c) (Int.add (Int.mul a3.c b3.c) (Int.add (Int.mul a4.c b4.c) (Int.add (Int.mul a5.c b5.c) (Int.add (Int.mul a6.c b6.c) (Int.mul a7.c b7.c)))))))) (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (Nat.add (eep a2 b2) (Nat.add (eep a3 b3) (Nat.add (eep a4 b4) (Nat.add (eep a5 b5) (Nat.add (eep a6 b6) (eep a7 b7)))))))) else bad
theorem q8_eq (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : F) : q8 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 = sop L2 [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5), (a6, b6), (a7, b7)] := by
  unfold q8 sop; rw [norm2_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
def H3 : Nat := L3.H
def LM3 : Nat := L3.LM
def K3 : Nat := L3.K
def KH3 : Nat := L3.KH
def kb3 : Int := (L3.kb : Nat)
def nk3 : Nat := L3.nk
def norm3 (c : Int) (e : Nat) : F := nrC H3 LM3 KH3 K3 kb3 nk3 e (Int.toNat (Int.add c (Int.ofNat H3)))
theorem norm3_eq (c : Int) (e : Nat) : norm3 c e = norm L3 c e := rfl
def t1 (a0 b0 : F) : F := bif Nat.blt (mmp a0 b0) E114 then norm3 (Int.mul a0.c b0.c) (eep a0 b0) else bad
theorem t1_eq (a0 b0 : F) : t1 a0 b0 = sop L3 [(a0, b0)] := by
  unfold t1 sop; rw [norm3_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
def t2 (a0 b0 a1 b1 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (mmp a1 b1)) E114 then norm3 (Int.add (Int.mul a0.c b0.c) (Int.mul a1.c b1.c)) (Nat.add (eep a0 b0) (eep a1 b1)) else bad
theorem t2_eq (a0 b0 a1 b1 : F) : t2 a0 b0 a1 b1 = sop L3 [(a0, b0), (a1, b1)] := by
  unfold t2 sop; rw [norm3_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
def t3 (a0 b0 a1 b1 a2 b2 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (mmp a2 b2))) E114 then norm3 (Int.add (Int.mul a0.c b0.c) (Int.add (Int.mul a1.c b1.c) (Int.mul a2.c b2.c))) (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (eep a2 b2))) else bad
theorem t3_eq (a0 b0 a1 b1 a2 b2 : F) : t3 a0 b0 a1 b1 a2 b2 = sop L3 [(a0, b0), (a1, b1), (a2, b2)] := by
  unfold t3 sop; rw [norm3_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
def t4 (a0 b0 a1 b1 a2 b2 a3 b3 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (Nat.add (mmp a2 b2) (mmp a3 b3)))) E114 then norm3 (Int.add (Int.mul a0.c b0.c) (Int.add (Int.mul a1.c b1.c) (Int.add (Int.mul a2.c b2.c) (Int.mul a3.c b3.c)))) (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (Nat.add (eep a2 b2) (eep a3 b3)))) else bad
theorem t4_eq (a0 b0 a1 b1 a2 b2 a3 b3 : F) : t4 a0 b0 a1 b1 a2 b2 a3 b3 = sop L3 [(a0, b0), (a1, b1), (a2, b2), (a3, b3)] := by
  unfold t4 sop; rw [norm3_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
def t5 (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (Nat.add (mmp a2 b2) (Nat.add (mmp a3 b3) (mmp a4 b4))))) E114 then norm3 (Int.add (Int.mul a0.c b0.c) (Int.add (Int.mul a1.c b1.c) (Int.add (Int.mul a2.c b2.c) (Int.add (Int.mul a3.c b3.c) (Int.mul a4.c b4.c))))) (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (Nat.add (eep a2 b2) (Nat.add (eep a3 b3) (eep a4 b4))))) else bad
theorem t5_eq (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : F) : t5 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 = sop L3 [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4)] := by
  unfold t5 sop; rw [norm3_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
def t6 (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (Nat.add (mmp a2 b2) (Nat.add (mmp a3 b3) (Nat.add (mmp a4 b4) (mmp a5 b5)))))) E114 then norm3 (Int.add (Int.mul a0.c b0.c) (Int.add (Int.mul a1.c b1.c) (Int.add (Int.mul a2.c b2.c) (Int.add (Int.mul a3.c b3.c) (Int.add (Int.mul a4.c b4.c) (Int.mul a5.c b5.c)))))) (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (Nat.add (eep a2 b2) (Nat.add (eep a3 b3) (Nat.add (eep a4 b4) (eep a5 b5)))))) else bad
theorem t6_eq (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : F) : t6 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 = sop L3 [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5)] := by
  unfold t6 sop; rw [norm3_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
def t7 (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (Nat.add (mmp a2 b2) (Nat.add (mmp a3 b3) (Nat.add (mmp a4 b4) (Nat.add (mmp a5 b5) (mmp a6 b6))))))) E114 then norm3 (Int.add (Int.mul a0.c b0.c) (Int.add (Int.mul a1.c b1.c) (Int.add (Int.mul a2.c b2.c) (Int.add (Int.mul a3.c b3.c) (Int.add (Int.mul a4.c b4.c) (Int.add (Int.mul a5.c b5.c) (Int.mul a6.c b6.c))))))) (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (Nat.add (eep a2 b2) (Nat.add (eep a3 b3) (Nat.add (eep a4 b4) (Nat.add (eep a5 b5) (eep a6 b6))))))) else bad
theorem t7_eq (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : F) : t7 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 = sop L3 [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5), (a6, b6)] := by
  unfold t7 sop; rw [norm3_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
def t8 (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : F) : F := bif Nat.blt (Nat.add (mmp a0 b0) (Nat.add (mmp a1 b1) (Nat.add (mmp a2 b2) (Nat.add (mmp a3 b3) (Nat.add (mmp a4 b4) (Nat.add (mmp a5 b5) (Nat.add (mmp a6 b6) (mmp a7 b7)))))))) E114 then norm3 (Int.add (Int.mul a0.c b0.c) (Int.add (Int.mul a1.c b1.c) (Int.add (Int.mul a2.c b2.c) (Int.add (Int.mul a3.c b3.c) (Int.add (Int.mul a4.c b4.c) (Int.add (Int.mul a5.c b5.c) (Int.add (Int.mul a6.c b6.c) (Int.mul a7.c b7.c)))))))) (Nat.add (eep a0 b0) (Nat.add (eep a1 b1) (Nat.add (eep a2 b2) (Nat.add (eep a3 b3) (Nat.add (eep a4 b4) (Nat.add (eep a5 b5) (Nat.add (eep a6 b6) (eep a7 b7)))))))) else bad
theorem t8_eq (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : F) : t8 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 = sop L3 [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5), (a6, b6), (a7, b7)] := by
  unfold t8 sop; rw [norm3_eq]; simp only [sc_, sm_, se_, Int.add_zero, Nat.add_zero]; rfl
end Cert
