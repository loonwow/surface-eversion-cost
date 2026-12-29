/- Machine words: Int64 operations as integers. -/
import Fast
open Lean Std
namespace Cert
abbrev z (x : Int64) : Int := x.toInt
theorem dec_enc (y : Int64) : dec (enc y) = y := by
  unfold dec enc
  have : ((y + bias).toUInt64.toNat).toUInt64 = (y + bias).toUInt64 := UInt64.ofNat_toNat
  rw [this, Int64.toInt64_toUInt64]
  exact Int64.add_sub_cancel y bias
theorem z_range (x : Int64) : -2 ^ 63 ≤ z x ∧ z x < 2 ^ 63 := ⟨x.le_toInt, x.toInt_lt⟩
theorem bmod_id {n : Int} (h : -2 ^ 63 ≤ n) (h' : n < 2 ^ 63) : n.bmod (2 ^ 64) = n := by
  apply Int.bmod_eq_of_le <;> omega
theorem bm (n : Int) : n.bmod (2 ^ 64) % 2 ^ 64 = n % 2 ^ 64 := by unfold Int.bmod; simp only []; split <;> omega
theorem z_add {x y : Int64} (h : -2 ^ 63 ≤ z x + z y) (h' : z x + z y < 2 ^ 63) : z (x + y) = z x + z y := by
  unfold z; rw [Int64.toInt_add]; exact bmod_id h h'
theorem z_sub {x y : Int64} (h : -2 ^ 63 ≤ z x - z y) (h' : z x - z y < 2 ^ 63) : z (x - y) = z x - z y := by
  unfold z; rw [Int64.toInt_sub]; exact bmod_id h h'
theorem z_mul {x y : Int64} (h : -2 ^ 63 ≤ z x * z y) (h' : z x * z y < 2 ^ 63) : z (x * y) = z x * z y := by
  unfold z; rw [Int64.toInt_mul]; exact bmod_id h h'
theorem z_ofInt {n : Int} (h : n.natAbs < 2 ^ 62) : z (Int64.ofInt n) = n :=
  Int64.toInt_ofInt_of_le (by omega) (by omega)
theorem z_ofNat {n : Nat} (h : n < 2 ^ 63) : z (Int64.ofNat n) = n := by
  exact Int64.toInt_ofNat_of_lt h
theorem z_abs (x : Int64) : abs64 x = (z x).natAbs := by
  unfold abs64 z
  have h1 := x.le_toInt; have h2 := x.toInt_lt
  have key : ∀ y : Int64, y.toUInt64.toNat = (y.toInt % 2 ^ 64).toNat := by
    intro y
    show y.toBitVec.toNat = (y.toBitVec.toInt % 2 ^ 64).toNat
    rw [BitVec.toInt_eq_toNat_bmod, bm]
    have := y.toBitVec.isLt; omega
  rw [key, key, Int64.toInt_neg]
  have hz : ((0 : Int64)).toInt = 0 := rfl
  split
  · rename_i h; rw [Int64.lt_iff_toInt_lt, hz] at h
    rw [bm]
    show ((-x.toInt) % (2 ^ 64)).toNat = _
    omega
  · rename_i h; rw [Int64.lt_iff_toInt_lt, hz] at h; omega
theorem smod64 {k : Nat} (hk : k < 63) : ((Int64.ofNat k).toBitVec.smod 64).toNat = k := by
  have e : (Int64.ofNat k).toBitVec = BitVec.ofNat 64 k := rfl
  rw [e]
  have : ((BitVec.ofNat 64 k).smod 64).toInt = k := by
    rw [BitVec.toInt_smod]
    have h1 : (BitVec.ofNat 64 k).toInt = k := by rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact bmod_id (by omega) (by omega)
    have h2 : (64 : BitVec 64).toInt = 64 := by decide
    rw [h1, h2]; rw [Int.fmod_eq_emod_of_nonneg _ (by decide)]; omega
  have h3 := BitVec.toInt_eq_toNat_bmod ((BitVec.ofNat 64 k).smod 64)
  rw [this] at h3
  have h4 := ((BitVec.ofNat 64 k).smod 64).isLt
  rw [BitVec.toInt_eq_toNat_cond] at this
  split at this <;> omega
theorem z_shr (x : Int64) {k : Nat} (hk : k < 63) : z (x >>> Int64.ofNat k) = z x / 2 ^ k := by
  unfold z
  show (x.toBitVec.sshiftRight' ((Int64.ofNat k).toBitVec.smod 64)).toInt = _
  rw [BitVec.sshiftRight', smod64 hk, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; norm_cast
theorem z_shl (x : Int64) {k : Nat} (hk : k < 63) : z (x <<< Int64.ofNat k) = (z x * 2 ^ k).bmod (2 ^ 64) := by
  unfold z
  show (x.toBitVec <<< ((Int64.ofNat k).toBitVec.smod 64)).toInt = _
  rw [BitVec.shiftLeft_eq', smod64 hk, BitVec.toInt_shiftLeft, Nat.shiftLeft_eq]
  have e : (x.toInt * 2 ^ k : Int) = (((x.toBitVec.toNat : Int)).bmod (2 ^ 64)) * 2 ^ k := by
    show x.toBitVec.toInt * _ = _; rw [BitVec.toInt_eq_toNat_bmod]
  rw [e, Int.bmod_mul_bmod]; congr 1
theorem z_and (x : Int64) : z (x &&& 262143) = z x % 2 ^ 18 := by
  have h : (x &&& 262143).toBitVec = BitVec.ofInt 64 (z x % 2 ^ 18) := by
    show x.toBitVec &&& (262143 : Int64).toBitVec = _
    have e : (262143 : Int64).toBitVec = BitVec.ofNat 64 (2 ^ 18 - 1) := rfl
    apply BitVec.eq_of_toNat_eq
    rw [e, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 2 ^ 18 - 1 < 2 ^ 64), Nat.and_two_pow_sub_one_eq_mod]
    rw [BitVec.toNat_ofInt]; unfold z
    show _ = ((x.toBitVec.toInt % 2 ^ 18) % ((2 ^ 64 : Nat) : Int)).toNat
    rw [BitVec.toInt_eq_toNat_cond]
    have := x.toBitVec.isLt
    split <;> omega
  show (x &&& 262143).toBitVec.toInt = _
  rw [h, BitVec.toInt_ofInt]; exact bmod_id (by omega) (by omega)
/-- m18: |x|,|y| ≤ 2^37 -/
theorem z_m18 {x y : Int64} (hx : (z x).natAbs ≤ 2 ^ 37) (hy : (z y).natAbs ≤ 2 ^ 37) :
    0 ≤ z x * z y - z (m18 x y) * 2 ^ 18 ∧ z x * z y - z (m18 x y) * 2 ^ 18 < 2 ^ 18 ∧ (z (m18 x y)).natAbs ≤ 2 ^ 57 := by
  have a1 := z_shr x (k := 18) (by decide)
  have a2 := z_and x
  have e18 : (Int64.ofNat 18) = (18 : Int64) := rfl
  rw [e18] at a1
  have hd := Int.mul_ediv_add_emod (z x) (2 ^ 18)
  have hr0 := Int.emod_nonneg (z x) (b := 2 ^ 18) (by decide)
  have hr1 := Int.emod_lt_of_pos (z x) (b := 2 ^ 18) (by decide)
  unfold m18
  generalize x >>> 18 = hi at *
  generalize x &&& 262143 = lo at *
  have bnd : ∀ a b A : Int, a.natAbs ≤ A.toNat → b.natAbs ≤ 2 ^ 37 → (a * b).natAbs ≤ A.toNat * 2 ^ 37 := by
    intro a b A h1 h2; rw [Int.natAbs_mul]; exact Nat.mul_le_mul h1 h2
  have b1 := bnd (z hi) (z y) (2 ^ 19) (by omega) hy
  have b2 := bnd (z lo) (z y) (2 ^ 18) (by omega) hy
  have c1 : (2 ^ 19 : Int).toNat = 2 ^ 19 := by decide
  have c2 : (2 ^ 18 : Int).toNat = 2 ^ 18 := by decide
  rw [c1] at b1; rw [c2] at b2
  have m1 : z (hi * y) = z hi * z y := z_mul (by omega) (by omega)
  have m2 : z (lo * y) = z lo * z y := z_mul (by omega) (by omega)
  have m3 := z_shr (lo * y) (k := 18) (by decide)
  rw [e18, m2] at m3
  have m4 : z (hi * y + (lo * y) >>> 18) = z hi * z y + z lo * z y / 2 ^ 18 := by
    rw [z_add, m1, m3] <;> rw [m1, m3] <;> omega
  rw [m4]
  have e : z x * z y = z hi * z y * 2 ^ 18 + z lo * z y := by
    rw [← hd, a1, a2, Int.add_mul, Int.mul_comm (2 ^ 18) (z x / 2 ^ 18), Int.mul_right_comm]
  rw [e]
  generalize z hi * z y = A at *
  generalize z lo * z y = B at *
  refine ⟨by omega, by omega, by omega⟩
end Cert
