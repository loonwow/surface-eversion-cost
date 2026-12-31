/- Taylor models with all coefficients packed into one whole number, and the operations on them (definitions only).
   A model (c, m, e) stands for the functions f with |2^40 f - Σ a_i w_i| ≤ e, where c = Σ a_i 2^(128 i), Σ|a_i| ≤ m and w_i is the
   monomial u^(i mod 13) v^(i/13 mod 13) σ^(i/169). -/
namespace Cert
structure F where
  c : Int
  m : Nat
  e : Nat
deriving Inhabited
/-- which slots are kept; n = number of slots of a product -/
structure Lv where
  n : Nat
  nk : Nat            -- number of kept slots
  ones : Nat          -- 1 in every slot
  ko : Nat            -- 1 in every kept slot
/-- 1 in each of n slots of w bits -/
def rep (w n : Nat) : Nat := (2 ^ (w * n) - 1) / (2 ^ w - 1)
/-- total degree ≤ 6 in u, v -/
def ko1 : Nat := rep 128 7 + (rep 128 6 <<< 1664) + (rep 128 5 <<< 3328) + (rep 128 4 <<< 4992) + (rep 128 3 <<< 6656) + (rep 128 2 <<< 8320) + (1 <<< 9984)
def L2 : Lv := ⟨169, 28, rep 128 169, ko1⟩
def L3 : Lv := ⟨1521, 140, rep 128 1521, ko1 * rep 21632 5⟩
def Lv.H (l : Lv) : Nat := l.ones <<< 114
def Lv.LM (l : Lv) : Nat := l.ones * (2 ^ 114 - 1)
def Lv.K (l : Lv) : Nat := l.ko * (2 ^ 128 - 1)
def Lv.KH (l : Lv) : Nat := l.ko * (2 ^ 128 - 2 ^ 40)
def Lv.kb (l : Lv) : Nat := l.ko <<< 74
/-- Σ|a_i| packed: T has the slots a_i + 2^114 -/
def absP (l : Lv) (T : Nat) : Nat :=
  let N := l.H - (T &&& l.H)
  (T &&& l.LM) + N - 2 * (T &&& (N - N >>> 114))
/-- from units of 2^-80 to units of 2^-40; slots that are not kept and roundings go into the error -/
def norm (l : Lv) (c : Int) (e : Nat) : F :=
  let T := (c + l.H).toNat
  let A := absP l T
  let k := (A &&& l.K) % (2 ^ 128 - 1)
  ⟨(((T &&& l.KH) >>> 40 : Nat) : Int) - (l.kb : Nat), k / 2 ^ 40 + l.nk, (e + (A % (2 ^ 128 - 1) - k)) / 2 ^ 40 + 1 + l.nk⟩
/-- a model that says nothing -/
def bad : F := ⟨0, 2 ^ 114, 0⟩
/-- sums of products -/
def sc_ : List (F × F) → Int
  | [] => 0
  | p :: l => p.1.c * p.2.c + sc_ l
def sm_ : List (F × F) → Nat
  | [] => 0
  | p :: l => (p.1.m + 1) * (p.2.m + 1) + sm_ l
def se_ : List (F × F) → Nat
  | [] => 0
  | p :: l => p.1.m * p.2.e + p.2.m * p.1.e + p.1.e * p.2.e + se_ l
def sop (l : Lv) (ps : List (F × F)) : F := bif Nat.blt (sm_ ps) (2 ^ 114) then norm l (sc_ ps) (se_ ps) else bad
def F.add (a b : F) : F := ⟨Int.add a.c b.c, Nat.add a.m b.m, Nat.add a.e b.e⟩
def F.sub (a b : F) : F := ⟨Int.sub a.c b.c, Nat.add a.m b.m, Nat.add a.e b.e⟩
def F.neg (a : F) : F := ⟨Int.neg a.c, a.m, a.e⟩
/-- whole multiple -/
def F.zm (a : F) (k : Int) : F := ⟨Int.mul a.c k, Nat.mul a.m k.natAbs, Nat.mul a.e k.natAbs⟩
/-- n 2^-j for 0 ≤ j ≤ 40 -/
def F.cst (n j : Int) : F := bif decide (0 ≤ j) && decide (j ≤ 40) then ⟨n * 2 ^ (40 - j).toNat, n.natAbs * 2 ^ (40 - j).toNat, 0⟩ else bad
end Cert
