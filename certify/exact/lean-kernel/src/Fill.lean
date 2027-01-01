/- Not trusted. Writes down the claims for the groups of patches: it works out the numbers with ordinary code, and Lean's kernel then checks each claim.
   `patches k of n` does the k-th of n parts, so that several parts can run at the same time. -/
import Lean
import Program
import Data
open Lean Elab Command
namespace Cert.Fill
deriving instance ToExpr for Out
deriving instance ToExpr for Cell
deriving instance ToExpr for U
/-- a subdivision -/
inductive Tr
  | l
  | x (a b : Tr)
  | y (a b : Tr)
deriving Inhabited
instance : Inhabited U := ⟨.e⟩
/-- stretches with their subdivisions at one patch -/
abbrev S := List (Nat × Tr)
/-- one letter for each stretch, see `cuts` -/
partial def letters (n : Nat) : List Char → List Char × List Char
  | a :: s =>
    if n = 0 then ([], a :: s) else
    let d := s.takeWhile Char.isDigit
    if d.isEmpty then (List.replicate n a, s) else
    let k := (String.ofList d).toNat!
    let (r, t) := letters (n - k) (s.drop d.length)
    (List.replicate k a ++ r, t)
  | [] => ([], [])
/-- reads the subdivisions of the stretches in J -/
partial def rd (J : List Nat) (s : List Char) : S × List Char := Id.run do
  let (w, s) := letters J.length s
  let sub := fun (c : Char) => (J.zip w).filterMap fun (j, a) => if a = c then some j else none
  let mut s := s
  let mut r : S := (sub 'l').map (·, .l)
  for (c, f) in [('x', Tr.x), ('y', Tr.y)] do
    let K := sub c
    unless K.isEmpty do
      let (a, t) := rd K s
      let (b, t) := rd K t
      s := t
      r := r ++ (a.zip b).map fun ((j, p), (_, q)) => (j, f p q)
  return (r.mergeSort (fun a b => a.1 ≤ b.1), s)
def here (s : S) : List Nat := s.filterMap fun | (j, .l) => some j | _ => none
def xs (s : S) : S × S := (s.filterMap fun | (j, .x a _) => some (j, a) | _ => none, s.filterMap fun | (j, .x _ b) => some (j, b) | _ => none)
def ys (s : S) : S × S := (s.filterMap fun | (j, .y a _) => some (j, a) | _ => none, s.filterMap fun | (j, .y _ b) => some (j, b) | _ => none)
partial def toU (s : S) : U :=
  if s.isEmpty then .e else
  let L := here s; let x := xs s; let y := ys s
  let r := if y.1.isEmpty then .e else .y (toU y.1) (toU y.2) .e
  let r := if x.1.isEmpty then r else .x (toU x.1) (toU x.2) r
  if L.isEmpty then r else .l L r
/-- guessed time in units of 1/100 s: 11 for the shape of the patch, 13 for each stretch with a slope, 24 with a second derivative -/
partial def cost (s : S) : Nat :=
  if s.isEmpty then 0 else
  let L := here s; let x := xs s; let y := ys s
  (if L.isEmpty then 0 else L.foldl (fun a j => a + if (stretches.getD j ⟨0, 0, 0⟩).i < 2 then 13 else 24) 11) + cost x.1 + cost x.2 + cost y.1 + cost y.2
/-- how the groups are joined -/
inductive Pl
  | grp (n : Nat)
  | cut (d : Bool) (c : Cell) (a b : Pl)
  | mrg (c : Cell) (a b : Pl)
deriving Inhabited
def cap : Nat := 200
partial def plan (c : Cell) (s : S) : StateM (Array (Cell × S × Nat)) Pl := do
  let w := cost s
  let L := here s; let x := xs s; let y := ys s
  if w ≤ cap || s.length = L.length then modifyGet fun g => (.grp g.size, g.push (c, s, w)) else
  let mut l : List Pl := []
  unless L.isEmpty do l := (← plan c (L.map (·, .l))) :: l
  unless x.1.isEmpty do l := .cut false c (← plan (split c false).1 x.1) (← plan (split c false).2 x.2) :: l
  unless y.1.isEmpty do l := .cut true c (← plan (split c true).1 y.1) (← plan (split c true).2 y.2) :: l
  match l with
  | a :: r => return r.foldl (.mrg c) a
  | [] => return .grp 0
def all : List Pl × Array (Cell × S × Nat) :=
  (((List.range 4).zip cuts).mapM fun (p : Nat × String) => plan (roots.getD p.1 default) (rd (List.range stretches.length) p.2.toList).1).run #[]
def st : Expr := mkConst ``stretches
def add (n : Name) (t v : Expr) : CommandElabM Unit := liftCoreM <| addDecl (.thmDecl { name := n, levelParams := [], type := t, value := v })
def yes : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
def nm (n : Nat) : Name := (`Cert.group).appendIndexAfter n
elab "patches " k:num " of " n:num : command => do
  let g := all.2
  let tot := g.foldl (fun a x => a + x.2.2) 0
  let mut w := 0
  for i in [0:g.size] do
    let (c, s, v) := g[i]!
    if w * n.getNat / tot + 1 = k.getNat then
      let u := toU s
      let R := toExpr (runU stretches u c)
      let c := toExpr c
      add (nm i) (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp2 (mkConst ``Res.beq) (mkApp3 (mkConst ``runU) st (toExpr u) c) R) (mkConst ``Bool.true)) yes
    w := w + v
end Cert.Fill
