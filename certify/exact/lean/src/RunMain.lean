/- Compiled program: `asm plan.txt main.txt` runs the verified `checkText`; `arith` compares models with ./cert arith. -/
import Assemble
open Cert
def dec4 (x : Rat) : String :=     -- rounded up, display only
  let v := (x * 10000).ceil; (if v < 0 then "-" else "") ++ toString (v.natAbs / 10000) ++ "." ++ ((toString (10000 + v.natAbs % 10000)).drop 1).toString
def showT (t : T) : String :=
  String.intercalate " " ([toString (t.c.length - 1), toString t.s, toString t.e] ++ t.c.flatten.map toString)
def rowsOf : Nat → Nat → List Int → Poly × List Int
  | 0, _, r => ([], r)
  | n + 1, d, r => let (p, q) := rowsOf n (d + 1) (r.drop (d + 1)); (r.take (d + 1) :: p, q)
/- the untrusted guess of tm.rs, ported only so that `inverse` can be compared end to end -/
def strip (t : T) : T := { t with e := 0 }
def cut (t : T) (d : Nat) : T := ⟨t.c.take (d + 1), 0, t.s⟩
def guessInv (f : T) (n : Nat) : Option T := Id.run do
  let c := (f.c.headD []).headD 0
  if c = 0 then return none
  let mut q := T.cst (max (-(2 ^ 54)) (min (2 ^ 54) ((2 ^ 100 : Int).tdiv c))) (100 - f.s)
  if c.natAbs < 2 ^ 46 then q := T.cst ((2 ^ 54 : Int).tdiv c) (54 - f.s)
  let mut d := 1
  for _ in [0:20] do
    q := strip (q.mul (strip ((T.cst 2 0).sub ((cut f d).mul q d))) d)
    if d ≥ n then break
    d := min (2 * d) n
  return some q
partial def arith : IO Unit := do
  let l ← (← IO.getStdin).getLine
  if l == "" then return
  let v := (words l.trimAscii.toString).filterMap String.toInt?
  match v with
  | op :: n :: da :: db :: sa :: ea :: r =>
    let (pa, r) := rowsOf (da.toNat + 1) 0 r
    match r with
    | sb :: eb :: r =>
      let (pb, r) := rowsOf (db.toNat + 1) 0 r
      let a : T := ⟨pa, ea, sa⟩; let b : T := ⟨pb, eb, sb⟩
      let x := r.getD 0 0; let y := r.getD 1 0
      let out := match op with
        | 0 => some (a.mul b n.toNat) | 1 => some (a.add b) | 2 => some (a.sub b) | 3 => some (a.scale x y)
        | 4 => (guessInv a n.toNat).bind (inverseFrom a · n.toNat)
        | 6 => some (a.widen x y) | _ => none
      IO.println (match out with | none => "none" | some t => showT t)
    | _ => IO.println "bad"
  | _ => IO.println "bad"
  arith
def main (args : List String) : IO UInt32 := do
  match args with
  | ["arith"] => arith; return 0
  | [p, m] =>
    let p ← IO.FS.readFile p; let m ← IO.FS.readFile m
    match planOf p, jobsOf m with
    | some pl, some js =>
      match resolve js pl with
      | none => IO.println "missing job"
      | some ps => for (j, h) in slopePairs ps do
          let us := jobUbs j h piLo piHi
          let w := us.foldl max (us.headD 0)
          let w := if j.c == 0 then w else w / h
          IO.println s!"[{dec4 (max (j.c - h) 0)},{dec4 (j.c + h)}] sup <= {dec4 w}"
    | _, _ => IO.println "parse error"
    let ok := checkText p m
    IO.println s!"checkText = {ok}"
    return if ok then 0 else 1
  | _ => return 2
