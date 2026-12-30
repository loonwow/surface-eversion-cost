/- Lists the operations that `native_decide` trusts beyond the kernel: every definition reachable from the checker whose compiled code
   is not generated from its Lean definition. Needs the .olean files of src/ in LEAN_PATH. Output summarised in TRUST.md. -/
import Lean
import Statement2
open Lean Meta
partial def reach (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: r => if seen.contains n then reach env r seen else
    match env.find? n with
    | none => reach env r seen
    | some c =>
      let us := match c with
        | .thmInfo _ => #[]
        | _ => (match c.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
      reach env (us.toList ++ r) (seen.insert n)
run_meta do
  let env ← getEnv
  let s := reach env [``Cert.checkOne, ``Cert.checkLine, ``Cert.checkAll, ``instDecidableEqBool] {}
  let mut ex := #[]; let mut im := #[]; let mut op := #[]; let mut n : Nat := 0; let mut cs : Array (Name × Name) := #[]
  for c in s.toList do
    n := n+1
    if isExtern env c then ex := ex.push c
    if let some i := Compiler.getImplementedBy? env c then im := im.push (c, i)
    match env.find? c with | some (.opaqueInfo _) => op := op.push c | some (.axiomInfo _) => op := op.push c | _ => pure ()
    if let some e := (Compiler.CSimp.ext.getState env).map.find? c then cs := cs.push (c, e.toDeclName)
  logInfo m!"{n} definitions reachable\nEXTERN {ex.qsort Name.lt}\nIMPLEMENTED_BY {im}\nCSIMP {cs}\nOPAQUE/AXIOM {op}"
