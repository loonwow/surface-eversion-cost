/- Not trusted. `join_patches` adds up the groups of patches; the kernel checks each step. -/
import Fill
import Path
open Lean Elab Command
namespace Cert.Fill
def acc (c R : Expr) : Expr := mkApp3 (mkConst ``AccR) st c R
unsafe def resOfU (e : Expr) : CommandElabM Res := liftTermElabM <| Meta.evalExpr Res (mkConst ``Res) e
@[implemented_by resOfU] opaque resOf (e : Expr) : CommandElabM Res
partial def join (p : Pl) (n : Name) : CommandElabM (Name × Expr × Res) := do
  match p with
  | .grp i =>
    let some t := (← getEnv).find? (nm i) | throwError "group {i} is missing"
    let e := t.type.getArg! 1; let R := e.appArg!; let r := e.appFn!.appArg!   -- Res.beq (runU stretches u c) R = true
    let a := nm i ++ `ok
    add a (acc r.appArg! R) (mkApp5 (mkConst ``AccR.run) st r.appFn!.appArg! r.appArg! R (mkConst (nm i)))
    return (a, R, ← resOf R)
  | .cut d c a b =>
    let (a, A, ra) ← join a (n ++ `a); let (b, B, rb) ← join b (n ++ `b)
    let r := zipA ra rb; let R := toExpr r
    add n (acc (toExpr c) R) (mkAppN (mkConst ``AccR.cut) #[st, toExpr c, A, B, R, toExpr d, mkConst a, mkConst b, yes]); return (n, R, r)
  | .mrg c a b =>
    let (a, A, ra) ← join a (n ++ `a); let (b, B, rb) ← join b (n ++ `b)
    let r := Cert.mrg ra rb; let R := toExpr r
    add n (acc (toExpr c) R) (mkAppN (mkConst ``AccR.mrg) #[st, toExpr c, A, B, R, mkConst a, mkConst b, yes]); return (n, R, r)
elab "join_patches" : command => do
  let mut k := 0
  for p in all.1 do
    discard <| join p ((`Cert.piece).appendIndexAfter k); k := k + 1
end Cert.Fill
