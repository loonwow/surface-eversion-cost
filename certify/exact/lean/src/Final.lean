/- METHOD part C on the actual output of the program (data/main.txt), evaluated by Lean's kernel (`decide +kernel`, no native code). -/
import Data
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
deriving instance DecidableEq for Cert.Job
namespace Cert
/-- the literals of Data.lean are the contents of the two files (evaluated at build time, not part of the theorem) -/
def sameData (plan main : String) : Bool := planOf plan == some planD && jobsOf main == some jobsD
#eval show IO Unit from do
  let ok := sameData (← IO.FS.readFile "../data/plan.txt") (← IO.FS.readFile "../data/main.txt")
  if ok then IO.println "Data.lean agrees with data/plan.txt and data/main.txt" else throw (IO.userError "data mismatch")

theorem ruleZ : ruleOK Rz = true := by decide +kernel
theorem ruleN : ruleOK Rn = true := by decide +kernel
theorem jobs_ok : jobsK Rz Rn piLoQ piHiQ slD ksD = true := by decide +kernel
theorem resolve_ok : resolve jobsD planD = some psD := by decide +kernel
theorem slope_ok : slopePairs psD = slD := by decide +kernel
theorem frame_ok : frame piLoQ psD = true := by decide +kernel
/-- the 29-digit bounds contain the Machin partial-sum bounds used by assemble.py -/
theorem machin_ok : piLoQ ≤ piLo ∧ piLo ≤ piHi ∧ piHi ≤ piHiQ := by decide +kernel

universe w
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- FINAL STATEMENT. In every ordered field (ℝ): if W has W 0 = 16 pi, dW 0 = 0, every DISC line of main.txt is a true
    power-series/Cauchy statement about W and dW, every NODES entry encloses W, and each disc's interval consists of
    immersions, then dW < 0 on (0,1], W 1 ≤ 7.71 pi, and all of [0,1] are immersions. -/
theorem final (W dW : α → α) (Imm : α → Prop) (pi : α)
    (hpi : rc piLoQ ≤ pi ∧ pi ≤ rc piHiQ) (W0 : W 0 = 16 * pi) (dW0 : dW 0 = 0)
    (hD : ∀ j ∈ jobsD, 0 < j.r → Disc W dW (rc j.c) (rc j.r) (rc j.B))
    (hI : ∀ j ∈ jobsD, 0 < j.r → ∀ s, rc (j.c - j.r) ≤ s → s ≤ rc (j.c + j.r) → Imm s)
    (hN : ∀ j ∈ jobsD, ∀ n ∈ j.nodes, rc n.2.1 ≤ W (rc n.1) ∧ W (rc n.1) ≤ rc n.2.2) :
    (∀ s, 0 < s → s ≤ 1 → dW s < 0) ∧ W 1 * 100 ≤ 771 * pi ∧ (∀ s, 0 ≤ s → s ≤ 1 → Imm s) :=
  certificate_core resolve_ok frame_ok (by rw [slope_ok]; exact jobsK_sound ruleZ ruleN jobs_ok) W dW Imm pi hpi W0 dW0 hD hI hN
end Cert
#print axioms Cert.final
