/- The complete computation for the cubic path P_s as one Boolean. (`Line.lean` and `One.lean` do the same for the line and for the one formula.) -/
import Fast
namespace Cert
/-- one stretch s = (m + σ h)/2^20, |σ| ≤ 1, on which the i-th s-derivative of the energy is bounded; tol·2^-50 = error allowed per cell -/
structure Job where
  i : Nat
  m : Int
  h : Int
  tol : Int
def jobs : List Job := [
  ⟨2, 10486, 10486, 841235836⟩,
  ⟨2, 31458, 10486, 1029781453⟩,
  ⟨2, 52429, 10485, 1267748615⟩,
  ⟨1, 73400, 10486, 8344390012⟩,
  ⟨1, 94372, 10486, 11467545430⟩,
  ⟨1, 115344, 10486, 11941839005⟩,
  ⟨1, 138937, 13107, 10782221463⟩,
  ⟨1, 165151, 13107, 34359738368⟩,
  ⟨1, 193987, 15729, 34359738368⟩,
  ⟨1, 225444, 15728, 137438953472⟩,
  ⟨1, 259522, 18350, 137438953472⟩,
  ⟨1, 287047, 9175, 68719476736⟩,
  ⟨1, 305397, 9175, 29527738327⟩,
  ⟨1, 325058, 10486, 22937652972⟩,
  ⟨1, 346030, 10486, 68719476736⟩,
  ⟨1, 377487, 20971, 137438953472⟩,
  ⟨1, 422051, 23593, 137438953472⟩,
  ⟨1, 469237, 23593, 137438953472⟩,
  ⟨1, 519045, 26215, 137438953472⟩,
  ⟨1, 571474, 26214, 137438953472⟩,
  ⟨1, 626524, 28836, 137438953472⟩,
  ⟨1, 684196, 28836, 137438953472⟩,
  ⟨1, 744489, 31457, 137438953472⟩,
  ⟨1, 807403, 31457, 137438953472⟩,
  ⟨1, 872939, 34079, 137438953472⟩,
  ⟨1, 941097, 34079, 137438953472⟩,
  ⟨1, 1011876, 36700, 137438953472⟩]
/-- the end point s = 1 -/
def jobE : Job := ⟨0, 1048576, 0, 17179869184⟩
def maxAbs : List Int → List Int → Int
  | a :: as, b :: bs => max a.natAbs b.natAbs + maxAbs as bs
  | _, _ => 0
/-- upper bound of Σ_k c_k σ^k + error over |σ| ≤ 1, times 2^50 -/
def Out.upper (o : Out) : Int := o.hi.headD 0 + maxAbs o.lo.tail o.hi.tail + o.er
/-- the four rectangles of a job, in parallel; none if some cell could not be certified -/
def runJob (fuel : Nat) (j : Job) : Task (Option Out) × Task (Option Out) × Task (Option Out) × Task (Option Out) :=
  let t := fun r => Task.spawn fun _ => sweep (cellOut j.i j.m j.h j.tol) fuel (roots.getD r default)
  (t 0, t 1, t 2, t 3)
def total (t : Task (Option Out) × Task (Option Out) × Task (Option Out) × Task (Option Out)) : Option Int := do
  let a ← t.1.get; let b ← t.2.1.get; let c ← t.2.2.1.get; let d ← t.2.2.2.get
  return (((a.add b).add c).add d).upper
/-- stretches with i = 2 come first and start at 0, the others follow with i = 1 without gaps up to s = 1 -/
def frameOK : Int → Bool → List Job → Bool
  | e, _, [] => e == 2 ^ 20
  | e, two, j :: js => decide (0 < j.h) && j.m - j.h == e && (j.i == 1 || (j.i == 2 && two)) && frameOK (j.m + j.h) (j.i == 2) js
/-- energy ≤ 7.71·3.14159265, a rational number; with 3.14159265 ≤ π this gives ≤ 7.71 π. u is an upper bound of 4·Σ∫h·2^50, and W = 2·Σ∫h -/
def endOK (u : Int) : Bool := decide (u * 10 ^ 10 ≤ 2 * 2 ^ 50 * (771 * 314159265))
/-- fuel = bound on the depth of subdivision -/
def checkAll (fuel : Nat) : Bool :=
  let e := runJob fuel jobE
  let ts := jobs.map (runJob fuel)
  frameOK 0 true jobs && jobs.head?.any (·.i == 2) && ts.all (fun t => (total t).any (· < 0)) && (total e).any endOK
end Cert
