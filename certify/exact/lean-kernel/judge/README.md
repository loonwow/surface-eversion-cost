# Checking the claims with Lean's own judge

`Challenge.lean` (25 lines) states the three final theorems of the formula proof with the proofs left out. Lean 4.37.1 contains a judge, `lake comparator`. It confirms that the files in `certify/exact/lean-kernel/src` prove exactly these statements and use only Lean's three standard axioms.

Run `bash run.sh` on Linux as an ordinary user, with Lean 4.37.1 and bubblewrap installed. It takes about an hour on four cores and needs about 12 GB of memory.

What you still have to read yourself: `Challenge.lean`, and the two files it imports, `Spec.lean` (what energy, regular homotopy and four sheets mean) and `Real.lean` (the real numbers). The judge cannot tell whether the statements mean what they should.

This covers the explicit formula and the lower bound. It does not cover the argument by hand.
