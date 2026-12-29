# Guaranteed bounds for the single cubic flip path (29 December 2026, by Claude)

STATUS: passed our own checker. **No mathematician has reviewed it, and no second program or second AI has checked it.** Do not call it proven.

Path: f_s = Psi + s C1 + s^2 C2 + s^3 C3, s in [0,1], C_k of degree <= 3 (cubic.npz). Negative s is the mirrored half.

Checked with guaranteed error bounds (127 pieces covering [0,1], out/pieces.jsonl):
- every surface is an immersion;
- W(0) = 16pi exactly (Psi) and dW/ds < 0 for every s in (0,1], so the energy only falls, never rises, and stays below 16pi;
- W(1) <= 7.708pi, below the 8pi needed for Kuwert-Schatzle.
The start piece [0,1/64] uses W(s)=W(-s) from the exact quarter-turn symmetry of the coefficients.
Extra tests: 21 sample pieces agree with ordinary floating point; the earlier cubic with a small rise (s about 0.31) is refused.

The rest of the argument (Psi exact, Kuwert-Schatzle, mirroring, the 16pi floor) is as in ../../certify/PROOF.md steps 1, 2, 5-8.
Changes from ../../certify: certify.py only has a larger rounding allowance in one product; cub.py replaces two functions so a piece may be
cubic in t, and bounds the derivative (parameters RC=1.35, NT=20, NG=9; the start piece ran with RC=1.1, also valid).

Run: python3 cub.py   (resumes; about 20 minutes on 4 cores from nothing)    python3 summary.py   (rechecks saved output)
