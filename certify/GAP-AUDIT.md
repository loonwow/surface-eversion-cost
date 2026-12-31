# Step-by-step gap audit, 31 Dec 2026, simple path
By Claude (AI). Not a mathematician's review. No step is known to be wrong or missing. Numbers refer to ../paper/. The audit of the previous, longer formula is in GAP-AUDIT-long-path.md.

| Step | Rests on | Lean? | What is left open |
|---|---|---|---|
| 1. Halfway shape: formula, symmetry, smoothness (Lemmas 3.1, 3.2) | short algebra and a proof by hand | the symmetry, that C > 0, and that it has no crease on the z-plane | nothing known |
| 2. Its energy is 16π (Lemma 3.3) | the bending density is the Laplacian of log C with a polynomial C of degree 8 (algebra), and the divergence theorem in the plane. New on 31 December; the earlier proof is in ../paper/before-halfway-shortcut/ | yes, the algebra (`Halfway.lean`) and the integral (`Flux.lean`). Taken as given: that the plane carries the whole energy (`plane`) | nothing known |
| 3. Negative s is the mirrored half; the ends are p and -p (Lemma 4.1) | exact algebra | yes | nothing known |
| 4. From the four pieces to the whole sphere (Lemma 4.3) | by hand | that the pieces cover the sphere up to z → -z, that interior points are met once, and that -z gives a half turn | nothing known; that the energy is twice that of the four pieces is now written out |
| 5. No crease, and the energy is below 16π for s > 0 (Prop. 4.2) | computed bounds | yes, by the kernel alone, relative to listed hypotheses; also that the integrand is H²dA | the hypotheses in exact/lean-kernel/TRUST.md (what the energy is). The rules for integrals, differentiation under the integral, π ≥ 3.14159265, roots, partial derivatives, the mean value theorem and W' = 0 at s = 0 are proved, not assumed. No program outside Lean has bounded this path; ordinary numerics agree |
| 6. No flip stays below 16π (Section 5) | the published theorem on four sheets (Max-Banchoff; Hughes 1985, read; Nowik), Sard's theorem, a smoothing argument by hand | no (hypothesis) | the proofs of Hughes and Nowik use a known eversion with exactly one quadruple point (Morin and Petit; Froissart and Morin), which we have only second-hand. Our own path can take its place (Section 5.1), but then the lower bound uses the computed bounds. Since then the lower bound goes through one lemma less: Lemma 5.5 (the limit) and Li-Yau give it directly |
| 7. Four sheets cost 16π | Li-Yau Theorem 6 (read) | no (hypothesis) | nothing known |

A second AI reader compared the paper with the Lean files on 31 December, derived Lemmas 3.1 to 4.3 again and computed the energy with a script of its own. It found no error that breaks the claim. A third reading (REFEREE-3.md) derived Lemmas 3.1 to 3.3 and the lemmas of Section 5 again and found two gaps, in steps 4 and 6; both are filled in the text now.
