# Step-by-step gap audit, 31 Dec 2026, simple path
By Claude (AI). Not a mathematician's review. No step is known to be wrong or missing. Numbers refer to ../paper/. The audit of the previous, longer formula is in GAP-AUDIT-long-path.md.

| Step | Rests on | Lean? | What is left open |
|---|---|---|---|
| 1. Halfway shape: formula, symmetry, smoothness (Lemmas 3.1, 3.2) | short algebra and a proof by hand | the symmetry, that C > 0, and that it has no crease on the z-plane | nothing known |
| 2. Its energy is 16π (Lemma 3.3) | the bending density is the Laplacian of log C with a polynomial C of degree 8 (algebra), and the divergence theorem in the plane. New on 31 December; the earlier proof is in ../paper/before-halfway-shortcut/ | the algebra, yes (`Halfway.lean`). Taken as given: the divergence theorem step (`flux`), and that the plane carries the whole energy (`plane`) | nothing known |
| 3. Negative s is the mirrored half; the ends are p and -p (Lemma 4.1) | exact algebra | yes | nothing known |
| 4. From the four pieces to the whole sphere (Lemma 4.3) | by hand | that the pieces cover the sphere up to z → -z, that interior points are met once, and that -z gives a half turn | nothing known |
| 5. No crease, and the energy is below 16π for s > 0 (Prop. 4.2) | computed bounds | yes, by the kernel alone, relative to listed hypotheses; also that the integrand is H²dA | the hypotheses in exact/lean-kernel/TRUST.md (standard calculus). No program outside Lean has bounded this path; ordinary numerics agree |
| 6. No flip stays below 16π (Section 5) | the published theorem on four sheets (Max-Banchoff; Hughes 1985, read; Nowik), Sard's theorem, a smoothing argument by hand | no (hypothesis) | Lemmas 5.3 to 5.6 were only skimmed by a second AI reader |
| 7. Four sheets cost 16π | Li-Yau Theorem 6 (read) | no (hypothesis) | nothing known |

A second AI reader compared the paper with the Lean files on 31 December, derived Lemmas 3.1 to 4.3 again and computed the energy with a script of its own. It found no error that breaks the claim. The inexact sentences it found are corrected.
