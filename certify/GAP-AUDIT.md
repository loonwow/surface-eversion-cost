# Step-by-step gap audit, 29 Dec 2026, evening version (one formula); steps 4 and 5 updated 30 Dec
By Claude (AI). Not a mathematician's review. No step is known to be wrong or missing. Numbers refer to ../paper/.

| Step | Rests on | Lean? | What is left open |
|---|---|---|---|
| 1. Halfway shape: formula, symmetry, smoothness (Lemmas 3.1, 3.2) | exact algebra and a short proof by hand | the algebra | nothing known |
| 2. Its energy is 16π (Lemma 3.3) | the normal of the surface before inversion is z(z²-√3)/(√3z²+1), of degree 3, so its total curvature is -12π; that (H²-K)dA is unchanged by inversion is proved in three lines; Gauss-Bonnet for closed surfaces | the exact products behind the degree, and 12+4=16 | nothing known |
| 3. The whole flip is one formula; negative s is the mirrored half; the ends are p and -p (Lemma 4.1) | exact algebra | yes | nothing known |
| 4. (With Lemma 4.3: from the four pieces to the whole sphere and to negative s.) No crease, and the energy falls from 16π to 4π (Prop. 4.2) | computed bounds, three programs that share no code (one-formula/, one-formula-arb/ on the Arb library, and exact/lean-full/ inside Lean) | yes, relative to listed hypotheses: falls up to s = 0.98, then at most 7.71π. The fall in the last 2 % is checked by the two others only | the hypotheses in exact/lean-full/README.md (standard calculus), Lean's compiler. That the integrand is H²dA is now proved in Lean |
| 5. No flip stays below 16π (6.1, 6.3 to 6.5) | the published theorem on four sheets (Max-Banchoff; Hughes 1985, read; Nowik), Sard's theorem, a smoothing argument by hand. Since 30 Dec it does not use our own flip | no (hypothesis) | 6.3 to 6.5 have had no second reader. Our own version of the count (6.7 to 6.9) is a sketch, and nothing rests on it |
| 6. Four sheets cost 16π | Li-Yau Theorem 6 (read) | no (hypothesis) | nothing known |

How the steps join is also in Lean (exact/lean-full/src/Main.lean), with the steps above as hypotheses.

Steps 5 and 6 matter only for "no flip can do better". They do not affect "16π is enough".

## No longer needed (earlier versions, kept in the repository)
- The four straight legs, the separate last stretch, and the constants 8, 15, 17, 44950.
- Kuwert-Schätzle 2001 and 2004 (rounding off by the flow), Smale 1959 (diffeomorphisms of the sphere).
- That the halfway shape is a critical point (Bryant, Theorems E and F). The energy is an even function of s, so it is level at s = 0.
- Mather's multijet theorem and the book of Golubitsky and Guillemin (never read). Sard's theorem is enough.
- Morin and Petit's flip as the example. The article is now read: it lists 14 steps with exactly one four-sheet point, and says that it illustrates and does not prove.

## Would Mathlib help?
It could remove the calculus hypotheses of step 4 and prove 6.3 and 6.4 (the smoothing and the clean crossings). It has nothing on Willmore energy, regular homotopy or the quoted theorems (text search of its source, 29 Dec 2026).
