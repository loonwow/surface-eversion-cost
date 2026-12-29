# Step-by-step gap audit, 29 Dec 2026
By Claude (AI). Not a mathematician's review. No step is known to be wrong or missing.

| Step | Rests on | Lean? | What is left open |
|---|---|---|---|
| 1. Halfway shape: formula, symmetry | exact algebra | yes (algebra) | nothing known |
| 2. It is smooth, with no pinch point | exact proof by hand (paper, Lemma 3.2); the programs agree | the algebra | new text; the Opus referee checked every line and found no error |
| 3. Its energy is 16π and it is critical | Bryant 1984 (4.2)-(4.4), Theorems E and F, read in the original | only 12+4=16 | nothing known; Jorge-Meeks is no longer needed |
| 4. Going down from it | computed bounds, plus step 3 | no | trust in the programs |
| 5. Older route, from 16π to 7.4964π (not needed if 5' is used) | computed bounds, 3 programs | no | trust in the programs; all share one definition of the shape |
| 5'. Alternative: one cubic formula, always falling, to 7.7073π | computed bounds on energy and slope, 3 programs (falling/, ../fit/certify_cubic/, and exact/ in whole numbers only) | yes, relative to listed hypotheses (exact/lean-full/: its own full check of the path, proved sound and run inside Lean) | the hypotheses in exact/lean-full/README.md (standard calculus, W'(0)=0 from step 3), H²dA = the stated formula, and Lean's compiler (`native_decide`) |
| 6. From there to a round sphere | NEW: a straight line, computed bounds (last-leg/, whole numbers). Alternative: Kuwert-Schätzle 2004 Thm 5.2 and 2001 Thm 5.1, both read in the original | no | the new line has one program and AI checks only; it is shown to stay below 8π, not to fall |
| 7. The other half, and that it is a true flip | symmetry; with the new ending everything is rigid, so Smale 1959 is no longer needed. The mirrored half is exactly P_s for negative s | yes, for the older version with the flow (assembly, including "below 16π except once") | elementary facts about paths are assumed |
| 8a. Normal crossings are dense | standard; count from Mather's multijet theorem | no | nothing known |
| 8b. Such a flip has an odd number of four-sheet points | Hughes 1985, read in the original; two short steps he leaves out are written in the paper | the parity step | needs one flip with exactly one clean four-sheet point. NEW: our own flip (paper, Lemma 7.5; AI-checked only, and then this step uses the computed bounds). Alternative: Morin and Petit's flip (reported by Apéry and Sullivan) |
| 8c. The limit keeps four sheets | our own proof, checked by one AI referee | no | nothing known |
| 8d. Four sheets cost 16π | Li-Yau Theorem 6; read in the original; H is the average, as here | no (hypothesis) | nothing known |

Steps 8a-8d matter only for "no flip can do better". They do not affect "16π is enough".

## Fixed after the owner sent three more papers
- Hughes 1985 replaces Max-Banchoff 1981 in step 8b. The unread paper and its word "generic" are no longer needed, and the long genericity proof is gone.
- Apéry 1992, with Morin's appendix: calls the density of generic flips "well-known" and defines "generic" as we did; the quarter-turn symmetry is Morin's; credits updated. One mismatch, not used by us: Morin says flips form two classes, while Rivière's figures give infinitely many.
- Sullivan 1999: describes the same route (Kusner's surface, downhill, repeat with a quarter turn), computed on triangle meshes without error bounds. He says there is not enough theory to know in advance that the surface stays smooth. Our draft would add guaranteed bounds, if it holds.
- Step 2 now has an exact proof, so the halfway shape no longer relies on the programs at all.

## Fixed in the round before
- The convergence in step 6 is now read in the original: "converges exponentially to a round sphere", with smooth convergence from its Lemmas 5.4 and 5.5.
- Steps 3 and 8d now rest on Bryant's text. The density proof (8a) is written out; an AI referee found four wording gaps, all fixed.

## Would Mathlib or MATLAB help?
- MATLAB: no. It is ordinary floating-point arithmetic, weaker than what programs 1 to 3 do.
- Mathlib: a little. A text search of its source (master, 29 Dec 2026, 8,801 files) found nothing on Willmore energy, mean curvature, Gauss-Bonnet, regular homotopy or multijets. It could formalise 8c and small lemmas, not the quoted theorems.
- What blocks it: the download hosts for its prebuilt files (mathlib4.lean-cache.cloud, lakecache.blob.core.windows.net) are not on this cloud workspace's allowed list. The source itself can be fetched from GitHub.
- The larger prize is a fully verified version of the program. Done for the falling path on 29 Dec 2026, up to listed calculus hypotheses: exact/lean-full/README.md. Removing those needs a real-analysis library such as Mathlib.
