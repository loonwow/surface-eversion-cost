# Step-by-step gap audit, 29 Dec 2026
By Claude (AI). Not a mathematician's review. No step is known to be wrong or missing.

| Step | Rests on | Lean? | What is left open |
|---|---|---|---|
| 1. Halfway shape: formula, symmetry | exact algebra | yes (algebra) | nothing known |
| 2. It is smooth, with no pinch point | computed bounds, 2 methods | no | trust in the programs |
| 3. Its energy is 16π and it is critical | Bryant 1984 (4.2)-(4.4), Theorems E and F, read in the original | only 12+4=16 | nothing known; Jorge-Meeks is no longer needed |
| 4. Going down from it | computed bounds, plus step 3 | no | trust in the programs |
| 5. From 16π to 7.4964π | computed bounds, 3 programs | no | trust in the programs; all share one definition of the shape |
| 6. From there to a round sphere | Kuwert-Schätzle 2004 Thm 5.2 (read through a reader), 2001 Thm 5.1 (read in the original) | no (hypothesis) | a person should compare the 2004 wording |
| 7. The other half, and that it is a true flip | symmetry, Smale 1959 | yes (assembly) | elementary facts about paths are assumed |
| 8a. Generic flips are dense | our own proof, using Mather's multijet theorem | no | new text, checked by one AI referee only |
| 8b. A generic flip has four sheets meeting | Max-Banchoff, as quoted by Nowik | no (hypothesis) | ORIGINAL NOT READ; its word "generic" is assumed to be the usual one |
| 8c. The limit keeps four sheets | our own proof | no | nothing known |
| 8d. Four sheets cost 16π | Li-Yau Theorem 6; same H confirmed by Bryant's quotation | no (hypothesis) | read through a reader only |

Steps 8a-8d matter only for "no flip can do better". They do not affect "16π is enough".

## Fixed in this round
- The convergence in step 6 is now read in the original: "converges exponentially to a round sphere", with smooth convergence from its Lemmas 5.4 and 5.5.
- Steps 3 and 8d now rest on Bryant's text. The density proof (8a) is written out; an AI referee found four wording gaps, all fixed.

## Would Mathlib or MATLAB help?
- MATLAB: no. It is ordinary floating-point arithmetic, weaker than what programs 1 to 3 do.
- Mathlib: a little. A text search of its source (master, 29 Dec 2026, 8,801 files) found nothing on Willmore energy, mean curvature, Gauss-Bonnet, regular homotopy or multijets. It could formalise 8c and small lemmas, not the quoted theorems.
- What blocks it: the download hosts for its prebuilt files (mathlib4.lean-cache.cloud, lakecache.blob.core.windows.net) are not on this cloud workspace's allowed list. The source itself can be fetched from GitHub.
- The larger prize would be a formally verified version of the interval program. That is a big separate project and does not need Mathlib's geometry.
