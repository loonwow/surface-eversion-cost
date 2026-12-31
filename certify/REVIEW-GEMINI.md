# Gemini's review of 29 Dec 2026: what was checked and what changed

This is a review and a follow-up list written by Google's Gemini. It had read the earlier version of the draft (cubic path, then a separate last stretch).
Every point was compared with the files. By Claude (AI), 29 Dec 2026. No mathematician has reviewed this.

| Gemini's point | Verdict | What was done |
|---|---|---|
| 1. Lean's formula was matched to H² dA only on paper | **Right.** One premise is wrong: `Halfway.lean` holds only algebra and never defines the energy, so there was nothing there to compare with | Proved in Lean from the definition of the principal curvatures (`Bridge.lean`, `integrand_is_H2dA`). Also: the surface depends only on z |
| 2. The last stretch was not in Lean | **Right for the version it read** | Now in Lean (`line_path`). The present route is one formula and needs no separate stretch |
| 2b. Let `Assembly.lean` use it instead of the Willmore flow | **Right.** `Assembly.lean` never contained the flow theorem, it assumed it | New `Main.lean` joins the pieces with neither the flow nor Smale's theorem on diffeomorphisms |
| 3. The crossing in the lower bound was checked only by a floating-point script | **Wrong:** the number was worked out exactly by hand | Now also exact in Lean (`Cross.lean`): zeros, normals, speeds, independence |
| 3b. Perhaps Hughes already covers every flip, so no example is needed | **Partly.** Hughes 1985 (read in the original) states the theorem for every eversion. But the proof counts generic crossings and needs one flip known to have an odd number of them. If you accept the theorem as published, plus the limit argument in Lemma 6.4, the example is not needed. The draft supplies its own so that this step can be checked | Said in the paper, Section 6 |
| 3c. Prove in Lean that there are no other four-sheet points | **Not done.** It rests on Li-Yau and on facts about minimal surfaces that Lean does not have | Short proof by hand in Lemma 6.5 |
| 4. The rectangles might leave a gap; the symmetry might fail for a stored coefficient | **Already covered.** Lean proves the cover (`chart_cover`) and the symmetry for the cubic (`P_neg`) | Also proved for the one formula (`flip_half`). The coefficient tables in the three files are identical (script) |
| 5. `native_decide` trusts the compiler | **Right.** The check has no custom Decidable instance and no `sorry`; the build script searches for both kinds of loophole and prints the axioms | For this way of writing the check the kernel is too slow (about 0.6 ms for one multiplication step, by estimate 10^5 times as long as compiled code). Corrected 2026-12-30: it can be removed. With packed arithmetic one of the 41 stretches is checked by the kernel alone (`exact/lean-kernel/`); the other 40 are not done. Written down in the paper, Section 7 |
| Next steps: a separate script | **Useful** | `one-formula/audit/audit_independent.py`: exact symmetries and speeds, energies from the definition of curvature. All checks pass. W(0) = 16π and W''(0) < 0 are numerics there; the exact proof of 16π is by hand (Lemma 3.3) |
| Next steps: check Hughes and Kuwert-Schätzle against our use | **Hughes: yes, first thing for a person.** Kuwert-Schätzle is no longer used | - |
| It names the Four Color Theorem and the Kepler conjecture as examples of accepting `native_decide` | **Not accurate.** From memory, not looked up: those proofs were done in other systems (Coq, HOL Light) | - |

**The goal "a referee only reads the definitions and the top Lean theorem" is not reached.** Still outside Lean: the value 16π of the halfway shape, standard calculus (needs Mathlib), and the
published theorems of Hughes, Smale and Li-Yau with the limit argument. These appear as named hypotheses in `Main.lean`. Removing the calculus ones with Mathlib would be a large job.
