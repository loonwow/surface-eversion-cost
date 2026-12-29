# Hostile check of the 16π argument, 29 December 2026

By Claude (Fable and Opus), with one Opus helper as second reader of the two new arguments. An AI check, not a mathematician's review. Nothing here makes the draft "proven".

## Result

I found no wrong step and no fatal gap. The weak points are places where the draft leans on other people's theorems. Two of those can be removed and a third can be replaced; details are below.

| # | Finding | Affects | How serious | Fix |
|---|---|---|---|---|
| 1 | The last stretch, from 7.71π to a round sphere, rests on a deep theorem (Kuwert-Schätzle) that nobody here can check line by line | 16π is enough | Not an error, but the largest thing taken on trust | Not needed: a straight line reaches a round sphere |
| 2 | Joining the two halves uses Smale's theorem on relabellings of the sphere | 16π is enough | Not an error | Not needed either, once 1 is changed |
| 3 | The lower bound needs one known flip with exactly one four-sheet point, crossing cleanly. The draft cites Morin-Petit, which nobody here has read, and never says the crossing must be clean | Nothing does better than 16π | Real but small gap | Use the draft's own flip as that example |
| 4 | The start uses the energy being exactly 16π and level at the halfway shape. No program proves this; it is a hand argument (Lemma 3.4) | 16π is enough | Not an error; it is the step a person should read first | Read Lemmas 3.1 to 3.4, about one page |
| 5 | "Checked in Lean" covers the falling path only, on four rectangles, with ordinary calculus taken as given | Wording | Small; the README and paper say so | Keep the full wording when quoting it |
| 6 | The paper's appendix gives `exact/main.rs`, `exact/tm.rs` and a bare `nodes.txt`; the files are in `exact/src/`, and in `second/` and `interval/` | Reading | Trivial; the checksums match | Correct the paths |

## Finding 1 and 2: a simpler ending (new)

Let P_1 be the last surface of the falling path, p the point of the round sphere, and k = 44950/65536. Put

Q(p) = k (8x + 15y, 15x - 8y, -17ζ), and S_t = (1-t) P_1 + t Q, for 0 ≤ t ≤ 1.

Because 8² + 15² = 17², Q is exactly a rotation times a scaling, so S_1 is an exactly round sphere with its standard labelling.

- **Computed with guaranteed bounds:** every S_t is an immersion and has energy below 8π. The bounds fall from 7.7073π on the first tenth to 4.0263π on the last. This is Program 4 with four added lines, in `last-leg/` (run.sh, under a minute).
- **Checks:** 40 energies from my own separate code lie inside the program's ranges. A first comparison on a coarse grid put 11 of the 40 just outside, by up to 0.000003; a finer grid put all 40 inside. With Q replaced by -Q, the program refused all 10 stretches, as it should.
- **Why Smale is not needed:** σ acts on the sphere as an orthogonal map of determinant -1. So the two ends are p followed by orthogonal maps of determinant +1 and -1, up to scale. Rotations and scaling take them to the standard sphere and its antipodal copy.

"16π is enough" then needs only Lemmas 3.1 to 3.4 (including the classical total curvature formula) and the computation. As built, the joined path runs from the reversed sphere to the standard one; run it backwards for the usual direction.

Status: assistant inference plus computation. One AI helper read the four added lines and `leg.py`, reran the program (same output) and compared 40 values from its own code (all inside). Lean has not checked this stretch.

What is lost: the flow version gives an energy that only falls. For the straight line I have only shown that it stays below 8π; ordinary numerics show it falling.

## Finding 3: using the draft's own flip (new)

Hughes's argument needs one flip with an odd number of clean four-sheet crossings. The draft's flip has exactly one:

1. Away from the halfway moment the energy is below 16π, so by Li-Yau no four sheets meet.
2. At the halfway shape four sheets meet at the origin, and nowhere else. Suppose four also met at q ≠ 0. Inverting about q would remove 16π and leave energy 0, a minimal surface. That surface is also the soap film X inverted about c = q/|q|², whose mean curvature is, up to sign, 2(X-c)·ν. So (X-c)·ν = 0 everywhere, which makes X a cone and therefore flat. But X has total curvature -12π, a contradiction.
3. The crossing is clean in space and time. The four upward unit normals are (±√(2/3), 0, 1/√3) and (0, ±√(2/3), 1/√3). Their only linear relation is n1 + n2 - n3 - n4 = 0. The sheets move along these normals at speeds +v, +v, -v, -v with v = 2.6707, so the matching sum is 4v = 10.68, not 0.
4. There is no corner in time at the halfway shape. The helper found, and I confirmed, the exact identity R∘C_k∘σ⁻¹ = (-1)^k C_k for k = 1, 2, 3. So the mirrored half is simply P_s for negative s, and the middle of the flip is the one formula P_s for -1 ≤ s ≤ 1. (Never remove a corner there by slowing to a stop: that would make the crossing unclean.)
5. A small change that makes the rest of the track generic keeps the count at one: near the crossing because it is clean, elsewhere because four distinct points cannot appear or merge in a limit (Lemma 7.4's argument).

So Morin-Petit is not needed. Smale's classification and Hughes's additivity still are. The helper worried that one odd flip might not fix Hughes's count. It does: Hughes also uses the mirrored standard sphere, class (-2, 1), with no four-sheet point, which settles the second coordinate. I checked this in his paper; the helper had not read it.

Cost: the lower bound would then rest on the computed bounds as well. Status: assistant inference, read by one AI helper, who found steps 1 to 3 correct and supplied step 4.

## What I redid myself

| Item | How | Outcome |
|---|---|---|
| Lemmas 3.1 to 3.4 | By hand; identities rerun in exact arithmetic | Agree |
| Energy at 16π, and level there | Own code, two different formulas; four random pushes | 16.0000000π; first-order change about 0 (at most 0.0000013) |
| Falling path | Own code, 200 steps | Falls at every step, ends at 7.7072736π; never close to a crease |
| Older four-leg path | Own code, 21 points per leg | Below 16π, ends at 7.49627π |
| Program 4 | Rebuilt and rerun from nothing | Same result, all claims certified |
| METHOD.md | Rederived parts A6, B7, B8, C1 to C3 | No error |
| Program 3's slope rule | Read the code: its error bounds hold for complex time, which the rule needs | Correct |
| Lean, full check | Statement and definitions read against the formulas; files rebuilt from nothing | Passed: "OK: everything checked", 14 minutes |
| Joining the halves | By hand, including orientations | Correct |
| Lower bound (Section 7) | By hand; Hughes read in the original | Correct, apart from finding 3 |
| Kuwert-Schätzle 2004 Theorem 5.2, 2001 Theorem 5.1 | Statements read in the originals | Hypotheses match |

## What I could not check

- The proofs of the quoted theorems: Li-Yau, Smale, Hughes's group structure, Mather, Osserman and Bryant, Kuwert-Schätzle. I read some statements, not all proofs.
- Compilers and processors. All runs used the same kind of cloud machine.
- Programs 1 to 3 were not rerun; Program 1 was not reread.
- Whether someone has already published this. I did no new search.
- Shared blind spots. Every check so far, this one included, was done by an AI from the same family.

## What to do next

1. Put the straight-line ending, the identity g_s = P_{-s} and the own-flip argument into the paper. Not done here: the paper belongs to another thread.
2. If a mathematician reads only one thing, it should be Lemmas 3.1 to 3.4 and then `exact/METHOD.md`.
