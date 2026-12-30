# The later AI reviews of 29 Dec 2026: what was checked and what changed

Two more reviews were written by an AI system. They had read the one-formula version (the text file for friends, then the two PDFs), without the Lean files.
Every point was compared with the files. By Claude (AI), 29 Dec 2026. No mathematician has reviewed this.

| Point | Verdict | What was done |
|---|---|---|
| W(0) = 16π is put into the slope certificate near s = 0 | **Right for Program B, wrong for the Lean program,** which never used it there (it bounds W'') | Removed. Program B now uses only W(-s) = W(s), an exact symmetry. The slope bound got stronger: W'/s ≤ -20.05 instead of -15.28 |
| Lemma 3.3 (16π) is not checked by any program | **Partly.** Older programs and the separate script had confirmed the number. The geometry stays a proof by hand | Proof made simpler and self-contained: the normal of the surface before inversion is z(z²-√3)/(√3z²+1), of degree 3, so the total curvature is 3·4π; the effect of inversion is proved in three lines. The products are checked in Lean (`Halfway.lean`, `gauss_*`). Program B also encloses W(0) by direct integration |
| W'(0) = 0 is an external given | **Not external:** it follows from the symmetry, which Lean proves (`flip_mirror`). In the Lean theorem it appears as a hypothesis because Lean does not know that an energy ignores rotations and relabelling | Program B no longer needs it separately |
| End near s = 1 (`endcheck`) may hide a wrong sign or factor | **Rederived, correct** | Written out in METHOD.md C3a. Direct integration at s = 1 gives 4π |
| `up` in `main.rs` has no guard against negative numbers | **Harmless, as the review says:** a negative factor makes it refuse | Guard added. It never fired, and all 32 results are identical to the digit |
| METHOD.md describes an older path; the label TEST-SURFACE | **Right** | New METHOD.md for the one formula; the label is gone |
| Soundness needs `jobs.txt`, `plan.txt` and `out/main.txt` to agree | **Wrong for jobs and plan:** the last step uses the discs and times that the program prints, and computes the cover itself. `coeffs.txt` defines the surface; the script compares its three copies | Explained in METHOD.md |
| The bound on complex discs does not match the code | **Wrong.** The code bounds the absolute value of the analytic integrand at every complex s of the disc; the last factors are the area of the cell and the two halves of the sphere | Spelled out in METHOD.md B8 |
| The lower bound is not independent of the computed part | **Right, and the draft says so** (Section 6) | - |
| Lemma 6.4: no uniform bounds for the smoothed and cut-off families | **Wrong:** the proof fixes such a bound at its start (\|df(v)\| ≥ 2m\|v\| on the whole compact family) | Two sentences added that show how it is used |
| Hughes's parity count is partly reconstructed | **Right, and the draft says so.** First thing for a person to check | - |
| Claim 1.2 covers only C² paths and rests on quoted theorems | **Right, and the draft says so** (Limitations) | - |
| The 8π remark in the study notes is only a heuristic | **Wrong.** Zero signed volume means the surface is not embedded, so two different points meet; that is Li-Yau with k = 2. No further care is needed. It is a side remark in any case | One sentence added |
| The Lean files were not available | **A limit of that chat.** They are in `Lean check.zip` | A text version of the main ones: `Lean files as text.md` |

## The last review (evening of 29 Dec)
It read the updated text files, found no error, and named four small points.

| Point | Verdict | What was done |
|---|---|---|
| Lean assumes two-sided derivatives at s = 0 and 1, but shows immersions only on [0,1] | **Right, harmless.** Being an immersion is an open condition; Program B certifies -0.024 ≤ s ≤ 1.006 | Reason written into the paper and the Lean README |
| Immersion on the four charts versus on the whole sphere is not in Lean | **Right, a short step on paper** | Reason written out |
| Lemma 6.4: choose the smoothing after the cutoff | **Fair wording point.** Its condition on the derivative of the cutoff is not needed: a track is an immersion as soon as each surface is, whatever the speed in time | Two sentences added |
| Unused old code in `assemble.py` | **Right** (there is no typo in `onepath.py`) | Removed; the last step gives the same output |

**Tests of the new step near s = 0:** energies turned upside down, constant energies, and a disc bound made 10 000 times larger were all refused; unequal values at s and -s stop the program; for a known function the bound was right (-5.78 for a true -5.97).

## A referee-style review (evening of 29 Dec, 20:00)
| Point | Verdict | What was done |
|---|---|---|
| `exact_cost` is about arbitrary objects, not about the flip | **Right.** The best point of this review | New `Price.lean`: one theorem about F_s itself. Four sheets and opposite ends are definitions; that F_0 has four sheets at a point and that F ends at opposite round spheres is proved; Hughes, Li-Yau, 16π and the calculus stay named hypotheses |
| Nothing shows that the data files are the table in the paper | **Half right.** The script already compared the Rust table with the Lean table | It now also reads the table printed in the paper: same 42 rows. `jobs.txt` and `plan.txt` only steer the search: the last step works out from the program's own output what is covered |
| "Exactly at 10 × 10 values" is not a proof | **Wrong.** The identities are polynomials of degree at most 8 in each variable, and such a polynomial that vanishes on a 10 × 10 grid is 0. Lean also has them without a grid | Reason written into the proof |
| `endcheck` assumes that W(1) = 4π is the minimum | **It does, and both parts are proved.** F_1 is exactly a round sphere (Lean: `flip_one`), so W(1) = 4π; that is the least possible energy (Willmore), and the path goes on past s = 1, so W'(1) = 0 | - |
| `norm` and `widen` should be tried with extreme inputs | **Fair.** Done: 22,500 cases with coefficients and errors up to 2^55, zero and one included, compared with exact fractions; no error bound was too small. Compiled with overflow checks | `widen` now also refuses a negative number. It never fired |
| Lemma 6.3 needs surjectivity on jets | **Wrong.** Normal crossings concern only the values at different points, not derivatives. The proof shows directly that polynomials of degree at most 4 can move up to five values independently | - |
| Test shapes (`psi` values) in the same program | **Harmless.** `run.sh` fixes the value, and the program prints a label for any other | - |
| Lean files, runs and hashes not checked in that chat | **A limit of that chat** | - |
| 16π by hand, Hughes's parity count, calculus, C¹ paths, novelty | **Right, and the draft says so** | - |

## A long chat with Gemini over all files (evening of 29 Dec, 20:18)
It read all Lean files in batches, some of them twice, and found no error in the proofs or the argument. Points not answered above:

| Point | Verdict | What was done |
|---|---|---|
| `addsub` in `tm.rs` stops a right shift at 63: "potential soundness bug" | **Wrong.** All numbers shifted are at most 2^55, so the true value is below 1, and 1 is added for each. The Lean version of this arithmetic proves the same rule (`clip_shift`) | 4000 cases with gaps from 62 to 1000 and the largest numbers, compared with exact fractions: every bound held. The reason is now in METHOD.md A4 |
| `F.al` in `Fast.lean` turns a difference into a natural number without checking its sign | **Wrong.** The line before it splits on the sign; `al_sound` proves both cases | - |
| `price_is_16pi` leaves the energy abstract | **Half right.** For the flip, `Analysis` ties it to the integral of H² dA. For all other eversions only the Li-Yau bound is needed, and it is a hypothesis | - |
| Claim 1.2 speaks of C² paths, Lemma 6.4 of C¹ paths | **No mismatch.** Every C² path is a C¹ path, so the lemma covers more than the claim needs | - |
| Output of `TrustedOps.lean` missing | **Right** | Added: `TrustedOps-output.txt` |
| The word scan in `check.sh` is short | **Fair.** `leanchecker` and the printed axioms are the real check; the scan is an extra | Scan now also looks for `partial def`, `initialize`, `run_cmd`, `elab`, `reduceBool`: none |
| "28-bit" comment, last stretch, `qM` against `L_end` | Answered in `TRUST.md`, section 5 | - |
| Its own numbers for the energy at nine times (16.0000, 15.9997, 15.3068, 11.2011, 6.6201, 4.0448, 4.0000 ...) | **Agree** with our separate script to every digit it printed, up to rounding | - |

**Follow-up (20:27).** Does Lean prove the condition for the capped shift, or assume it? For the checker that runs in Lean: proved (`rshift_sound`); it has no cap and tests its condition itself. For the Rust program: Lean proves the rule and that the numbers are small enough, but not that the Rust code equals the model. The trust report now starts with a table "what Lean checks, what it takes from elsewhere", and its list of hypotheses includes those of `price_is_16pi`.

**Overflow in the Rust program (20:41).** The product loop in `tm.rs` used wrapping arithmetic, protected only by a bound on paper (120 products of at most 2^110 stay below 2^117). The bound is right. The loop and the conversions to 64 bits now use checked arithmetic, so an overflow would stop the program. The full run gives the same numbers in every job. Sums in `disc` were already checked (the program is built with overflow checks). `String.Internal.append` in the list of trusted operations only builds error messages.

## A review by a separate Claude session (evening of 29 Dec, 22:21)
It reran the Rust program, wrote its own energy code and derived the hand arguments again. It found no error that affects the result, and five points in the text. All five are right.

| Point | Verdict | What was done |
|---|---|---|
| Lemma 4.1(2): the sign rule for monomials should have i+l, not j+l | **Right, a real mistake in the text.** Rechecked on the 42 lines: i+l matches for C1, C2, C3, j+l for none. The identity itself is true (also proved in Lean, `flip_mirror`), so the lemma stands | Corrected |
| W''(0) is -6.70π, not -7.0π | **Right, a real mistake.** The old value used one step of 0.02; smaller steps give -6.722, -6.706, and in the limit -6.70. Nothing used it | Corrected in the paper and the script |
| Slopes in plain numbers next to figures in units of π | **Right** | Both now given |
| "30 Dec" in a file dated 29 December | **Right.** Those were dates in universal time | All local dates; the Lean log keeps its UTC times and says so |
| Sauvaget 2022 and Apery 1994 not cited at Lemma 6.5 | **Right.** Sauvaget's note read in full (text, not figures). It claims a unique quadruple point, argues partly by figures and does not discuss transversality; it calls Apery's proof simplicial with the smoothing left to the reader | Both cited, with the reason why they do not replace our example. Apery's preprint was not seen |

## A second audit, by an AI model that reran the Rust program (30 Dec 2026)
It derived the hand arguments again, wrote its own energy code, reran the Rust program (identical output) and found no error that breaks the claim. It could not check the Lean part. It lists six gaps. (Lemma numbers above this section are those of the 29 December version. Old 6.3, 6.4, 6.5 are now 6.8, 6.6, 6.9.)

| Gap | Verdict | What was done |
|---|---|---|
| 1. The lower bound uses the computed path, and need not | **Right.** An eversion below 16π can be moved slightly, still below 16π, to one that meets the conditions of the published theorem | New main argument, Lemmas 6.3 to 6.5, written out in full. The old route is kept as a remark on which nothing rests |
| 2. Our version of Hughes's count is a sketch | **Right** | Now called a sketch in the text, one step added, and no longer used. The published theorem is quoted instead |
| 3. The smoothing paragraph in old Lemma 6.4 is a sketch | **Right.** The step was sound but terse | Replaced by a complete short proof without mollifiers (Lemma 6.3) |
| 4. The Lean theorems are conditional, and the kernel replay leaves out the `Run` files | **Right.** The conditions were already listed; the point about the replay was not said clearly | Said in the paper and in TRUST.md |
| 5. No independent rigorous check with a standard interval library | **Right.** Both programs have the same author and share the definition of the surface | New Program C (`one-formula-arb/`), on the Arb library, with other coordinates and Gauss quadrature: immersion and falling energy certified for all s. It has the same author and uses the same 42 lines of coefficients |
| 6. Three short steps are not written down | **Right** | New Lemma 4.3 with proof: whole sphere, negative s, two-sided derivatives |

**Still outside Lean:** the geometry behind 16π, standard calculus, and the theorems of Max-Banchoff (Hughes, Nowik) and Li-Yau with the argument that extends them to every eversion.
