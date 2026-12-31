# Do the published theorems used in PROOF.md apply?

29 December 2026, by Claude (AI). Citation check only; it does not check the computation. Not reviewed by a mathematician.

## UPDATE, 31 December 2026: a simpler path, the same theorems
The new path (../paper/, Section 4) needs no further theorem. The value 16π of the halfway shape no longer uses Gauss-Bonnet; the divergence theorem in the plane is enough (Lemma 3.3). Section numbers of the lower bound changed: it is now Section 5.
What the theorem on four sheets rests on: Hughes (p. 504) and Nowik (p. 3) both use one known eversion with exactly one quadruple point, that of Morin and Petit or of Froissart and Morin. So the argument does depend on that example, second-hand. Section 5.1 shows that our own path can take its place. Where this file says below that nothing rests on Morin and Petit, read it with this.

## UPDATE, evening of 29 December 2026: the one-formula version needs fewer theorems
The current argument (one-formula/, ../paper/) no longer uses rows on Kuwert-Schaetzle, Smale's Diff(S^2), Mather, Osserman or Jorge-Meeks. It rests on Li-Yau, on the theorem of Max and Banchoff as Hughes and Nowik state it (paper, Theorem 6.1),
on Sard's theorem and on Gauss-Bonnet; Bryant is used for the halfway surface. Li-Yau, Hughes and Bryant were read in the original. Smale's paper was read only through an automated reader.
Morin-Petit 1979 has now been read in the original (all 14 pages): exactly one quadruple point in their model (p. 49); they say they illustrate a proof and do not give one (p. 49). Nothing rests on it.
Still not seen: Max-Banchoff 1981 (used only as Hughes and Nowik state and reprove it), Jorge-Meeks 1983 (nothing rests on it). The rest of this file describes earlier versions.

Update, 31 December 2026, evening: the four-sheet theorem and Li-Yau (for spheres) are now proved in Lean, the first by an argument of its own (`exact/lean-kernel/FOUR-SHEETS.md`). The paper no longer rests on the published proofs, on Sard's theorem or on a known example of an eversion.

## UPDATE, later on 29 December 2026: two originals read directly
The originals have now been read. This replaces what is said below about them.
- **Kuwert-Schätzle 2001, Theorem 5.1 (p. 435):** if W(f0) = ∫|A°|² < ε0 then the flow "exists smoothly for all times and converges exponentially to a round sphere as t → ∞". Lemma 5.4: subsequences converge smoothly, up to diffeomorphisms and translations, to an embedded round sphere. Lemma 5.5 and p. 438: exponential decay of A° and all derivatives, "from this one obtains smooth convergence". **Match**, stronger than what we use. Their W is 2(∫H² - 4π) on a sphere, a different normalisation from the 2004 paper; it only matters for "small".
- **Bryant 1984:** (4.2)-(4.4), p. 47: d embedded flat ends give ∫H² = 4πd, crediting Osserman, so 16π for d = 4. Theorems E and F with the converse, pp. 44-49: inverted minimal spheres with simple poles are smooth critical surfaces. Section 5: no critical sphere between 4π and 16π, and a 4-parameter family at 16π. **Match**; Jorge-Meeks is no longer needed on its own.
- **Li-Yau's H:** Bryant (4.5) quotes their Theorem 6 as ∫H² ≥ 4πk with H the average curvature (his H² - K vanishes at umbilics). The normalisation question is settled.
- Mather's multijet theorem: number and statement (Golubitsky-Guillemin II.4.13) confirmed through arXiv 2205.14947, not the book.
- **Hughes 1985 (read in the original):** Theorem 1, every eversion has a quadruple point; the introduction adds "in fact an odd number". The proof counts generic quadruple points of the capped-off 3-sphere in 4-space. His Lemma 5 is stated for eversions only and he asserts the homomorphism, so the paper writes out invariance and additivity. Two harmless misprints: q(-1) should be q(1), and one matrix entry in Lemma 3 should be 2cd - 2ab. **Match**; replaces Max-Banchoff.
- **Apéry 1992, appendix by Morin:** A1(g) states as "well-known" that generic regular homotopies are open and dense; section 3 has the quarter-turn symmetry and lists exactly one quadruple point for Morin-Petit's eversion.
- Still not opened: Max-Banchoff 1981 and Jorge-Meeks 1983 (neither is needed now), Morin-Petit 1979.

**How sources were read.** Direct downloads were refused by this session's network settings, so no PDF was read directly. "Via reader" means the
original's PDF was fetched by a tool in which a small model answers questions and gives short quotes. Those quotes can be wrong, and some come from
poor scans. A person should still compare the rows marked * with the page.

**Result.** No mismatch found that breaks the argument. Four things to fix or know:
1. Max-Banchoff is stated for GENERIC eversions by Nowik, so step 8's limit argument is needed, not optional. No opened source proves that generic ones are dense. Section 2 gives the missing step.
2. Riviere's number beta_0 is for eversions homotopic to the Froissart-Morin one only. PROOF.md does not show its path is in that class, so it would settle Kusner's conjecture, not Riviere's question as he words it.
3. The way Kuwert-Schaetzle's flow converges (smoothly) is not in the wording of Theorem 5.2. It comes from an earlier paper that could not be opened. Two later papers confirm it.
4. Originals not opened: Max-Banchoff, Bryant, Jorge-Meeks, Kuwert-Schaetzle 2001.

| # | Result | Original opened? | Verdict |
|---|---|---|---|
| 1 | Kuwert-Schaetzle 2004, Thm 5.2 * | yes, read in the original (p. 347) | match |
| 1b | Kuwert-Schaetzle 2001, Thm 5.1 | yes, read in the original | match; smooth convergence from Lemmas 5.4 and 5.5 |
| 2 | Max-Banchoff 1981 | NO (no copy found) | secondary only; genericity matters |
| 2b | Hughes 1985, Thm 1 * | yes, via reader | says "every", proof counts generic points |
| 2c | Nowik, Thms 2.3 and 3.9 | yes: arXiv version in the original, all 18 pages, 31 Dec 2026 | generic only; match after the limit argument |
| 3 | Li-Yau 1982, Thm 6 * | yes, read in the original (p. 286) | match; H is the average |
| 4 | Bryant 1984 | NO (blocked); author's abstract page only | not needed by the steps, except inside Kuwert-Schaetzle |
| 4b | Kusner 1987 (Bull. AMS) | yes, via reader, poor scan | not needed; Psi is explicit |
| 4c | Hirsch-Kusner-Maeder-Baumdicker 2110.14367 | yes, via reader | match, not needed |
| 5 | Jorge-Meeks 1983 | NO (no copy found); Hoffman-Karcher survey | match |
| 6 | Smale 1959, Thm A | yes, via reader | match |
| 7 | Riviere 1512.08918 and JEMS version | yes, via reader (first 100,000 characters) | narrower class of paths, see section 7 |
| 7b | arXiv 2506.23359 | yes, via reader | conjecture's wording matches our claim |

## 1. Kuwert-Schaetzle (used in step 5)
Update, 29 Dec 2026: read in the original (Annals 160, p. 347). "Let f0 : S2 -> R3 be a smooth immersion of a sphere with Willmore energy W(f0) <= 8pi. Then the Willmore flow with initial data f0 exists smoothly for all times and converges to a round sphere." No further hypothesis. The proof first uses 16pi for non-round critical spheres (Bryant), then their 2001 Theorem 5.1, whose text ends with smooth convergence. The notes below are from before.
Source: annals.math.princeton.edu/wp-content/uploads/annals-v160-n1-p07.pdf
- Quote: "Let f0 : S2 → R3 be a smooth immersion of a sphere with Willmore energy" "W(f0) ≤ 8π." Then "the Willmore flow with initial data f0 exists smoothly for all times and converges to a round sphere."
- So: R^3 only, <= 8π (the introduction says "less than 8π"), smooth start, no extra assumption reported. 2506.23359 (Theorem A) restates it the same way, with <= 8π.
- Normalisation: "W(f) = 1/4 ∫ |H|² dµ" and "W(f) ≥ 4π with equality only for round spheres". Hence H is the trace and W equals ours. (The reader called H "not the trace"; the value 4π and A° = A - ½ g⊗H show that it is.)
- The proof uses Bryant (non-round Willmore spheres in R^3 have W >= 16π), Li-Yau, and at the end "[KuSch 1, Th. 5.1]", the 2001 paper. Step 5 depends on these too.
- Convergence: Theorem 5.2 does not name the topology. Secondary: arXiv 1906.02454, Cor. 1, "converges smoothly to a standard round sphere"; Rupp, arXiv 2012.03553, has convergence "smoothly, after reparametrization, to a round sphere" and says that by Theorem 5.2 "the reparametrization in Theorem 1.2 is not necessary".
- Our use: start at most 7.53π (as reported to me, not checked here), smooth (analytic Psi plus polynomials), a sphere in R^3. PROOF.md needs only C^2 closeness at one finite time, up to reparametrisation, which is weaker than smooth convergence. **Match**, once the 2001 Theorem 5.1 is checked.
- 2506.23359 instead rescales [0,∞) to [0,1) and adds the limit sphere. PROOF.md's finite-time line is safer.

## 2. Max-Banchoff, Hughes, Nowik (used in step 8)
Sources: cs.brown.edu/~jhughes/papers/Hughes-APT-1985/paper.pdf ; arxiv.org/pdf/math/9808046 ; u.math.biu.ac.il/~tahl/papers/Quadruple.pdf
- Hughes, title and Theorem 1: every eversion of S^2 in R^3 has a quadruple point. No hypothesis is stated, but the proof is "Counting generic quadruple points, mod 2", and he does not discuss degenerate eversions. He says Max-Banchoff "have shown that every eversion" has one.
- Nowik on Max-Banchoff: "any generic regular homotopy of S2 in R3 which 'turns S2 inside out' has an odd number of quadruple points." His Theorem 2.3: "Every generic eversion of the sphere has an odd number of quadruple points." Theorem 3.9: closed generic homotopies in R^3 have an even number. "Generic" is not defined in the arXiv version; the author's copy (seen through a reader) says "defined in a natural way", with a pointer to Max-Banchoff.
- Update, 31 Dec 2026: Nowik read in the original (arXiv:math/9808046v1, 11 Aug 1998). The first quotation is on p. 1, Theorem 2.3 on p. 3, Theorem 3.9 on p. 9; all match. An eversion there is a regular homotopy from one isotopy class of embeddings of S^2 in R^3 to the other (p. 3). Generic homotopies have generic ends (p. 4). Theorem 2.3 follows from Theorem 2.2 (closed generic homotopies of the sphere have an even number) and the one quadruple point of the Froissart-Morin eversion. Theorem 2.2 uses Lemma 1 of Max-Banchoff, so this is not an independent proof. The paper's lower bound rests on Hughes and does not need it.
- 2506.23359, Theorem B, cites Max-Banchoff as "Every regular homotopy between two round spheres of opposite orientation has a quadruple point."
- **Does step 8's limit argument work? Yes, in my judgement, with these details added:**
  a. The path is continuous into C^1 immersions (true for ours, and part of the usual definition). A path continuous only in C^0 would not do.
  b. Density: smooth the path, then perturb it. Quadruple points are zeros of a map from quadruples of distinct points times time (dimension 9) into (R^3)^3 (dimension 9), so standard transversality makes them isolated. Full genericity also needs the usual conditions on double and triple points. No opened source writes this out; cite a transversality theorem or prove it.
  c. The ends are embedded and embeddings are C^1-open, so the ends can be kept fixed, or the slightly moved ends joined back through embeddings. No quadruple points are added.
  d. Each approximating path has a moment t_n with four distinct points meeting. C^1 closeness on a compact family gives one radius on which all the maps are one-to-one, so the four points stay apart. A subsequence converges to a true quadruple point of the original path.
- PROOF.md has d, assumes b and omits a and c. **Match after this repair.** It affects only the floor (>= 16π), not the existence of the path.

## 3. Li-Yau (used in step 8)
Update, 29 Dec 2026: read in the original (Invent. Math. 69, p. 286). Theorem 6: "Let psi: M -> R^n be an immersion of a compact surface. Suppose there is a point p such that psi^-1(p) = {x_1,...,x_k} where x_i's are all distinct points in M. Then the integral of |H|^2 is >= 4k pi." H is the average curvature: p. 270 gives 2 pi^2 for the Clifford torus, and (5.3) reads m^2 * integral |H|^2 = sum of integrals of (Laplacian X_i)^2. Question settled.
Source: scispace.com copy of Invent. Math. 69, section 5
- Theorem 6, paraphrased from a garbled scan: for an immersion φ: M → R^n of a compact surface with φ^-1(p) = {x_1..x_k}, "where xi's are all distinct points in M", ∫|H|² >= 4kπ.
- Normalisation matters: if H were the trace, the bound would be four times weaker for our W. The reader found no explicit statement, only an indirect sign that H is the average. Independent check: Kuwert-Schaetzle (A.17) states Li-Yau as density <= W/(4π) with W = ¼∫|trace|². At a point with four sheets the density is 4, so W >= 16π in our normalisation.
- No embeddedness or transversality needed; any n; compact without boundary. **Match.**

## 4. Bryant, Kusner, index
- Bryant: not opened. His abstract page says, in paraphrase, that compact genus-0 extremals are conformally minimal surfaces and the critical values on 2-spheres are discrete. Steps 1 and 2 build Psi explicitly and compute W, so they do not need his classification. Do not cite him for more without opening the paper.
- Kusner 1987: W(M') = ∫H² da; equality W = 4πp exactly for conformal compactifications of complete minimal surfaces with p embedded flat ends; the compactification is "unbranched" exactly when each end is embedded. This supports W(Psi) = 4·4π = 16π independently of step 2. **Unclear:** the reader gives his sphere examples N_p (2p ends) for "even p > 2", which would leave out our 4-end case p = 2. This may be a scan error for p >= 2. It does not matter here because Psi is explicit.
- 2110.14367: Theorem 1.1, index = W/(4π) - 3 for unbranched inversions of complete minimal spheres with embedded planar ends; Corollary 3.7, index 1 when W = 16π. Consistent with a single downhill direction, but PROOF.md certifies the descent directly and does not need it.

## 5. Jorge-Meeks (used in step 2)
Read in: Hoffman-Karcher, arXiv math/9508213, Theorem 2.3 (credited to Gackstatter and Jorge-Meeks). Original not opened.
- ∫K dA = 2π(χ(M) - Σ d_j) for a complete, regular, conformal minimal immersion of finite total curvature; d_j = 1 exactly when end j is embedded. All ends embedded, genus k, r ends: "-4π(k+r-1)".
- The formula does not need the whole surface to be embedded, only each end near infinity. X crosses itself, so this matters, and it is fine.
- Our use: k = 0, r = 4 gives -12π, degree 3, W(Psi) = 12π + 4π = 16π. χ(M) = 2 - 4 = -2, and 2π(-2-4) = -12π agrees. **Match**, given step 1's facts that X is regular and that each end is simple and embedded.

## 6. Smale (used in step 7)
Source: AMS copy of Proc. AMS 10 (1959) 621-626
- Theorem A: the space of "all orientation preserving C∞ diffeomorphisms of S2 has as a strong deformation retract the rotation group SO(3)" (scan errors corrected). Topology C^r, with r fixed, 1 <= r <= ∞.
- So any orientation-preserving diffeomorphism joins to the identity by a path continuous in C^r. **Match.** Reparametrising a round sphere keeps W = 4π.

## 7. The conjecture and the allowed paths
- 2506.23359, "16π-Conjecture (Kusner, 1984)": "There exists a sphere eversion H" with W(H_t) <= 16π for all t. An eversion is "a regular homotopy connecting two round spheres of opposite orientation". W = ∫H² with H = ½(κ1+κ2), as ours. So one path as in PROOF.md is exactly what is asked. **Match.**
- It builds the second half by "reversing the orientation and the temporal direction of the first half", as in step 6. Question 1.12 asks whether the 12π result extends to 16π with "quadruple points"; a yes would imply the conjecture. PROOF.md does not answer Question 1.12.
- For the flow route it says "it is not known whether the Willmore flow exists for all time and converges to a round sphere". PROOF.md uses the flow only below 8π, so this open problem does not affect it.
- Riviere, Corollary I.1: beta_0 is the infimum of max W over "continuous paths of C2 immersions into R3 joining the standard sphere S2 with the two opposite orientations and homotopic to the Froisart-Morin sphere eversion". "Hence using Li-Yau's result we deduce that β0 ≥ 16π." He asks "Is it true that in Corollary I.1, β0 = 16π ?" (Open Problem 3 in the journal, 4 on arXiv).
  - Weak immersions: his main theorem uses W^{2,4} immersions with that topology, but the paths in the corollary are C^2. Smooth paths qualify, so the weak class is no obstacle to the upper bound.
  - Floor for weaker classes: W^{2,4} surfaces embed in C^1, so step 8 carries over. W^{2,2} does not embed in C^1, so step 8 says nothing about such paths. Keep the "exactly 16π" claim to smooth (or C^2) paths.
  - Homotopy class: he gives π_1(Imm(S^2,R^3)) = Z_2 × Z, so eversions fall into infinitely many classes (my inference). PROOF.md does not identify its class. To claim beta_0 = 16π in his sense, show its path can be deformed to Froissart-Morin.

## Suggested edits to PROOF.md
- Step 5: say that smooth convergence comes from Kuwert-Schaetzle 2001, Theorem 5.1, through Theorem 5.2.
- Step 8: quote the generic statement, then add points a to d.
- Claim: say "among smooth regular homotopies", and that Riviere's class is not settled.

## For a person with library access, in this order
1. Kuwert-Schaetzle 2001 (J. Differential Geom. 57, 409-441), Theorem 5.1: the convergence.
2. Max-Banchoff 1981: the exact theorem and its meaning of "generic".
3. Li-Yau, Theorem 6: definition of H.
4. Jorge-Meeks 1983 and Bryant 1984: the exact statements.
