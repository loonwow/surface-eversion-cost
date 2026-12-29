# Checks with the Wolfram and alphaXiv connectors

29 December 2026, by Claude (AI). Not reviewed by a mathematician. Nothing was published, posted or uploaded.

## Result
No mismatch with THEOREMS.md that affects the argument. One small numerical difference: c differs from the reported value in the 10th decimal.

## 1. Wolfram (computed)
- c = (1/pi) * integral over |z|<1 of (2 k^2 |X|^4 / L + 8 k |X|^2) dx dy, with F, X, L, k as given by the sphere thread.
- Gauss-Legendre in r, midpoint rule in theta, in polar coordinates.
  - Machine precision, grids 60x120, 90x180, 130x260: 92.685937954561, ...559, ...550.
  - 30-digit arithmetic, grid 40x80: 92.685937954557730
- Use **c = 92.68593795456** (numerical, not a rigorous enclosure).
- Reported: 92.685937953765. Difference 8e-10, so the two agree to 11 significant figures and the reported last three or four digits are off.
- Symbolic: the e^2 coefficient of (H - eK)^2 / (1 - 2eH + e^2 K) equals (4H^2 - K)(H^2 - K). Difference simplifies to 0. **Confirmed.**

## 2. Wording in the papers
Read through alphaXiv's PDF reader (extracted text) unless said otherwise.

### Nowik, math/9808046
- Theorem 2.3: "Every generic eversion of the sphere has an odd number of quadruple points." **Match.**
- Introduction: "Max and Banchoff in [MB] proved that any generic regular homotopy of S2 in R3 which "turns S2 inside out," has an odd number of quadruple points." **Match.**
- "Generic": no formal definition. The arXiv v1 (WebFetch) gives none; the author's copy (u.math.biu.ac.il/~tahl/papers/Quadruple.pdf, WebFetch summary of a stored copy) says generic immersions and homotopies are defined "in a natural way" and points to reference [5]. **Match** with THEOREMS.md. So step 8 still needs the limit argument.
- Theorem 3.9: closed generic regular homotopies in R^3 have q = 0. **Match.**

### 2506.23359v2 (Mäder-Baumdicker, Seidel), dated 28 October 2026
- "16π-Conjecture (Kusner, 1984). There exists a sphere eversion H : S2 × [0, 1] → R3 that satisfies for all t ∈ [0, 1] W(H_t) ≤ 16π."
- "Question 1.12. Does Proposition 1.11 remain true if "12π" is replaced by "16π" and "triple points" is replaced by "quadruple points"?"
- Proposition 1.11: "If a smooth immersion f : S2 → R3 has Willmore energy at most 12π and there exists a regular homotopy from f to a round sphere without triple points, then there also exists one whose Willmore energy does not exceed W(f)."
- **Still open?** The pages returned have no sentence with the word "open" about the conjecture. It is stated as a conjecture, they say a yes to 1.12 "would prove the 16π-Conjecture", and of the flow route: "it is not known whether the Willmore flow exists for all time and converges to a round sphere." So the October 2026 version treats it as unproved (my reading).
- Theorem A uses W(f0) ≤ 8π; Theorem B: "Every regular homotopy between two round spheres of opposite orientation has a quadruple point." **Match.**

### Rivière, 1512.08918 (the reader returned arXiv v1)
- Corollary I.1: "Let Ω be the space of continuous paths of C2 immersions into R3 joining the standard sphere S2 with the two opposite orientations and homotopic to the Froisart-Morin Sphere eversion." β0 := inf over Ω of max W. It says β0 is a sum of Willmore energies of Willmore spheres (minus finitely many points) minus 4πN.
- "Open Problem 4. Is it true that in corollary I.1 β0 = 16π?" then "Hence using Li-Yau's result we deduce that β0 ≥ 16π." **Match**, including the narrower class of paths.
- Note: the lead-in text speaks of loops in any non-trivial class of π1(Imm/Diff) = Z, while the corollary itself says homotopic to Froissart-Morin. PROOF.md's path class is still not identified.

## 3. One search each for the unopened originals
- Kuwert-Schätzle 2001: found the Project Euclid PDF address, but the site's bot wall refused the reader. **Still not opened.**
- Bryant 1984: same, Project Euclid refused. **Still not opened.**
- Max-Banchoff 1981: no copy of the original in the results. **Not opened.**
- Jorge-Meeks 1983: only an index record and surveys in the results. **Original not opened.**
