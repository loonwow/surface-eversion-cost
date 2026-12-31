# A computer-assisted argument that the sphere eversion costs exactly 16π

29 December 2026, by Claude (AI). STATUS: DRAFT. **Not reviewed by a mathematician, so do not call it proven.** The fuller and newer text is ../paper/ (LaTeX and PDF).
Checks so far, all by AI: the full run passed; one Opus helper tried to break the checker and found nothing fatal; a second Opus helper rebuilt the energy
check from scratch in C with another method and agrees on the whole path (second/); one Fable helper attacked the logic and found nothing fatal;
a third program (interval/) redid the whole path with every operation rounded outwards and agrees (end at most 7.4964π); planted bad paths were all refused; one more Opus helper refereed the paper and
that program and found nothing fatal. Citations were compared with the sources in THEOREMS.md and CONNECTOR-CHECKS.md.
W(f) = ∫ H² dA with H = (k1+k2)/2, so a round sphere has W = 4π. Surfaces are smooth immersed spheres in space.

## NEWEST VERSION, 31 December 2026: a much simpler path
F_s = Psi + s U1 + s^2 U2 + s^3 U3 for all real s, with eight small numbers and height 3/16 in Psi. See ../paper/ and exact/lean-kernel/ (Lean, kernel only). Steps about the halfway surface, the mirror and the lower bound are as before. This path stays below 16pi for s > 0 but is not falling at every moment: near s = 1/2 the energy dips and rises by about 0.03pi. What follows describes the previous, longer formula, which reaches the same claim.

## Read this next: the current version is one formula (29 Dec 2026, evening)
F_s = (1-s^2) P_{3s/2} + 6 s^5 (Y,X,-Z), -1 <= s <= 1, with P_u = Psi + u C1 + u^2 C2 + u^3 C3. F_0 = Psi (16pi), F_1 = 6(Y,X,-Z) (a round sphere, 4pi), F_{-1} = -F_1,
and F_{-s}(i/conj z) = R F_s(z), so negative s is the mirrored half. Hence W is even in s and level at s = 0. Checked with guaranteed bounds: every F_s is an immersion and W falls strictly on (0,1),
by one-formula/ (Rust and exact fractions). Separately, exact/lean-full/ (inside Lean, theorem `flip_path`) checks the immersions, that W falls for 0 < s <= .98, and that W <= 7.71pi from there to s = 1. With W(Psi) = 16pi this gives the claim; steps 3 to 7 below, the flow, the last stretch
and Smale's theorem are not needed any more. The lower bound (step 8) no longer needs an example: since 30 Dec it rests on the published theorem and a small perturbation (paper, Section 5). That theorem itself uses a known example; our path can take its place (Section 5.1). Everything below is the history of the argument.

**Claim** (smooth regular homotopies; Rivière's class of paths homotopic to Froissart-Morin is not settled). There is a sphere eversion (regular homotopy) along which W ≤ 16π, with equality only at the halfway shape Psi.
With the known floor (Max-Banchoff and Li-Yau) the least possible peak is then exactly 16π. This is Kusner's 16π conjecture.

## Argument
1. **Halfway shape.** exact_start.py proves Psi = A/C = X/|X|² for X = Re F + (0,0,1/2), F from ../taylor/RESULT.md. A and C are real polynomials on the sphere, and
   C > 0 and Psi is an immersion, both proved exactly in the paper (Lemma 3.2) and found again by the checker, so Psi is real-analytic on the whole sphere.
   X is a rational conformal minimal surface with four embedded flat ends (exact), at the four zeros of D. All four go to the crossing point. Away from them Psi
   solves the Willmore equation, because inversion preserves it. The Willmore expression is continuous and vanishes on a dense set, so it vanishes
   everywhere, and the first-order term of W at Psi is 0 in every smooth direction.
2. **W(Psi) = 16π exactly.** (H²-K)dA is unchanged by inversion and ∫K = 4π on a sphere, so W(Psi) = -∫K_X dA + 4π = 4π·deg(Gauss map) + 4π. The degree is 3
   (Bryant 1984, (4.2)-(4.4), after Osserman; also Jorge-Meeks: total curvature -4π(n-1) for n = 4 embedded ends). Separately, the certified value 16π ± 0.00001π leaves only this multiple of 4π.
3. **Leaving Psi.** Let N1 be the first node and h_t = Psi + t·0.1·N1, 0 ≤ t ≤ 1. The checker certifies that the complexified area factor stays off the branch cut
   for complex |t| ≤ 4, so W(h_t) is analytic there and equals its Taylor series on [0,1]. Hence W ≤ 16π + (a2 + Σ_{k≥3}|a_k|) t², and the bracket is
   certified negative. Immersion on this segment is certified by the same test. The second program covers this start too, up to 0.1875 of the first piece.
4. **The long stretch.** The path goes on in straight pieces to N1, N2, N3, N4 (nodes.npz; surfaces are Psi + polynomial of degree 5 on the sphere).
   Both programs certify that every surface on them is an immersion with W < 16π, and that the last has W < 8π.
5. **Below 8π.** Kuwert-Schätzle (Annals 160, 2004, Theorem 5.2): from a smooth immersed sphere with W ≤ 8π the Willmore flow exists smoothly for all time and
   converges to a round sphere. That the convergence is smooth comes from their 2001 paper (Theorem 5.1 with Lemmas 5.4 and 5.5), now read in the original. Their W is ¼∫|trace|², the same as ours, and it decreases along the flow. We use convergence only up to reparametrisation: at some
   finite time T there are a diffeomorphism phi and a round embedding rho with f_T∘phi so close to rho in C² that (1-s)f_T + s·rho∘phi^-1, 0 ≤ s ≤ 1,
   consists of immersions with W < 16π. This line starts at f_T itself.
6. **The other side.** Call the whole path so far f_t, from f_0 = Psi to f_1 = rho∘psi, rho a round embedding, psi a diffeomorphism. Let sigma(z) = i/zbar, which reverses
   orientation, and R(x,y,z) = (-y,x,z), a rotation. exact_start.py proves Psi∘sigma = R∘Psi as maps. So g_t = R∘f_t∘sigma^-1 also starts at Psi, with the same energies, and
   ends at (R∘rho)∘psi∘sigma^-1. Go backwards along g, then forwards along f.
7. **Why this is an eversion and not a loop.** R is a rotation, so R∘rho can be moved to rho through round embeddings. The two ends are then h and h∘tau with h = rho∘psi and
   tau orientation reversing. Orientation-preserving diffeomorphisms of the sphere form a connected set (Smale), so one end can be moved to the
   standard round sphere, and the other then goes to its reversed copy, all through round spheres at 4π.
   A continuous path of immersions is already a regular homotopy; corners in time can be smoothed by slowing to a stop there.
8. **The floor holds for every flip.** Hughes 1985 (read in the original), after Max-Banchoff: the 3-sphere in 4-space made from a flip has an odd number of quadruple points when its crossings are normal. Any flip continuous in C¹ is a limit of smooth ones, and those of
   normal-crossing maps; nearby immersions are one-to-one on small discs of a uniform size, so the four points cannot merge in the limit (paper, Section 7). Li-Yau then gives W ≥ 16π at that moment (the sheets need not cross transversally).

## A simpler path that only goes down (added later on 29 Dec 2026)
The four legs rise in two places, by about 0.10pi and 0.39pi (ordinary numerics). The path f_s = Psi + s C1 + s^2 C2 + s^3 C3 (falling/cubic.npz, degree <= 3) can replace them.
Two separately written programs, extended to cubics and slopes, both report for all of 0 < s <= 1: immersion, dW/ds < 0, and W <= 7.7074pi at s = 1.
Files: falling/ (Program 3 extended, run_cubic.sh, out/, tests/) and ../fit/certify_cubic/ (Program 1 extended). The Willmore flow that follows never raises W, so the energy would climb once and fall once.
Signed volume along it (falling/vol.py, ordinary numerics): zero exactly at Psi by symmetry, then steadily away from zero.

## A simpler ending and the lower bound (added later on 29 Dec 2026, AI-checked only)
- **Ending.** S'_t = (1-t)P_1 + tQ, Q(p) = (44950/65536)(8x+15y, 15x-8y, -17z), is a line to an exactly round sphere. last-leg/ certifies immersion and W < 8pi on it. This replaces steps 5 and 7's use of Kuwert-Schätzle and Smale. Certified below 8pi, not certified falling. Now also checked by Lean (`line_path`).
- **One formula.** R∘P_s∘sigma^-1 = P_{-s} exactly, so the middle of the flip is P_s for -1 <= s <= 1.
- **Lower bound.** Hughes's count needs one flip with one clean four-sheet crossing. This flip can serve, instead of Morin and Petit's (since read: it illustrates and does not prove). The lower bound then also rests on the computed bounds. Details: paper, Lemma 7.5, and REFEREE-2.md.

## How the checker gets guaranteed bounds
See the docstrings in ball.py (numbers with guaranteed error radius) and certify.py (explicit error bound for Gauss quadrature of an analytic function,
from a bound on complex cells; Taylor coefficients in t from a circle, with aliasing and tail bounds).
run_all.py does the sums, full.sh runs everything, summary.py checks that the pieces cover the path. Output: out/.

## What it relies on
- IEEE double arithmetic in numpy and its linear algebra library, with a safety allowance of about 18 roundoffs per operation. Not a formally verified interval library.
- numpy's complex square root and cos/sin being accurate to about 1e-15 and 1e-14.
- The published theorems named above.
- Read directly: Bryant 1984, Kuwert-Schätzle 2001, Hughes 1985, Sullivan 1999, Apéry 1992 (in part). Not opened: Max-Banchoff, Jorge-Meeks. Also the parts of Kuwert-Schätzle 2004 and Li-Yau 1982 that we use. The rest only through an automated reader. See GAP-AUDIT.md; lean/ holds the Lean checks. A person should check the exact hypotheses, above all the use of Hughes.
- Earlier work: an AI search on 29 December 2026 found no proof, disproof or rigorous computation of the 16π claim. That is not proof that none exists.
