# Lean check of the argument by hand: some steps only

1 January 2027. AI-made, not reviewed by any mathematician.

The paper has two arguments. Lean has checked the second (Appendix A) and the lower bound in full; those files are in `certify/exact/lean-kernel/`. Of the first, the argument by hand (sections 3 to 10 of the paper), Lean has checked the steps listed here. **This is not a check of that argument as a whole.** No mistake was found in the steps that were formalised.

Lean's kernel and a second checker (nanoda) accept everything below. Axioms used: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no axioms of our own, no Mathlib.

Run `SECOND=1 bash check.sh` (about 2 minutes, Lean 4.37.1). It uses twelve of the files in `certify/exact/lean-kernel/src` and the 15 files in `src/`.

## Checked

| Step of the paper | Lean theorem (file) | What it says |
|---|---|---|
| Lemma 4.1 (ends), in a weaker form | `height`, `grows` (Ends) | near a simple pole a with real residues the height in the direction N is -2k\|u\|^2 log\|z-a\| plus a bounded function, and the sign of k decides the side to which the end grows |
| Section 7, Stage 3 | `exists_σ`, `immersed`, `ends`, `signs` (Stage3) | the number sigma of equation (3) exists; p and q have no common zero; the residues are real; a surface with these data exists away from the poles; the ends at 1 and -1 grow towards N for beta > 0, the ends at eta and -eta towards -N (the signs (4)) |
| Section 8, the three limits | `Par.lim_K`, `lim_L`, `lim_K'` (Limits) | as beta tends to 1 the scaled data tend to those of the three catenoids, at each point |
| Section 9, the three heights | `sides` (Sides) | both round spheres hang down from their neck point, and the neck grows down at one end and up at the other: exactly one good side |
| Lemma 4.3 (caps), for a single end | `capping`, `cap_loss` (Reg, Tail) | see below |
| The touching cap | `cap_touch`, `cap_sphere`, `sphere_0` (Sides, Sph) | the cap meets the catenoid with first derivatives and lies on a round sphere, and a piece of a round sphere has E = 0 |

Lemma 4.3 in Lean: let the end be the graph of w log rho + d + (odd part) + (small part), with derivatives of order i at most C/rho^(1+i) and C/rho^(2+i), Lipschitz up to order two, and 0 < w <= C. If w rho_1 >= M0(C), the capped end has less energy E than the old one. M0 is an explicit formula in C alone, so it also works for w tending to 0. The cut-off and the catenoid are explicit (`cut`, `jcat`), and the new height fits at both edges with first derivatives (`newh_ends`). `cap_loss` gives the loss pi w^2/rho_1^2 with an explicit error.

## Not checked

- That the ends of Stages 2 and 3 have the form assumed in Lemma 4.3 (in the paper: "by Cauchy's estimates").
- Lemma 4.2 and Lemma 4.6, and the uniform passage to the chain of catenoids (Stage 4).
- The formulas of Stages 1 and 2, the energies of the capped catenoids and of the last neck.
- Joining everything into one path. The Gauss-Bonnet theorem and Smale's theorem on diffeomorphisms of the sphere would be assumed.

## Numbering

Comments inside the files use the numbering of an earlier stand-alone text of the argument. Its Lemmas 2.1, 2.2, 2.3 and 2.4 are Lemmas 4.1, 4.2, 4.3 and 4.6 of the paper, and its sections 2 to 7 are sections 4 to 9 of the paper.
