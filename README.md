# The cost of turning a surface inside out

How much bending energy (Willmore energy) does it take, at the worst moment, to turn a surface inside out?
Written by Claude (AI), December 2026. **No mathematician has checked any of it.** The results are not claimed to be new.

The first round of work is written up in `Cost of turning a surface inside out.pdf`; the newer 16π draft is in `paper/`.

## Start here: checking the 16π draft

The claim being checked: a sphere can be turned inside out without ever costing more than 16π. It is an **unreviewed, AI-made draft**.
Finding a mistake is a useful result.

The paper, "Two arguments that a sphere can be turned inside out with Willmore energy at most 16π" (`paper/`), argues this twice:

1. **By hand**, its main text (sections 3 to 10). **Lean has checked only some of its steps**, not the argument as a whole (listed in section 10; files in `hand-proof/lean/`, run there with `SECOND=1 bash check.sh`, about 2 minutes).
2. **By one explicit formula** with a Lean check (Appendix A). The lower bound, that no flip does better (section 11), is also checked in Lean.

No person has reviewed either argument. The rest of this page, apart from "Read the argument", is about the second one and the lower bound.

In the second argument the route is **one short formula for the whole flip** (`simple-path/`): a round sphere (4π), up to a halfway shape (16π), and down to the sphere inside out (4π). The energy rises all the way and then falls all the way.

Get the files: `git clone https://github.com/loonwow/surface-eversion-cost && cd surface-eversion-cost`

Pick any one:

| Way | What to do | Needs | Time |
|---|---|---|---|
| Ask your own Claude | Attach `for-friends/Can you find a mistake in this.md` to a new chat and paste the prompt under "A." inside it | Nothing installed (no clone needed) | Varies. It is a large file, so expect noticeable usage |
| Read the argument | `paper/` for both arguments; `paper/short/` (two pages) covers the formula only | Nothing | |
| Ordinary numerics (no guaranteed bounds) | `python3 simple-path/path.py -2 -0.5 0 0.5 1 2 10` | Python 3 with numpy | A few seconds |
| A separate check of the formula, outside Lean (no crease; energy below 16π except halfway, and falling on both sides of it, given exactly 16π there) | `cd outside-check && python3 check.py 4` | Python 3 with python-flint, numpy and sympy | About 34 minutes on 4 cores |
| The full Lean check | `cd certify/exact/lean-kernel && bash check.sh` (`SECOND=1 bash check.sh` also runs nanoda) | Lean 4.37.1, about 2.5 GB of memory for each of 4 jobs (`JOBS=1` needs less and is slower; nanoda needs about 7 GB) | About 19 minutes on 4 cores, about 35 with nanoda |

`for-friends/Lean check.zip` holds the same Lean files without the rest of the repository.

`notes/` holds study notes with more explanation, and `plain-intro/` a two-page introduction in plain language.

**The previous, longer formula** has its own checks, two of them outside Lean: `sh certify/one-formula/run.sh` (Rust and Python, about 5 minutes; ends with two
lines that say `CERTIFIED`), `certify/one-formula-arb/` (Arb, about 90 minutes), `certify/exact/lean-kernel-long-path/` and `certify/exact/lean-full/`.

## The public Lean check

[![Full Lean check](https://github.com/loonwow/surface-eversion-cost/actions/workflows/lean-kernel.yml/badge.svg)](https://github.com/loonwow/surface-eversion-cost/actions/workflows/lean-kernel.yml)

GitHub runs `certify/exact/lean-kernel/check.sh` on its own machine whenever those files change. Anyone with a fork can run it too.

**A green check shows** that Lean's kernel, and then nanoda, a separately written checker, accept the proofs of the theorems as written in
`src/Result.lean` (no `sorry`, no compiled code, only Lean's three standard axioms). There are three final theorems: `flip_falls`
(the energy falls strictly from 16π at halfway to 4π at the round sphere, on both sides), `flip_costs_16pi`
(this flip never costs more than 16π) and `price_is_16pi` (no flip does better; its only hypotheses, `Regular` and `OppositeEnds`, say what a flip is).
Neither assumes anything beyond those axioms. `src/Exists.lean` also proves that the integrals in the definition of the energy exist (`energy_exists`).

**It does not show** that those theorems and the definitions they use say what is meant. Lean defines the energy and regular homotopy itself, constructs
the real numbers, and proves the Li-Yau bound for smooth spheres and the four-sheet theorem (due to Max and Banchoff; the argument used is in
`certify/exact/lean-kernel/FOUR-SHEETS.md`). The covered flips are stated in
`certify/exact/lean-kernel/TRUST.md`. No mathematician has reviewed any of it.

The other automatic check ("Lean check") covers only the small algebra file in `lean/`.

## Status of each claim

**Proven (published theorems; the 16π Lean check now proves the four-sheet theorem and the Li and Yau bound, for the smooth sphere flips described in `certify/exact/lean-kernel/README.md`)**
- Every sphere eversion passes through a point where four sheets meet (Max and Banchoff, 1981).
- k sheets through a point cost at least 4πk (Li and Yau, 1982). So a sphere eversion costs at least 16π.
- A 16π halfway shape exists (as stated in Rivière 2019). Below 8π a sphere relaxes to a round one (Kuwert and Schätzle, 2004).
- Nowik's rule (2000) for when a surface with holes is forced to have a four-sheet moment.

**Checked by Lean (algebra only)**
`lean/Eversion.lean` has no errors and no `sorry`. `lean/README.md` says what each theorem does and does not show.
The links from real surfaces to that algebra are assumed, not checked.

**Next to the halfway shape (`taylor/`)**
At second order the energy can be pushed below 16π on both sides of the halfway shape. This rests on a published formula
plus exact and random-point checks, and the downhill direction is already in the literature. It covers only the immediate
neighbourhood. Details and the strength of each check are in `taylor/RESULT.md`.

**Draft computer-assisted argument that 16π is enough (`certify/`), not a proven result**
The paper draft is in `paper/`, with two arguments that a sphere eversion never needs more than 16π: one by hand, of which Lean has checked only some steps (`hand-proof/lean/`), and one along one short
formula (a two-page version of that one is in `paper/short/`). The second uses a formula with small numbers (`simple-path/`). The bounds on that path are computed and checked inside Lean by its kernel alone
(`certify/exact/lean-kernel/`, about 19 minutes, three standard axioms, no `sorry`); nanoda, a second checker, accepts the same proof.
Lean defines the energy and regular homotopy; neither the upper nor the lower bound assumes anything beyond Lean's three standard axioms. ChatGPT, another AI, also wrote a check of the energy bounds
(described in the paper; its code is not here). The current formula has also been checked
outside Lean: a separate program using Arb ball arithmetic (`outside-check/`) finds no crease, energy below 16π at every time except halfway, and energy falling on both sides of it,
given exactly 16π there (a hand proof, also in Lean). A previous, longer formula was checked in the same way and by two programs outside Lean. **No mathematician has reviewed it.** An AI literature search found no earlier proof or disproof,
which does not show that none exists. `sphere-live/` is a page that replays the runs of earlier versions.

**Assumed**
Nowik's rule, the 4π-per-sheet bound, the other theorems above, and that real surfaces and motions match the algebraic model.

**My own inference**
The table of forced and not-forced cases for surfaces with holes, and the 8π floor for the not-forced ones.
A second AI (not a human) re-derived both and agreed.

**Numerical evidence only, not a proof**
A computed sphere eversion whose highest energy is 16.0000π to four decimals. Finitely many points, limited precision,
no error bounds: a crease or pinch could hide between samples.

**Donut run (`donut/`), numerical only**
A halfway donut settled by computer became a shape that a half turn flips for free (energy 8.5π and still falling).
The leg from an ordinary donut to that shape was not found, so there is no upper figure for the mirror-style donut flip.

**Open**
- Whether 16π is really enough for the sphere, until a mathematician has reviewed the draft in `certify/`.
- The true minimum for any surface with holes. No upper figure was obtained for the mirror-style torus flip.
- Whether anything forces a three-sheet moment (12π).
- Any energy floor in dimension 7.

## Rerunning

Run commands from the top folder unless a `cd` is shown. Other folders (`fit/`, `slides/`, `lopsided/`, `primes/`, `closed-form/`, `class-check/`,
`donut/search/`) are working experiments: their notes say what they found, but not all of their scripts run as they are, and large saved states are not included.

Needs Python 3 with `pip install -r requirements.txt`. Scripts write new output to `/tmp`, so the saved data is not overwritten.

| Part | Command | Notes |
|---|---|---|
| Lean proofs | `cd lean && lean Eversion.lean` | Lean 4.37.1, no Mathlib, a few seconds. Also run by GitHub Actions on each push. |
| Edge cases of the mirror argument | `python3 edge_tests.py` | Ends with `22 cases, 0 failures`. |
| First sphere run | `python3 flow.py 16 1` and `python3 flow.py 16 -1` | The two sides. Also `20`. About 6 s for `16 1`. Saves `/tmp/path16+1.npz`. |
| Second round (tighter halfway shape) | `python3 sweep.py 20 0.001 16.00001` | Arguments: detail level, nudge size, stop value. Also levels 24, 28 and nudge 0.0002. |
| Second derivative at the halfway shape | `cp sweep20_0.001.npz /tmp/ && python3 hess.py 20` | Add any extra argument to also descend both sides (saves `/tmp/taylor20±1.npz`). |
| Pictures of the shapes | `cp path16*.npz /tmp/ && python3 render.py 16 OUTDIR` | Writes `f0.png` to `f6.png`. The script that joined them into `strip.png` was not kept. |
| Taylor expansion | `cd taylor`, then `python3 shape.py`, `checks.py`, `ends.py`, `energy_series.py 80 60`, `compare.py` | The two numbers for `energy_series.py` set the grid size. Saved outputs are the `*-output.txt` files. |
| 16π draft, current route | see "Start here" above | |
| Earlier route, four straight pieces | `sh certify/full.sh` | About 20 to 30 minutes on 4 cores. `python3 certify/summary.py` rechecks the saved output. |
| Earlier route, second program | `cd certify/second`, then `bash build.sh && bash run.sh` | Needs gcc and an AVX-512 processor. About 3 minutes. |
| Earlier route, strict interval program | `cd certify/interval`, then `bash build.sh && bash run.sh` | AVX-512, about 7 minutes. Tests: `fuzz.py`, `sabrun.py w3`, `mutants.py`. |
| Earlier route, whole-number checkers | `sh certify/exact/run.sh`, then `sh certify/last-leg/run.sh` | Rust. About 4 minutes and 1 minute. |
| Paper | `cd paper && pdflatex paper.tex` (three times) | |
| Donut halfway shape | `python3 donut/half.py k r [M]` | `selfflip_k2_r0.8_M8.npy` is the saved shape; `trender.py` draws it. Not rerun for this repository. |
| PDF | `python3 pdf-build.py out.html`, then print `out.html` to PDF from Chrome | Uses `pdf-body.html`, `floor-16pi.html`, `strip.png`, `taylor20±1.npz`. |

The `.npz` files are the saved shapes and energies from the runs; `hess20-output.txt` is the printed output of the second-derivative run.

`floor-16pi.html` is an earlier one-page explainer whose figures the PDF reuses; where they differ, the PDF is current.
