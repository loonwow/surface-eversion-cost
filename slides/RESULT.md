# Downhill slides from nudged copies of the 16π halfway shape (2026-12-29)

Label: NUMERICAL EVIDENCE, assistant-run, no human check. Not a proof, not a new result.

## What was done
Start: the relaxed Morin halfway sphere (W = 16.00001π, from sweep28_0.001.npz). Nudge it, then lower the
bending energy W step by step (L-BFGS, small steps) and watch. 1,271 runs in a cloud container.

Nudge kinds (random seeds; none keeps the 4-fold symmetry except "sym"):
- below-*: the known downhill direction (either sign, size 0.03 or 0.1 of the radius) plus as much random
  noise as still starts under 16π. Noise: low / mid / high detail, or 1 to 3 narrow bumps.
- low, mid, high, bump, vec, sym, big: noise only (normal pushes, bumps, or a full 3D push). These start ABOVE 16π
  (16.004π to 34π), so they test "does anything get stuck or break nearby", not the 16π claim itself.

Grids: harmonic degree L = 20, 28, 36, 48 (441 to 2,401 modes per coordinate). Energy re-measured on a finer grid.

| set | runs | start drawn properly | reached target |
|---|---|---|---|
| L=20, 560 nudges, stop under 7.5π | 560 | 537 | 537 |
| L=28, same 560 nudges | 560 | 541 | 541 |
| L=36 | 55 | 53 | 53 |
| L=48 | 14 | 14 | 14 |
| strict method, L=20 | 54 | 52 | 52 |
| strict method, L=28 | 14 | 14 | 13 (one ran out of steps at 7.517π, still falling) |
| run on to round, L=20 | 14 | 14 | 5 at 4.001π, 9 ran out of steps between 4.002π and 4.022π |

"Start drawn properly" = the nudged start has the same energy on the coarse and fine grid (within 0.05π) and its
normals never flip during the nudge. The 46 excluded starts were huge kicks (energy 19π to 7,000π) the grid cannot
represent; several of those end in garbage. They say nothing either way.

## What was watched, and what was seen (properly drawn starts)
- Energy above the start: never, in any run. For the 547 starts under 16π the highest value on the whole slide is the
  start itself (at most 15.9990π), also on the finer measuring grid.
- Energy rising within a step: standard method uses a "mesh health" term, so W alone can tick up, at most 0.17π in a
  step, never above the start. Strict method (W only, mesh repaired by sliding points along the surface): no rise in
  any step; repair moves added at most 0.016π over a whole run.
- Concentration: most energy inside any ball of radius 0.1R / 0.25R (R = area radius). Starts under 16π: at most
  0.29π / 0.93π over the whole slide; halfway shape itself 0.14π / 0.74π. A break needs at least 4π gathering in a
  shrinking ball; nothing close.
- Curvature: peak |H|·R at most 31 for starts under 16π (halfway shape 3.4, so curvature does sharpen about ninefold at the worst moment); did not grow with grid (31, 28, 17, 26 at L=20,28,36,48).
- Sudden jumps: normals between consecutive steps always agreed to cos > 0.80 (enforced by step control, never hit the floor of the step size).
- Stalls: none above 7.5π. No second resting shape found.
- Which side: starts under 16π end on the side their downhill sign points to (30/30 every group). Noise-only starts
  end on either side.

## Limits (read before quoting)
- A minimiser with small steps is not the true Willmore flow; a true flow could still do something this does not see.
- Finite grids: a break at a scale finer than the grid would be invisible. Checked only by repeating on finer grids.
- Random nudges sample a few hundred directions out of infinitely many.
- Triple / quadruple points are not tracked here, only energy, concentration, curvature and smoothness.
- Starts above 16π are not paths of an eversion under 16π; they only show nearby shapes also slide down.
- Same halfway shape and same energy code as the earlier run (flow.py), so a shared bug would not be caught. The new
  fast transform (fastgrid.py) agrees with flow.Grid to 1e-11.

## Files
slide.py (runner), fastgrid.py, jobs.py (nudge lists), runall.sh, summ.py (`python3 summ.py results/*.jsonl`), results/*.jsonl (one line per run).
Runs with numpy only: 560 runs at L=20 take 4 minutes on 4 cores. Paths in slide.py point at  and /tmp/slides.

## One thing worth a follow-up
Every slide has a brief curvature spike near 15π (where the grid also gets most squeezed): typical |H|·R is 3.3,
the spike's median is 11 to 15 and its worst 31. Its size is about the same at L=20, 28, 36, 48 (medians 12.3, 11.1, 12.7, 15.4;
only 6 runs at L=48), so it does not look like a break forming, and the energy in small balls stays low there.
Not settled: whether it is a real brief crease or the squeezed grid mis-measuring curvature. The strict method shows it too.
