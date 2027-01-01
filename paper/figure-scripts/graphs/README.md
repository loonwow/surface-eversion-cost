# Scripts behind the graphs of the paper

Ordinary numerics (floating point, numpy only), by Claude, an AI. No error bounds: the bounds are in ../../../certify/exact/lean-kernel/ and ../../../outside-check/.

- `fast.py`: the energy of F_s for any choice of the seven numbers and the height (exact derivatives of the formula, numerical integration).
- `d1.py` (energy and area along the path, and the room below 16 pi), `d2.py` (which pairs of the first two numbers stay at or below 16 pi), `d3.py` (bending density on the sphere), `d4.py` (the landscape around the path; the slowest of them, uses three processes), `d5.py` (smallest stretching factor: no crease).
- `mk.py` turns their output into the `.dat` files, `png.py` into the `.png` files that `paper.tex` names.
- `relief.py` draws the landscape as a shaded block seen from the front (`land3d.png`), writes the path, the ridge line and the outline in the units of that picture (`landpath.dat`, `ridge.dat`, `block.dat`), and prints the coordinates of the scales and labels that `paper.tex` contains.

Run d1 to d5, then mk.py, png.py and relief.py, in this folder. The pictures of the surfaces come from `../simple-path/shapes.py`.
