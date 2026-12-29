# Lopsided sphere flips (29 December 2026, by Claude). NUMERICAL, not reviewed by a person.

## 1. Up the smooth path, down the older four-leg path
- Both start at the same parametrised surface Psi (s = 0), so the join is literally one map.
- Smooth half mirrored (s <= 0): signed volume -83% at s=-1. Older half: +82% at its last node. Opposite sides, both under 8pi (7.71pi, 7.50pi),
  so both are embedded there and the flow to a round sphere cannot change which side is out. This gives a flip with unmirrored halves.
- Peak 16pi at Psi. The older half rises twice on the way down (0.10pi, 0.39pi).
- At the join the direction turns by about 45 degrees (cosine 0.71 between normal speeds, area weighted, shift and size removed).
- Distance from Psi: smooth half 0.53 (to 7.71pi), older half 0.74 (to 7.50pi).

## 2. A 16pi peak with signed volume not zero: yes
- Changing the inversion centre is a Mobius map M of space applied to the surface: M(q) = (q + d|q|^2)/(1 + 2 q.d + |d|^2|q|^2), centre c + d.
  M sends the point p* = -d/|d|^2 to infinity. Mobius maps keep bending energy exactly (published fact).
- So M_d(s) f_s has the same energy as f_s at every s, as long as p*(s) never touches f_s. With d(s) -> 0 before the ends, the round ends are unchanged.
- Used: p* on the ray at 75 degrees in the x-y plane, 1.0 beyond Psi (p0 = (0.80, 3.00, 0)), d(s) = (1-(s/0.6)^2)^2 d0, zero for |s| >= 0.6.
  Smallest sampled distance from p* to the surface 0.90. Peak 16pi, signed volume there +62%.
- Pole 0.3 beyond Psi: +93% at the peak (mesh level 8, about 1 point of mesh error), same s0, clearance 0.24 (smooth), 0.26 (four-leg).
- Mirror poles give the negative values. Moving the centre along the symmetry axis keeps signed volume zero.
- Centre hitting the surface: p* on the surface sends a sheet through infinity; those values are not allowed and were avoided.
- Energy check: W(M f_s) by finite differences equals W(f_s) to 3e-6 pi at s = 0, +-0.3, 0.6.
- Both sides fall below 8pi from the off-centre peak (same energies as the even flip), ending on opposite sides.

## Limits
This is the same flip seen through a space-bending map, so it moves the peak's signed volume but is not a new mechanism.
16pi shapes from other four-ended minimal surfaces (Bryant's family) were not tried. Signed volume is not Mobius invariant, which is why it moves.

Graph: lopsided.png (curves.py, plot.py; scripts run from this folder, common.py holds the shared code).
