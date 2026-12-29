# Lean check of the eversion algebra (29 Dec 2026)

Status: `Eversion.lean` compiles in Lean 4.37.1 with no errors and no `sorry`. Only Lean's standard axioms are used (`propext`, `Classical.choice`, `Quot.sound`); the per-theorem list is in `axioms-output.txt`. The separate `leanchecker` pass also accepted it. No Mathlib is used: its download site is blocked in the cloud container, and it was not needed.

Rerun: `lean Eversion.lean` (about 3 seconds).

"Loops mod 2" are modelled as g pairs of bits with the usual crossing form. That a real surface with g holes gives this model is a textbook fact, assumed.

| Lean theorem | What it shows | What it does not show |
|---|---|---|
| `neg_same_iff`, `dot_self` | Negating the twist values (mod 4) changes nothing exactly when every loop has self-crossing 0, the two-sided case | That mirroring a real surface negates its twist values (Pinkall) |
| `count_twists` | Exactly 4^g = 2^(2g) twist patterns | That patterns match deformation classes one to one (Pinkall) |
| `arf_relabel`, `same_of_arf`, `two_classes`, `one_class_sphere` | Up to mod 2 relabelling: 1 class with no holes, exactly 2 for any g of 1 or more, told apart by the Arf type | That every mod 2 relabelling comes from a real relabelling of the surface (textbook fact) |
| `arf_zero_of_half` | If one basic loop per handle has value 0, the Arf type is 0 | That surfaces which do not cross themselves have such loops |
| `unscramble` | Any scrambling can be undone; the undoing map is just the inverse, so the Arf type is not needed in that step | The real side-keeping relabelling behind it |
| `mirror_reverses`, `mirror_mod2`, `swap_reverses` | On one handle, (a,b) to (a,-b) and (a,b) to (b,a) both reverse crossing signs; the first is the identity mod 2 | That real mirror-like maps act this way |
| `rank_id`, `rank_swap`, `rank_unique`, `table_*` | The arithmetic of every row in the PDF's table of holes | Nowik's rule itself (Theorem 5.7 of arXiv math/9909020, assumed) |
| `torus_only_two` | For the donut, the table's two kinds are the only ones | |
| `both_parities` | With one or more holes, both parities occur | |
| `floor_of_odd` | If the count is odd, some moment costs at least 4 sheets' worth | Li-Yau, Nowik (hypotheses of the theorem) |
| `mirror_quat`, `mirror_eq_rotation`, `slide1_unit`, `slide2_unit`, `slide_ends` | The formulas in the second proof are right: mirror = rotation by e·n on tangent vectors, both slides stay on the unit sphere, and the ends match | Continuity of the slide, and the Hirsch-Smale theorem |

Kernel size stands in for rank: rank r is stated as (fixed loops) x 2^r = 4^g.

Not touched: the 16.003 pi computer run, whether 16 pi is enough, and the 8 pi floor (which rests on Li-Yau and a self-crossing argument).

Added to the PDF table after this check: with 2 or more holes, swapping the two loops of one handle flips the parity. 3, 5, 7... holes become forced (16 pi), and 2, 4, 6... become not forced.
