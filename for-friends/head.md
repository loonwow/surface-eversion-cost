# Can you find a mistake in this?

1 January 2027. One self-contained text file: the claim, two separate arguments for it, a short numerical check, and the Lean files that say what was proved.
**Status: a draft made entirely by an AI (Claude). No mathematician has checked it, so please do not treat or cite it as proved.** Finding a mistake would be a useful result.

# PART 1. Start here

## The claim in plain words
A sphere can be turned inside out if it may pass through itself but never crease. Bending costs energy, W = the integral of H² over the surface, where H is the average of the two principal curvatures. A round sphere costs 4π.

- **Known, from published work:** every way of turning the sphere inside out must at some moment cost at least 16π.
- **Conjectured by Rob Kusner in the 1980s:** 16π is enough.
- **What this draft argues:** there is a route that never costs more than 16π. It gives two arguments for this. Neither uses the other.

## The two arguments
**First, by hand (Part 2, sections 3 to 10). Lean has checked some of its steps only.** No computer is used. The route starts at a known halfway shape that costs exactly 16π: a minimal surface with four flat ends, closed up by an inversion (Bryant, Kusner). The minimal surface is then bent so that its ends widen like the ends of a catenoid, the shape of a soap film between two rings. Each widening end is cut off and closed with a piece of a round sphere that touches it, which brings the cost below 16π. After that the surface turns into a chain of three thin necks between round spheres, and the necks are closed by explicit formulas, down to one round sphere at 4π. The other half of the route is the mirror image. This argument shows that a route exists. It gives no formula for the whole route, and its constants are only "large enough" and "small enough". Part 2, section 10 lists which of its steps Lean has checked and which not.

**Second, by one formula (Part 2, Appendix A). Lean has checked this one, including all the arithmetic.** The whole route is one short formula with time s, and its cost falls all the way from 16π at the halfway shape to 4π at the round sphere:

> F_s = Ψ + s U₁ + s² U₂ + s³ U₃

Ψ is a known halfway shape that costs exactly 16π (due to Morin, Bryant and Kusner). For a point of the sphere with w = x + iy and height ζ, written as (complex number, height),

> U₁ = ( (7 - 5|w|²) w̄ + w³/3 , 4ζ - 2 Im(w²)/3 ),  U₂ = ( -3i w̄ ζ , -5|w|² ),  U₃ = ( i w̄ , -ζ ).

U₃ is a round sphere and wins for large s. For s going to minus infinity the same sphere appears inside out. Size does not matter for this energy. In the 1990s Francis, Sullivan, Kusner and others computed a flip from the same minimal surface numerically, by letting the energy run downhill. This route is a different one, a fixed formula, and not the downhill flow. Whether that flow always ends at a round sphere is a separate open question, which this draft does not touch. Picture two valleys at 4π, one for each side facing out, and a mountain pass between them at 16π: the route goes up to the pass and straight down the other side. What the formula would add is guaranteed error bounds.

A side note on the numbers of the formula: the first route that passed a computer check with error bounds had 216 fitted numbers, a later one had 36, and this one has seven, plus the height 3/16 of the halfway shape. The seven are dials, not special values. The argument needs one setting that works, and nearby settings work too. Five of them aim the first move away from the halfway shape. By a published theorem there is, in a precise sense, only one direction in which that shape can be pushed so that its bending energy drops, and the five have to point into it. The other two steer the approach to the round sphere, where mainly their difference counts.

## What rests on what
| Step | Rests on |
|---|---|
| First argument: a route at or below 16π exists | Argument by hand, Part 2 sections 3 to 10. **Lean has checked some steps only** (list in section 10), not the argument as a whole. Read only by other sessions of the same AI, which tried to break it |
| Second argument: the halfway shape costs 16π | Short argument, Part 2 Lemma A.4. Lean has checked it |
| Second argument: for s > 0 the surface never creases, and its cost falls as s grows, from 16π down to 4π | Part 2 Proposition A.6. **A computation whose every step was accepted by the core of the proof assistant Lean**, starting from the definition of the energy, with nothing assumed |
| Second argument: negative s is the mirrored half, and the whole is a real inside-out turn | Short algebra, Part 2 Lemma A.5; also in Lean |
| No route can do better than 16π | Known theorems: every route has a moment when four sheets meet (Max and Banchoff; Hughes; Nowik), and that costs 16π (Li and Yau). **Lean has checked a proof of both, with nothing else assumed.** Part 2 section 11; Appendix D has an argument for the first, and says how Lean's differs |

The formula was also checked by a separate program outside Lean (Arb ball arithmetic). ChatGPT, another AI, wrote a check of its own. It passed for the previous version of the formula (1/4 and 1/2 in place of 1/3 and 2/3), and its energy part passes for the current one, with the two numbers put in by us.

An older, longer formula reached the same claim. It was checked by Lean in the same way, and by two programs outside Lean.

## Ways to check it. Pick any one
You do not need Lean, and you do not need to read the whole file.

### A. With only Claude (or another AI chat)
Attach this file to a new chat and paste this:

> Attached is an unreviewed, AI-made draft argument. Try to break it. Do not trust its own statements about how well it was checked. First restate the claim precisely. Then go through Part 2 step by step: the argument by hand (sections 3 to 10), the argument by formula (Appendix A) and the lower bound (section 11). Re-derive each step yourself instead of agreeing with it, and judge the two arguments separately. Check that each published theorem is quoted with its real hypotheses. Compare Spec.lean in Part 4 with the formulas in Part 2: do they describe the same surface and the same energy? If you can run code, compute the energy W at a few values of s with code you write yourself, and check that it is 16 pi at s = 0, below 16 pi for other s, and close to 4 pi for large s. Finish with: (1) errors that break the claim, (2) gaps that need filling, (3) what you could not check.

An AI finding nothing wrong is weak evidence, since an AI also wrote it. A specific mistake is worth a lot, and so is a person following one of the steps.

### B. With Python (about a minute)
This is an ordinary numerical check, without guaranteed bounds. It needs Python 3 and numpy. Save the block in Part 3 as `path.py` and run

```
python3 path.py -2 -1 0 1 2 10
```

Each line shows s and then W divided by π. It should be 16 at s = 0, the same at -1 and 1, and close to 4 for large s. A stronger version: write your own code from Part 2 alone and compare.

### C. With Lean (optional): the strongest check of the computed part
This covers the second argument and the lower bound. The steps of the argument by hand that Lean has checked have their own files, which are not in the zip (Part 2, Appendix E says where they are). Lean is a free program that checks proofs. Its core, the kernel, accepts a proof only if every step follows. The separate zip `Lean check.zip` holds the whole proof. Download Lean 4.37.1 from github.com/leanprover/lean4, unpack the zip and run `./check.sh` (about 19 minutes on four cores, about 10 GB of memory). `SECOND=1 ./check.sh` also runs nanoda, a checker written separately, which comes with Lean (about 35 minutes in all). For the previous version of the formula, ChatGPT reports that `./check.sh` ran to the end on its own machine (all 47 files, 44 minutes, same closing lines). It ran nanoda on part of the proof only. A second outside AI reader reports the same for `./check.sh`, and that nanoda accepted the whole proof there.

- **You only need to read** `Spec.lean` (what the surface, a crease, the energy and a regular homotopy are) and the statements of the final theorems in `Result.lean`. Both are in Part 4.
- **The theorem `flip_falls`** says that along this route the cost falls from 16π to 4π, **`flip_costs_16pi`** that it never costs more than 16π, and **`price_is_16pi`** that no route does better. The last is about every route that fits the definition of an eversion in `Spec.lean`. Nothing else is assumed beyond Lean's three standard axioms. `TRUST.md` in Part 4 explains this.

A Lean user could help most by checking that `Spec.lean` really describes this surface and this energy.

## Where a mistake is most likely to hide
1. In the argument by hand (Part 2, sections 3 to 10), of which Lean has checked only some steps (listed in section 10). Where to look first: Lemma 4.3, which says that closing a widening end with a touching sphere lowers the cost, because the route leaves 16π there with no room to spare; the order in which the constants are chosen in section 8; and the heights at the start of section 9, which decide whether the last neck can be closed.
2. Between `Spec.lean` and the real surface: does the file say what the draft says?
3. The definitions `energy` and `Regular` in `Spec.lean`: are they the usual Willmore energy and the usual regular homotopies? They are written on six faces that cover the sphere. In that file a derivative or an integral that does not exist counts as 0; for the routes the two theorems speak about this never happens, and `TRUST.md` says why.
4. Part 2, lower bound (section 11 and Appendix D): do `OppositeEnds` and `FourSheets` in `Spec.lean` mean what the text says? The argument given in Appendix D for four sheets is an outline; the complete finite version is in Lean and in `FOUR-SHEETS.md` in the zip.
5. Part 2, Lemma A.5: does changing the sign of s really give a true inside-out turn and not a loop back to the start?
6. Whether the claim is already in print somewhere. Three AI searches, the second by ChatGPT with 36 sources and the third for the argument by hand, found no proof and no disproof. That is weak evidence.

## Useful things to send back
The place (part and step), what you think is wrong, and why. "I checked step X by hand and it holds" helps too.
