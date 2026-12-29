# Can you find a mistake in this?

29 December 2026. One self-contained text file: the claim, the argument, the program and its output.
**Status: a draft made entirely by an AI (Claude). No mathematician has checked it, so please do not treat or cite it as proved.** Finding a mistake would be a useful result.

# PART 1. Start here

## The claim in plain words
A sphere can be turned inside out if it may pass through itself but never crease. Bending costs energy, W = the integral of H² over the surface, where H is the average of the two principal curvatures. A round sphere costs 4π.

- **Known, from published work:** every way of turning the sphere inside out must at some moment cost at least 16π.
- **Conjectured by Rob Kusner in the 1980s:** 16π is enough.
- **What this draft argues:** there is a route that never costs more than 16π.

The route starts from a known halfway shape that costs exactly 16π (due to Morin, Bryant and Kusner) and slides down one explicit formula to a shape costing under 8π. From there a straight line takes it to an exactly round sphere. A mirrored copy gives the other half. The same route was already computed numerically by Francis, Sullivan, Kusner and others in the 1990s; what this would add is guaranteed error bounds.

## What rests on what
| Step | Rests on |
|---|---|
| The halfway shape costs 16π and is balanced (energy flat to first order) | Pen-and-paper argument, Part 2 section 3 |
| Along the formula the surface never creases and the energy only falls, ending below 7.71π | **The computer program** in Part 5, explained in Part 3; also a separate Lean check (route D) |
| From below 8π to a round sphere | A second run of the computer program, on a straight line (new); or a published theorem (Kuwert and Schätzle 2004) |
| The two halves join into a real inside-out turn | Pen-and-paper argument, Part 2 |
| No route can do better than 16π | Published theorems (Max and Banchoff; Hughes; Li and Yau) plus a limit argument and one example, for which the draft uses its own route |

## Ways to check it. Pick any one
You do not need Lean, and you do not need to read the whole file.

### A. With only Claude (or another AI chat)
Attach this file to a new chat and paste this:

> Attached is an unreviewed, AI-made draft argument. Try to break it. Do not trust its own statements about how well it was checked. First restate the claim precisely. Then go through Part 2 (section 3, sections 4.2 to 4.4 and the sections on completing the eversion and on the lower bound) and Part 3 step by step, and re-derive each step yourself instead of agreeing with it. Check that each published theorem is quoted with its real hypotheses. If you can run code, compute the energy W at a few values of s from the formulas in SPEC.md with code you write yourself, and compare it with Part 4. Finish with: (1) errors that break the claim, (2) gaps that need filling, (3) what you could not check.

An AI finding nothing wrong is weak evidence, since an AI also wrote it. A specific mistake is worth a lot, and so is a person following one of the steps.

### B. With Python (about a minute)
This is an ordinary numerical check, without guaranteed bounds. It needs Python 3 and numpy.
1. Save this file as `check.md` in an empty folder, and unpack the program files with this command:

```
python3 -c "import re,os;t=open('check.md',encoding='utf8').read();[(os.makedirs(os.path.dirname(f) or '.',exist_ok=True),open(f,'w',encoding='utf8',newline='\n').write(b)) for f,b in re.findall(r'^<!-- FILE (\S+) -->\n~~~~text\n(.*?)^~~~~$',t,re.S|re.M)]"
```

2. Run `python3 ref_numeric.py 0 0.25 0.5 0.75 1`. Each line shows s, then W divided by π, then a number that must stay above 0 (no crease). W/π should start at 16 and end near 7.70727.

A stronger version: write your own code from `SPEC.md` alone and compare.

### C. With Rust and Python (a few minutes): the full guaranteed check
After unpacking as in B, on Mac or Linux with the Rust compiler (rustup.rs) installed, run `sh run.sh`. It took us about 4 minutes. It uses whole numbers only, always rounds to the safe side, and should end with `ALL CLAIMS CERTIFIED`, as in Part 4. Then run `sh last-leg/run.sh` for the straight line to the round sphere; it takes under a minute and should end with `W < 8 pi: CERTIFIED`. The question left for a reader is whether Part 3 is right, and whether the code does what Part 3 says.

### D. With Lean (optional): the strongest check of the computed part
Lean is a free program that checks proofs. The separate zip `Lean check.zip` holds a second version of the check, written inside Lean, together with a Lean proof that it can be trusted. Download Lean 4.37.1 from github.com/leanprover/lean4, unpack the zip, and run `./check.sh` (about 15 minutes on four cores).

- **You only need to read two short files,** `Spec.lean` and `Statement.lean`. They say exactly what is proved: along the formula the surface never creases, the energy strictly falls, and it ends at or below 7.71π.
- **It takes some things as given,** listed in its README: standard calculus (integrals, the mean value theorem, differentiating under an integral), that the energy is flat to first order at the halfway shape, and that Lean's compiler ran the long computation correctly.
- **It does not cover** the straight line to the round sphere, the published theorems, the energy 16π of the halfway shape, or how the two halves join.

A Lean user could help most by checking that `Spec.lean` really describes this surface and this energy.

## Where a mistake is most likely to hide
1. Part 3, section B8 and part C: going from finitely many computed values to a statement about every moment.
2. Part 3, section B2: do the four pieces really cover half of the sphere exactly once?
3. Part 2, lower bound: Hughes's theorem is proved for "generic" motions, and the draft extends it to all smooth ones by a limit argument.
4. Part 2, the join of the two halves: is the result a true inside-out turn and not a loop back to the start?
5. Whether the claim is already in print somewhere. An AI search found nothing, which is weak evidence.

## Useful things to send back
The place (part and step), what you think is wrong, and why. "I checked step X by hand and it holds" helps too.
