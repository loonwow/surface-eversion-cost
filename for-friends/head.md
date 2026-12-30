# Can you find a mistake in this?

29 December 2026. One self-contained text file: the claim, the argument, the program and its output.
**Status: a draft made entirely by an AI (Claude). No mathematician has checked it, so please do not treat or cite it as proved.** Finding a mistake would be a useful result.

# PART 1. Start here

## The claim in plain words
A sphere can be turned inside out if it may pass through itself but never crease. Bending costs energy, W = the integral of H² over the surface, where H is the average of the two principal curvatures. A round sphere costs 4π.

- **Known, from published work:** every way of turning the sphere inside out must at some moment cost at least 16π.
- **Conjectured by Rob Kusner in the 1980s:** 16π is enough.
- **What this draft argues:** there is a route that never costs more than 16π.

The whole route is one explicit formula with time s running from -1 to 1. At s = 0 it passes through a known halfway shape that costs exactly 16π (due to Morin, Bryant and Kusner). From there it slides down to an exactly round sphere at s = 1. Changing the sign of s gives the mirrored half, which ends at the same sphere inside out. The same route was already computed numerically by Francis, Sullivan, Kusner and others in the 1990s; what this would add is guaranteed error bounds.

## What rests on what
| Step | Rests on |
|---|---|
| The halfway shape costs 16π | Pen-and-paper argument, Part 2 Lemma 3.3; the program also computes it directly, with error bounds |
| Along the formula, from s = 0 to s = 1, the surface never creases and the energy only falls, from 16π to 4π | **The computer program** in Part 5, explained in Part 3; also a separate Lean check (route D) |
| Negative s is the mirrored half, and the whole is a real inside-out turn | Exact algebra, Part 2 Lemma 4.1; also in Lean |
| No route can do better than 16π | Published theorems (Max and Banchoff; Hughes; Li and Yau) plus a limit argument and one example, for which the draft uses its own route |

## What Lean checks and what it takes from elsewhere
| Step | Lean's kernel | Lean's compiled run | Outside Lean |
|---|---|---|---|
| No crease along the formula, 0 ≤ s ≤ 1 | proof that a "yes" of the checker implies it | the "yes" itself (`native_decide`: compiled code, not kernel reduction) | derivatives exist (`PartialsOf`); from four rectangles to the sphere |
| Energy falls for 0 < s ≤ 0.98, then stays ≤ 7.71π | same | same | calculus (`Analysis`, `IsInt`, `NegDeriv`, `rt`) |
| Energy also falls for 0.98 < s < 1 | no | no | the Rust and Python program; not needed for "at most 16π" |
| The integrand is H² dA | yes | - | - |
| Mirror half (s < 0), both ends, four sheets meeting at s = 0 | yes | - | that the energy ignores a turn and a relabelling (`turn`, `relabel`) |
| Halfway surface costs 16π | only its algebra (`Halfway.lean`, a separate file) | - | pen and paper, Lemma 3.3 (`half`) |
| Four sheets through a point cost 16π | no | - | Li and Yau 1982 (`liYau`) |
| Every eversion has such a moment | no | - | Hughes, Smale, a limit argument (`hughes`) |

"No `sorry` and no extra axioms" therefore does not mean "nothing left to trust".

Energy at some times, in units of π (ordinary numerics, not guaranteed bounds):

| s | 0 | 0.25 | 0.5 | 0.75 | 0.98 | 1 |
|---|---|---|---|---|---|---|
| W/π | 16 | 15.3069 | 11.2012 | 6.6202 | 4.0449 | 4 |

## Ways to check it. Pick any one
You do not need Lean, and you do not need to read the whole file.

### A. With only Claude (or another AI chat)
Attach this file to a new chat and paste this:

> Attached is an unreviewed, AI-made draft argument. Try to break it. Do not trust its own statements about how well it was checked. First restate the claim precisely. Then go through Part 2 (section 3, section 4 and the section on the lower bound) and Part 3 step by step, and re-derive each step yourself instead of agreeing with it. Check that each published theorem is quoted with its real hypotheses. If you can run code, compute the energy W at a few values of s from the formulas in SPEC.md with code you write yourself, and check that it falls from 16 pi to 4 pi. Finish with: (1) errors that break the claim, (2) gaps that need filling, (3) what you could not check.

An AI finding nothing wrong is weak evidence, since an AI also wrote it. A specific mistake is worth a lot, and so is a person following one of the steps.

### B. With Python (about a minute)
This is an ordinary numerical check, without guaranteed bounds. It needs Python 3 and numpy.
1. Save this file as `check.md` in an empty folder, and unpack the program files with this command:

```
python3 -c "import re,os;t=open('check.md',encoding='utf8').read();[(os.makedirs(os.path.dirname(f) or '.',exist_ok=True),open(f,'w',encoding='utf8',newline='\n').write(b)) for f,b in re.findall(r'^<!-- FILE (\S+) -->\n~~~~text\n(.*?)^~~~~$',t,re.S|re.M)]"
```

2. Run `python3 check_numeric.py -1 -0.5 0 0.25 0.5 0.75 1`. Each line shows s, then W divided by π, then a number that must stay above 0 (no crease). W/π should be 4 at both ends and 16 in the middle, and the same at -0.5 and 0.5.

A stronger version: write your own code from `SPEC.md` alone and compare.

### C. With Rust and Python (a few minutes): the full guaranteed check
After unpacking as in B, on Mac or Linux with the Rust compiler (rustup.rs) installed, run `sh run.sh`. It took us about 5 minutes on four cores. It uses whole numbers only, always rounds to the safe side, and should end with two lines that say `CERTIFIED`, as in Part 4. The question left for a reader is whether Part 3 is right, and whether the code does what Part 3 says.

### D. With Lean (optional): the strongest check of the computed part
Lean is a free program that checks proofs. The separate zip `Lean check.zip` holds a second version of the check, written inside Lean, together with a Lean proof that it can be trusted. Download Lean 4.37.1 from github.com/leanprover/lean4, unpack the zip, and run `ONLY=RunFlip ./check.sh` (20 minutes on four cores; without `ONLY=RunFlip` it also checks two earlier versions of the route).

- **You only need to read two short files,** `Spec.lean` and `Statement2.lean`. They say exactly what is proved: along the formula the surface never creases, the energy strictly falls from s = 0 to s = 0.98 and stays below 7.71π from there to s = 1 (the program of route C shows that it falls there too), and negative s gives the mirrored half. `Bridge.lean` proves that the formula used is the bending energy. `Price.lean` states the whole claim in one theorem, with everything it takes from elsewhere as a named assumption.
- **It takes some things as given,** listed in its README: standard calculus (integrals, the mean value theorem, differentiating under an integral), that the energy is level at s = 0 (by symmetry), and that Lean's compiler ran the long computation correctly.
- **It does not cover** the published theorems, the energy 16π of the halfway shape, or the lower bound: they are assumptions of `Price.lean`.

A Lean user could help most by checking that `Spec.lean` really describes this surface and this energy.

If your chat cannot open a zip, attach `Lean files as text.md` instead. It holds the files that say what is proved, the ones that match the formulas to the geometry, and the log of the run.

## Where a mistake is most likely to hide
1. Part 3, section B8 and part C: going from finitely many computed values to a statement about every moment.
2. Part 3, section B2: do the four pieces really cover half of the sphere exactly once?
3. Part 2, lower bound: Hughes's theorem is proved for "generic" motions, and the draft extends it to all smooth ones by a limit argument.
4. Part 2, Lemma 4.1: does changing the sign of s really give a true inside-out turn and not a loop back to the start?
5. Whether the claim is already in print somewhere. An AI search found nothing, which is weak evidence.

## Useful things to send back
The place (part and step), what you think is wrong, and why. "I checked step X by hand and it holds" helps too.
