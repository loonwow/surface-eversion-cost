# Lean 4 check of parts of ../METHOD.md
Lean 4.37.1, core library only (no Mathlib). Run: `sh check.sh` (about 4 min) or `sh check.sh full` (about 6 min; also needs python3 and ../cert).
The Lean release is not included: unpack lean-4.37.1-linux from github.com/leanprover/lean4 into `toolchain/`.
Output of the last full run: `check.log`. Altered input is rejected: `tamper.log`.
No `sorry`, no added axioms, no `native_decide`. Every main theorem uses only Lean's standard axioms propext, Classical.choice, Quot.sound (listed in check.log).
All theorems hold in any linearly ordered field α (Lean.Grind.Field + IsLinearOrder + OrderedRing). The reals are such a field; core Lean has no reals, so that instance is not checked here (ℚ is).
No error was found in METHOD.md, in the parts covered here or in the reading of tm.rs, main.rs, assemble.py.

## What the end result says
`final` (src/Final.lean): for functions W, dW on α and a number pi with 3.14159265358979323846264338327 <= pi <= ...328, W(0)=16pi, dW(0)=0, **if** every line of data/main.txt is true, that is
- DISC line: on |s-c|<r, W is a convergent power series with |w_k| r^k <= B and dW is its termwise derivative (`Disc`),
- NODES entries: lo <= W(s) <= hi,
- the immersion property holds on [c-r,c+r],

**then** dW(s)<0 for all s in (0,1], W(1)<=7.71 pi, and the immersion property holds on all of [0,1].
The arithmetic was evaluated by Lean's kernel. It does **not** show that the lines of main.txt are true: they are hypotheses.

## Theorems (shows / does not show)
| METHOD | File: theorem | Shows | Does not show |
|---|---|---|---|
| A1-A5 | TM: `normK_sound`, `norm_sound`, `mulT_sound`, `mul_sound`, `add_sound`, `sub_sound`, `neg_sound`, `scale_sound`, `widen_sound`, `sup_sound`, `supQ_sound`, `shiftUp_sound`, `shiftDn_sound` | executable Lean versions of the tm.rs operations keep "model encloses the value f at (u,v)" for all \|u\|,\|v\|<=1, including floors, alignment, truncation above the degree cap | that the Rust code equals these definitions; Lean integers are unbounded |
| A2 | Geo: `norm_I0`, `clip_shift` | after norm \|c\|<=2^54, e<=2^54+1+nc; the shift clipped at 63 is harmless | the other i64/i128 overflow estimates (A3, A4); in Rust these are guarded by overflow checks, except the wrapping product loop, whose bound stays on paper |
| A6 | TM: `inverse_bound`, `inverseFrom_sound` | for any guess q: a returned model implies f != 0 and encloses 1/f | - |
| A7 | Geo: `isqrt_sound` | r^2<=n<(r+1)^2 gives r<=sqrt(n)<=r+1 | - |
| B2 | Geo: `b2_chart`, `b2_mono`, `b2_surj`, `b2_sectors`, `b2_cover` | the charts have the stated form; every z != 0 is in one of the four sectors; in a sector the two squares and the strip cover, the squares are disjoint, and the strip meets them only at rho=1/2, q=2; m -> q strictly increasing and onto | z=0 and infinity, diffeomorphism, measure zero of the overlaps, tiling under z->-z, exact halving of cells |
| B7 | Geo: `g_pos`, `rel_bound`, `integrand_rel` | \|1-gp^2\|<1 gives g>0, p != 0; y>0 with y^2(1-t)^5=1 is within c^3-1 of 1; \|4F-F0\|<=k F0 | existence of real roots; sign p>0 on the cell (connectedness) is a hypothesis |
| B7 | Cell: `polyInt_sound`, `nodeTail_sound` | the integer end of `node` encloses the cell integral | integration itself: "integral" is any linear monotone functional with the right values on monomials |
| B8 | Geo: `disc_nonzero`, `disc_bound`; Cell: `discTail_sound` | for complex x, \|x\|<=r (pairs): g != 0, Re(gp^2)>0, and \|4F\|<=X, with the integer rounding of `disc` | analyticity, the branch of g^(5/2) (S with S^2=g^5 is a hypothesis), summing over cells, final width factor |
| C1 | Lagrange: `interp_values`, `interp_reproduces` | n distinct nodes reproduce polynomials with at most n coefficients | not used by the final computation, which bounds L(x^k - I x^k) for each k directly |
| C2 | Interp: `tl_sound`, `ubJ_sound`, `slope_neg` | the bound for every finite partial sum, then for the limit (epsilon form) | that W has such a series (Cauchy estimate, termwise differentiation) |
| C3 | Assemble: `job_sound` | the c=0 disc: from W(0)=16pi, dW(0)=0 the bound gives dW<0 on (0,h] | the two given facts |
| C5 | Interp: `covers_sound`; Assemble: `certificate` | negative bounds + covering => slope negative everywhere; same for (I), (E) | - |
| C4 | Final: `machin_ok` | the 29-digit bounds contain assemble.py's Machin partial-sum bounds | Machin's formula / that pi lies there: hypothesis |
| last step | KCheck: `jobK_sound`; Final: `final` | see above | see above |

## Two computations of the last step
1. `checkText` (Assemble.lean): same exact-rational method as assemble.py, compiled and run by check.sh full. Returns true; its 27 printed bounds agree with out/result.txt to 4 decimals. Relies on the Lean compiler.
2. `final`: a separate integer computation (tables up to k=39, closed tail after that), checked by the kernel.
Data.lean (generated) holds the numbers of main.txt and plan.txt as literals. Its agreement with the files is tested by running the parser at build time; that comparison is evaluation, not part of the theorem.

## Evidence only (no proof)
`difftest.py`: 60000 random mul/add/sub/scale/inverse/widen calls, Lean definitions against `../cert arith`: identical integers in all cases, including 2799 refusals. `nodeTail`, `discTail` were compared with main.rs by reading only.

## Only on paper
Integrals and change of variables; analyticity in s, Cauchy's estimate; that charts, homogeneous forms, jets, jdiv, H^2 dA (B1, B3, B5, B6) are right; coeffs.txt and the parity check; that the Rust program implements the Lean definitions and combines them correctly (sweep, disc re-centring, sums, factor 2); rustc, CPU, and that main.txt came from cert.
Also trusted: Lean's kernel and its big-integer arithmetic, and the downloaded release (sha256 of lean-4.37.1-linux.tar.zst: dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1, not compared with a published checksum).
The Lean files were written by one author (an AI agent) in one session; the statements deserve a second reader.
