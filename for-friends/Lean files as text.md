# The Lean files as text

1 January 2027. For chats that cannot open `Lean check.zip`. AI-made, not reviewed by any mathematician.
These are the files that say what is claimed, that connect it with the geometry, and the written argument for the four sheets, copied unchanged. The zip holds the rest: the program inside Lean and the proof that its answers are right.

**What to check:** does `Spec.lean` describe the surface and the energy of the draft? Do the two final theorems in `Result.lean` say what the draft says they say, with every assumption visible as a hypothesis?

# FILE TRUST.md

~~~~text
# What Lean proves here, and what is trusted

1 January 2027, by Claude (AI). Not reviewed by any mathematician. Names refer to the files in `src/`.

| Step | Lean's kernel | Taken from outside Lean |
|---|---|---|
| The path is a regular homotopy: smooth immersions, changing continuously | yes (`Smooth.regular`) | - |
| Its ends are the round sphere and the same sphere with opposite places | yes (`flip_opposite_ends`) | - |
| The energy is the integral of H² dA over the sphere | this is the definition (`energy`), on six faces. Proved: the faces cover the sphere and interior points are met once (`face_cover`, `face_unique`); the integrand is H² times the area element (`integrand_is_H2dA`) | - |
| The energy is twice the integral over the four rectangles that the program uses, and the same at s and -s | yes (`Energy.all_faces`), from the change of variables for H² dA (`density_sub`) and for integrals (`Change.lean`) | - |
| The energy falls from the halfway moment to the round sphere: its slope has the right sign, or its second derivative has next to the two ends, where the slope is 0 | yes, the whole computation included (`chainA` to `chainD`) | - |
| The round sphere costs exactly 4π | yes (`Energy.energy_round`) | - |
| The derivatives used are the derivatives of the surfaces, of the density and of the energy in time, and W' = 0 at s = 0 | yes | - |
| Rules for integrals, π ≥ 3.14159265 | yes (`Integral.lean`, `Bounds.lean`, `Pi.lean`). The integral of f from a to b is defined as F(b) - F(a) with F' = f, over the square as an integral of integrals. Those in the energy exist (`energy_exists`) | - |
| The halfway surface costs 16π, and four sheets meet there | yes (`Half.half16`, `Energy.energy_half`, `flip_four_sheets`) | - |
| Every eversion has a moment with four sheets through a point | yes (`Sheets.four_sheets`), by an argument of its own, see `FOUR-SHEETS.md`; the theorem is due to Max and Banchoff, with later proofs by Hughes and Nowik | - |
| That costs 16π | yes, for smooth spheres and any number of sheets (`Plane.li_yau`; Li and Yau 1982, by L. Simon's identity) | - |
| The numbers are the real numbers | yes: constructed from Cauchy sequences of fractions, with least upper bounds (`Real.lean`) | - |

**Axioms.** `propext`, `Classical.choice`, `Quot.sound`, Lean's three standard ones. `check.sh` prints them. No `sorry`, no compiled code.
**Software trusted.** Lean's kernel, and the GMP library to which it hands multiplications of large whole numbers. nanoda, a checker written separately from Lean's kernel, accepted the finished proof with the same three axioms (15 minutes on four cores).

## What is assumed
Nothing beyond the three axioms. `flip_falls` (on this flip the energy falls from 16π to 4π) and `flip_costs_16pi` (this flip never costs more than 16π) are about one path and have no hypothesis. `price_is_16pi` (no flip does better) is about every path that satisfies `Regular` and `OppositeEnds`, the two conditions in `Spec.lean` that say what an eversion is; it has no other hypothesis.

## What a reader has to judge
Whether the definitions in `Spec.lean` (167 lines) and before the theorems in `Result.lean` say what they should. The first point below is not written out in Lean; the others say what is.
- *The faces are local coordinates.* Each is a smooth map of the plane to the sphere, and near its closed square it is invertible (faces 2 to 5: ∂q/∂u = (3 - v²)/4 > 0 and q > 0). So smooth on the faces means smooth on the sphere, and `Regular` is the usual notion: C^∞ immersions, continuous in the C¹ topology.
- *The integral is the usual one.* `integral` is 0 for a function without an antiderivative. That case does not occur in the energy: at every time of every regular homotopy all its integrals exist (`energy_exists` in `Exists.lean`).
- *The derivatives are the usual ones.* `deriv` is 0 at a point where a function has no derivative. That case does not occur either: `Regular` asks that every surface of the path is C^∞ on every face (`Smooth`), and `Smooth` asks for an actual derivative of every order (`HasD`), not for `deriv`. So for every surface of a regular homotopy `energy` is the integral of H² dA, and neither default value is used. `Immersed` (no crease) does not by itself ask for smoothness, and applied to a surface that is not smooth `energy` can return a number without meaning. Both final theorems use it only on the surfaces of regular homotopies.
- *Which eversions.* Those from a round sphere (of any size, turned or mirrored) to the same sphere with every point at the opposite place, by C^∞ surfaces. Other parametrisations of the end sphere, and rougher surfaces, are not covered.

`Calculus.lean` defines a small tactic, `krfl`: it proposes that two sides compute to the same thing, and the kernel decides. It adds nothing to trust.
~~~~

# FILE FOUR-SHEETS.md

~~~~text
# Four sheets must meet: the argument behind `Sheets.four_sheets`

AI-written; no mathematician has read it. The Lean files prove Part II; Part I is the idea in the language of topology, for readers.

**Theorem** (Hughes 1985; other proofs: Max and Banchoff 1981, Nowik 1998). In every eversion of the sphere there is a time at which four different points of the sphere are at the same point of space.

What Lean checks: the path consists of C^∞ immersions, is continuous in C¹, starts at the round sphere x ↦ -x and ends at x ↦ x (up to one enlargement and one rotation or reflection). Hughes also covers other ends, and shows that the number of such points is odd in general position; that is not checked here.

Those proofs use the classification of immersions or a known example of an eversion. The argument below uses neither. Its step 2 also follows from Koschorke, Multiple points of immersions, and the Kahn–Priddy theorem, Math. Z. 169 (1979), Theorem F(b): for an immersed closed 3-manifold in R^4 the number of quadruple points and the Euler number of the double point surface have the same parity. (Cap the track with two balls; a below is w_1(S), so a²[S] is the Euler number mod 2.) He says that Theorem F contains folk theorems and many results of Freedman (1978). We have not found step 1, or this combination, in print, after a limited search.

# Part I. The idea

Let f_t, -1 ≤ t ≤ 1, be an eversion. Suppose that no four sheets ever meet. By compactness this stays true after a small change, so we may take the path in general position.

Let S be the surface of all double points: a point of S is a time t and an unordered pair {x, y}, x ≠ y, with f_t(x) = f_t(y). S is closed: the two end spheres are embedded, and the immersions are one-to-one on small discs, of one size for all t, so S stays away from x = y. Going around a loop in S may exchange x and y; this defines a class a in H^1(S; Z/2). We compute the number a²[S] in Z/2 in two ways.

**1. a²[S] = 1.** a²[S] is the parity of the number of pairs in S at which two given functions, both odd under the exchange of x and y, vanish together. Take the first two coordinates of x - y on the round sphere: they vanish when y is the mirror image of x in the equator. Let R_θ be the rotation by θ about the axis through the poles. Turning the mirror image by R_θ, θ from 0 to π, into the opposite point -x does not change the parity: a zero can reach the equator during the turn, as a pair {x, R_θ x}. Follow it further among the pairs {x, R_θ x} with x in the upper half sphere. These zeros cannot end at θ = 0 or at the pole, where the two points merge; at θ = π they are pairs {x, R_π x}, each counted twice, as x and as R_π x. So a²[S] is the parity of the number A of opposite pairs {x, -x} with f_t(x) = f_t(-x).
A is odd: on one hemisphere let g_t(x) = f_t(x) - f_t(-x). At the two ends g is -2x and 2x, and on the equator g_t(-x) = -g_t(x). The parity of the number of zeros is the same for all families with these two properties: join two of them by straight lines; zeros leave or enter only through the equator, in pairs x, -x. With e3 = (0,0,1), the family 2t·x + (1-t²)·(e3 × x) has exactly one zero, at t = 0 and x = e3, the pole. So A is odd.

**2. a²[S] = 0 when no four sheets meet.** Let γ be the curve on S where one odd function (the first coordinate of x - y) vanishes. Order the two points of a pair by that function. This orients S away from γ, and as an integral chain ∂S = 2γ.
Push the sheets a little: f_t + bν, with ν a field transverse to the sheets. S_b is the double surface of the pushed sheets, and γ_b is its curve.
- *S_-b and S_b are disjoint for small b ≠ 0.* A common point comes from pairs {x, y} and {z, w} at almost the same place. Not all four are different sheets, so say z = x or nearly so; but the pushes -b and b move one sheet to different places.
- *A division by 4.* γ_b = ∂Z_b for a chain Z_b. The chains S_-b - 2Z_-b and S_b - 2Z_b have no boundary, so their intersection number is 0. With S_-b·S_b = 0 this gives 2 Z_-b·S_b + 2 S_-b·Z_b = 4 Z_-b·Z_b; hence lk(γ_-b, S_b) + lk(γ_b, S_-b) is even. (Linking numbers with S_b are taken mod 2, as ∂S_b = 2γ_b.) In other words, X(b) + X(-b) is even, where X(b) := lk(γ_-b, S_b).
- *From -b to b.* While b passes through 0 the curve γ_-b meets S_b only at b = 0. There {z, w} contains x or y. If the other point is a third sheet, the crossings come in twos (once with x, once with y). If {z, w} = {x, y}, use the heights over the two sheets, in units of ν, as coordinates in the normal plane of S. There S_b and γ_-b differ by 2b(1,1), so at b = 0 all of γ lies on S_0. Push S_b further by small heights (h, -h), with h a generic function on S that changes sign when x and y are exchanged. The crossings are then the zeros of h on γ, all at b = 0, and their number mod 2 is a[γ] = a²[S].
So a²[S] = X(b) - X(-b) = X(b) + X(-b) = 0 in Z/2. This contradicts step 1. ∎

**A shorter way, not the one in Lean.** It uses general position and the theorem of Koschorke named above, and gives an odd number of quadruple points directly (section 5 of the paper). *Step 1:* over the pair {x, y} take the line spanned by x - y. This line bundle λ on S has w_1(λ) = a. The vector x + y is orthogonal to x - y, because |x| = |y|, so it is a section of the complement λ^⊥ in S × R^3, and w(λ^⊥) = 1/(1 + a) = 1 + a + a². So a²[S] is the parity of the number of zeros of x + y, that is, of pairs {x, -x}; it is odd as above. *Step 2:* in the capped track the two normals at a double point span the normal plane of S, and exchanging the sheets reverses its orientation, so a = w_1(S) and a²[S] is the Euler number of S mod 2, which by Koschorke is the number of quadruple points mod 2. (Pointed out by ChatGPT in a review, 31 December 2026; checked again by Claude.)

# Part II. The finite version, as in Lean

General position, chains, linking numbers and classes are replaced by finite sums. A path is sampled on a fine grid, a function is replaced by its sign (0 or 1), and "g_1, ..., g_n vanish together" by "n sign functions change in one small cube". The count is the alternating sum of the products of their differences (a cup product of coboundaries). Stokes' formula gives its value at the boundary, without general position. The path need not be generic, only C¹-continuous in time.

**1. Calculus** (Cochain.lean). V = Nat → Int; up i v adds 1 to coordinate i; dif a i v = a(up i v) - a(v). wd [a1,...,an] D v is the alternating sum, over the orders of the directions D, of the products of differences of a1,...,an. Leibniz and d² = 0: 1.1 `d_mul`, 1.2 `d_d`, 1.3 `d_cup`, `d_wd`. 1.4 `Skew`: directions alternate. 1.5 `d_sq`: functions alternate up to a boundary. 1.6 `stokes`: a sum of d w over a box is a sum over its faces. 1.7 `Inv`: exchanges of coordinates. 1.8 `box_elim`: a sum over a product of boxes when some functions do not see some directions. 1.9 `wd_ne`: where a product is not 0, all its functions change. 1.10 `Ex.half` (in Halve.lean): a sum that is invariant under an exchange is even.
**2. Signs** (Signs.lean). 2.1 `support`: if the sign of a slowly varying g changes in a cube, then g is small on the cube. Under a mask c, a product does not change mod 2 when its functions are moved (2.3 `homotopy`) or put in another order (2.4 `permute`), as long as they never all change where c varies or on a face; 2.2 `closed_box`: then the sum of d(c·product) is 0. 2.5 `even` (Halve.lean): a sum with d(ψe') in it is even.
**3. Geometry** (Param.lean, Push.lean). A point of the sphere is given by (k, p), k from pole to pole. 3.2 `coords`: the path in the coordinates in which it ends in ± the round sphere. 3.3 `push_field`: a field ν transverse to all sheets at all times, equal to the outer normal of the parameter sphere at both ends. Put F(t,b,x) = f_t(x) + bν_t(x). 3.4: F is uniformly continuous. 3.5 `F_low`, `F_up`: |F(t,b,x) - F(t,b',y)| and |x - y| + |b - b'| have the same order for near x, y. 3.7 `quad`: without four sheets meeting, four points that are far from each other are never sent to almost the same place. 3.8 `data` collects this.

**Notation.** ≡ is equality mod 2. ∫_D is the sum over the box with directions D. e, ψ are the signs of the first and third coordinate of x - y, e', ψ' those of z - w. al, be, ka are the signs of the three coordinates of (sheet at x) - (sheet at y), (z) - (w), and (x)+(y)-(z)-(w), where the sheets at x, y are pushed one way and those at z, w the other. X(b) is the linking number of Part I, and M counts the pairs (x, mirror image of x).

## P. What is needed from the geometry: `Grid` (Grid.lean)

Numbers: K, n, T, B, m ≥ 1 (Nat); reals ρ, ε, κ, a, C > 0 with C ≥ 1, ρ ≤ 1/10, ε ≤ ρ/10, 1000·C²·κ ≤ ρ and **10^9·C·a ≤ ε·ρ²·κ**.
A *point* is x=(k,p), Int, 0≤k≤2K, 0≤p (4n is one turn); the real point is (k/2K, p/n). d(x,y) := max_i |U_i x - U_i y|.
Functions: U(x), F(t,β,x) in R^3, t in 0..T, |β|≤4ε. ref(k,p)=(2K-k,p), A(k,p)=(2K-k,p+2n), R(k,p)=(k,p+2n). can(x) := (k, p mod 4n, but 0 if k=0 or 2K).

 (P1) U and F(t,β,·) depend only on can(x).  U(ref x)=(U1,U2,-U3), U(Ax)=-U(x), ΣU_i²=1.  U3(x)>0 iff k<K.
 (P2) For 0<k<2K: U1>0 for n>p≥0 or 3n<p≤4n, U1<0 for n<p<3n, U1=0 for p=n,3n.  U2(K,n)=1, U2(K,3n)=-1.
 (P3) F(T,β,x) = (1+β)U(x),   F(0,β,x) = -(1-β)U(x).
 (P4) `low`: d(x,y)≤ρ and |F(t,β,x)-F(t,β',y)|≤r ⇒ d(x,y)≤C·r and |β-β'|≤C·r.   Hence **(near or far)**: |F-F|≤r ⇒ d≤C·r or d>ρ.
 (P5) `up`: |F(t,β,x)-F(t,β',y)| ≤ C(d(x,y)+|β-β'|).
 (P6) `quad`: if x1..x4 have all d ≥ ρ/4, the four F(t,β_i,x_i) are not all within 100a of the first one.
 (P7) mesh: in one step U and F change by at most e, 400·C·e ≤ a. So every real function used below changes by at most a in a cube.

**Coordinates.** kx ky px py kz kw pz pw = 0..7, t=8, b=9, b'=10, l=11.  β(b) := ε(2b/B-1), exactly ∓ε at b=0,B.  l stands for the real number l/m.
**Signs.** O(x,y):=[can x > can y] (lexicographic). For can x≠can y: O(y,x)=1-O(x,y). μ(x,y):=[d(x,y)≥ρ/2]. If μ=1 at one corner then can x≠can y at every corner of the cube (P7).
 φ:=U(x)-U(y).  e:=`sign` φ1 O,  ψ:=`sign` φ3 O,  e',ψ' the same of (z,w).  **ζ(x,y):=(ε/8)·φ2(x,y)**, real, |ζ|≤ε/4, ζ(y,x)=-ζ(x,y).
**Tent push.** c(b):=1-|β(b)|/ε (0 at both ends).   β_x=-β-cζ(x,y), β_y=-β+cζ(x,y), β_z=β+cζ(z,w), β_w=β-cζ(z,w).   All |β.|≤2ε.
 al:=F(t,β_x,x)-F(t,β_y,y),   be:=F(t,β_z,z)-F(t,β_w,w),   ka:=F(t,β_x,x)+F(t,β_y,y)-F(t,β_z,z)-F(t,β_w,w).
 Ties: al: O(x,y) xor [t≥1];  be: O(z,w) xor [t≥1];  ka: [b=B].      I write al_i etc. also for the sign functions.
**Table** (exact at all points with can x≠can y, can z≠can w; `sign_neg`, `sign_same`):
 | | e ψ | e' ψ' | al1..3 | be1..3 | ka1..3 | μμ |
 |---|---|---|---|---|---|---|
 | s1 (x↔y) | 1- | same | 1- | same | same | same |
 | s2 (z↔w) | same | 1- | same | 1- | same | same |
 | tau, b=B ↔ b=0 | e',ψ' | e,ψ | be | al | 1-ka | same |
 (ζ is odd, so β_x and β_y are exchanged by s1. tau is used only at |β|=ε, where c=0.)
**Faces.** p-directions: `Per`. k-directions: `Pole` with the p of the same point. All functions depend on can only, so both are automatic. Only t, b, b' faces need an argument.

**Support facts.** "small" = 2.1: every coordinate |g|≤2a at every point of the cube, if all signs of the list change in it.
 (S1) al small ⇒ d(x,y)≤4Ca or >ρ at every point of the cube; so μ(x,y) is constant on it. If also μ(x,y)=1 then t≠0,T.  [(P4); at t=0,T: |al| ≥ d-4ε ≥ ρ/2-2ρ/5 > 2a.]  The same for be.
 (S2) al, be, ka all small, μ(x,y)=μ(z,w)=1 ⇒ each cross distance (x,z),(x,w),(y,z),(y,w) is ≤4Ca or >ρ; at least one is ≤4Ca; no point is near two others; for a near pair |β.-β.|≤4Ca. So |β|≠ε.
   [2(F_z-F_x)=be-al-ka etc. So all four F are within 4a. (P4), (P6). At |β|=ε the pushes of a cross pair differ by 2ε>4Ca.]

## 4. X(ε)+X(-ε) ≡ 0 (Halve.lean)

D9 := [0..8]; the base point v has v 9 = b.  L := [al1,al2,al3,be1,be2,be3,ka1,ka2] at this b.   mm:=μ(x,y)μ(z,w).
 **X(b) := ∫_{D9} mm·ka3·ψ·e'·wd(e::L)**,    Y(b) := ∫_{D9} mm·ka3·ψ'·e·wd(e'::L).
The mask mm·ka3 is constant where the other functions change: mm by S1; if ka3 changed too, all nine were small, against S2. The faces of t vanish by S1.
Three tools: an invariant sum is even (1.10); **2.5**: ∫ mm·q·d(ψe')∪w ≡ 0 if s1 keeps q and w, and s2 keeps q and changes the sign of w (d(ψe') = e'dψ + ψde' up to a shift; s1 changes the sign of the first part, which is therefore 0, and the second part is s2-invariant); and so the order of the functions behind ψe' does not matter mod 2 (`swp`).

**4.1** X(B)+Y(B) ≡ 0. By Stokes 0 = ∫ d(mm·ka3·e·e'·wd L) = 2X+2Y+4Z. The first two terms are halved with s1, s2 and ψ, ψ'; the third, with de·de', twice.
**4.2** Y(B) = ∫_{b=0} mm·(1-ka3)·ψe'·wd(e::L'), L'=[be,al,ka1,ka2], by the exchange tau and the table. (Two factors 1-ka: sign +.)
**4.3** ∫_{b=0} mm·ka3·ψe'·wd(e::L') ≡ X(0), by `swp`.
**4.4** ∫_{b=0} mm·ψe'·wd(e::L') ≡ 0: put ka1 in front (`swp`) and use Stokes (`pull`); without ka3 in the mask this is allowed.
**4.5** So X(B) ≡ Y(B) ≡ X(0).

## 5. X(ε)-X(-ε) ≡ M (Halve.lean for 5.1-5.3, Slide.lean for 5.4-5.6, Ends.lean for 5.7, 5.8)

D10 := D9++[9].  Om := wd(ka3::e::L) on D10.
**5.1** X(B)-X(0) ≡ ∫_{D10} mm·ψe'·Om: Stokes in the direction b, and `pull`.
**5.2 Zones.** near(u,v):=[d(u,v)<ρ/8]; constant on the support cube (S2).  e'':=near(z,x)+near(z,y)-near(z,y)near(w,x).
   Where mm·Om≠0, e''∘s2 = 1-e'': by S2 the partners of (z, w) are (x,y),(x,-),(-,y), with e''=1,1,0, or (y,x),(y,-),(-,x), with e''=0,1,0.
   a) ∫mmψ(e'-e'')Om ≡ 0: Om and e'-e'' both change sign under s2, so 1.10 applies with ψ'.
   b) Om∘s1=Om. So ∫mmψ·near(z,y)·Om = ∫mm(1-ψ)·near(z,x)·Om, and ∫mmψe''Om = T0 - T3' with T0:=∫mm·near(z,x)·Om, T3':=∫mmψ·near(z,y)near(w,x)·Om.
   c) s2: T3' = -T3,   **T3 := ∫_{D10} mm·ψ·near(z,x)·near(w,y)·Om**.     Result: X(B)-X(0) ≡ T0+T3.
**5.3** T0 ≡ 0: put e in front (2.4) and use Stokes (2.2). The mask mm·near(z,x) is constant when al, be, ka change (S1, S2; e is not needed). b-faces: S2. t-faces: S1.

**5.4 The parameter b'.** D11:=D10++[10]; b' has the same length B. δ0:=[b'≥b]. By 1.8 T3 ≡ ∫_{D11} c*·wd(ka3::e::L++[δ0]), c* := μ(x,y)·ψ(x,y)·near(z,x)·near(w,y): the sum over b' is 1. mm may be replaced by μ(x,y), because near, near, μ(x,y)=1 and S1 give d(z,w)>ρ/2.

**5.5 The one homotopy.** l from 0 to 1, D11++[11].  s:=(1-l)·c(b),  E:=(1-l)β(b)+l·β(b').
   β_x=-β-sζ(x,y), β_y=-E+sζ(x,y), β_z=β+sζ(z,w), β_w=E-sζ(z,w);   u:=F(β_z,z)-F(β_x,x),  v:=F(β_w,w)-F(β_y,y).
   al^:=F(β_x,x)-F(β_y,y),   al_l := (1-l)·al^ + l·(F(0,x)-F(0,ref x)),     be_l := u-(1-l)v+(1-l)·al_l,
   ka_l := -((1-l)u+v),        δ_l := (1-l)(β(b')-β(b)) + l·ζ(x,y).         e does not move.
   At l=0 these are the old functions: u-v+al = be, -(u+v) = ka.
   At l=1: al^ref:=F(t,0,x)-F(t,0,ref x);  u0:=F(t,β(b),z)-F(t,-β(b),x);  -v0, v0:=F(t,β(b'),w)-F(t,-β(b'),y);  ζ.
   *Lemma 5.5.* If all 11 signs change in the cube, then either c*=0 on the cube, or c* is constant on it and the cube is not on a face of t, b, b'. Proof, at one point:
    (1) be-(1-l)al = u-(1-l)v is ≤4a and ka is ≤2a, so |u|,|v|≤6a.  By (P4) d(z,x), d(w,y) are ≤θ:=6Ca or >ρ. So near, near are constant; let both be 1.
    (2) (P4): |β_z-β_x|≤θ, |β_w-β_y|≤θ; |ζ(z,w)-ζ(x,y)|≤θ. So |β_x|,|β_y|≤θ.
    (3) Put D:=β(b')-β(b), ζ:=ζ(x,y). Then |lD-2sζ|≤2θ and |(1-l)D+lζ|≤θ. With Δ:=l²+2c(1-l)²:  Δ·ζ = l·((1-l)D+lζ) - (1-l)(lD-2sζ),  Δ·D = l(lD-2sζ)+2(1-l)c·((1-l)D+lζ).
        |β|≤θ+ε/4 ⇒ c≥1/2 ⇒ Δ≥1/2.  Hence |ζ|≤4θ, |β|≤5θ, |β(b')|≤9θ, all <ε. Not on the b, b' faces.
    (4) |φ2|=8|ζ|/ε≤192Ca/ε≤ρκ/16 and |φ1|≤2a. ΣU²=1 at x and y ⇒ |φ3|≤ρ/4 or |U3(x)+U3(y)|≤κ.
        In the first case d(x,y)≤ρ/4, so μ=0 in the cube and c*=0.  In the second case d(y,ref x)≤κ.
    (5) In the second case (P5) gives |F(0,x)-F(0,ref x)| ≤ 20Cκ. By (P4) d(x,ref x) is ≤20C²κ≤ρ/50 or >ρ; the first is impossible as d(x,y)>ρ/4. So d(x,y)≥3ρ/4: μ=1 in the cube, |φ3|>ρ/2, ψ constant.
        At t=0 or T: |F(0,x)-F(0,ref x)|=d(x,ref x)>ρ, impossible. ∎
   So 2.3 gives T3 ≡ ∫_{D11} c*·wd[-v0_3, e, al^ref, u0, -v0_1, -v0_2, ζ].

**5.6 Eliminate three times.** Order the functions as [al^ref | e, f2 | u0 | -v0] (2.4), f2:=[ζ>0]=[φ2>0], and the directions as [kx,px,t | ky,py | kz,pz,b | kw,pw,b'] (1.4).
   al^ref depends on x,t; e, f2 on x,y; u0 on x,t,z,b; v0 on y,t,w,b'. So 1.8 applies three times (`elim`), with the masks taken at the far corner x+ of the cube, where they have the same value:
   T3 ≡ Σ_{x,t} wd[al^ref](x,t) · Σ_y μ(x+,y)ψ(x+,y)·wd[e,f2](y; x+) · Dl(x+,t+)·Dl(y+,t+).
   **Dl(x,t) := ∫_{kz,pz,b} near(z,x)·wd[u0_1,u0_2,u0_3]**  (the same for -v0, by the exchange of (x,z,b) and (y,w,b')).

**5.7** Dl(x,t) is odd for all x,t in range.
   (i) Dl(x,t) ≡ Dl((K,n),T): 2.3 three times with **l:=kx, then px, then t** and n l := the wanted value (so compare every value with the value at 0). Hits ⇒ |u0|≤2a, near ⇒ d(z,x)≤2Ca, |2β|≤2Ca.
   (ii) x0=(K,n), U(x0)=(0,1,0), t=T, (P3): u0=(1+β)U(z)-(1-β)U(x0). Signs [g>0]. Since 1+β>0: [u0_1>0]=[U1(z)>0], [u0_3>0]=[kz<K] exactly, both free of b. Order [u0_3,u0_1,u0_2] (2.4), then 1.8 with fibre b:
     if z=(kz,pz) is in the unit square around x0, then |U2(z)-1|≤a<ε, so u0_2>0 at β=ε and u0_2<0 at β=-ε: the fibre sum is 1.
     wd[U1>0, kz<K](z) = -(change of [U1>0] in pz at kz) ·(change of [kz<K] at pz+1) + 0; not 0 only for kz=K-1 and pz=n-1 or 3n. near kills pz=3n. So ±1.

**5.8** n(x):=Σ_y μψ·wd[e,f2] ≡ μ(x,ref x)·[kx<K], for x with |F(t,0,x)-F(t,0,ref x)|≤2a at some t.
   d(x,ref x)=2|U3(x)| is ≤2Ca or >ρ.  Where wd[e,f2]≠0: |φ1|,|φ2|≤2a ⇒ |φ3|·|U3x+U3y|≤8a.
   ≤2Ca: then |U3(y)| is small too (U3(y)²≤U3(x)²+8a), d(x,y)<ρ/2, μ=0. Both sides 0.
   >ρ: y is within 16a/ρ of x (μ=0) or of ref x (μ=1). If kx>K then U3(y)>U3(x), ψ=0, sum 0. If kx<K, then on the support μψ=[ky≥K].
     So n(x)=∫_{K≤ky<2K} wd[e,f2] = (Stokes, `nx_line`; pole at 2K, period in py) ∓Σ_{py<4n} e·df2 at ky=K.
     On this circle U3=0. Where f2 changes, |U2(x)-U2(y)|≤a, so U1(y)²≥U1(x)²+U3(x)²-2a·1.1>U1(x)²; so e=0 where U1(y)>0, e=1 where U1(y)<0 (P2).
     The sum is Σ_{n≤p<3n} df2 = f2(3n)-f2(n) = [U2(x)+1>0]-[U2(x)-1>0] = 1.
   With 5.6, 5.7:  **T3 ≡ M := ∫_{0≤kx<K, px, t} μ(x,ref x)·wd[al^ref]**  (the mask at x+ and at x agree; kx+=K has μ=0).

## 6. M ≡ 1 (Ends.lean)

For points x,y let al(x,y,t) := signs of F(t,0,x)-F(t,0,y), tie O(x,y) xor [t≥1]. For y = ref x this is al^ref.
**6.1 From ref x to Ax.** Coordinates j in 0..2K, p in 0..4n, t, and l:=s in 0..2n.
   **x:=(min(j,2K-j), p),  y:=(2K-j, p+s)**,  prefix μ(x,y), list al(x,y,t)_{1,2,3}. 2.3 applies: mask and t-faces by S1, p periodic. j=0: x and y are opposite poles; j=2K: both are the pole 0; direction p is dead.
   s=0: for j≥K x=y, μ=0; for j<K y=ref x: value M.
   s=2n: for j<K y=Ax, d=2max|U_i|>ρ, so μ=1: value A'. For K≤j: y=Rx, x=(2K-j,p): value R0.  R0=0: p→p+2n exchanges x and y, so all three functions f→1-f, μ stays, and R0=-R0.
   So M ≡ A' := ∫_{0≤j<K,p,t} wd[al(x,Ax,t)].
**6.2** A' is odd: `odd_end` with the directions j (length K), p (half a turn is 2n) and t. Ends: F(T,0,x)-F(T,0,Ax)=2U(x), at t=0: -2U(x), and the tie changes. Equator: at k=K A²x=x and al(Ax,x)=1-al(x,Ax).

**6.3** (`odd_end`, OddEnd.lean) Let a1, a2, a3 have values 0, 1 on (half sphere) × (time), with a(x,T) = 1 - a(x,0), and a(Ax,t) = 1 - a(x,t) on the equator. Then ∫ da1∪da2∪da3 is odd.
   Stokes with a1·da2∪da3. The two ends together give ∫(1-2a1)da2∪da3 ≡ ∫da2∪da3 over the half sphere = ∫ a2·da3 over the equator ≡ ∫ da3 over half of it = 1-2a3 ≡ 1.
   The side gives ∫da2∪da3 over (half equator) × (time); its ends give 1 in the same way, its sides ±(1-2a3) ≡ 1. Together 1+1+1. ∎

**7.** By 4.5 X(B)-X(0) ≡ 0. By 5.1-5.8 it is ≡ M, and by 6 M ≡ 1. Contradiction.
~~~~

# FILE Spec.lean

~~~~text
/- What is claimed, in ordinary notation over an arbitrary ordered field α (the reals are an instance).
   Nothing in this file mentions the checker. -/
open Lean Lean.Grind Std
namespace Spec
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-! ## Vectors and complex numbers -/
abbrev Vec (α : Type w) := Fin 3 → α
def dot (u v : Vec α) : α := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
def cross (u v : Vec α) : Vec α
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0
structure Co (α : Type w) where
  re : α
  im : α
namespace Co
def add (a b : Co α) : Co α := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : Co α) : Co α := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : Co α) : Co α := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
instance : Add (Co α) := ⟨add⟩
instance : Sub (Co α) := ⟨sub⟩
instance : Mul (Co α) := ⟨mul⟩
def real (r : α) : Co α := ⟨r, 0⟩
def i : Co α := ⟨0, 1⟩
/-- Re(a · conj b); in particular reConj a a = |a|² -/
def reConj (a b : Co α) : α := a.re * b.re + a.im * b.im
end Co
open Co
/-! ## The surfaces
A point of the sphere is z = a/b (z = ∞ is b = 0). With b = 1 the formulas are the usual ones in z; for general b they are
the same formulas with numerators and denominators multiplied by |b|⁸ (Psi) and |b|² (p). r3 stands for the square root of 3. -/
/-- D = z⁴ + 2√3 z² - 1 -/
def D (r3 : α) (a b : Co α) : Co α := a*a*a*a + real (2 * r3) * (a*a*b*b) - b*b*b*b
/-- D* = z⁴ - 2√3 z² - 1 -/
def Dst (r3 : α) (a b : Co α) : Co α := a*a*a*a - real (2 * r3) * (a*a*b*b) - b*b*b*b
/-- N = ( i(z³ - z), z³ + z, (i/2)(z⁴ + 1) ) -/
def N (a b : Co α) : Fin 3 → Co α
  | 0 => i * (a*a*a*b - a*b*b*b)
  | 1 => a*a*a*b + a*b*b*b
  | 2 => i * real (1/2) * (a*a*a*a + b*b*b*b)
/-- A = Re(N conj D) + h|D|² e₃ with h = 3/16 -/
def A (r3 : α) (a b : Co α) : Vec α
  | 0 => reConj (N a b 0) (D r3 a b)
  | 1 => reConj (N a b 1) (D r3 a b)
  | 2 => reConj (N a b 2) (D r3 a b) + 3/16 * reConj (D r3 a b) (D r3 a b)
/-- C = (1/2)|N|² - (1/8) Re(D* conj D) + 2h Re(N₃ conj D) + h²|D|² -/
def C (r3 : α) (a b : Co α) : α :=
  1/2 * (reConj (N a b 0) (N a b 0) + reConj (N a b 1) (N a b 1) + reConj (N a b 2) (N a b 2))
  - 1/8 * reConj (Dst r3 a b) (D r3 a b) + 3/8 * reConj (N a b 2) (D r3 a b) + 9/256 * reConj (D r3 a b) (D r3 a b)
/-- the halfway surface -/
def Psi (r3 : α) (a b : Co α) (j : Fin 3) : α := A r3 a b j / C r3 a b
/-- p = (2x, 2y, 1 - |z|²)/(1 + |z|²) -/
def sph (a b : Co α) : Vec α
  | 0 => 2 * reConj a b / (reConj a a + reConj b b)
  | 1 => 2 * (a.im * b.re - a.re * b.im) / (reConj a a + reConj b b)
  | 2 => (reConj b b - reConj a a) / (reConj a a + reConj b b)
/-- first order in time: with w = X + iY and ζ = Z this is ( (7 - 5|w|²) conj w + w³/3 , 4ζ - 2 Im(w²)/3 ) -/
def U1 (p : Vec α) : Vec α
  | 0 => (7 - 5 * (p 0 ^ 2 + p 1 ^ 2)) * p 0 + (p 0 ^ 3 - 3 * p 0 * p 1 ^ 2) / 3
  | 1 => -(7 - 5 * (p 0 ^ 2 + p 1 ^ 2)) * p 1 + (3 * p 0 ^ 2 * p 1 - p 1 ^ 3) / 3
  | 2 => 4 * p 2 - 4 / 3 * (p 0 * p 1)
/-- second order: ( -3i conj w ζ , -5|w|² ) -/
def U2 (p : Vec α) : Vec α
  | 0 => -3 * p 1 * p 2
  | 1 => -3 * p 0 * p 2
  | 2 => -5 * (p 0 ^ 2 + p 1 ^ 2)
/-- third order: the round sphere ( i conj w , -ζ ) -/
def U3 (p : Vec α) : Vec α
  | 0 => p 1
  | 1 => p 0
  | 2 => -p 2
/-- THE WHOLE PATH. Up to the size factor u³ this is Psi + t U1 + t² U2 + t³ U3 at the time t = v/u, at the point z = a/b of the sphere.
    t = 0 is the halfway surface; t = ±∞ (u = 0) is the round sphere U3. -/
def Path (r3 : α) (u v : α) (a b : Co α) : Vec α := fun c =>
  u^3 * Psi r3 a b c + u^2 * v * U1 (sph a b) c + u * v^2 * U2 (sph a b) c + v^3 * U3 (sph a b) c
/-! ## Derivatives and integrals, by their properties -/
/-- f has derivative f' at x: |f(x+t) - f(x) - t f'| ≤ ε|t| for |t| < δ -/
def HasD (f : α → α) (f' x : α) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ t r, -δ < t → t < δ → -r ≤ t → t ≤ r → 
    -(ε * r) ≤ f (x + t) - f x - t * f' ∧ f (x + t) - f x - t * f' ≤ ε * r
/-- the integral of f from a to b: F(b) - F(a) for a function F whose derivative on [a,b] is f. (0 if there is no such F; `prim` in Integral.lean proves that
    there is one whenever |f(y) - f(x)| ≤ L|y - x|, which is so for all functions integrated here.) -/
noncomputable def integral (a b : α) (f : α → α) : α :=
  open Classical in if h : ∃ F : α → α, ∀ x, a ≤ x → x ≤ b → HasD F (f x) x then h.choose b - h.choose a else 0
/-- the integral over the square [-1,1]² -/
noncomputable def integral2 (f : α → α → α) : α := integral (-1) 1 fun u => integral (-1) 1 (f u)
/-- π = 4 arctan 1 -/
noncomputable def pi : α := integral (-1) 1 fun x => 2 / (1 + x ^ 2)
/-! ## Geometry of the surfaces -/
/-- the derivative of f at x (0 if there is none) -/
noncomputable def deriv (f : α → α) (x : α) : α :=
  open Classical in if h : ∃ d, HasD f d x then h.choose else 0
/-- the first and second partial derivatives at one point of a surface P(x, y) -/
structure Parts (α : Type w) where
  (x y xx xy yy : Vec α)
noncomputable def parts (P : α → α → Vec α) (x y : α) : Parts α :=
  let X := fun x y c => deriv (fun t => P t y c) x; let Y := fun x y c => deriv (fun t => P x t c) y
  ⟨X x y, Y x y, fun c => deriv (fun t => X t y c) x, fun c => deriv (fun t => X x t c) y, fun c => deriv (fun t => Y x t c) y⟩
section
variable (d : Parts α)
def normal : Vec α := cross d.x d.y
def E1 : α := dot d.x d.x
def F1 : α := dot d.x d.y
def G1 : α := dot d.y d.y
/-- squared area element EG - F² -/
def g : α := E1 d * G1 d - F1 d ^ 2
/-- E (P_yy·n) - 2F (P_xy·n) + G (P_xx·n), n = P_x × P_y; the average of the principal curvatures is H = M/(2 g^(3/2)) -/
def M : α := E1 d * dot d.yy (normal d) - 2 * F1 d * dot d.xy (normal d) + G1 d * dot d.xx (normal d)
/-- H² dA = M²/(4 g^(5/2)) dx dy; `rt t` stands for t^(-5/2) -/
def h (rt : α → α) : α := M d ^ 2 * rt (g d) / 4
end
/-! ## The real numbers -/
/-- Every nonempty set with an upper bound has a least one. The ordered field with this property is ℝ. -/
def Complete (α : Type w) [LE α] : Prop :=
  ∀ S : α → Prop, (∃ x, S x) → (∃ b, ∀ x, S x → x ≤ b) → ∃ m, (∀ x, S x → x ≤ m) ∧ ∀ b, (∀ x, S x → x ≤ b) → m ≤ b
open Classical in
/-- the square root of a positive number (0 if there is none; `sqrt_ok` in Reals.lean excludes that) -/
noncomputable def sqrt (x : α) : α := if h : ∃ y, 0 < y ∧ y ^ 2 = x then h.choose else 0
/-- t^(-5/2) -/
noncomputable def pow52 (t : α) : α := (sqrt (t ^ 5))⁻¹
/-! ## The energy of a surface
A map of the sphere to space is given in homogeneous coordinates, z = a/b. Like a cube, the sphere is cut into six faces, each parametrised by (u, v) in [-1,1]². -/
abbrev Surf (α : Type w) := Co α → Co α → Vec α
/-- 0: z = (u + iv)/2;  1: 1/z = (u + iv)/2;  2, 3, 4, 5: z = q/(1-iv) times 1, i, -1, -i, where q goes from (1 + v²)/2 to 2.
    They cover the sphere, and interior points only once (`face_cover`, `face_unique` in Geometry.lean). -/
def face (i : Fin 6) (u v : α) : Co α × Co α :=
  let q := 1 + u + (1 - u) * (1 + v ^ 2) / 4
  match i with
  | 0 => (⟨1/2 * u, 1/2 * v⟩, ⟨1, 0⟩) | 1 => (⟨1, 0⟩, ⟨1/2 * u, 1/2 * v⟩)
  | 2 => (⟨q, 0⟩, ⟨1, -v⟩) | 3 => (⟨0, q⟩, ⟨1, -v⟩) | 4 => (⟨-q, 0⟩, ⟨1, -v⟩) | 5 => (⟨0, -q⟩, ⟨1, -v⟩)
/-- the partial derivatives of the surface f on face i -/
noncomputable def on (f : Surf α) (i : Fin 6) : α → α → Parts α := parts fun u v => f (face i u v).1 (face i u v).2
/-- ∫ H² dA over face i -/
noncomputable def part (f : Surf α) (i : Fin 6) : α := integral2 fun u v => h (on f i u v) pow52
/-- THE ENERGY ∫ H² dA of the surface f -/
noncomputable def energy (f : Surf α) : α := part f 0 + part f 1 + part f 2 + part f 3 + part f 4 + part f 5
/-- f has no crease: its two first derivatives are independent at every point -/
def Immersed (f : Surf α) : Prop := ∀ i u v, -1 ≤ u → u ≤ 1 → -1 ≤ v → v ≤ 1 → 0 < g (on f i u v)
/-! ## Regular homotopies -/
/-- F(s, u, v) is continuous on [-1,1] × ℝ² -/
def Cont (F : α → α → α → α) : Prop := ∀ s u v ε, -1 ≤ s → s ≤ 1 → 0 < ε → ∃ δ, 0 < δ ∧ ∀ s' u' v', -1 ≤ s' → s' ≤ 1 →
  -δ < s' - s → s' - s < δ → -δ < u' - u → u' - u < δ → -δ < v' - v → v' - v < δ → -ε < F s' u' v' - F s u v ∧ F s' u' v' - F s u v < ε
/-- f(u, v) is C^∞: it belongs to a set of continuous functions that contains the two partial derivatives of each of its members -/
def Smooth (f : α → α → α) : Prop := ∃ S : (α → α → α) → Prop, S f ∧ ∀ g, S g → Cont (fun _ => g) ∧
  ∃ gu gv, S gu ∧ S gv ∧ ∀ u v, HasD (fun t => g t v) (gu u v) u ∧ HasD (g u) (gv u v) v
/-- p(s), -1 ≤ s ≤ 1, is a path of C^∞ immersions of the sphere that is continuous in the C¹ topology. The first condition says that p(s) is a function
    of the point z = a/b. The faces are smooth maps of ℝ² to the sphere, invertible near the closed squares; so the others can be checked on them. -/
structure Regular (p : α → Surf α) : Prop where
  point : ∀ s c a b, -1 ≤ s → s ≤ 1 → (c.re ≠ 0 ∨ c.im ≠ 0) → p s (c * a) (c * b) = p s a b
  smooth : ∀ s i c, -1 ≤ s → s ≤ 1 → Smooth fun u v => p s (face i u v).1 (face i u v).2 c
  immersed : ∀ s, -1 ≤ s → s ≤ 1 → Immersed (p s)
  cont : ∀ i c, Cont (fun s u v => p s (face i u v).1 (face i u v).2 c) ∧ Cont (fun s u v => (on (p s) i u v).x c) ∧ Cont fun s u v => (on (p s) i u v).y c
/-- a/b and c/d are different points of the sphere (this also excludes the meaningless pair a = b = 0) -/
def Differ (z w : Co α × Co α) : Prop := z.1 * w.2 ≠ w.1 * z.2
/-- four different points of the sphere are sent to the same point of space -/
def FourSheets (f : Surf α) : Prop :=
  ∃ z1 z2 z3 z4 : Co α × Co α, Differ z1 z2 ∧ Differ z1 z3 ∧ Differ z1 z4 ∧ Differ z2 z3 ∧ Differ z2 z4 ∧ Differ z3 z4 ∧
    f z1.1 z1.2 = f z2.1 z2.2 ∧ f z1.1 z1.2 = f z3.1 z3.2 ∧ f z1.1 z1.2 = f z4.1 z4.2
/-- the linear map with columns e0, e1, e2 -/
def frame (e0 e1 e2 : Vec α) (p : Vec α) : Vec α := fun c => p 0 * e0 c + p 1 * e1 c + p 2 * e2 c
/-- at time 1 the path p is a round sphere (the standard one, enlarged by r and rotated or reflected), at time -1 the same with every point at the opposite place -/
def OppositeEnds (p : α → Surf α) : Prop :=
  ∃ (r : α) (e0 e1 e2 : Vec α), 0 < r ∧ dot e0 e0 = r^2 ∧ dot e1 e1 = r^2 ∧ dot e2 e2 = r^2 ∧ dot e0 e1 = 0 ∧ dot e0 e2 = 0 ∧ dot e1 e2 = 0 ∧
    (∀ a b, p 1 a b = frame e0 e1 e2 (sph a b)) ∧ (∀ a b c, p (-1) a b c = - frame e0 e1 e2 (sph a b) c)
end Spec
~~~~

# FILE Result.lean

~~~~text
/- THE FINAL THEOREM. Every bit of arithmetic is checked by Lean's kernel (no compiled code). -/
import Join
import Round
import Smooth
import LiYau
import Four
import Real
import Part1
import Part2
import Part3
import Part4
section
set_option maxRecDepth 100000
join_patches
namespace Cert
/-- second derivative of the energy < 0 at (1,s), 0 ≤ s ≤ 1/16 -/
theorem chainA : Chain 2 Out.neg 0 65536 := chain_ok piece_0 piece_1 piece_2 piece_3 (by decide +kernel)
/-- slope of the energy < 0 at (1,s), 1/16 ≤ s ≤ 1 -/
theorem chainB : Chain 0 Out.neg 65536 1048576 := chain_ok piece_0 piece_1 piece_2 piece_3 (by decide +kernel)
/-- second derivative > 0 at (s,1), 0 ≤ s ≤ 1/32 -/
theorem chainC : Chain 3 Out.pos 0 32768 := chain_ok piece_0 piece_1 piece_2 piece_3 (by decide +kernel)
/-- slope > 0 at (s,1), 1/32 ≤ s ≤ 1 -/
theorem chainD : Chain 1 Out.pos 32768 1048576 := chain_ok piece_0 piece_1 piece_2 piece_3 (by decide +kernel)
end Cert
end
open Lean Lean.Grind Std Spec
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
open Classical in
/-- (u,v) for -1 ≤ s ≤ 1: from (0,-1) to (1,-1), then to (1,1), then to (0,1); s = 0 is (1,0) -/
noncomputable def corner (s : α) : α × α := if 2 * s < -1 then (2 + 2 * s, -1) else if 2 * s ≤ 1 then (1, 2 * s) else (2 - 2 * s, 1)
/-- the whole flip, -1 ≤ s ≤ 1 -/
noncomputable def flipAt (r3 s : α) : Surf α := Path r3 (corner s).1 (corner s).2
/-- the corner path at -s, at 0 and at 1 -/
theorem corner_neg {s : α} (h : 0 ≤ s) : corner (-s) = ((corner s).1, -(corner s).2) := by
  have := OrderedRing.zero_lt_one (R := α); unfold corner; grind
theorem corner_0 : corner (0 : α) = (1, 0) := by
  have := OrderedRing.zero_lt_one (R := α); unfold corner; grind
theorem corner_1 : corner (1 : α) = (0, 1) := by
  have := OrderedRing.zero_lt_one (R := α); unfold corner; grind
/-- the flip ends in the round sphere and in the same sphere with opposite places -/
theorem flip_opposite_ends (r3 : α) : OppositeEnds (flipAt r3) := by
  have o := OrderedRing.zero_lt_one (R := α)
  refine ⟨1, (fun | 0 => 0 | 1 => 1 | 2 => 0), (fun | 0 => 1 | 1 => 0 | 2 => 0), (fun | 0 => 0 | 1 => 0 | 2 => -1), o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp only [dot]; grind)
  · intro a b; funext c; unfold flipAt; rw [corner_1]; refine (path_ends r3 a b c).2.1.trans ?_
    match c with | 0 | 1 | 2 => simp only [frame, U3]; grind
  · intro a b c; unfold flipAt; rw [corner_neg (by grind), corner_1]; refine (path_ends r3 a b c).2.2.trans ?_
    match c with | 0 | 1 | 2 => simp only [frame, U3]; grind
/-- where D = 0 the halfway surface passes through the origin -/
theorem psi_origin (r3 : α) (a b : Co α) (h : D r3 a b = ⟨0, 0⟩) : flipAt r3 0 a b = fun _ => 0 := by
  funext c
  unfold flipAt; rw [corner_0]; refine (path_ends r3 a b c).1.trans ?_
  match c with | 0 | 1 | 2 => simp only [Psi, A, h, Co.reConj, Field.div_eq_mul_inv]; grind
/-- At s = 0 four sheets of the flip pass through the origin: z = ±t and z = ±iu, where t and u are the square roots of 2 - √3 and 2 + √3. -/
theorem flip_four_sheets (r3 t u : α) (h3 : r3 ^ 2 = 3) (ht : t ^ 2 = 2 - r3) (hu : u ^ 2 = 2 + r3) : FourSheets (flipAt r3 0) := by
  have pr : t ^ 2 * u ^ 2 = 1 := by grind
  have t0 : t ≠ 0 := by intro e; rw [e] at pr; grind
  have u0 : u ≠ 0 := by intro e; rw [e] at pr; grind
  have O : ∀ p q : α, p ^ 2 = 2 - r3 ∧ q = 0 ∨ p = 0 ∧ q ^ 2 = 2 + r3 → flipAt r3 0 ⟨p, q⟩ (Co.real 1) = fun _ => 0 := fun p q h => psi_origin r3 _ _ (by
    apply Cert.ce <;> simp only [D, Cert.mre, Cert.mim, Cert.are, Cert.aim, Cert.sre, Cert.sim, Co.real] <;> grind)
  have a := O t 0 (by grind)
  refine ⟨(⟨t, 0⟩, Co.real 1), (⟨-t, 0⟩, Co.real 1), (⟨0, u⟩, Co.real 1), (⟨0, -u⟩, Co.real 1), ?_, ?_, ?_, ?_, ?_, ?_,
    a.trans (O _ _ (by grind)).symm, a.trans (O _ _ (by grind)).symm, a.trans (O _ _ (by grind)).symm⟩
  all_goals
    intro e
    have e1 := congrArg Co.re e
    have e2 := congrArg Co.im e
    simp only [Cert.mre, Cert.mim, Co.real] at e1 e2
    grind
/-- the corner path is Lipschitz with constant 2 -/
theorem corner_near (s0 : α) : (Cert.Near s0 fun p : Cert.X3 α => (corner p.1).1) ∧ Cert.Near s0 fun p : Cert.X3 α => (corner p.1).2 := by
  have o := OrderedRing.zero_lt_one (R := α)
  obtain ⟨K, k, _⟩ := Cert.abs_ex s0; have k0 := k.nonneg
  have L : ∀ x y r : α, Cert.Bd (y - x) r → Cert.Bd ((corner y).1 - (corner x).1) (2 * r) ∧ Cert.Bd ((corner y).2 - (corner x).2) (2 * r) := fun x y r h => by
    unfold corner; unfold Cert.Bd at *; grind
  have B : ∀ x : α, Cert.Bd (x - s0) 1 → Cert.Bd (corner x).1 (4 + 2 * K) ∧ Cert.Bd (corner x).2 (4 + 2 * K) := fun x h => by
    unfold corner; unfold Cert.Bd at *; grind
  constructor <;> refine ⟨1, 4 + 2 * K, o, by grind, fun p q r t => ?_⟩
  · exact ⟨(B _ t.p1).1, (B _ t.q1).1, (L _ _ _ t.d1).1.mono (by have := t.d1.nonneg; have := Cert.mul_nn k0 this; grind)⟩
  · exact ⟨(B _ t.p1).2, (B _ t.q1).2, (L _ _ _ t.d1).2.mono (by have := t.d1.nonneg; have := Cert.mul_nn k0 this; grind)⟩
/-- the flip over any ordered field with least upper bounds, r = √3 -/
theorem flip_over (H : Complete α) {r3 : α} (hr3 : r3 = sqrt 3) : Regular (flipAt r3) ∧ OppositeEnds (flipAt r3) ∧ FourSheets (flipAt r3 0) ∧
    energy (flipAt r3 0) = 16 * pi ∧ energy (flipAt r3 1) = 4 * pi ∧ (∀ s, 0 ≤ s → s ≤ 1 → energy (flipAt r3 (-s)) = energy (flipAt r3 s)) ∧
    ∀ s t, 0 ≤ s → s < t → t ≤ 1 → energy (flipAt r3 t) < energy (flipAt r3 s) := by
  have o := OrderedRing.zero_lt_one (R := α)
  obtain ⟨r0, r1⟩ : 0 < r3 ∧ r3 ^ 2 = 3 := hr3 ▸ Cert.sqrt_ok H (by grind)
  have r2 : 0 < 2 - r3 := Classical.byContradiction fun c => by
    have := Cert.mul_nn (show 0 ≤ r3 - 2 by grind) (show 0 ≤ r3 + 2 by grind); grind
  have F := fun j s h => Energy.all_faces (j := j) (s := s) H r1 h
  obtain ⟨i0, d0⟩ := Cert.side_core (c := 1) (fun hs n k => by have := Cert.neg_ok hs n k; grind) (by decide) (by decide) (by decide) Cert.chainA Cert.chainB
    H ⟨Cert.lle r0, r1⟩ (Cert.pow52_ok H) (W := fun s => energy (Path r3 1 s)) (fun s h => (F 0 s h).2.2) (fun s h => (F 0 s h).2.1)
  obtain ⟨i1, d1⟩ := Cert.side_core (c := -1) (fun hs n k => by have := Cert.pos_of hs n k; grind) (by decide) (by decide) (by decide) Cert.chainC Cert.chainD
    H ⟨Cert.lle r0, r1⟩ (Cert.pow52_ok H) (W := fun s => energy (Path r3 s 1)) (fun s h => (Energy.energy_minus r3 s 1).trans (F 1 s h).2.2) (fun s h => (F 1 s h).2.1)
  have c0 : ∀ s : α, 0 ≤ s → 2 * s ≤ 1 → corner s = (1, 2 * s) := fun s a b => by unfold corner; rw [ite_eq_right (by grind), ite_eq_left b]
  have c1 : ∀ s : α, 1 ≤ 2 * s → corner s = (2 - 2 * s, 1) := fun s a => by unfold corner; rw [ite_eq_right (by grind)]; split <;> grind
  have h0 : energy (Path r3 1 0) = 16 * pi := Energy.energy_half H r1 (Energy.F_sq H 0 0 (Energy.all_pos H r1 (i0 0 (by grind) (by grind))) 0 r1)
  -- the times s ≥ 0, and -s
  have key : ∀ s, 0 ≤ s → s ≤ 1 → (Immersed (flipAt r3 s) ∧ Immersed (flipAt r3 (-s))) ∧ energy (flipAt r3 (-s)) = energy (flipAt r3 s) := fun s s0 s1 => by
    unfold flipAt; rw [corner_neg s0]
    by_cases c : 2 * s ≤ 1
    · obtain ⟨a, _, b⟩ := F 0 _ (i0 (2 * s) (by grind) c); rw [c0 s s0 c]; exact ⟨a, b⟩
    · obtain ⟨a, _, b⟩ := F 1 _ (i1 (2 - 2 * s) (by grind) (by grind)); rw [c1 s (by grind)]; exact ⟨a, b⟩
  have imm : ∀ s, -1 ≤ s → s ≤ 1 → Immersed (flipAt r3 s) := fun s a b => by
    by_cases c : 0 ≤ s
    · exact (key s c b).1.1
    · have := (key (-s) (by grind) (by grind)).1.2; rwa [show - -s = s by grind] at this
  refine ⟨Smooth.regular H r1 (fun s => (corner_near s).1) (fun s => (corner_near s).2) imm, flip_opposite_ends r3,
    flip_four_sheets r3 (sqrt (2 - r3)) (sqrt (2 + r3)) r1 (Cert.sqrt_ok H r2).2 (Cert.sqrt_ok H (by grind)).2, by unfold flipAt; rw [corner_0]; exact h0,
    by unfold flipAt; rw [corner_1]; exact Energy.energy_round H r1, fun s a b => (key s a b).2, fun s t s0 st t1 => ?_⟩
  have L : 2 * t ≤ 1 → energy (flipAt r3 t) < energy (flipAt r3 s) := fun h => by
    unfold flipAt; rw [c0 s s0 (by grind), c0 t (by grind) h]; have := d0 (2 * s) (2 * t) (by grind) (by grind) h; dsimp only at *; grind
  have R : ∀ s, 1 ≤ 2 * s → s < t → energy (flipAt r3 t) < energy (flipAt r3 s) := fun s h st => by
    unfold flipAt; rw [c1 s h, c1 t (by grind)]; have := d1 (2 - 2 * t) (2 - 2 * s) (by grind) (by grind) (by grind); dsimp only at *; grind
  by_cases a : 2 * t ≤ 1
  · exact L a
  by_cases b : 1 ≤ 2 * s
  · exact R s b st
  have m := R (1 / 2) (by grind) (by grind)
  have n : energy (flipAt r3 (1 / 2)) < energy (flipAt r3 s) := by
    unfold flipAt; rw [c0 s s0 (by grind), c0 (1 / 2) (by grind) (by grind)]; have := d0 (2 * s) (2 * (1 / 2)) (by grind) (by grind) (by grind); dsimp only at *; grind
  grind
/-- CLAIM 1, without any assumption. `Real` is the field of real numbers (Real.lean), `energy` the integral of H² dA over the sphere, and `Regular p` says that p is
    a regular homotopy (a C¹-continuous path of smooth immersions of the sphere); all definitions are in Spec.lean and above.
    The flip is an eversion. Its energy is 16π at s = 0, where four sheets meet, and falls strictly from there to each end, where it is 4π, the energy of a round sphere. -/
theorem flip_falls : let F : Real → Surf Real := flipAt (sqrt 3)
    Regular F ∧ OppositeEnds F ∧ FourSheets (F 0) ∧ energy (F 0) = 16 * pi ∧ energy (F 1) = 4 * pi ∧ (∀ s, 0 ≤ s → s ≤ 1 → energy (F (-s)) = energy (F s)) ∧
    ∀ s t, 0 ≤ s → s < t → t ≤ 1 → energy (F t) < energy (F s) := flip_over Real.complete rfl
/-- So it costs at most 16π, and 16π only at s = 0. -/
theorem flip_costs_16pi : let F : Real → Surf Real := flipAt (sqrt 3)
    Regular F ∧ OppositeEnds F ∧ (∀ s, -1 ≤ s → s ≤ 1 → energy (F s) ≤ 16 * pi ∧ (energy (F s) = 16 * pi ↔ s = 0)) ∧ FourSheets (F 0) := by
  obtain ⟨a, b, c, d, _, e, f⟩ := flip_falls
  have k : ∀ s : Real, 0 ≤ s → s ≤ 1 → energy (flipAt (sqrt 3) s) ≤ 16 * pi ∧ (energy (flipAt (sqrt 3) s) = 16 * pi ↔ s = 0) := fun s s0 s1 => by
    by_cases z : s = 0
    · subst z; exact ⟨Std.le_of_eq d, by simp [d]⟩
    · have := f 0 s (by grind) (by grind) s1; rw [d] at this; exact ⟨Cert.lle this, by grind⟩
  refine ⟨a, b, fun s s0 s1 => ?_, c⟩
  by_cases z : 0 ≤ s
  · exact k s z s1
  · have h := k (-s) (by grind) (by grind); rw [← e (-s) (by grind) (by grind), show - -s = s by grind] at h; exact ⟨h.1, h.2.trans ⟨by grind, by grind⟩⟩
/-- CLAIM 2, also without any assumption. An eversion here is a regular homotopy from the round sphere to the same sphere with
    every point at the opposite place (`OppositeEnds`). It has a time at which four sheets meet, and at that time it costs at least 16π. So 16π is the lowest possible peak.
    The four sheets: Four.lean, after Hughes 1985 but with a different argument. That four sheets through a point cost 16π (Li and Yau 1982): LiYau.lean. -/
theorem price_is_16pi (p : Real → Surf Real) (rp : Regular p) (ep : OppositeEnds p) : ∃ s, -1 ≤ s ∧ s ≤ 1 ∧ FourSheets (p s) ∧ 16 * pi ≤ energy (p s) := by
  obtain ⟨s, a, c, q⟩ := Sheets.four_sheets Real.complete rp ep
  exact ⟨s, a, c, q, Plane.four_sheets Real.complete p s rp a c q⟩
#print axioms flip_falls
#print axioms flip_costs_16pi
#print axioms price_is_16pi
~~~~

# FILE Exists.lean

~~~~text
/- The energies in the two final theorems are genuine integrals. `integral` is 0 for a function without an antiderivative;
   here it is proved that this case does not occur, at any time of any regular homotopy. Nothing else depends on this file. -/
import Simon
open Lean Lean.Grind Std Spec
open Cert hiding dot
universe w
namespace Plane
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- On each of the six faces the inner integrals of H² dA and the outer one have an antiderivative `F` on [-1,1]. -/
theorem energy_exists (H : Complete α) {p : α → Surf α} (rp : Regular p) {s : α} (a : -1 ≤ s) (b : s ≤ 1) (i : Fin 6) :
    (∀ u, -1 ≤ u → u ≤ 1 → ∃ F : α → α, ∀ v, -1 ≤ v → v ≤ 1 → HasD F (h (on (p s) i u v) pow52) v) ∧
    ∃ F : α → α, ∀ u, -1 ≤ u → u ≤ 1 → HasD F (integral (-1) 1 fun v => h (on (p s) i u v) pow52) u := by
  obtain ⟨hf, im⟩ := of_regular rp a b
  have S : Sq fun u v => h (on (p s) i u v) pow52 := by
    have P : Sm (fc (p s) i) := hf.smooth i
    have x : Near 0 fun p : X3 α => p.2.1 := .u
    have y : Near 0 fun p : X3 α => p.2.2 := .v
    have a : NV 0 fun q => (on (p s) i q.2.1 q.2.2).x := P.d.1.near H x y
    have b : NV 0 fun q => (on (p s) i q.2.1 q.2.2).y := P.d.2.near H x y
    have xx : NV 0 fun q => (on (p s) i q.2.1 q.2.2).xx := P.d.1.d.1.near H x y
    have xy : NV 0 fun q => (on (p s) i q.2.1 q.2.2).xy := P.d.1.d.2.near H x y
    have yy : NV 0 fun q => (on (p s) i q.2.1 q.2.2).yy := P.d.2.d.2.near H x y
    have n := a.cross b
    have := a.dot a; have := a.dot b; have := b.dot b; have := xx.dot n; have := xy.dot n; have := yy.dot n
    have G : Near 0 fun q => g (on (p s) i q.2.1 q.2.2) := by unfold g E1 F1 G1; near
    have r := G.rt H (pow52_ok H) fun u v a b => im i u v a.1 a.2 b.1 b.2
    unfold Sq h M E1 F1 G1 normal; simp only [Field.div_eq_mul_inv]; near
  obtain ⟨I, O⟩ := S.prm H
  exact ⟨fun u a b => I u ⟨a, b⟩, O⟩
end Plane
#print axioms Plane.energy_exists
~~~~

# FILE LiYau.lean

~~~~text
/- Li and Yau 1982: a surface that passes n times through one point costs at least 4πn. -/
import Turn
import Local
open Lean Lean.Grind Std Spec Energy
open Cert hiding dot
universe w
namespace Plane
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- a/b is a point of the sphere: a and b are not both 0 -/
def IsPoint (z : Co α × Co α) : Prop := (z.1.re ≠ 0 ∨ z.1.im ≠ 0) ∨ z.2.re ≠ 0 ∨ z.2.im ≠ 0
/-- a list of numbers is bounded -/
theorem list_bdd (l : List (α × α)) : ∃ r, 1 ≤ r ∧ ∀ p ∈ l, Bd p.1 r ∧ Bd p.2 r := by
  induction l with
  | nil => exact ⟨1, Std.le_refl _, by simp⟩
  | cons p l ih =>
    obtain ⟨r, r1, h⟩ := ih; obtain ⟨a, ha, _⟩ := abs_ex p.1; obtain ⟨b, hb, _⟩ := abs_ex p.2; have := ha.nonneg; have := hb.nonneg
    refine ⟨r + a + b, by grind, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨ha.mono (by grind), hb.mono (by grind)⟩
    · exact ⟨(h q hq).1.mono (by grind), (h q hq).2.mono (by grind)⟩
/-- the points of a list with the same image c, in the coordinate z, and at most one more, ∞, in the coordinate 1/z -/
theorem collect {f : Surf α} (hf : OnSphere f) {c : Vec α} (L : List (Co α × Co α)) (d : L.Pairwise fun z w => z.1 * w.2 ≠ w.1 * z.2) (h : ∀ z ∈ L, IsPoint z ∧
    f z.1 z.2 = c) :
    ∃ l0 l1 : List (α × α), l0.Nodup ∧ l1.Nodup ∧ l0.length + l1.length = L.length ∧ (∀ p ∈ l0, ch0 f p.1 p.2 = c ∧ ∃ z ∈ L, z.1 = ⟨p.1, p.2⟩ * z.2) ∧
      ∀ p ∈ l1, p = (0, 0) ∧ ch1 f p.1 p.2 = c ∧ ∃ z ∈ L, z.2 = ⟨0, 0⟩ := by
  have o : (1 : α) ≠ 0 := by have := OrderedRing.zero_lt_one (R := α); grind
  induction L with
  | nil => exact ⟨[], [], by simp⟩
  | cons z L ih =>
    obtain ⟨d0, d⟩ := List.pairwise_cons.1 d; obtain ⟨hz, hc⟩ := h z List.mem_cons_self
    obtain ⟨l0, l1, n0, n1, e, h0, h1⟩ := ih d fun w hw => h w (List.mem_cons_of_mem _ hw)
    have m0 : ∀ p ∈ l0, ch0 f p.1 p.2 = c ∧ ∃ w ∈ z :: L, w.1 = ⟨p.1, p.2⟩ * w.2 := fun p hp => by
      obtain ⟨a, w, hw, b⟩ := h0 p hp; exact ⟨a, w, List.mem_cons_of_mem _ hw, b⟩
    have m1 : ∀ p ∈ l1, p = (0, 0) ∧ ch1 f p.1 p.2 = c ∧ ∃ w ∈ z :: L, w.2 = ⟨0, 0⟩ := fun p hp => by
      obtain ⟨a, b, w, hw, k⟩ := h1 p hp; exact ⟨a, b, w, List.mem_cons_of_mem _ hw, k⟩
    by_cases b : z.2.re ≠ 0 ∨ z.2.im ≠ 0
    · obtain ⟨⟨x, y⟩, hw⟩ := Geo.div_ex z.1 z.2 b
      replace hw : z.1 = ⟨x, y⟩ * z.2 := hw
      refine ⟨(x, y) :: l0, l1, List.nodup_cons.2 ⟨fun k => ?_, n0⟩, n1, by simp only [List.length_cons]; omega, fun p hp => ?_, m1⟩
      · obtain ⟨_, w, hw', k⟩ := h0 _ k
        exact d0 w hw' (by rw [hw, k]; apply ce <;> simp only [mre, mim] <;> grind)
      · rcases List.mem_cons.1 hp with rfl | hp
        · refine ⟨?_, z, List.mem_cons_self, hw⟩
          rw [← hc, hw]; exact (hf.point z.2 _ _ b).symm.trans (congr (congrArg f (by apply ce <;> simp only [mre, mim] <;> grind)) (by apply ce <;> simp only [mre,
              mim] <;> grind))
        · exact m0 p hp
    · have b' : z.2 = ⟨0, 0⟩ := ce (by grind) (by grind)
      have a : z.1.re ≠ 0 ∨ z.1.im ≠ 0 := hz.resolve_right b
      refine ⟨l0, (0, 0) :: l1, n0, List.nodup_cons.2 ⟨fun k => ?_, n1⟩, by simp only [List.length_cons]; omega, m0, fun p hp => ?_⟩
      · obtain ⟨_, _, w, hw, k⟩ := h1 _ k
        exact d0 w hw (by rw [b', k]; apply ce <;> simp only [mre, mim] <;> grind)
      · rcases List.mem_cons.1 hp with rfl | hp
        · refine ⟨rfl, ?_, z, List.mem_cons_self, b'⟩
          rw [← hc, b']; exact (hf.point z.1 _ _ a).symm.trans (congr (congrArg f (by apply ce <;> simp only [mre, mim] <;> grind)) (by apply ce <;> simp only [mre,
              mim] <;> grind))
        · exact m1 p hp
variable (H : Complete α)
include H
/-- the square |x|, |y| ≤ r in one of the two coordinates -/
theorem piece {P : α → α → Vec α} (hP : Sm P) (p : Imm P) {r : α} (r0 : 0 < r) : Local.Piece (fun u v => P (r * u) (r * v)) (fun u v i => r * du P (r * u) (r * v) i)
    (fun u v i => r * dv P (r * u) (r * v) i) fun u v => r ^ 2 * sqrt (gg (du P (r * u) (r * v)) (dv P (r * u) (r * v))) := by
  have x := (Smooth.cst H r).mul H (.u H); have y := (Smooth.cst H r).mul H (.v H)
  have X : ∀ (r x : α), HasD (fun t => r * t) r x := fun r x => ((HasD.id x).smul r).congr (fun _ => rfl) (by grind)
  refine ⟨fun i => ((hP i).comp H x y).sq H, fun i => ((Smooth.cst H r).mul H ((hP.d.1 i).comp H x y)).sq H, fun i => ((Smooth.cst H r).mul H ((hP.d.2 i).comp H x y)).sq H,
    ((Smooth.cst H (r ^ 2)).mul H ((area_sm H hP p).comp H x y)).sq H, fun i u v _ _ => ((hP i).chain H (X r u) (.cst (r * v) u)).congr (fun _ =>
        rfl) (by unfold du; grind),
    fun i u v _ _ => ((hP i).chain H (.cst (r * u) v) (X r v)).congr (fun _ => rfl) (by unfold dv; grind), fun u v _ _ => ?_⟩
  obtain ⟨a, b⟩ := sqrt_ok H (p (r * u) (r * v))
  refine ⟨OrderedRing.mul_pos (pow_ps r0 2) a, ?_⟩
  have s : ∀ a b : Vec α, dot (fun i => r * a i) (fun i => r * b i) = r ^ 2 * dot a b := fun a b => by simp only [Spec.dot]; grind
  rw [s, s, s, show ∀ q : α, (r ^ 2 * q) ^ 2 = r ^ 4 * q ^ 2 by intros; grind, b]; unfold gg; grind
/-- different points with |x|, |y| < r and the same image c, in one of the two coordinates -/
theorem box_low {P : α → α → Vec α} (hP : Sm P) (p : Imm P) {c : Vec α} {r : α} (r0 : 0 < r) (l : List (α × α)) (nd : l.Nodup)
    (hl : ∀ q ∈ l, (-r < q.1 ∧ q.1 < r ∧ -r < q.2 ∧ q.2 < r) ∧ P q.1 q.2 = c) {η : α} (hη : 0 < η) :
    ∃ ε0, 0 < ε0 ∧ ∀ ε, 0 < ε → ε ≤ ε0 → (l.length : α) * pi - η ≤ box (dens P c ε) r := by
  have i := inv1 r0; have ip := inv_pos r0
  obtain ⟨ε0, e0, h⟩ := (piece H hP p r0).sheets H (c := c) (l.map fun q => (r⁻¹ * q.1, r⁻¹ * q.2)) (List.pairwise_map.2 (nd.imp fun {a b} n e => n (by
      have := congrArg Prod.fst e; have := congrArg Prod.snd e; dsimp only at *; exact Prod.ext (by grind) (by grind)))) (fun q hq => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq; obtain ⟨⟨h1, h2, h3, h4⟩, h⟩ := hl a ha
      have m := fun {x : α} (h : 0 < x) => OrderedRing.mul_pos ip h
      have := m (show 0 < r - a.1 by grind); have := m (show 0 < r + a.1 by grind); have := m (show 0 < r - a.2 by grind); have := m (show 0 < r + a.2 by grind)
      refine ⟨by clear m; and_intros <;> dsimp only <;> grind, ?_⟩
      dsimp only; rw [show r * (r⁻¹ * a.1) = a.1 by grind, show r * (r⁻¹ * a.2) = a.2 by grind]; exact h) hη
  refine ⟨ε0, e0, fun ε he hl => ?_⟩
  have := (h ε he hl).2; rw [List.length_map] at this
  refine Std.le_trans this (Std.le_of_eq (congrArg integral2 (funext fun u => funext fun v => ?_)))
  unfold Local.conc dens ker; show ε * (Local.dist2 _ c u v + ε)⁻¹ ^ 2 * _ = r ^ 2 * (ε * (Local.dist2 (fun u v => P (r * u) (r * v)) c u v + ε)⁻¹ ^ 2 * _); grind
/-- LI AND YAU: if a smooth immersed surface sends n different points a/b of the sphere to one point c, then ∫ H² dA ≥ 4πn. -/
theorem li_yau {f : Surf α} (hf : OnSphere f) (im : Immersed f) (c : Vec α) (L : List (Co α × Co α)) (d : L.Pairwise fun z w => z.1 * w.2 ≠ w.1 * z.2)
    (h : ∀ z ∈ L, IsPoint z ∧ f z.1 z.2 = c) : 4 * pi * (L.length : α) ≤ energy f := by
  obtain ⟨l0, l1, n0, n1, e, h0, h1⟩ := collect hf L d h
  obtain ⟨p0, p1⟩ := ch_imm H hf im; obtain ⟨s0, s1⟩ := hf.ch H
  have o := OrderedRing.zero_lt_one (R := α)
  obtain ⟨r, r1, hr⟩ := list_bdd l0
  have rp : 0 < 1 / (2 * (4 * r)) := by rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_pos o (inv_pos (by grind))
  refine Classical.byContradiction fun n => ?_
  have hη : 0 < (4 * pi * (L.length : α) - energy f) / 16 := by grind
  obtain ⟨a, a0, A⟩ := box_low H s0 p0 (c := c) (show 0 < 1/2 * (4 * r) by grind) l0 n0 (fun q hq => ⟨by have := hr q hq; grind [Bd], (h0 q hq).1⟩) hη
  obtain ⟨b, b0, B⟩ := box_low H s1 p1 (c := c) rp l1 n1 (fun q hq => ⟨by rw [(h1 q hq).1]; dsimp only; grind, (h1 q hq).2.1⟩) hη
  obtain ⟨ε, ε0, l, l'⟩ := min2 a0 b0
  have A := A ε ε0 l; have B := B ε ε0 l'; have S := simon_turn H hf im c ε0 (show 1 ≤ 4 * r by grind)
  rw [← e, Semiring.natCast_add] at *; grind
/-- four sheets that meet cost at least 16π -/
theorem four_sheets (p : α → Surf α) (s : α) (rp : Regular p) (a : -1 ≤ s) (b : s ≤ 1) (h : FourSheets (p s)) : 16 * pi ≤ energy (p s) := by
  obtain ⟨hf, im⟩ := of_regular rp a b
  obtain ⟨z1, z2, z3, z4, n12, n13, n14, n23, n24, n34, e2, e3, e4⟩ := h
  unfold Differ at *
  -- 0/0 is not different from any point
  have k : ∀ {z w : Co α × Co α}, z.1 * w.2 ≠ w.1 * z.2 → IsPoint z ∧ IsPoint w := fun {z w} n => by
    constructor <;> refine Classical.byContradiction fun q => n ?_ <;> unfold IsPoint at q <;> apply ce <;> simp only [mre, mim] <;> grind
  have := li_yau H hf im (p s z1.1 z1.2) [z1, z2, z3, z4] (by simp [*]) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro z (rfl | rfl | rfl | rfl)
    · exact ⟨(k n12).1, rfl⟩
    · exact ⟨(k n12).2, e2.symm⟩
    · exact ⟨(k n13).2, e3.symm⟩
    · exact ⟨(k n14).2, e4.symm⟩)
  rw [show (([z1, z2, z3, z4].length : Nat) : α) = 4 by simp only [List.length]; grind] at this; grind
end Plane
~~~~

# FILE Four.lean

~~~~text
import Halve
import Slide
import Ends
/- The end: every eversion of the sphere has a time at which four sheets meet, because the count T3 would be both even (Halve.lean) and odd (Slide.lean, Ends.lean). The argument on paper is FOUR-SHEETS.md. (AI-written, not read by a person.) -/
open Lean Lean.Grind Std Spec Energy
open Cert hiding dot lin
universe w
namespace Sheets
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- every eversion has a time with four sheets meeting -/
theorem four_sheets (H : Complete α) {p : α → Surf α} (rp : Regular p) (ep : OppositeEnds p) : ∃ s, -1 ≤ s ∧ s ≤ 1 ∧ FourSheets (p s) := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨D⟩ := data H rp ep fun s a b f => no ⟨s, a, b, f⟩
  obtain ⟨G⟩ := grid H D
  have := G.t3_even; have := G.t3_mm G.dl_odd G.nx_ok; have := G.mm_odd
  omega
end Sheets
~~~~

# FILE Halfway.lean

~~~~text
/- The halfway surface costs 16π. Over the z-plane, z = x + iy, it is Ψ = A/C with polynomials A, C. Lean checks: C > 0, Ψ is an immersion,
   and H² dA = Δ log C dx dy. Half16.lean integrates Δ log C over the sphere. -/
import Geometry
open Lean Lean.Grind Std Spec
open Cert hiding dot
universe w
namespace Half
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
/-! ## Ψ = A/C as jets, straight from Spec.lean -/
section
attribute [local instance] arA
variable {j k : α → C2 α} {p q s : α}
theorem _root_.Cert.CD.add (h : CD j p q s) (h' : CD k p q s) : CD (fun t => j t + k t) p q s := ⟨h.re.add h'.re, h.im.add h'.im⟩
theorem _root_.Cert.CD.sub (h : CD j p q s) (h' : CD k p q s) : CD (fun t => j t - k t) p q s := ⟨h.re.sub h'.re, h.im.sub h'.im⟩
theorem _root_.Cert.CD.mul (h : CD j p q s) (h' : CD k p q s) : CD (fun t => j t * k t) p q s :=
  ⟨(h.re.mul h'.re).sub (h.im.mul h'.im), (h.re.mul h'.im).add (h.im.mul h'.re)⟩
theorem _root_.Cert.CD.mi (h : CD j p q s) : CD (fun t => (j t).mi) p q s := ⟨h.im.neg, h.re⟩
theorem _root_.Cert.CD.half (h : CD j p q s) : CD (fun t => (j t).half) p q s := ⟨h.re.sc 1 1, h.im.sc 1 1⟩
/-- finds the rule for each operation -/
macro "jC" : tactic => `(tactic| with_reducible repeat' (first
  | assumption | exact JD.cst _ | apply CD.dot | apply JD.add | apply JD.sub | apply JD.mul | apply JD.neg | apply JD.sc
  | apply CD.add | apply CD.sub | apply CD.mul | apply CD.mi | apply CD.half | apply CD.re | apply CD.im | apply CD.mk))
theorem psiD (r : α) {ab : α → C2 α × C2 α} (h1 : CD (fun t => (ab t).1) p q s) (h2 : CD (fun t => (ab t).2) p q s) :
    (∀ c, JD (fun t => pc c (psiND r (ab t)).1) p q s) ∧ JD (fun t => (psiND r (ab t)).2) p q s := by
  refine ⟨fun c => match c with | 0 | 1 | 2 => ?_, ?_⟩ <;> dsimp only [psiND, pc] <;> jC
theorem psi_v (r : α) (ab : C2 α × C2 α) : (∀ c, (pc c (psiND r ab).1).v = A r (vC ab.1) (vC ab.2) c) ∧ (psiND r ab).2.v = C r (vC ab.1) (vC ab.2) := by
  refine ⟨fun c => ?_, ?_⟩
  · match c with | 0 | 1 | 2 => simp only [pc, A, D, N, vC, Co.real, Co.i, Co.reConj, mre, mim, are, aim, sre, sim]; jets; grind (ringSteps := 1000000)
  · simp only [C, D, Dst, N, vC, Co.real, Co.i, Co.reConj, mre, mim, are, aim, sre, sim]; jets; grind (ringSteps := 1000000)
end
/-- jets of the numerators A and of the denominator C at z = x + iy -/
abbrev nz (r x y : α) := letI := arA (α := α); psiND r (ch 0 x y)
abbrev An (r x y : α) (c : Fin 3) : J α := pc c (nz r x y).1
abbrev Cn (r x y : α) : J α := (nz r x y).2
/-- D = z⁴ + 2√3 z² - 1 and dD/dz; Q = |D|², its two derivatives and its Laplacian -/
def D0 (r x y : α) : Co α := ⟨(x^2-y^2)^2 - (2*x*y)^2 + 2*r*(x^2-y^2) - 1, 4*(x^2-y^2)*x*y + 4*r*x*y⟩
def D1 (r x y : α) : Co α := ⟨4*(x^3-3*x*y^2) + 4*r*x, 4*(3*x^2*y-y^3) + 4*r*y⟩
def Q (r x y : α) : α := (D0 r x y).re^2 + (D0 r x y).im^2
def Qx (r x y : α) : α := 2 * ((D0 r x y).re * (D1 r x y).re + (D0 r x y).im * (D1 r x y).im)
def Qy (r x y : α) : α := 2 * ((D0 r x y).im * (D1 r x y).re - (D0 r x y).re * (D1 r x y).im)
def QL (r x y : α) : α := 4 * ((D1 r x y).re^2 + (D1 r x y).im^2)
/-- p = √3 z² + 1, q = z(z² - √3); the normal of X is V/S and its support function is B/S -/
def p (r x y : α) : Co α := ⟨r*(x^2-y^2) + 1, 2*r*x*y⟩
def q (r x y : α) : Co α := ⟨x^3-3*x*y^2 - r*x, 3*x^2*y-y^3 - r*y⟩
def S (r x y : α) : α := (p r x y).re^2 + (p r x y).im^2 + ((q r x y).re^2 + (q r x y).im^2)
def V (r x y : α) : Vec α
  | 0 => 2 * ((q r x y).re * (p r x y).re + (q r x y).im * (p r x y).im)
  | 1 => 2 * ((q r x y).im * (p r x y).re - (q r x y).re * (p r x y).im)
  | 2 => (q r x y).re^2 + (q r x y).im^2 - ((p r x y).re^2 + (p r x y).im^2)
def B (r x y : α) : α := 3/16 * V r x y 2 + 2*r*x*y*(1 + x^2 + y^2)
/-- writes everything out as polynomials in r, x, y -/
macro "un" : tactic => `(tactic| (simp only [An, Cn, nz, pc, ch, bx, by', Q, QL, Qy, Qx, D0, D1, S, V, B, p, q, dot]; jets; grind (ringSteps := 10000000)))
/-- a sum of two squares is 0 only for a = b = 0 -/
theorem sq2 {a b : α} (k : a*a + b*b ≤ 0) : a = 0 ∧ b = 0 := by
  have := sqs a; have := sqs b; have : a*a = 0 := by grind
  have : b*b = 0 := by grind
  grind
/-- if W is orthogonal to u and v, |u|² = |v|² = l and u·v = 0, then u × v = ± l W/|W| -/
theorem gram {u v W : Vec α} {l : α} (l0 : l ≠ 0) (h1 : dot u u = l) (h2 : dot v v = l) (h3 : dot u v = 0) (h4 : dot W u = 0) (h5 : dot W v = 0) (w : Vec α) :
    dot W W * dot w (cross u v) ^ 2 = l ^ 2 * dot W w ^ 2 := by
  have k : ∀ w, dot W (cross u v) * dot w (cross u v) = dot W w * l ^ 2 := fun w => by
    have : dot W (cross u v) * dot w (cross u v) = dot W w * (dot u u * dot v v - dot u v ^ 2) - dot W u * (dot w u * dot v v - dot u v * dot w v) +
      dot W v * (dot w u * dot u v - dot u u * dot w v) := by simp only [Spec.dot, cross]; grind
    rw [this, h1, h2, h3, h4, h5]; grind
  have a := k W; have b := k w; clear k h1 h2 h3 h4 h5
  generalize dot W (cross u v) = p at *; generalize dot w (cross u v) = q at *; generalize dot W w = m at *; generalize dot W W = n at *
  have : l ^ 2 * (n * q ^ 2 - l ^ 2 * m ^ 2) = 0 := by grind
  grind
/-! rules of the inner product -/
theorem dc (u v : Vec α) : dot u v = dot v u := by simp only [Spec.dot]; grind
theorem da (u v w : Vec α) : dot (fun k => u k + v k) w = dot u w + dot v w := by simp only [Spec.dot]; grind
theorem ds (u v w : Vec α) : dot (fun k => u k - v k) w = dot u w - dot v w := by simp only [Spec.dot]; grind
theorem dm (u w : Vec α) (s : α) : dot (fun k => u k * s) w = dot u w * s := by simp only [Spec.dot]; grind
theorem da' (u v w : Vec α) : dot w (fun k => u k + v k) = dot w u + dot w v := by simp only [Spec.dot]; grind
theorem ds' (u v w : Vec α) : dot w (fun k => u k - v k) = dot w u - dot w v := by simp only [Spec.dot]; grind
theorem dm' (u w : Vec α) (s : α) : dot w (fun k => u k * s) = dot w u * s := by simp only [Spec.dot]; grind
/-- the inner product of two derivatives of A/C -/
theorem quad {C i Q Cx Cy Qx Qy K : α} {A Ax Ay : Vec α} (hi : C * i = 1) (j0 : dot A A = Q * C) (j3 : 2 * dot Ax Ay = Cx * Qy + Cy * Qx + 2 * K)
    (j5 : 2 * dot A Ax = Qx * C + Q * Cx) (j6 : 2 * dot A Ay = Qy * C + Q * Cy) :
    dot (fun k => (Ax k - A k * i * Cx) * i) (fun k => (Ay k - A k * i * Cy) * i) = K * i^2 := by
  simp only [ds, ds', dm, dm', dc Ax A]; grind
/-- the normal is orthogonal to a derivative of A/C -/
theorem perp {C i Q B Cx Qx : α} {A Ax V : Vec α} (hi : C * i = 1) (j0 : dot A A = Q * C) (j5 : 2 * dot A Ax = Qx * C + Q * Cx) (i2 : dot V A = Q * B)
    (i3 : dot V Ax = B * Qx) : dot (fun k => V k - A k * (2 * B * i)) (fun k => (Ax k - A k * i * Cx) * i) = 0 := by
  simp only [ds, ds', dm, dm']; grind
/-- everything the density needs, at one point: P = A/C with its derivatives, i = 1/C, PL = ΔP, and the identities i1 to j7;
    W is S times the unit normal -/
theorem alg {C Cx Cy CL Q Qx Qy QL S B i : α} {A Ax Ay AL V Px Py PL : Vec α} (hi : C * i = 1) (l0 : S^2 * i^2 ≠ 0)
    (px : Px = fun k => (Ax k - A k * i * Cx) * i) (py : Py = fun k => (Ay k - A k * i * Cy) * i)
    (pL : PL = fun k => (AL k - (Px k * Cx + Py k * Cy) * 2 - A k * i * CL) * i)
    (i1 : dot V V = S ^ 2) (i2 : dot V A = Q * B) (i3 : dot V Ax = B * Qx) (i4 : dot V Ay = B * Qy) (i5 : dot V AL = B * QL)
    (j0 : dot A A = Q * C) (j1 : dot Ax Ax = Cx * Qx + S ^ 2) (j2 : dot Ay Ay = Cy * Qy + S ^ 2) (j3 : 2 * dot Ax Ay = Cx * Qy + Cy * Qx)
    (j5 : 2 * dot A Ax = Qx * C + Q * Cx) (j6 : 2 * dot A Ay = Qy * C + Q * Cy) (j7 : 2 * dot A AL = QL * C + Q * CL - 4 * S ^ 2) :
    dot Px Px = S^2 * i^2 ∧ dot Py Py = S^2 * i^2 ∧ dot Px Py = 0 ∧ S^2 * dot PL (cross Px Py) ^ 2 = 16 * B^2 * (S^2 * i^2)^4 := by
  have x : dot Px Px = S^2 * i^2 := px ▸ quad hi j0 (by rw [j1]; grind) j5 j5
  have y : dot Py Py = S^2 * i^2 := py ▸ quad hi j0 (by rw [j2]; grind) j6 j6
  have z : dot Px Py = 0 := by rw [px, py, quad (K := 0) hi j0 (by rw [j3]; grind) j5 j6]; grind
  let W : Vec α := fun k => V k - A k * (2 * B * i)
  have w : dot W W = S^2 := by simp only [W, ds, ds', dm, dm', dc A V, i1, i2, j0]; grind
  have wx : dot W Px = 0 := px ▸ perp hi j0 j5 i2 i3
  have wy : dot W Py = 0 := py ▸ perp hi j0 j6 i2 i4
  have wL : dot W PL = 4 * B * (S^2 * i^2) := by
    simp only [pL, da', ds', dm', wx, wy]; simp only [W, ds, dm, i2, j0, i5]; rw [show dot A AL = (QL * C + Q * CL - 4 * S^2) / 2 by grind]; grind
  exact ⟨x, y, z, by rw [← w, gram l0 x y z wx wy, wL]; grind⟩
/-- the Laplacian of a quotient -/
theorem lap (a c : J α) (i : α) : letI := arA (α := α); (a.div c i).xx + (a.div c i).yy =
    (a.xx + a.yy - ((a.div c i).x * c.x + (a.div c i).y * c.y) * 2 - a.v * i * (c.xx + c.yy)) * i := by
  jets; grind
/-- M²/(4 g^(5/2)) = 4B²/C² -/
theorem cost {C i L S B l t a b m X Y : α} (hi : C * i = 1) (hS : 0 < S) (hl : S ^ 2 * i ^ 2 = l) (N : S ^ 2 * (a + b) ^ 2 = 16 * B ^ 2 * l ^ 4)
    (R : t * l ^ 5 = 1) (j : C * L = X ^ 2 + Y ^ 2 + 4 * B ^ 2) : (l * b - 2 * 0 * m + l * a) ^ 2 * t / 4 = (C * L - X ^ 2 - Y ^ 2) / C ^ 2 := by
  have e : S ^ 2 * ((l * b - 2 * 0 * m + l * a) ^ 2 * t / 4) = S ^ 2 * (4 * B ^ 2 * i ^ 2) := by
    rw [show S ^ 2 * ((l * b - 2 * 0 * m + l * a) ^ 2 * t / 4) = S ^ 2 * (a + b) ^ 2 * (l ^ 2 * t) / 4 by clear hl N R; grind, N,
      show 16 * B ^ 2 * l ^ 4 * (l ^ 2 * t) / 4 = 4 * B ^ 2 * l * (t * l ^ 5) by clear hl N R; grind, R, ← hl]; grind
  have ii : (C ^ 2)⁻¹ = i ^ 2 := by clear N R hl j e; have := Field.mul_inv_cancel (show C ^ 2 ≠ 0 by grind); grind
  rw [j, Field.div_eq_mul_inv _ (C ^ 2), ii]
  generalize (l * b - 2 * 0 * m + l * a) ^ 2 * t / 4 = z at *; clear N R hl j
  have := Field.of_mul_eq_zero (show S * (S * (z - 4 * B ^ 2 * i ^ 2)) = 0 by grind); have := @Field.of_mul_eq_zero _ _ S; grind
/-- C of Spec.lean -/
theorem C_eq (r x y : α) : C r ⟨x, y⟩ ⟨1, 0⟩ = (Cn r x y).v := by
  have := ch_v 0 x y; rw [show C r ⟨x, y⟩ ⟨1, 0⟩ = C r (za 0 x y) (zb 0 x y) from rfl, ← this.1, ← this.2]; exact (psi_v ..).2.symm
section
variable (r x y : α) (h : r^2 = 3)
include h
/- V/S is the unit normal of X = A/Q, S/Q its conformal factor, B/S its distance function X·n. All of it as polynomial identities. -/
theorem i1 : dot (V r x y) (V r x y) = S r x y ^ 2 := by un
theorem i2 : dot (V r x y) (fun c => (An r x y c).v) = Q r x y * B r x y := by un
theorem i3 : dot (V r x y) (fun c => (An r x y c).x) = B r x y * Qx r x y := by un
theorem i4 : dot (V r x y) (fun c => (An r x y c).y) = B r x y * Qy r x y := by un
theorem i5 : dot (V r x y) (fun c => (An r x y c).xx + (An r x y c).yy) = B r x y * QL r x y := by un
theorem j0 : dot (fun c => (An r x y c).v) (fun c => (An r x y c).v) = Q r x y * (Cn r x y).v := by un
theorem j1 : dot (fun c => (An r x y c).x) (fun c => (An r x y c).x) = (Cn r x y).x * Qx r x y + S r x y ^ 2 := by un
theorem j2 : dot (fun c => (An r x y c).y) (fun c => (An r x y c).y) = (Cn r x y).y * Qy r x y + S r x y ^ 2 := by un
theorem j3 : 2 * dot (fun c => (An r x y c).x) (fun c => (An r x y c).y) = (Cn r x y).x * Qy r x y + (Cn r x y).y * Qx r x y := by un
theorem j4 : (Cn r x y).v * ((Cn r x y).xx + (Cn r x y).yy) = (Cn r x y).x ^ 2 + (Cn r x y).y ^ 2 + 4 * B r x y ^ 2 := by un
theorem j5 : 2 * dot (fun c => (An r x y c).v) (fun c => (An r x y c).x) = Qx r x y * (Cn r x y).v + Q r x y * (Cn r x y).x := by un
theorem j6 : 2 * dot (fun c => (An r x y c).v) (fun c => (An r x y c).y) = Qy r x y * (Cn r x y).v + Q r x y * (Cn r x y).y := by un
theorem j7 : 2 * dot (fun c => (An r x y c).v) (fun c => (An r x y c).xx + (An r x y c).yy) =
    QL r x y * (Cn r x y).v + Q r x y * ((Cn r x y).xx + (Cn r x y).yy) - 4 * S r x y ^ 2 := by un
end
/-- S is positive -/
theorem Spos (r x y : α) (h : r^2 = 3) : 0 < S r x y := by
  have := sqs (p r x y).re; have := sqs (p r x y).im; have := sqs (q r x y).re; have := sqs (q r x y).im
  by_cases c : 0 < S r x y
  · exact c
  unfold S at c
  obtain ⟨p1, p2⟩ := sq2 (a := (p r x y).re) (b := (p r x y).im) (by grind)
  obtain ⟨q1, q2⟩ := sq2 (a := (q r x y).re) (b := (q r x y).im) (by grind)
  simp only [p, q] at p1 p2 q1 q2; grind
/-- |E| ≤ s, from the squares -/
theorem sq_le {E s : α} (s0 : 0 ≤ s) (h : E ^ 2 ≤ s ^ 2) : 0 ≤ s + E := by
  by_cases c : 0 ≤ s + E
  · exact c
  · have := OrderedRing.mul_pos (show 0 < -(s + E) by grind) (show 0 < s - E by grind); grind
/-- C is positive -/
theorem Cpos (r x y : α) (h : r^2 = 3) : 0 < (Cn r x y).v := by
  -- with z² = a + ib and s = |z|²
  obtain ⟨a, b, s, e1, s0, e⟩ : ∃ a b s, a^2 + b^2 = s^2 ∧ 0 ≤ s ∧
      (Cn r x y).v = 9/256 * (1 + s^4) + s * (1 + s^2) + (s^2 - 1) * (r * (9/64*a - 3/8*b)) + 301/128*a^2 + 3/4*a*b + 191/128*b^2 :=
    ⟨x^2-y^2, 2*x*y, x^2+y^2, by grind, by have := sqs x; have := sqs y; grind, by un⟩
  have ha := sqs (a + b); have ha' := sqs a; have hb' := sqs b; have hs := sqs (s * s); have o := OrderedRing.zero_lt_one (R := α)
  have k : (r * (9/64*a - 3/8*b))^2 ≤ s^2 := by rw [show (r * (9/64*a - 3/8*b))^2 = 3 * (9/64*a - 3/8*b)^2 by grind]; grind
  rw [e]; clear e h
  generalize r * (9/64*a - 3/8*b) = E at *
  have := mul_nn (sqs s) (sq_le s0 k); have := sq_le (E := -E) s0 (by grind); grind
/-- a function has only one derivative -/
theorem HasD_unique {f : α → α} {a b x : α} (h : HasD f a x) (k : HasD f b x) : a = b := by
  have h := h.sub k; obtain ⟨r, hr, c⟩ := abs_ex (a - b); by_cases z : a - b = 0
  · grind
  obtain ⟨δ, d0, h⟩ := h (r / 2) (by have := hr.nonneg; grind)
  have := h (δ / 2) (δ / 2) (by grind) (by grind) (by grind) (by grind)
  have := OrderedRing.mul_pos d0 (show 0 < r by have := hr.nonneg; grind)
  clear h hr k; rcases c with rfl | rfl <;> grind
/-- jets along every curve are determined by their values -/
theorem jet_eq {P Q : α → α → J α} (v : ∀ x y, (P x y).v = (Q x y).v)
    (hP : ∀ {X Y : α → α} {p q s : α}, HasD X p s → HasD Y q s → JD (fun t => P (X t) (Y t)) p q s)
    (hQ : ∀ {X Y : α → α} {p q s : α}, HasD X p s → HasD Y q s → JD (fun t => Q (X t) (Y t)) p q s) (x y : α) : P x y = Q x y := by
  have u := fun x y => hP (HasD.id x) (HasD.cst y x); have u' := fun x y => hQ (HasD.id x) (HasD.cst y x)
  have w := fun x y => hP (HasD.cst x y) (HasD.id y); have w' := fun x y => hQ (HasD.cst x y) (HasD.id y)
  have a : ∀ x y, (P x y).x = (Q x y).x := fun x y => by have := HasD_unique (u x y).v ((u' x y).v.congr (fun _ => v ..) rfl); grind
  have b : ∀ x y, (P x y).y = (Q x y).y := fun x y => by have := HasD_unique (w x y).v ((w' x y).v.congr (fun _ => v ..) rfl); grind
  have c := HasD_unique (u x y).x ((u' x y).x.congr (fun _ => a ..) rfl)
  have d := HasD_unique (w x y).x ((w' x y).x.congr (fun _ => a ..) rfl)
  have e := HasD_unique (w x y).y ((w' x y).y.congr (fun _ => b ..) rfl)
  have v := v x y; have a := a x y; have b := b x y
  generalize P x y = P at *; generalize Q x y = Q at *; cases P; cases Q; simp only at *; congr <;> grind
/-- the surface of the program is A/C -/
theorem quot_eq {r : α} (h : r ^ 2 = 3) (x y : α) (c : Fin 3) : pc c (quot (nd r 0 x y)) = pc c (quot (nz r x y)) := by
  have n : ∀ x y, C r (za 0 x y) (zb 0 x y) ≠ 0 := fun x y => by have := Cpos r x y h; rw [← C_eq] at this; exact fun e => by rw [show C r ⟨x, y⟩ ⟨1, 0⟩ = _ from e] at this; grind
  refine jet_eq (P := fun x y => pc c (quot (nd r 0 x y))) (Q := fun x y => pc c (quot (nz r x y))) (fun x y => ?_) (@fun X Y p q s hX hY => ?_) (@fun X Y p q s hX hY => ?_) x y
  · have := ch_v 0 x y
    refine (Cert.psi_v h 0 x y c (n x y)).trans ?_; rw [quot_v, (psi_v ..).1, (psi_v ..).2]; erw [this.1, this.2]; rfl
  · obtain ⟨h1, h2⟩ := chD 0 hX hY
    exact quot_D (halfD r (quot_D (sphD h1 h2) (sph_den 0 _ _))) ((nd_den h 0 ..).2 (n _ _)) c
  · obtain ⟨h1, h2⟩ := chD 0 hX hY
    have c0 : (Cn r (X s) (Y s)).v ≠ 0 := by have := Cpos r (X s) (Y s) h; grind
    exact quot_D (psiD r h1 h2) c0 c
/-- The halfway surface over the z-plane is an immersion, and H² dA = Δ log C dx dy, where Δ log C = (C ΔC - |∇C|²)/C². -/
theorem density (r x y : α) (h : r ^ 2 = 3) (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1) :
    0 < g (SP r 1 0 0 x y) ∧ Spec.h (SP r 1 0 0 x y) rt =
      ((Cn r x y).v * ((Cn r x y).xx + (Cn r x y).yy) - (Cn r x y).x ^ 2 - (Cn r x y).y ^ 2) / (Cn r x y).v ^ 2 := by
  have c := Cpos r x y h; have s := Spos r x y h
  have hi : (Cn r x y).v * (Cn r x y).v⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have ip := inv_pos c
  have l0 : 0 < S r x y ^ 2 * (Cn r x y).v⁻¹ ^ 2 := by have := OrderedRing.mul_pos s ip; have := OrderedRing.mul_pos this this; grind
  have q0 : ∀ a b c d : α, cub3 1 0 a b c d = a := by intros; unfold cub3; grind
  obtain ⟨X, Y, Z, N⟩ := alg (V := V r x y) (Px := (SP r 1 0 0 x y).x) (Py := (SP r 1 0 0 x y).y)
    (PL := fun k => (SP r 1 0 0 x y).xx k + (SP r 1 0 0 x y).yy k) hi (by grind)
    (funext fun k => (q0 ..).trans ((congrArg J.x (quot_eq h x y k)).trans (by match k with | 0 | 1 | 2 => rfl)))
    (funext fun k => (q0 ..).trans ((congrArg J.y (quot_eq h x y k)).trans (by match k with | 0 | 1 | 2 => rfl)))
    (funext fun k => by
      show cub3 1 0 _ _ _ _ + cub3 1 0 _ _ _ _ = (_ - (cub3 1 0 _ _ _ _ * _ + cub3 1 0 _ _ _ _ * _) * 2 - _) * _
      simp only [q0]; rw [show pc k (quot (nd r (0 : Fin 4).val x y)) = _ from quot_eq h x y k]
      match k with | 0 | 1 | 2 => exact lap _ _ _)
    (i1 r x y h) (i2 r x y h) (i3 r x y h) (i4 r x y h) (i5 r x y h)
    (j0 r x y h) (j1 r x y h) (j2 r x y h) (j3 r x y h) (j5 r x y h) (j6 r x y h) (j7 r x y h)
  have j := j4 r x y h
  have R := Geo.rt_sq hrt l0
  rw [da] at N
  simp only [Spec.h, M, g, E1, F1, G1, normal]
  generalize SP r 1 0 0 x y = d at *
  rw [X, Y, Z]
  generalize dot d.xx (cross d.x d.y) = a at *; generalize dot d.yy (cross d.x d.y) = b at *
  generalize hl : S r x y ^ 2 * (Cn r x y).v⁻¹ ^ 2 = l at *
  rw [show l * l - 0 ^ 2 = l ^ 2 by grind]
  refine ⟨by have := OrderedRing.mul_pos l0 l0; grind, ?_⟩
  exact cost hi s hl N R j
end Half
~~~~

# FILE Half16.lean

~~~~text
/- The halfway surface costs 16π, by the divergence theorem on the faces. -/
import Halfway
import Pi
import Density
import Change
open Lean Lean.Grind Std Spec
open Cert hiding dot
universe w
namespace Half
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
/-! ## C and its derivatives in homogeneous coordinates: z = (x + iy)/t -/
def chA {A} [Ar A] (r t x y : A) : J A := (psiND r (⟨⟨x, Ar.cst 1 0, zr, zr, zr, zr⟩, ⟨y, zr, Ar.cst 1 0, zr, zr, zr⟩⟩, ⟨J.cst t, J.cst zr⟩)).2
abbrev Ch (r t x y : α) : J α := @chA α arA r t x y
/-- C at a moving point (X, Y) -/
theorem Ch_curve (r t : α) {X Y : α → α} {p q s : α} (hX : HasD X p s) (hY : HasD Y q s) : JD (fun s => Ch r t (X s) (Y s)) p q s :=
  (psiD r (ab := fun s => letI := arA (α := α); (⟨bx (X s), by' (Y s)⟩, ⟨J.cst t, J.cst zr⟩)) ⟨bxD hX, byD hY⟩ ⟨JD.cst _, JD.cst _⟩).2
/-- the integral of ∂F/∂x + ∂G/∂y over the square is the integral of F and G over the edges -/
theorem green (H : Complete α) {F F1 G G1 : α → α → α} (hF : ∀ s, Near s fun p => F p.1 p.2.2) (hF1 : ∀ s, Near s fun p => F1 p.1 p.2.2) (hG : ∀ s, Near s fun p => G p.2.2 p.1)
    (DF : ∀ x y, HasD (fun t => F t y) (F1 x y) x) (DG : ∀ x y, HasD (fun t => G x t) (G1 x y) y) :
    integral2 (fun x y => F1 x y + G1 x y) = integral (-1) 1 (fun y => F 1 y - F (-1) y) + integral (-1) 1 fun x => G x 1 - G x (-1) := by
  have ab : (-1 : α) ≤ 1 := by grind
  obtain ⟨Φ, hΦ⟩ := ((hG 1).prm H).lin ((hG (-1)).prm H) 1 (-1)
  unfold integral2
  rw [integral_eq H ab (F := fun x => integral (-1) 1 (F x) + Φ x) fun x h k => ?_,
    int_lin H ab (k := fun y => F 1 y - F (-1) y) ((hF 1).prm H) ((hF (-1)).prm H) 1 (-1) fun _ _ _ => by grind,
    integral_eq H ab fun x h k => (hΦ x h k).congr (b := G x 1 - G x (-1)) (fun _ => rfl) (by grind)]
  · grind
  obtain ⟨P, hP⟩ := (hF1 x).prm H
  rw [integral_eq H ab fun y h k => (hP y h k).add (DG x y), show ∀ a b c d : α, a + b - (c + d) = a - c + (1 * b + -1 * d) by intros; grind, ← integral_eq H ab hP]
  refine HasD.add ?_ (hΦ x h k)
  exact (hF x).both (P := fun _ => _) (hF1 x) fun δ K K' d0 a b => On.int_D H (a.le (show K ≤ K + K' by have := b.1; grind)) (b.le (by have := a.1; grind)) d0
    (fun s _ v _ _ _ => DF s v) (u := 0) (Bd.zero.mono (by grind)) (.z (by grind))
/-- writes them out as polynomials -/
macro "poly" : tactic => `(tactic| (simp only [Ch, chA, Cn, nz, ch, bx, by']; jets))
/-- t = 1 is the plane -/
theorem Ch_one (r x y : α) : Cn r x y = Ch r 1 x y := by poly
/-- C is homogeneous of degree 8 -/
theorem Ch_hom (r q t x y : α) : (Ch r (q*t) (q*x) (q*y)).v = q^8 * (Ch r t x y).v ∧ (Ch r (q*t) (q*x) (q*y)).x = q^7 * (Ch r t x y).x ∧
    (Ch r (q*t) (q*x) (q*y)).y = q^7 * (Ch r t x y).y := by poly; and_intros <;> grind (ringSteps := 10000000)
/-- turning the plane by a right angle changes the sign of √3 -/
theorem Ch_turn (r t x y : α) : (Ch r t x y).v = (Ch (-r) t (-y) x).v ∧ (Ch r t x y).y = -(Ch (-r) t (-y) x).x ∧ (Ch r t x y).x = (Ch (-r) t (-y) x).y := by poly; and_intros <;> grind (ringSteps := 10000000)
/-- C and its derivatives are bounded with the Lipschitz condition, as polynomials -/
theorem Ch_near (r t : α) {s : α} {X Y : X3 α → α} (hX : Near s X) (hY : Near s Y) : let c := fun p => Ch r t (X p) (Y p)
    Near s (fun p => (c p).v) ∧ Near s (fun p => (c p).x) ∧ Near s (fun p => (c p).y) ∧ Near s (fun p => (c p).xx) ∧ Near s (fun p => (c p).xy) ∧ Near s fun p => (c p).yy := by
  let c := letI := arN s; chA (⟨_, .cst r⟩ : Fn s) ⟨_, .cst t⟩ ⟨X, hX⟩ ⟨Y, hY⟩
  exact ⟨cast (congrArg _ (by krfl)) c.v.2, cast (congrArg _ (by krfl)) c.x.2, cast (congrArg _ (by krfl)) c.y.2, cast (congrArg _ (by krfl)) c.xx.2,
    cast (congrArg _ (by krfl)) c.xy.2, cast (congrArg _ (by krfl)) c.yy.2⟩
/-- C_x/C and C_y/C -/
abbrev Lx (r x y : α) : α := (Ch r 1 x y).x * (Ch r 1 x y).v⁻¹
abbrev Ly (r x y : α) : α := (Ch r 1 x y).y * (Ch r 1 x y).v⁻¹
/-- Δ log C -/
def Lap (r x y : α) : α := ((Cn r x y).v * ((Cn r x y).xx + (Cn r x y).yy) - (Cn r x y).x ^ 2 - (Cn r x y).y ^ 2) / (Cn r x y).v ^ 2
/-- a smooth map (X, Y) of the square, with the partial derivatives that are used -/
structure Map (α : Type w) [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] where
  (X Y Xu Xv Yu Yv Xw Yw : α → α → α)
  dX : ∀ u v, HasD (fun t => X t v) (Xu u v) u ∧ HasD (X u) (Xv u v) v ∧ HasD (fun t => Xv t v) (Xw u v) u ∧ HasD (Xu u) (Xw u v) v
  dY : ∀ u v, HasD (fun t => Y t v) (Yu u v) u ∧ HasD (Y u) (Yv u v) v ∧ HasD (fun t => Yv t v) (Yw u v) u ∧ HasD (Yu u) (Yw u v) v
  n : Complete α → ∀ s U V, Near s U → Near s V → ∀ f ∈ [X, Y, Xu, Xv, Yu, Yv, Xw, Yw], Near s fun p => f (U p) (V p)
/-- the flux of ∇ log C through the lines u = const and v = const -/
def Map.F (m : Map α) (r u v : α) : α := Lx r (m.X u v) (m.Y u v) * m.Yv u v - Ly r (m.X u v) (m.Y u v) * m.Xv u v
def Map.G (m : Map α) (r u v : α) : α := Ly r (m.X u v) (m.Y u v) * m.Xu u v - Lx r (m.X u v) (m.Y u v) * m.Yu u v
/-- the integral of Δ log C over the image of the square is the flux through the edges -/
theorem pull (H : Complete α) {r : α} (h : r ^ 2 = 3) (m : Map α) : (∀ {s U V}, Near s U → Near s V → Near s (fun p => m.F r (U p) (V p)) ∧ Near s fun p => m.G r (U p) (V p)) ∧
    integral2 (fun u v => (m.Xu u v * m.Yv u v - m.Xv u v * m.Yu u v) * Lap r (m.X u v) (m.Y u v)) =
    integral (-1) 1 (fun v => m.F r 1 v - m.F r (-1) v) + integral (-1) 1 fun u => m.G r u 1 - m.G r u (-1) := by
  have c0 := fun x y => (show (Ch r 1 x y).v ≠ 0 by have := Cpos r x y h; rw [← Ch_one]; grind)
  -- the derivatives of C_x/C and C_y/C along a curve
  let Dx := fun x y p q : α => let c := Ch r 1 x y; (c.xx * p + c.xy * q) * c.v⁻¹ + c.x * -((c.x * p + c.y * q) * (c.v⁻¹ * c.v⁻¹))
  let Dy := fun x y p q : α => let c := Ch r 1 x y; (c.xy * p + c.yy * q) * c.v⁻¹ + c.y * -((c.x * p + c.y * q) * (c.v⁻¹ * c.v⁻¹))
  have D : ∀ {X Y : α → α} {p q s : α}, HasD X p s → HasD Y q s →
      HasD (fun s => Lx r (X s) (Y s)) (Dx (X s) (Y s) p q) s ∧ HasD (fun s => Ly r (X s) (Y s)) (Dy (X s) (Y s) p q) s := fun a b => by
    have c := Ch_curve r 1 a b; exact ⟨c.x.mul (c.v.inv (c0 _ _)), c.y.mul (c.v.inv (c0 _ _))⟩
  have N : ∀ {s} {X Y p q : X3 α → α}, Near s X → Near s Y → Near s p → Near s q → Near s (fun t => Lx r (X t) (Y t)) ∧ Near s (fun t => Ly r (X t) (Y t)) ∧
      Near s (fun t => Dx (X t) (Y t) (p t) (q t)) ∧ Near s fun t => Dy (X t) (Y t) (p t) (q t) := fun a b c d => by
    obtain ⟨a, b, _, _, _, _⟩ := Ch_near r 1 a b
    have i := a.inv' H fun u v _ _ => c0 _ _
    and_intros <;> near
  let F1 := fun u v => Dx (m.X u v) (m.Y u v) (m.Xu u v) (m.Yu u v) * m.Yv u v + Lx r (m.X u v) (m.Y u v) * m.Yw u v
    - (Dy (m.X u v) (m.Y u v) (m.Xu u v) (m.Yu u v) * m.Xv u v + Ly r (m.X u v) (m.Y u v) * m.Xw u v)
  let G1 := fun u v => Dy (m.X u v) (m.Y u v) (m.Xv u v) (m.Yv u v) * m.Xu u v + Ly r (m.X u v) (m.Y u v) * m.Xw u v
    - (Dx (m.X u v) (m.Y u v) (m.Xv u v) (m.Yv u v) * m.Yu u v + Lx r (m.X u v) (m.Y u v) * m.Yw u v)
  have n := fun {s U V} (a : Near s U) (b : Near s V) => (show Near s (fun p => m.F r (U p) (V p)) ∧ Near s (fun p => m.G r (U p) (V p)) ∧ Near s fun p => F1 (U p) (V p) by
    have n := m.n H s U V a b
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at n
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := n
    obtain ⟨_, _, _, _⟩ := N n1 n2 n3 n5
    unfold Map.F Map.G F1; and_intros <;> near)
  refine ⟨fun a b => ⟨(n a b).1, (n a b).2.1⟩, ?_⟩
  rw [← green H (F1 := F1) (G1 := G1) (fun s => (n .s .v).1) (fun s => (n .s .v).2.2) (fun s => (n .v .s).2.1) (fun u v => ?_) fun u v => ?_]
  · congr; funext u v
    have i := Field.mul_inv_cancel (c0 (m.X u v) (m.Y u v))
    have e : ((Ch r 1 (m.X u v) (m.Y u v)).v ^ 2)⁻¹ = (Ch r 1 (m.X u v) (m.Y u v)).v⁻¹ ^ 2 := inv_eq (by grind)
    unfold Lap; simp only [Ch_one]; rw [Field.div_eq_mul_inv, e]; unfold F1 G1 Dx Dy Lx Ly; dsimp only; clear n N D c0
    generalize (Ch r 1 (m.X u v) (m.Y u v)).v⁻¹ = I at *; grind
  · have x := m.dX u v; have y := m.dY u v; have d := D x.1 y.1
    exact (d.1.mul y.2.2.1).sub (d.2.mul x.2.2.1)
  · have x := m.dX u v; have y := m.dY u v; have d := D x.2.1 y.2.1
    exact (d.2.mul x.2.2.2).sub (d.1.mul y.2.2.2)
/-- the inner square -/
def sq : Map α where
  X u _ := 1/2 * u; Y _ v := 1/2 * v; Xu _ _ := 1/2; Xv _ _ := 0; Yu _ _ := 0; Yv _ _ := 1/2; Xw _ _ := 0; Yw _ _ := 0
  dX u v := ⟨((HasD.id u).smul (1/2)).congr (fun _ => rfl) (by grind), .cst _ _, .cst _ _, .cst _ _⟩
  dY u v := ⟨.cst _ _, ((HasD.id v).smul (1/2)).congr (fun _ => rfl) (by grind), .cst _ _, .cst _ _⟩
  n H s U V a b f h := by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h | h | h | h | h | h <;> subst h <;> near
/-- 1/(1+v²), the width of the strip at v, and T = q/(1+v²), which runs from 1/2 to 2/(1+v²) -/
def iv (v : α) : α := (1 + v ^ 2)⁻¹
def wd (v : α) : α := 2 * iv v - 1/2
def T (u v : α) : α := 1/2 + 1/2 * (1 + u) * wd v
theorem iv_D (v : α) : HasD iv (-(2 * v * (iv v * iv v))) v :=
  ((((HasD.cst 1 v).add ((HasD.id v).mul (HasD.id v))).congr (fun t => show 1 + t ^ 2 = 1 + t * t by grind) (show 2 * v = _ by grind)).inv (by have := OrderedRing.sq_nonneg (a := v); grind))
theorem wd_D (v : α) : HasD wd (-(4 * v * (iv v * iv v))) v := (((iv_D v).smul 2).sub (.cst (1/2) v)).congr (fun _ => rfl) (by grind)
/-- z = T(1 + iv), the strip next to the right edge of the inner square -/
def strip : Map α where
  X := T; Xu _ v := 1/2 * wd v; Xv u v := 1/2 * (1 + u) * (-(4 * v * (iv v * iv v))); Xw _ v := 1/2 * (-(4 * v * (iv v * iv v)))
  Y u v := T u v * v; Yu _ v := 1/2 * wd v * v; Yv u v := 1/2 * (1 + u) * (-(4 * v * (iv v * iv v))) * v + T u v; Yw _ v := 1/2 * (-(4 * v * (iv v * iv v))) * v + 1/2 * wd v
  dX u v := ⟨(((HasD.cst 1 u).add (HasD.id u)).smul (1/2 * wd v)).add (.cst (1/2) u) |>.congr (fun _ => by unfold T; grind) (by grind),
    ((wd_D v).smul (1/2 * (1 + u))).add (.cst (1/2) v) |>.congr (fun _ => by unfold T; grind) (by grind),
    (((HasD.cst 1 u).add (HasD.id u)).smul (1/2 * (-(4 * v * (iv v * iv v))))).congr (fun _ => by grind) (by grind), (wd_D v).smul (1/2)⟩
  dY u v := ⟨(((HasD.cst 1 u).add (HasD.id u)).smul (1/2 * wd v * v)).add (.cst (1/2 * v) u) |>.congr (fun _ => by unfold T; grind) (by grind),
    ((((wd_D v).smul (1/2 * (1 + u))).add (.cst (1/2) v)).mul (HasD.id v)).congr (fun _ => by unfold T; grind) (by unfold T; grind),
    (((HasD.cst 1 u).add (HasD.id u)).smul (1/2 * (-(4 * v * (iv v * iv v))) * v + 1/2 * wd v)).add (.cst (1/2) u) |>.congr (fun _ => by unfold T; grind) (by grind),
    (((wd_D v).smul (1/2)).mul (HasD.id v)).congr (fun _ => rfl) (by grind)⟩
  n H s U V a b f h := by
    have i : Near s fun p => iv (V p) := ((Near.cst 1).add (b.pow 2)).inv H fun u v _ _ => by have := OrderedRing.sq_nonneg (a := V (s, u, v)); grind
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h | h | h | h | h | h <;> subst h <;> simp only [T, wd] <;> near
/-- the edge x = 1/2 of the inner square, for r and for -r -/
theorem edge_in (r v : α) : strip.F r (-1) v = sq.F r 1 v := by
  simp only [Map.F, strip, sq, T]; rw [show (1:α) + -1 = 0 by grind, show (1/2 : α) + 1/2 * 0 * wd v = 1/2 by grind, show (1/2 : α) * 1 = 1/2 by grind]; grind
/-- the outer edge: the map z ↦ i/conj z takes it to the edge x = 1/2 for -r, and C(z) = |z|⁸ C(i/conj z) -/
theorem out_id (r v : α) (h : r ^ 2 = 3) : let c := Ch r ((1 + v ^ 2) / 2) 1 v; let d := Ch (-r) 2 1 v
    16 * c.v = ((1 + v ^ 2) / 2) ^ 4 * d.v ∧ 2 * (1 - v ^ 2) * c.x + 4 * v * c.y = 16 * c.v - ((1 + v ^ 2) / 2) ^ 5 / 4 * d.x := by
  poly; constructor <;> grind (ringSteps := 10000000)
/-- C_x/C and C_y/C at (X, Y) = q (x, y) are 1/q times those at (x, y) with t = 1/q -/
theorem L_hom {r q t x y : α} (h : q * t = 1) : let c := Ch r t x y
    Lx r (q * x) (q * y) = t * (c.x * c.v⁻¹) ∧ Ly r (q * x) (q * y) = t * (c.y * c.v⁻¹) := by
  obtain ⟨a, b, c⟩ := Ch_hom r q t x y
  rw [h] at a b c; unfold Lx Ly; rw [a, b, c]; dsimp only
  rw [Field.inv_mul, Field.inv_pow, inv_eq h]; have k : ∀ X I : α, q ^ 7 * X * (t ^ 8 * I) = t * (X * I) := fun X I => by
    rw [show q ^ 7 * X * (t ^ 8 * I) = (q * t) ^ 7 * (t * (X * I)) by grind, h]; grind
  exact ⟨k _ _, k _ _⟩
theorem edge_out {r v : α} (h : r ^ 2 = 3) : strip.F r 1 v = 4 * (2 / (1 + v ^ 2)) - sq.F (-r) 1 v := by
  have p : 0 < 1 + v ^ 2 := by have := OrderedRing.sq_nonneg (a := v); grind
  have i := inv1 p
  obtain ⟨a, b⟩ := out_id r v h
  obtain ⟨X, Y⟩ := L_hom (r := r) (q := 2 * iv v) (t := (1 + v ^ 2) / 2) (x := 1) (y := v) (by unfold iv; grind)
  obtain ⟨Z, _⟩ := L_hom (r := -r) (q := 1/2) (t := 2) (x := 1) (y := v) (by grind)
  have e : T 1 v = 2 * iv v * 1 := by unfold T wd; grind
  simp only [Map.F, strip, sq]
  rw [show T 1 v * v = 2 * iv v * v by grind, e, X, Y, Z, Field.div_eq_mul_inv 2]
  have c0 : (Ch (-r) 2 1 v).v ≠ 0 := by
    have := Cpos (-r) (1/2 * 1) (1/2 * v) (by grind); rw [Ch_one, show Ch (-r) 1 = Ch (-r) (1/2 * 2) by congr; grind, (Ch_hom ..).1] at this; grind
  have j := Field.mul_inv_cancel c0
  have k : (Ch r ((1 + v ^ 2) / 2) 1 v).v⁻¹ = 256 * iv v ^ 4 * (Ch (-r) 2 1 v).v⁻¹ := inv_eq (by unfold iv; grind)
  have i : (1 + v ^ 2) * iv v = 1 := i
  rw [k]; change _ = 4 * (2 * iv v) - _; clear k c0 X Y Z e
  generalize (Ch (-r) 2 1 v).v⁻¹ = D at *; generalize iv v = I at *; generalize (Ch r ((1 + v ^ 2) / 2) 1 v) = c at *; generalize (Ch (-r) 2 1 v) = d at *
  have e : 128 * I ^ 5 * D * (2 * (1 - v ^ 2) * c.x + 4 * v * c.y) = 8 * I * (d.v * D) - d.x * D := by rw [b, a]; clear a b j; grind
  rw [j] at e; clear a b j; grind
/-- C(iz) = C(z) with √3 changed to -√3; so C(-z) = C(z) -/
theorem L_turn (r x y : α) : Lx r x y = Ly (-r) (-y) x ∧ Ly r x y = -Lx (-r) (-y) x := by
  obtain ⟨a, b, c⟩ := Ch_turn r 1 x y; unfold Lx Ly; rw [a, b, c]; grind
theorem L_odd (r x y : α) : Lx r (-x) (-y) = -Lx r x y ∧ Ly r (-x) (-y) = -Ly r x y := by
  have := L_turn r x y; have := L_turn (-r) (-y) x; grind
/-- the edges v = 1 for r and v = -1 for -r cancel -/
theorem edge_side (r u : α) : strip.G r u 1 = strip.G (-r) u (-1) := by
  have e : wd (-1 : α) = wd 1 := by unfold wd iv; congr 4; grind
  simp only [Map.G, strip, T, e]; generalize 1/2 + 1/2 * (1 + u) * wd 1 = t
  have := L_turn r t t; have := L_odd (-r) t (-t); rw [show - -t = t by grind] at this; rw [show t * 1 = t by grind, show t * -1 = -t by grind]; grind
theorem sq_side (r u : α) : sq.G r u 1 - sq.G r u (-1) = sq.F (-r) 1 u - sq.F (-r) (-1) u ∧ sq.F r (-1) u = -sq.F r 1 (-u) := by
  simp only [Map.G, Map.F, sq]
  have := L_turn r (1/2 * u) (1/2 * 1); have := L_turn r (1/2 * u) (1/2 * -1); have := L_odd r (1/2 * 1) (1/2 * -u)
  simp only [show (-(1/2 * 1) : α) = 1/2 * -1 by grind, show (-(1/2 * -1) : α) = 1/2 * 1 by grind, show -(1/2 * -u) = 1/2 * u by grind] at *; grind
/-- the integral of Δ log C over the inner square and the two strips -/
theorem half16 (H : Complete α) {r : α} (h : r ^ 2 = 3) : let I := fun r => integral2 fun u v => 1/2 * wd v * T u v * Lap r (T u v) (T u v * v)
    2 * integral2 (fun u v => 1/4 * Lap r (1/2 * u) (1/2 * v)) + 2 * (I r + I (-r)) = 16 * pi := by
  have ab : (-1 : α) ≤ 1 := by grind
  let S := fun r : α => integral (-1) 1 (sq.F r 1); let Γ := fun r : α => integral (-1) 1 fun u => strip.G r u 1
  have P : ∀ {r : α}, r ^ 2 = 3 → Prm (-1) 1 (sq.F r 1) ∧ Prm (-1) 1 fun u => strip.G r u 1 := fun h =>
    ⟨((pull H h sq).1 (s := 0) (.cst 1) .v).1.prm H, ((pull H h strip).1 (s := 0) .v (.cst 1)).2.prm H⟩
  have A : ∀ {r : α}, r ^ 2 = 3 → integral (-1) 1 (fun v => sq.F r 1 v - sq.F r (-1) v) = 2 * S r := fun h => by
    have q := int_neg H (P h).1
    rw [int_lin H ab (P h).1 q.1 1 1 fun v _ _ => by rw [(sq_side _ v).2]; grind, q.2]; grind
  have B : ∀ {r : α}, r ^ 2 = 3 → integral2 (fun u v => 1/2 * wd v * T u v * Lap r (T u v) (T u v * v)) = 4 * pi - S (-r) - S r + (Γ r - Γ (-r)) := fun {r} h => by
    have h' : (-r) ^ 2 = 3 := by grind
    have a := (pull H h strip).2
    rw [int_lin H ab ((pi_prm H).lin (P h').1 4 (-1)) (P h).1 1 (-1) fun v _ _ => by rw [edge_out h, edge_in]; grind,
      int_lin H ab (pi_prm H) (P h').1 4 (-1) fun _ _ _ => rfl,
      int_lin H ab (P h).2 (P h').2 1 (-1) (k := fun u => strip.G r u 1 - strip.G r u (-1)) fun u _ _ => by have := edge_side (-r) u; rw [show - -r = r by grind] at this; rw [this]; grind] at a
    rw [show (fun u v => 1/2 * wd v * T u v * Lap r (T u v) (T u v * v)) = _ from funext fun u => funext fun v => ?_, a]
    · unfold S Γ pi; grind
    · simp only [strip]; grind
  have h' : (-r) ^ 2 = 3 := by grind
  have a := (pull H h sq).2
  simp only [fun u => (sq_side r u).1] at a
  rw [A h, A h', show (fun u v => (sq.Xu u v * sq.Yv u v - sq.Xv u v * sq.Yu u v) * Lap r (sq.X u v) (sq.Y u v)) = fun u v => 1/4 * Lap r (1/2 * u) (1/2 * v) from
    funext fun u => funext fun v => by simp only [sq]; grind] at a
  intro I; unfold I; rw [a, B h, B h', show - -r = r by grind]; grind
end Half
~~~~

# FILE Geometry.lean

~~~~text
/- The surfaces and the sphere.
   1. The integrand is H² times the area element. 2. The six faces cover the sphere, and interior points only once.
   3. The surfaces depend only on the point of the sphere; z → -z is a half turn of space, and z → i/conj z a quarter turn and a change of the sign of time. -/
import Calculus
open Lean Lean.Grind Std Spec
namespace Geo
open Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
theorem _root_.Cert.Bd.sub {x y a b : α} (h : Bd x a) (k : Bd y b) : Bd (x - y) (a + b) := by grind [Bd]
/-- a point X + iY with |Y| ≤ X outside the squares of the faces 0 and 1 is q/(1 - iv) with (u, v) in face 2 -/
theorem strip {X Y : α} (h1 : Bd Y X) (h3 : 1 < 2 * X) (h4 : X * X + Y * Y < 2 * X) :
    ∃ u v, Bd u 1 ∧ Bd v 1 ∧ Y = X * v ∧ 1 + u + (1 - u) * (1 + v ^ 2) / 4 = X * (1 + v * v) := by
  have h : 0 < X := by grind
  have i := inv1 h; have p := inv_pos h
  have b := h1.mul (Bd.self (lle p)); have e : Y = X * (Y * X⁻¹) := by grind
  rw [i] at b; generalize Y * X⁻¹ = t at *; clear p i; subst e
  have T := (b.mul b).2
  have j := inv1 (show 0 < 3 - t * t by grind); have jp := lle (inv_pos (show 0 < 3 - t * t by grind))
  have q : X * (1 + t * t) ≤ 2 := le_of_mul_le (c := X) (by grind) h
  have l := OrderedRing.mul_pos (show 0 < 2 * X - 1 by grind) (show 0 < 1 + t * t by have := sqs t; grind)
  have := mul_nn (show 0 ≤ 2 * (X * (1 + t * t)) - (1 + t * t) by grind) jp
  have := OrderedRing.mul_le_mul_of_nonneg_right (show 2 * (X * (1 + t * t)) - (1 + t * t) ≤ 3 - t * t by grind) jp
  exact ⟨2 * ((2 * (X * (1 + t * t)) - (1 + t * t)) * (3 - t * t)⁻¹) - 1, t, ⟨by grind, by grind⟩, b, rfl, by grind⟩
/-- z = X + iY is the point (u, v) of a closed face -/
def Cov (X Y : α) : Prop := ∃ i u v, Bd u 1 ∧ Bd v 1 ∧ Co.mul ⟨X, Y⟩ (face i u v).2 = (face i u v).1
/-- writes the complex products out -/
macro "cof" : tactic => `(tactic| (simp only [Co.mul, face, Co.mk.injEq]; grind))
/-- z is in face 0, 1, or one of the others when z, 1/z, or neither is in the square |x|, |y| ≤ 1/2 -/
theorem cov (X Y : α) : Cov X Y := by
  have S : ∀ {X Y : α}, Bd Y X → 1 < 2 * X → X * X + Y * Y < 2 * X → Cov X Y ∧ Cov (-Y) X ∧ Cov (-X) (-Y) ∧ Cov Y (-X) := fun a b c => by
    obtain ⟨u, v, hu, hv, h1, h2⟩ := strip a b c
    exact ⟨⟨2, u, v, hu, hv, by cof⟩, ⟨3, u, v, hu, hv, by cof⟩, ⟨4, u, v, hu, hv, by cof⟩, ⟨5, u, v, hu, hv, by cof⟩⟩
  have s1 := @S X Y; have s2 := @S Y (-X); have s3 := @S (-X) (-Y); have s4 := @S (-Y) X; clear S
  have := sqs X; have := sqs Y
  by_cases a : Bd (2 * X) 1 ∧ Bd (2 * Y) 1
  · exact ⟨0, 2 * X, 2 * Y, a.1, a.2, by cof⟩
  by_cases b : 0 < X * X + Y * Y ∧ Bd (2 * X) (X * X + Y * Y) ∧ Bd (2 * Y) (X * X + Y * Y)
  · obtain ⟨h, a, b⟩ := b
    have i := inv1 h; have p := Bd.self (lle (inv_pos h)); have a := a.mul p; have b := (b.mul p).neg; rw [i] at a b
    exact ⟨1, _, _, a, b, by cof⟩
  simp only [show - -X = X by grind, show - -Y = Y by grind, show -X * -X = X * X by grind, show -Y * -Y = Y * Y by grind] at *
  generalize X * X = x at *; generalize Y * Y = y at *; grind [Bd]
theorem rc_pos (c : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) : 0 < Co.reConj c c := by
  have := sqs c.re; have := sqs c.im; have : c.re * c.re ≠ 0 ∨ c.im * c.im ≠ 0 := by grind
  unfold Co.reConj; grind
/-- for b ≠ 0 there is z with a = z b -/
theorem div_ex (a b : Co α) (h : b.re ≠ 0 ∨ b.im ≠ 0) : ∃ z, a = Co.mul z b := by
  have i := inv1 (rc_pos b h); obtain ⟨a1, a2⟩ := a; generalize (Co.reConj b b)⁻¹ = n at i
  refine ⟨⟨(a1 * b.re + a2 * b.im) * n, (a2 * b.re - a1 * b.im) * n⟩, ?_⟩; simp only [Co.reConj, Co.mul, Co.mk.injEq] at *; grind
/-- Every point a/b of the sphere (b = 0 is ∞) is a point of one of the closed faces. -/
theorem face_cover (a b : Co α) (h : a.re ≠ 0 ∨ a.im ≠ 0 ∨ b.re ≠ 0 ∨ b.im ≠ 0) :
    ∃ i u v, Bd u 1 ∧ Bd v 1 ∧ Co.mul a (face i u v).2 = Co.mul (face i u v).1 b := by
  by_cases hb : b.re ≠ 0 ∨ b.im ≠ 0
  · obtain ⟨⟨X, Y⟩, rfl⟩ := div_ex a b hb
    obtain ⟨i, u, v, hu, hv, H⟩ := cov X Y; refine ⟨i, u, v, hu, hv, ?_⟩; rw [← H]; simp only [Co.mul, Co.mk.injEq]; grind
  · exact ⟨1, 0, 0, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩, by simp only [Co.mul, face, Co.mk.injEq]; grind⟩
/-! ## interior points are met once -/
/-- (u, v) is in the open square -/
def Inner (u v : α) : Prop := -1 < u ∧ u < 1 ∧ -1 < v ∧ v < 1
/-- where z = X + iY is for the interior points of face i, s = |z|², and that z determines (u, v) -/
def Loc2 (u v X Y s : α) : Prop := 1 < 2 * X ∧ s < 2 * X ∧ -X < Y ∧ Y < X ∧ v = Y * X⁻¹ ∧ u = 2 * ((2 * s * X⁻¹ - 1 - v * v) * (3 - v * v)⁻¹) - 1
def Loc (i : Fin 6) (u v X Y s : α) : Prop := match i with
  | 0 => -1 < 2 * X ∧ 2 * X < 1 ∧ -1 < 2 * Y ∧ 2 * Y < 1 ∧ 2 * s < 1 ∧ u = 2 * X ∧ v = 2 * Y
  | 1 => -s < 2 * X ∧ 2 * X < s ∧ -s < 2 * Y ∧ 2 * Y < s ∧ 2 < s ∧ u = 2 * X * s⁻¹ ∧ v = -2 * Y * s⁻¹
  | 2 => Loc2 u v X Y s | 3 => Loc2 u v Y (-X) s | 4 => Loc2 u v (-X) (-Y) s | 5 => Loc2 u v (-Y) X s
theorem sq_lt {x c : α} (h1 : -c < x) (h2 : x < c) : x * x < c * c := by
  have := OrderedRing.mul_pos (show 0 < c - x by grind) (show 0 < c + x by grind); grind
theorem loc2 {u v X Y : α} (h : Inner u v) (e : 1 + u + (1 - u) * (1 + v ^ 2) / 4 = X * (1 + v * v)) (hY : Y = X * v) : Loc2 u v X Y (X * X + Y * Y) := by
  obtain ⟨u1, u2, v1, v2⟩ := h; subst hY; unfold Loc2
  have y1 := sq_lt v1 v2; have := sqs v
  have a := OrderedRing.mul_pos (show 0 < 1 - u by grind) (show 0 < 3 - v * v by grind)
  have b := OrderedRing.mul_pos (show 0 < 1 + u by grind) (show 0 < 3 - v * v by grind)
  have c : 1 < 2 * X := by have := mul_nn (a := 1 - 2 * X) (b := 1 + v * v); grind
  have d := OrderedRing.mul_pos (show 0 < X by grind) (show 0 < 2 - X * (1 + v * v) by grind)
  have p := OrderedRing.mul_pos (show 0 < X by grind) (show 0 < 1 - v by grind); have q := OrderedRing.mul_pos (show 0 < X by grind) (show 0 < 1 + v by grind)
  have i := inv1 (show 0 < 3 - v * v by grind); have j := inv1 (show 0 < X by grind)
  refine ⟨c, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
/-- an interior point is z = 0 on face 0, z = ∞ on face 1, or has a finite z ≠ 0 where `Loc` says -/
theorem loc {i : Fin 6} {u v : α} (h : Inner u v) (n : ((face i u v).2.re ≠ 0 ∨ (face i u v).2.im ≠ 0)) : ∃ X Y, (face i u v).1 = Co.mul ⟨X, Y⟩ (face i u v).2 ∧
    Loc i u v X Y (X * X + Y * Y) := by
  obtain ⟨⟨X, Y⟩, e⟩ := div_ex (face i u v).1 _ n
  refine ⟨X, Y, e, ?_⟩
  match i with
  | 2 => simp only [face, Co.mul, Co.mk.injEq] at e; exact loc2 h (by grind) (by grind)
  | 3 => simp only [face, Co.mul, Co.mk.injEq] at e; have := loc2 (X := Y) (Y := -X) h (by grind) (by grind); unfold Loc; rwa [show X * X + Y * Y = Y * Y + -X * -X by grind]
  | 4 => simp only [face, Co.mul, Co.mk.injEq] at e; have := loc2 (X := -X) (Y := -Y) h (by grind) (by grind); unfold Loc; rwa [show X * X + Y * Y = -X * -X + -Y * -Y by grind]
  | 5 => simp only [face, Co.mul, Co.mk.injEq] at e; have := loc2 (X := -Y) (Y := X) h (by grind) (by grind); unfold Loc; rwa [show X * X + Y * Y = -Y * -Y + X * X by grind]
  | 0 =>
    obtain ⟨u1, u2, v1, v2⟩ := h; simp only [face, Co.mul, Co.mk.injEq] at e
    have a := sq_lt u1 u2; have b := sq_lt v1 v2; obtain ⟨rfl, rfl⟩ : u = 2 * X ∧ v = 2 * Y := by constructor <;> grind
    simp only [Loc]; clear e n; and_intros <;> grind
  | 1 =>
    obtain ⟨u1, u2, v1, v2⟩ := h; simp only [face, Co.mul, Co.mk.injEq] at e
    have x1 := sq_lt u1 u2; have y1 := sq_lt v1 v2; have := sqs X; have := sqs Y
    obtain ⟨s, hs⟩ : ∃ s, s = X * X + Y * Y := ⟨_, rfl⟩
    have a : u * s = 2 * X := by grind
    have b : v * s = -2 * Y := by grind
    have c : (u * u + v * v) * s = 4 := by clear hs; rw [show (u * u + v * v) * s = u * (u * s) + v * (v * s) by grind, a, b]; grind
    have s1 : 0 ≤ s := by rw [hs]; grind
    have s2 : s ≠ 0 := fun z => by rw [z, Semiring.mul_zero] at c; clear hs e a b; grind
    have s0 : 0 < s := by clear hs e a b c; grind
    simp only [Loc]; rw [← hs]; have i := inv1 s0; clear hs e n
    have M := fun a (h : 0 < a) => OrderedRing.mul_pos h s0
    have := M (1 - u) (by grind); have := M (1 + u) (by grind); have := M (1 - v) (by grind); have := M (1 + v) (by grind)
    have := M (2 - (u * u + v * v)) (by grind)
    clear M; and_intros <;> grind
/-- Two interior points of faces with the same z are the same point of the same face. -/
theorem face_unique {i i' : Fin 6} {u v u' v' : α} (h : Inner u v) (h' : Inner u' v')
    (H : Co.mul (face i u v).1 (face i' u' v').2 = Co.mul (face i' u' v').1 (face i u v).2) : i = i' ∧ u = u' ∧ v = v' := by
  have Z : ∀ {i i' : Fin 6} {u v u' v' : α}, Inner u v → Inner u' v' → Co.mul (face i u v).1 (face i' u' v').2 = Co.mul (face i' u' v').1 (face i u v).2 →
      ((face i u v).2.re ≠ 0 ∨ (face i u v).2.im ≠ 0) → i = i' ∧ u = u' ∧ v = v' := fun {i i' u v u' v'} h h' H n => by
    obtain ⟨X, Y, e, l⟩ := loc h n
    have n' : (face i' u' v').2.re ≠ 0 ∨ (face i' u' v').2.im ≠ 0 := Classical.byContradiction fun k => by
      have a : (face i' u' v').1.re ≠ 0 ∨ (face i' u' v').1.im ≠ 0 := by match i' with | 0 | 1 | 2 | 3 | 4 | 5 => simp only [face] at k ⊢; grind
      have := rc_pos _ a; have := rc_pos _ n; have := OrderedRing.mul_pos (rc_pos _ a) (rc_pos _ n); simp only [Co.mul, Co.mk.injEq, Co.reConj] at *; grind
    obtain ⟨X', Y', e', l'⟩ := loc h' n'
    have E : X' = X ∧ Y' = Y := by
      obtain ⟨w, f⟩ := div_ex ⟨1, 0⟩ _ n; obtain ⟨w', f'⟩ := div_ex ⟨1, 0⟩ _ n'
      rw [e, e'] at H; clear e e' n n' l l' h h'; generalize (face i u v).2 = b at *; generalize (face i' u' v').2 = b' at *
      simp only [Co.mul, Co.mk.injEq] at *; constructor <;> grind
    rw [E.1, E.2] at l'; clear E e e' n n' h h' H; revert l l'
    generalize X * X + Y * Y = s
    match i with | 0 | 1 | 2 | 3 | 4 | 5 => match i' with | 0 | 1 | 2 | 3 | 4 | 5 => simp only [Loc, Loc2]; grind
  by_cases n : (face i u v).2.re ≠ 0 ∨ (face i u v).2.im ≠ 0
  · exact Z h h' H n
  by_cases n' : (face i' u' v').2.re ≠ 0 ∨ (face i' u' v').2.im ≠ 0
  · have := Z h' h H.symm n'; exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
  match i with | 0 | 1 | 2 | 3 | 4 | 5 => match i' with | 0 | 1 | 2 | 3 | 4 | 5 => simp only [face] at n n'; grind
/-! ## z and -z give points that differ by the half turn diag(-1,-1,1): the faces 4 and 5 are the faces 2 and 3 after a half turn -/
def neg (a : Co α) : Co α := ⟨-a.re, -a.im⟩
/-- the diagonal of the half turn about the third axis -/
def turn : Fin 3 → α
  | 0 => -1 | 1 => -1 | 2 => 1
def conj (a : Co α) : Co α := ⟨a.re, -a.im⟩
def imul (a : Co α) : Co α := ⟨-a.im, a.re⟩
/-- the quarter turn R(x1,x2,x3) = (-x2, x1, x3) -/
def quart (p : Vec α) : Vec α
  | 0 => - p 1
  | 1 => p 0
  | 2 => p 2
/-- writes the formulas of Spec out in real and imaginary parts -/
macro "coords" : tactic => `(tactic| (simp only [A, C, D, Dst, N, sph, neg, conj, imul, turn, quart, mre, mim, are, aim, sre, sim, Co.real, Co.i, Co.reConj]; try grind))
theorem frac {q x y X Y : α} (hx : X = q * x) (hy : Y = y) : X / Y = q * (x / y) := by subst hx hy; simp only [Field.div_eq_mul_inv]; grind
theorem neg_frac {x y X Y : α} (hx : X = -x) (hy : Y = y) : X / Y = -(x / y) := by subst hx hy; simp only [Field.div_eq_mul_inv]; grind
theorem same_frac {x y X Y : α} (hx : X = x) (hy : Y = y) : X / Y = x / y := hx ▸ hy ▸ rfl
theorem Psi_neg (r3 : α) (a b : Co α) (c : Fin 3) : Psi r3 (neg a) b c = turn c * Psi r3 a b c := by
  match c with | 0 | 1 | 2 => exact frac (by coords) (by coords)
theorem sph_neg (a b : Co α) (c : Fin 3) : sph (neg a) b c = turn c * sph a b c := by
  match c with | 0 | 1 | 2 => exact frac (by coords) (by coords)
/-- the half turn: the surface at -z is diag(-1,-1,1) times the surface at z. So the four rectangles, which contain one of each pair z, -z, give half of the energy. -/
theorem _root_.path_half (r3 u v : α) (a b : Co α) (c : Fin 3) : Path r3 u v (neg a) b c = turn c * Path r3 u v a b c := by
  have h := sph_neg a b
  unfold Path; rw [Psi_neg]
  match c with
  | 0 | 1 | 2 => simp only [U1, U2, U3, h, turn]; grind
/-- σ(z) = i/z̄ : (a,b) ↦ (i b̄, ā); on the sphere (X,Y,Z) ↦ (-Y, X, -Z) -/
theorem sph_sig (a b : Co α) : sph (imul (conj b)) (conj a) 0 = - sph a b 1 ∧ sph (imul (conj b)) (conj a) 1 = sph a b 0 ∧
    sph (imul (conj b)) (conj a) 2 = - sph a b 2 := by
  refine ⟨neg_frac ?_ ?_, same_frac ?_ ?_, neg_frac ?_ ?_⟩ <;> coords
theorem Psi_sig (r3 : α) (a b : Co α) (c : Fin 3) : Psi r3 (imul (conj b)) (conj a) c = quart (Psi r3 a b) c := by
  match c with
  | 0 => exact neg_frac (by coords) (by coords)
  | 1 | 2 => exact same_frac (by coords) (by coords)
def four (c : Co α) : Co α := c*c*c*c
/-- the formulas are homogeneous of degree 4 in (a,b) -/
theorem scale (r3 : α) (c a b : Co α) : D r3 (c*a) (c*b) = four c * D r3 a b ∧ Dst r3 (c*a) (c*b) = four c * Dst r3 a b ∧
    ∀ j, N (c*a) (c*b) j = four c * N a b j := by
  refine ⟨?_, ?_, fun j => match j with | 0 | 1 | 2 => ?_⟩ <;> apply ce <;>
    simp only [D, Dst, N, four, mre, mim, are, aim, sre, sim, Co.real, Co.i] <;> grind
theorem rc_scale (p u v : Co α) : Co.reConj (p*u) (p*v) = Co.reConj p p * Co.reConj u v := by
  simp only [Co.reConj, mre, mim]; grind
theorem cancel {l x y X Y : α} (h : 0 < l) (hx : X = l * x) (hy : Y = l * y) : X / Y = x / y := by
  subst hx hy; by_cases hy : y = 0
  · rw [hy]; simp only [Field.div_eq_mul_inv, Semiring.mul_zero, Field.inv_zero]
  · grind
theorem C_scale (r3 : α) (c a b : Co α) : C r3 (c*a) (c*b) = Co.reConj c c ^ 4 * C r3 a b := by
  obtain ⟨d, e, n⟩ := scale r3 c a b
  simp only [C, n, d, e, rc_scale]; simp only [four, rc_scale]; grind
theorem Psi_scale (r3 : α) (c a b : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) (j : Fin 3) : Psi r3 (c*a) (c*b) j = Psi r3 a b j := by
  obtain ⟨d, _, n⟩ := scale r3 c a b
  refine cancel (pow_ps (rc_pos c h) 4) ?_ ?_
  · match j with | 0 | 1 | 2 => simp only [A, n, d, rc_scale]; simp only [four, rc_scale]; grind
  · exact C_scale ..
theorem sph_scale (c a b : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) : sph (c*a) (c*b) = sph a b := by
  funext j; match j with | 0 | 1 | 2 => refine cancel (rc_pos c h) ?_ ?_ <;> simp only [rc_scale, mre, mim] <;> (try unfold Co.reConj) <;> grind
/-- multiplying a and b by the same complex number c ≠ 0 changes nothing, so the surface depends only on z = a/b -/
theorem _root_.path_depends_on_z (r3 u v : α) (c a b : Co α) (h : c.re ≠ 0 ∨ c.im ≠ 0) : Path r3 u v (c*a) (c*b) = Path r3 u v a b := by
  funext j; unfold Path; rw [Geo.Psi_scale r3 c a b h, Geo.sph_scale c a b h]
/-- (1,0) is the halfway surface, (0,1) the round sphere (Y, X, -Z), and (0,-1) the same sphere with every point sent to its opposite -/
theorem _root_.path_ends (r3 : α) (a b : Co α) (c : Fin 3) :
    Path r3 1 0 a b c = Psi r3 a b c ∧ Path r3 0 1 a b c = U3 (sph a b) c ∧ Path r3 0 (-1) a b c = - U3 (sph a b) c := by
  unfold Path; refine ⟨?_, ?_, ?_⟩ <;> grind
/-- negative times: the surface at (u,-v) at the point i/conj(z) is the surface at (u,v) at z, turned by 90 degrees about the axis:
    quart (x,y,z) = (-y,x,z); conj and imul are conjugation and multiplication by i -/
theorem _root_.path_mirror (r3 u v : α) (a b : Co α) (c : Fin 3) :
    Path r3 u (-v) (Geo.imul (Geo.conj b)) (Geo.conj a) c = Geo.quart (Path r3 u v a b) c := by
  obtain ⟨s0, s1, s2⟩ := Geo.sph_sig a b
  unfold Path; rw [Geo.Psi_sig]
  match c with
  | 0 | 1 | 2 => simp only [U1, U2, U3, s0, s1, s2, Geo.quart]; grind
theorem rt_sq {rt : α → α} (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1) {w : α} (hw : 0 < w) : rt (w ^ 2) * w ^ 5 = 1 := by
  have h2 := OrderedRing.mul_pos hw hw
  obtain ⟨a, b⟩ := hrt (w ^ 2) (by grind)
  have := OrderedRing.mul_pos a (pow_ps hw 5)
  generalize rt (w ^ 2) = q at *
  have : (q * w ^ 5 - 1) * (q * w ^ 5 + 1) = 0 := by grind
  have := Field.of_mul_eq_zero this; grind
/-- Let w > 0 be the area element (w² = EG - F²), ν = (P_x × P_y)/w the unit normal, and k1, k2 the principal curvatures: the two numbers for which
    det(II - k I) = (EG - F²)(k - k1)(k - k2) for all k, where I = (E, F, G) and II = (P_xx·ν, P_xy·ν, P_yy·ν) are the two fundamental forms.
    Then ((k1 + k2)/2)² w, that is H² dA, is the integrand `h`. -/
theorem _root_.integrand_is_H2dA (d : Parts α)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (w : α) (hw : 0 < w) (hg : w ^ 2 = g d) (ν : Vec α) (hν : ∀ c, ν c = normal d c / w)
    (k1 k2 : α)
    (hk : ∀ κ : α, (dot d.xx ν - κ * E1 d) * (dot d.yy ν - κ * G1 d)
        - (dot d.xy ν - κ * F1 d) ^ 2 = g d * (κ - k1) * (κ - k2)) :
    ((k1 + k2) / 2) ^ 2 * w = h d rt := by
  have dv : ∀ u : Vec α, dot u ν * w = dot u (normal d) := fun u => by
    simp only [Spec.dot, hν]; have : w ≠ 0 := by grind
    grind
  have e := dv d.xx; have f := dv d.xy; have g' := dv d.yy
  have a := hk 1; have b := hk (-1)
  -- the middle coefficient: (k1 + k2) (EG - F²) = e G - 2 f F + g E
  have c : 2 * (g d * (k1 + k2)) = 2 * (E1 d * dot d.yy ν - 2 * F1 d * dot d.xy ν + G1 d * dot d.xx ν) := by grind
  have m : (k1 + k2) * w ^ 3 = M d := by
    simp only [M]; rw [← e, ← f, ← g']; rw [← hg] at c; grind
  have one := rt_sq hrt hw
  simp only [h]; rw [← m, ← hg]; generalize rt (w ^ 2) = q at one ⊢; generalize k1 + k2 = T; grind
end Geo
~~~~
