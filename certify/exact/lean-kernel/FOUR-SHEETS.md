# Four sheets must meet: the argument behind `Sheets.four_sheets`

AI-written; no mathematician has read it. The Lean files prove Part II; Part I is the idea in the language of topology, for readers.

**Theorem** (Hughes 1985; other proofs: Max and Banchoff 1981, Nowik 1998). In every eversion of the sphere there is a time at which four different points of the sphere are at the same point of space.

What Lean checks: the path consists of C^∞ immersions, is continuous in C¹, starts at the round sphere x ↦ -x and ends at x ↦ x (up to one enlargement and one rotation or reflection). Hughes also covers other ends, and shows that the number of such points is odd in general position; that is not checked here.

Those proofs use the classification of immersions or a known example of an eversion. The argument below uses neither. Its step 2 is a special case of Koschorke, Multiple points of immersions, and the Kahn-Priddy theorem, Math. Z. 169 (1979), Theorem F(b): for an immersed closed 3-manifold in R^4 the number of quadruple points and the Euler number of the double point surface have the same parity. (Cap the track with two balls; a below is w_1(S), so a²[S] is the Euler number mod 2.) He says that Theorem F contains folk theorems and many results of Freedman (1978). We have not found step 1, or this combination, in print, after a limited search.

# Part I. The idea

Let f_t, -1 ≤ t ≤ 1, be an eversion. Suppose that no four sheets ever meet. By compactness this stays true after a small change, so we may take the path in general position.

Let S be the surface of all double points: a point of S is a time t and an unordered pair {x, y}, x ≠ y, with f_t(x) = f_t(y). S is closed, because the two end spheres are embedded and immersions are one-to-one on small discs, of one size for all t, so that S stays away from x = y. Going around a loop in S may exchange x and y; this defines a class a in H^1(S; Z/2). We compute the number a²[S] in Z/2 in two ways.

**1. a²[S] = 1.** a² is counted by the pairs of S on which two given functions, both odd under the exchange of x and y, vanish together. Take the first two coordinates of x - y on the round sphere: they vanish when y is the mirror image of x in the equator. Turning the mirror image into the opposite point -x by a rotation does not change the parity: a zero can reach the equator during the turn by θ, as a pair {x, R_θ x}. Follow it further among the pairs {x, R_θ x} with x in the upper half sphere. These zeros cannot end at θ = 0 or at the pole, where the two points merge; at θ = π they are pairs {x, R_π x}, each counted twice, as x and as R_π x. So a²[S] is the parity of the number A of opposite pairs {x, -x} with f_t(x) = f_t(-x).
A is odd: on one hemisphere let g_t(x) = f_t(x) - f_t(-x). At the ends g is 2x and -2x, and on the equator g_t(-x) = -g_t(x). The parity of the number of zeros is the same for all families with these two properties: join two of them by straight lines; zeros leave or enter only through the equator, in pairs x, -x. The family 2t·x + (1-t²)·(e3 × x) has exactly one zero, at t = 0 and the pole e3. So A is odd.

**2. a²[S] = 0 when no four sheets meet.** Let γ be the curve on S where one odd function (the first coordinate of x - y) vanishes. Order the two points of a pair by that function. This orients S away from γ, and as an integral chain ∂S = 2γ.
Push the sheets a little: f_t + bν, ν a field transverse to the sheets. S_b is the double surface of the pushed sheets, γ_b its curve.
- *S_-b and S_b are disjoint for small b ≠ 0.* A common point comes from pairs {x, y} and {z, w} at almost the same place. Not all four are different sheets, so say z = x or nearly so; but the pushes -b and b move one sheet to different places.
- *A division by 4.* γ_b = ∂Z_b for a chain Z_b. The chains S_-b - 2Z_-b and S_b - 2Z_b have no boundary, so their intersection number is 0. With S_-b·S_b = 0 this gives 2 Z_-b·S_b + 2 S_-b·Z_b = 4 Z_-b·Z_b; hence lk(γ_-b, S_b) + lk(γ_b, S_-b) is even. (Linking numbers with S_b are taken mod 2, as ∂S_b = 2γ_b.) In other words X(b) + X(-b) is even, X(b) := lk(γ_-b, S_b).
- *From -b to b.* While b passes through 0 the curve γ_-b meets S_b only at b = 0. There {z, w} contains x or y. If the other point is a third sheet, the crossings come in twos (once with x, once with y). If {z, w} = {x, y}, use the heights over the two sheets, in units of ν, as coordinates in the normal plane of S. There S_b and γ_-b differ by 2b(1,1), so at b = 0 all of γ lies on S_0. Push S_b further by small heights (h, -h), h a generic function on S that changes sign when x and y are exchanged. The crossings are then the zeros of h on γ, all at b = 0, and their number mod 2 is a[γ] = a²[S].
So a²[S] = X(b) - X(-b) = X(b) + X(-b) = 0 in Z/2. This contradicts 1. ∎

# Part II. The finite version, as in Lean

General position, chains, linking numbers and classes are replaced by finite sums. A path is sampled on a fine grid; a function is replaced by its sign (0 or 1), and "g_1, ..., g_n vanish together" by "n sign functions change in one small cube". The count is the alternating sum of the products of their differences (a cup product of coboundaries), which can be computed at the boundary (Stokes) without any general position. The path need not be generic, only C¹-continuous in time.

**1. Calculus** (Cochain.lean). V = Nat → Int, up i v adds 1 to coordinate i. wd [a1,...,an] D v is the alternating sum over the orders in which the directions D are used of the products of differences of a1,...,an. `d_mul`, `d_wd`: Leibniz and d² = 0. `stokes`: a sum of d w over a box is a sum over its faces. `Skew.perm`: directions alternate. `d_sq`: functions alternate up to a boundary. `box_elim`: a sum over a product of boxes when some functions do not see some directions. `Inv.half`, `Inv.odd`: a sum that is invariant under an exchange is even, one that changes sign is 0.
**2. Signs** (Signs.lean). `support`: if the sign of a slowly varying g changes in a cube then g is small on the cube. `closed_box`, `homotopy_free`, `permute_free`: a product does not change (mod 2) when its functions are moved, or put in another order, as long as they never all become small where the mask varies or on a face. `even_two`: the sum with d(ψe') is even. `homotopy_two`, `permute_two`: the same as before for prefixes ψ·e' that change under the exchanges of x, y and of z, w.
**3. Geometry** (Param.lean, Push.lean). The sphere has parameters (k, p), k from pole to pole. `push_field`: a field ν transverse to all sheets at all times, equal to the outer normal of the parameter sphere at both ends. `F_low`: |F(t,b,x) - F(t,b',y)| ≥ (|x - y| + |b - b'|)/C for near x, y, where F(t,b,x) = f_t(x) + bν_t(x). `quad`: without four sheets meeting, four points that are far from each other are never sent to almost the same place.

**Numbers used in the comments of the files.** 1.1 `d_mul`, 1.2 `d_d`, 1.3 `d_cup`, `d_wd`, 1.4 `Skew`, 1.5 `d_sq`, 1.6 `stokes`, 1.7 `Inv`, 1.8 `box_elim`, 1.9 `wd_ne`, 1.10 `cups_dead`, 1.11 `Inv.half`. 2.1 `support`, 2.2 `closed_box`, 2.3 `homotopy`, 2.4 `permute`, 2.5 `even_two`, 2.6 `even_one`. 3.1, 3.2 `coords`, 3.3 `push_field`, 3.4 `slow`, 3.5 `F_low`, `F_up`, 3.6 `Cpt.prod`, 3.7 `quad`, 3.8 `data`.

**Notation from here on.** ≡ is equality mod 2. e, ψ are the signs of the first and third coordinate of x - y, e', ψ' those of z - w. al, be, ka are the signs of the three coordinates of (sheet at x) - (sheet at y), (z) - (w), and (x)+(y)-(z)-(w), where the sheets at x, y are pushed one way and those at z, w the other. X(b) is the linking number of Part I, and M counts the pairs (x, mirror image of x).

## P. What is needed from the geometry: `Grid` (Grid.lean)

Numbers: K, n, T, B, m ≥ 1 (Nat); reals ρ, ε, C, a > 0 with C ≥ 1, ρ ≤ 1/10, ε ≤ ρ/10, a ≤ η (the η of `Data`), and **10^6·C³·a ≤ ε·ρ²**.
A *point* is x=(k,p), Int, 0≤k≤2K, 0≤p (N:=4n is one turn). x ~ x' means |k-k'|≤1 and |p-p'|≤2. Real point: (k/2K, p/n). d(x,y) := `ds` (U x) (U y) = max_i |U_i x - U_i y|.
Functions: U_i(x) real; F(t,β,x) in R^3 for t in 0..T, |β|≤4ε. ref(k,p)=(2K-k,p), A(k,p)=(2K-k,p+2n), R(k,p)=(k,p+2n). can(x) := (k, p mod N, but 0 if k=0 or 2K).

 (P1) U and F(t,β,·) depend only on can(x).  U(ref x)=(U1,U2,-U3), U(Ax)=-U(x), ΣU_i²=1.  U3(x)>0 iff k<K; U3=0 iff k=K.
 (P2) For 0<k<2K: U1>0 for n>p≥0 or 3n<p≤4n, U1<0 for n<p<3n, U1=0 for p=n,3n.  U2(K,n)=1, U2(K,3n)=-1.
 (P3) F(T,β,x) = (1+β)U(x),   F(0,β,x) = -(1-β)U(x).
 (P4) `low`: d(x,y)≤ρ and |F(t,β,x)-F(t,β',y)|≤r ⇒ d(x,y)≤C·r and |β-β'|≤C·r.   Hence **(near or far)**: |F-F|≤r ⇒ d≤C·r or d>ρ.
 (P5) `up`: |F(t,β,x)-F(t,β',y)| ≤ C(d(x,y)+|β-β'|).
 (P6) `quad`: if x1..x4 have all d ≥ ρ/4, the four F(t,β_i,x_i) are not all within 100a of the first one.
 (P7) mesh: every real function g of the finite list below satisfies `Slow a g D v`; d and the U_i also change by ≤ a in a cube.
       [`D.slow e` with 400·C·e ≤ a, then B, m large. For l: |g_l-g_l'| ≤ |l-l'|·(bound of g).]
Nothing below uses p, topology, or (P1)-(P7) in another way. F needs real β because the push depends on x and y.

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

**Support facts.** "small" = `support`: every coordinate |g|≤2a at every point of the cube, if all signs of the list change in it.
 (S1) al small ⇒ d(x,y)≤4Ca or >ρ at every point of the cube; so μ(x,y) is constant on it. If also μ(x,y)=1 then t≠0,T.  [(P4); at t=0,T: |al| ≥ d-4ε ≥ ρ/2-2ρ/5 > 2a.]  The same for be.
 (S2) al,be,ka all small, μ(x,y)=μ(z,w)=1 ⇒ each cross distance (x,z),(x,w),(y,z),(y,w) is ≤4Ca or >ρ; at least one is ≤4Ca; no point is near two others; for a near pair |β.-β.|≤4Ca. So |β|≠ε.
   [2(F_z-F_x)=be-al-ka etc. So all four F are within 4a. (P4), (P6). At |β|=ε c=0 and the pushes of a cross pair differ by 2ε>4Ca.]

## 4. X(ε)+X(-ε) ≡ 0 (Halve.lean)

D9 := [0..8]; the base point v has v 9 = b.  L := [al1,al2,al3,be1,be2,be3,ka1,ka2] at this b.   mm:=μ(x,y)μ(z,w).
 **X(b) := ∫_{D9} mm·ka3·ψ·e'·wd(e::L)**,    Y(b) := ∫_{D9} mm·ka3·ψ'·e·wd(e'::L).    At b=0,B only.
`Const` for prefix mm·ka3 and list L: mm by S1; if ka3 changed too, all nine were small, against S2. `Face` for t: S1.

**4.1** X(B)+Y(B) ≡ 0. `closed_box` with prefix mm·ka3·e·e' and list L; take out mm·ka3 (`cup_const`).  dif(e e')(i,v) = e'(v)de + e(v)de' + de·de'.
   0 = 2X+2Y+4Z, Z=∫mm·ka3·ψψ'·cup(sq e e')(wd L): first term s1-invariant (de, dL change sign) ⇒ `Inv.half` with q=ψ; second s2, q=ψ'; third s1 and then s2. Halve with `omega`.
**4.2** Y(B) = ±(Z0 - X'), where at b=0: X'=∫mm·ka3·ψe'·wd(e::L'), Z0=∫mm·ψe'·wd(e::L'), L'=[be,al,ka1,ka2]. `Inv.int` with tau and the table. (Two factors 1-ka: sign +; prefix 1-ka3.)
**4.3** X' ≡ X(0). `permute_two`, c=mm·ka3, permutation [3,4,5,0,1,2,6,7]. The hypotheses are the table, S1, S2.
**4.4** Z0 ≡ 0. `homotopy_two` with **n l = 1**: replace ka1 by (ka1 at l=0, constant 1 at l=1). c=mm needs only that al, be change, and they do not depend on l. So nothing must be slow in l.
   At l=1 a function is constant, so the product is 0. No large number R.
**4.5** So X(B) ≡ Y(B) ≡ X' ≡ X(0).

## 5. X(ε)-X(-ε) ≡ M (Halve.lean for 5.1-5.3, Slide.lean for 5.4-5.6, Ends.lean for 5.7, 5.8)

D10 := D9++[9].  Om := wd(ka3::e::L) on D10.
**5.1** X(B)-X(0) ≡ ∫_{D10} mm·ψe'·Om. `homotopy_eq` (l:=9), prefix mm·ka3·ψe', list e::L. Then mm goes out (S1) and, exactly,
   dif(ψe'ka3)(i,v) = ψe'(v)·dif ka3(i,v) + ka3(up i v)·dif(ψe')(i,v). The second part is even: `even_two` with c=mm, z(i,v)=ka3(up i v), w=wd L.
**5.2 Zones.** near(u,v):=[d(u,v)<ρ/8]; constant on the support cube (S2).  e'':=near(z,x)+near(z,y)-near(z,y)near(w,x).
   Where mm·Om≠0: e''∘s2 = 1-e''. The cases (z's partner, w's partner): (x,y),(x,-),(-,y): e''=1,1,0 ; (y,x),(y,-),(-,x): e''=0,1,0. Check by the values of the four near's; `decide`.
   a) ∫mmψ(e'-e'')Om ≡ 0: Om∘s2=-Om, e'-e''→-(e'-e''); so invariant; `Inv.half` with q=ψ'.
   b) Om∘s1=Om. So ∫mmψ·near(z,y)·Om = ∫mm(1-ψ)·near(z,x)·Om, and ∫mmψe''Om = T0 - T3' with T0:=∫mm·near(z,x)·Om, T3':=∫mmψ·near(z,y)near(w,x)·Om.
   c) s2: T3' = -T3,   **T3 := ∫_{D10} mm·ψ·near(z,x)·near(w,y)·Om**.     Result: X(B)-X(0) ≡ T0+T3.
**5.3** T0 ≡ 0. `homotopy_free` with n l = 1: replace e by 1 at l=1. Prefix mm·near(z,x) is constant when al,be,ka change (S1, S2; e is not needed). b-faces: S2. t-faces: S1.

**5.4 The parameter b'.** D11:=D10++[10]; b' has the same length B. δ0:=[b'≥b]. By `box_elim` (M=D10, F=[10]), T3 = ∫_{D11} c*·wd(ka3::e::L++[δ0]): the inner sum is
   δ0(b+1,B)-δ0(b+1,0)=1-0 for 0≤b<B (the fibre sees the far corner b+1).
   Here c* := μ(x,y)·ψ(x,y)·near(z,x)·near(w,y); mm may be replaced by μ(x,y), because near, near, μ(x,y)=1 and S1 give d(z,w)>ρ-16Ca.

**5.5 The one homotopy.** l from 0 to 1, D11++[11].  s:=(1-l)·c(b),  E:=(1-l)β(b)+l·β(b').
   β_x=-β-sζ(x,y), β_y=-E+sζ(x,y), β_z=β+sζ(z,w), β_w=E-sζ(z,w);   u:=F(β_z,z)-F(β_x,x),  v:=F(β_w,w)-F(β_y,y).
   al^:=F(β_x,x)-F(β_y,y),   al_l := (1-l)·al^ + l·(F(0,x)-F(0,ref x)),     be_l := u-(1-l)v+(1-l)·al_l,
   ka_l := -((1-l)u+v),        δ_l := (1-l)(β(b')-β(b)) + l·ζ(x,y).         e does not move.
   Use al_l in be_l, not al^: al^ is not one of the functions for l>0, so it is not known to be small. At l=0: u-v+al = be, -(u+v) = ka.
   At l=0: L, ka3, δ0 (the sign functions at l=0 are the old ones with the old ties; at l>0 use `sign g 0`. Only `IsSign` is needed; δ0 is an a-sign of β(b')-β(b).)
   At l=1: al^ref:=F(t,0,x)-F(t,0,ref x);  u0:=F(t,β(b),z)-F(t,-β(b),x);  -v0, v0:=F(t,β(b'),w)-F(t,-β(b'),y);  ζ.   For -v0 take the sign function 1-[v0>0].
   *Lemma 5.5 (support).* If all 11 signs change in the cube, then at all its points either c*=0 at all points, or c* is constant and the point is not on a face of t, b, b'. Proof, at one point:
    (1) A:=be-(1-l)al = u-(1-l)v, |A|≤4a; |ka|≤2a; u=(A-(1-l)ka)/(1+(1-l)²), v=(-ka-(1-l)A)/(1+(1-l)²), so |u|,|v|≤6a.  By (P4) d(z,x), d(w,y) are ≤θ:=6Ca or >ρ. So near, near are constant; let both be 1.
    (2) (P4): |β_z-β_x|≤θ, |β_w-β_y|≤θ; |ζ(z,w)-ζ(x,y)|≤εθ/4. So |β+sζ|≤θ and |E-sζ|≤θ (ζ:=ζ(x,y)); in other words |β_x|,|β_y|≤θ.
    (3) Put D:=β(b')-β(b). E-β=lD, so |lD-2sζ|≤2θ. |δ|≤2a≤θ: |(1-l)D+lζ|≤θ. Then Δ·ζ = l·((1-l)D+lζ) - (1-l)(lD-2sζ), Δ:=l²+2c(1-l)².
        |β|≤θ+ε/4 ⇒ c≥1/2 ⇒ Δ≥1/2 ⇒ **|ζ|≤6θ**.   And Δ·D = l(lD-2sζ)+2(1-l)c·((1-l)D+lζ) ⇒ |D|≤8θ.  So |β|≤7θ, |β(b')|≤15θ, both <ε. Not on the b, b' faces.
    (4) |φ2|=8|ζ|/ε≤48θ/ε=:κ, |φ1|≤2a≤κ. ΣU²=1 at x and y ⇒ |φ3|·|U3(x)+U3(y)|≤4κ.
        Either |φ3|<ρ/4: then d(x,y)<ρ/4 here and <ρ/2 in the whole cube, μ=0, c*=0 there.  Or |U3(x)+U3(y)|≤16κ/ρ=:κ', that is d(y,ref x)≤κ' (κ≤κ').
    (5) In the second case (P5) gives |al^ - (F(0,x)-F(0,ref x))| ≤ 2Cθ+Cκ', so |F(0,x)-F(0,ref x)| ≤ 2a+2Cθ+Cκ' ≤ 800Cθ/(ερ) = 4800C²a/(ερ) =: r.
        (P4): d(x,ref x)≤C·r≤ρ/16 or >ρ. The first is impossible as d(x,ref x)≥d(x,y)-κ'≥ρ/4-κ'. So d(x,y)>ρ-κ', μ=1 in the whole cube, |φ3|≥ρ/2, ψ constant.
        t=0 or T: |F(0,x)-F(0,ref x)|=d(x,ref x)>ρ>r, impossible. ∎
    Constants used: Cr≤ρ/16 ⇐ 76800C³a≤ερ²; κ'≤ρ/16; 15θ<ε. All follow from 10^6·C³a≤ερ². (Lean gets slightly better constants: |ζ|≤4θ, |β|≤5θ, |β(b')|≤9θ, κ=192Ca/ε.)
   So `homotopy_free` gives T3 ≡ ∫_{D11} c*·wd[-v0_3, e, al^ref, u0, -v0_1, -v0_2, ζ] (the order is that of the list).

**5.6 Eliminate three times.** `permute_free` to [al^ref | e, f2 | u0 | -v0], f2:=[ζ>0]=[φ2>0]; `Const`, `Face` are Lemma 5.5 at l=1. Order the directions as [kx,px,t | ky,py | kz,pz,b | kw,pw,b'] (`Skew.perm`, `box_perm`).
   Then `box_elim` three times; al^ref depends on x,t; e,f2 on x,y; u0 on x,t,z,b; v0 on y,t,w,b'. Before each step replace the argument of the masks by the far corner (`Const`; both sides are 0 if the product is 0).
   T3 ≡ Σ_{x,t} wd[al^ref](x,t) · Σ_y μ(x+,y)ψ(x+,y)·wd[e,f2](y; x+) · Dl(x+,t+)·Dl(y+,t+).       x+ := far corner.
   **Dl(x,t) := ∫_{kz,pz,b} near(z,x)·wd[u0_1,u0_2,u0_3]**  (for -v0: the same up to sign; each function f becomes 1-f, three times).

**5.7** Dl(x,t) is odd for all x,t in range.
   (i) Dl(x,t) ≡ Dl((K,n),T): `homotopy_free` three times with **l:=kx, then px, then t** and n l := the wanted value (so compare every value with the value at 0). Hits ⇒ |u0|≤2a, near ⇒ d(z,x)≤2Ca, |2β|≤2Ca. No new mesh.
   (ii) x0=(K,n), U(x0)=(0,1,0), t=T, (P3): u0=(1+β)U(z)-(1-β)U(x0). Signs [g>0]. Since 1+β>0: [u0_1>0]=[U1(z)>0], [u0_3>0]=[kz<K] exactly, both free of b. `permute_free` to [u0_3,u0_1,u0_2], `box_elim`, fibre b:
     if z=(kz,pz) is in the unit square around x0, then |U2(z)-1|≤a<ε, so u0_2>0 at β=ε and u0_2<0 at β=-ε: the fibre sum is 1.
     wd[U1>0, kz<K](z) = -(change of [U1>0] in pz at kz) ·(change of [kz<K] at pz+1) + 0; not 0 only for kz=K-1 and pz=n-1 or 3n. near kills pz=3n. So ±1.  No homotopy, no estimates.

**5.8** n(x):=Σ_y μψ·wd[e,f2] ≡ μ(x,ref x)·[kx<K], for x with |F(t,0,x)-F(t,0,ref x)|≤2a at some t.
   d(x,ref x)=2|U3(x)| is ≤2Ca or >ρ.  Where wd[e,f2]≠0: |φ1|,|φ2|≤2a ⇒ |φ3|·|U3x+U3y|≤8a.
   ≤2Ca: then |U3(y)| is small too (U3(y)²≤U3(x)²+8a), d(x,y)<ρ/2, μ=0. Both sides 0.
   >ρ: y is within 16a/ρ of x (μ=0) or of ref x (μ=1). If kx>K then U3(y)>U3(x), ψ=0, sum 0. If kx<K, then on the support μψ=[ky≥K].
     So n(x)=∫_{K≤ky<2K} wd[e,f2] = (`closed_box` with the mask [ky≥K], see `nx_line`; pole at 2K, period in py) ∓Σ_{py<N} e·df2 at ky=K.
     On this circle U3=0. Where f2 changes, |U2(x)-U2(y)|≤a, so U1(y)²≥U1(x)²+U3(x)²-2a·1.1>U1(x)²; so e=0 where U1(y)>0, e=1 where U1(y)<0 (P2).
     The sum is Σ_{n≤p<3n} df2 = f2(3n)-f2(n) = [U2(x)+1>0]-[U2(x)-1>0] = 1.   No winding number, no homotopy.
   With 5.6, 5.7:  **T3 ≡ M := ∫_{0≤kx<K, px, t} μ(x,ref x)·wd[al^ref]**  (the mask at x+ and at x agree; kx+=K has μ=0).

## 6. M ≡ A' ≡ 1 (Ends.lean)

For points x,y let al(x,y,t) := signs of F(t,0,x)-F(t,0,y), tie O(x,y) xor [t≥1]. (Change M to these ties at once: in 5.5 take these ties for al^ref at l=1; they are allowed. al^ref=al(x,ref x) up to the tie at x=ref x, where μ=0.)
**6.1 One box instead of Z1, Z2.** Coordinates j in 0..2K, p in 0..N, t, and l:=s in 0..2n.
   **x:=(min(j,2K-j), p),  y:=(2K-j, p+s)**,  prefix μ(x,y), list al(x,y,t)_{1,2,3}. `homotopy_free`: Const, t-faces: S1. p: `Per`. j=0: x and y are opposite poles; j=2K: both are the pole 0; direction p is dead.
   (min is Lipschitz, so x moves to a neighbour x~x' in every step.)
   s=0: for j≥K x=y, μ=0; for j<K y=ref x: value M.
   s=2n: for j<K y=Ax, d=2max|U_i|>ρ, so μ=1: value A'. For K≤j: y=Rx, x=(2K-j,p): value R0.  R0=0: p→p+2n exchanges x and y, so all three functions f→1-f, μ stays, and R0=-R0. (Sum over p is periodic: `box_half` or shift.)
   So M ≡ A' := ∫_{0≤j<K,p,t} wd[al(x,Ax,t)].
**6.2** A' is odd: `odd_end` with i=j-coordinate (length K), j=p (M=2n), t. ends: F(T,0,x)-F(T,0,Ax)=2U(x), at t=0: -2U(x), and the tie changes. opp: at k=K A²x=x and al(Ax,x)=1-al(x,Ax). pole, per: (P1).

**6.3** (`odd_end`, OddEnd.lean) Let a1, a2, a3 have values 0, 1 on (half sphere) × (time), with a(x,T) = 1 - a(x,0), and a(Ax,t) = 1 - a(x,t) on the equator. Then ∫ da1∪da2∪da3 is odd.
   Stokes with a1·da2∪da3. The two ends together give ∫(1-2a1)da2∪da3 ≡ ∫da2∪da3 over the half sphere = ∫ a2·da3 over the equator ≡ ∫ da3 over half of it = 1-2a3 ≡ 1.
   The side gives ∫da2∪da3 over (half equator) × (time); its ends give 1 in the same way, its sides ±(1-2a3) ≡ 1. Together 1+1+1. ∎

**7.** 4.5: X(B)-X(0) ≡ 0. 5.1-5.8: ≡ M. 6: M ≡ 1. Contradiction.
