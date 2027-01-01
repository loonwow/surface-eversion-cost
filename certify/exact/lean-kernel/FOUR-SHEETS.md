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

**A shorter way, not the one in Lean.** It uses general position and the theorem of Koschorke named above, and gives an odd number of quadruple points directly (Appendix D of the paper). *Step 1:* over the pair {x, y} take the line spanned by x - y. This line bundle λ on S has w_1(λ) = a. The vector x + y is orthogonal to x - y, because |x| = |y|, so it is a section of the complement λ^⊥ in S × R^3, and w(λ^⊥) = 1/(1 + a) = 1 + a + a². So a²[S] is the parity of the number of zeros of x + y, that is, of pairs {x, -x}; it is odd as above. *Step 2:* in the capped track the two normals at a double point span the normal plane of S, and exchanging the sheets reverses its orientation, so a = w_1(S) and a²[S] is the Euler number of S mod 2, which by Koschorke is the number of quadruple points mod 2. (Pointed out by ChatGPT in a review, 31 December 2026; checked again by Claude.)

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
