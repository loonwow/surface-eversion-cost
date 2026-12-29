(* Recheck of the cubic path with ordinary high-precision numerics. Self-contained. Not a rigorous bound. *)
data={{{0,0,0},{{0/1,0/1,0/1},{0/1,0/1,627305/65536},{0/1,0/1,0/1}}},
{{0,1,0},{{163493/32768,-41373/16384,0/1},{107605/32768,13357/32768,0/1},{380401/32768,-80765/65536,0/1}}},
{{0,2,0},{{0/1,0/1,-102621/65536},{0/1,0/1,-509153/32768},{0/1,0/1,18897/65536}}},
{{0,3,0},{{-89837/32768,665/2048,0/1},{303/16384,-24461/65536,0/1},{-327017/65536,-132043/65536,0/1}}},
{{1,0,0},{{41373/16384,163493/32768,0/1},{13357/32768,-107605/32768,0/1},{80765/65536,380401/32768,0/1}}},
{{1,1,0},{{0/1,0/1,-98151/32768},{0/1,0/1,0/1},{0/1,0/1,-23717/8192}}},
{{1,2,0},{{-289105/65536,-129107/32768,0/1},{-475/65536,380205/65536,0/1},{176633/32768,-203451/65536,0/1}}},
{{2,0,0},{{0/1,0/1,102621/65536},{0/1,0/1,-509153/32768},{0/1,0/1,-18897/65536}}},
{{2,1,0},{{-129107/32768,289105/65536,0/1},{-380205/65536,-475/65536,0/1},{-203451/65536,-176633/32768,0/1}}},
{{3,0,0},{{-665/2048,-89837/32768,0/1},{-24461/65536,-303/16384,0/1},{132043/65536,-327017/65536,0/1}}},
{{0,0,1},{{0/1,0/1,-163951/65536},{0/1,0/1,0/1},{0/1,0/1,-187253/32768}}},
{{0,1,1},{{-43783/32768,26055/65536,0/1},{-1024947/65536,-104475/32768,0/1},{180925/65536,-10425/16384,0/1}}},
{{0,2,1},{{0/1,0/1,178373/32768},{0/1,0/1,116527/65536},{0/1,0/1,15937/8192}}},
{{1,0,1},{{26055/65536,43783/32768,0/1},{104475/32768,-1024947/65536,0/1},{-10425/16384,-180925/65536,0/1}}},
{{1,1,1},{{0/1,0/1,0/1},{0/1,0/1,-155853/65536},{0/1,0/1,0/1}}},
{{2,0,1},{{0/1,0/1,178373/32768},{0/1,0/1,-116527/65536},{0/1,0/1,15937/8192}}}};
s3=Sqrt[3];
(* halfway shape: Psi = A/CC, polynomials in z and its conjugate w *)
dd[z_]:=z^4+2 s3 z^2-1;
p[z_]:={I(z^3-z),z^3+z,(I/2)(z^4+1)+dd[z]/2}; pb[w_]:={-I(w^3-w),w^3+w,(-I/2)(w^4+1)+dd[w]/2};
qq[z_]:=(1+2 s3 z^2-z^4)/4+(I/2)(z^4+1)+dd[z]/4; qb[w_]:=(1+2 s3 w^2-w^4)/4-(I/2)(w^4+1)+dd[w]/4;
CC[z_,w_]:=(qq[z]dd[w]+qb[w]dd[z]+2 p[z].pb[w])/4; A[z_,w_]:=(p[z]dd[w]+pb[w]dd[z])/2;
checkA=Expand[A[z,w].A[z,w]-dd[z]dd[w]CC[z,w]]===0;
(* coordinates (r,t): z=Exp[-r+I t] *)
mon=((Cos[t]/Cosh[r])^#1 (Sin[t]/Cosh[r])^#2 Tanh[r]^#3)&@@@data[[All,1]];
cf=data[[All,2]]; poly=Table[mon.cf[[All,n]],{n,3}];
jq={D[#,r],D[#,t],D[#,r,r],D[#,r,t],D[#,t,t]}&/@poly;
density[{fu_,fv_,a_,b_,d_}]:=Module[{n,g,num},
 n={fu[[2]]fv[[3]]-fu[[3]]fv[[2]],fu[[3]]fv[[1]]-fu[[1]]fv[[3]],fu[[1]]fv[[2]]-fu[[2]]fv[[1]]};
 g=Total[n^2]; num=Total[a n]Total[fv^2]-2 Total[b n]Total[fu fv]+Total[d n]Total[fu^2]; num^2/(4 g^(5/2))];
(* psi jet by the quotient rule: A, CC are polynomials in z,w; d/dr gives -(a+b), d/dt gives I(a-b) on z^a w^b *)
rules=CoefficientRules[#,{z,w}]&/@Expand/@Append[A[z,w],CC[z,w]]; ex=Union@@(Keys/@rules);
coef=N[Table[Lookup[Association[rr0],Key[#],0]&/@ex,{rr0,rules}],30]; ab=ex[[All,1]]; bb=ex[[All,2]];
mult={1+0 ab,-(ab+bb),I(ab-bb),(ab+bb)^2,-I(ab+bb)(ab-bb),-(ab-bb)^2};
chunk[rs_]:=Module[{rr,tt,P,Q,ev,g,zz,ww,zp,wp,m,F,c,x,u,v},
g=Tuples[{rs,(Range[80]-1/2)Pi/80}];{rr,tt}=N[Transpose[g],30];zz=Exp[-rr+I tt];ww=Exp[-rr-I tt];
zp=FoldList[#1 zz&,zz^0,Range[8]];wp=FoldList[#1 ww&,ww^0,Range[8]];m=Table[zp[[e[[1]]+1]] wp[[e[[2]]+1]],{e,ex}];
F=Table[(coef[[k]] mult[[j]]).m,{j,6},{k,4}];c=F[[All,4]];x=Table[F[[1,k]]/c[[1]],{k,3}];
u=Table[(F[[2,k]]-x[[k]] c[[2]])/c[[1]],{k,3}];v=Table[(F[[3,k]]-x[[k]] c[[3]])/c[[1]],{k,3}];
P={Re[u],Re[v],Re[Table[(F[[4,k]]-2 u[[k]] c[[2]]-x[[k]] c[[4]])/c[[1]],{k,3}]],Re[Table[(F[[5,k]]-u[[k]] c[[3]]-v[[k]] c[[2]]-x[[k]] c[[5]])/c[[1]],{k,3}]],Re[Table[(F[[6,k]]-2 v[[k]] c[[3]]-x[[k]] c[[6]])/c[[1]],{k,3}]]};
ev[e_]:=With[{val=N[e,30]/.{r->rr,t->tt}},If[ListQ[val],Re[val],ConstantArray[val,Length[rr]]]];Q=Map[ev,jq,{3}];
N[2 (1/20)/80,30] Table[Total[density[Table[P[[j,l]]+sv Q[[1,j,l]]+sv^2 Q[[2,j,l]]+sv^3 Q[[3,j,l]],{j,5},{l,3}]]],{sv,{0,1/2,1}}]];
rgrid=Range[-16+1/40,16,1/20];
(* run one k per call (60 s limit), then add the eight results *)
Do[res=AbsoluteTiming[chunk[rgrid[[80 k-79;;80 k]]]];Print["CHUNK ",k," ",InputForm[res]],{k,8}];
