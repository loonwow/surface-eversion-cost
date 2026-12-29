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

# PART 2. The full argument (LaTeX source of the 15-page draft)

Pictures and data files named in it are not included; nothing depends on them.
Sections 4 and 5 also describe an older route and their programs, which are not in this file. For the main claim, the single falling path (4.2 and 4.3) and the straight line (4.4) are enough.

~~~~latex
\documentclass[11pt]{amsart}
\usepackage[T1]{fontenc}\usepackage{lmodern}\usepackage[margin=1in]{geometry}\usepackage{microtype,amssymb,booktabs,caption,graphicx,pgfplots,xcolor,listings}
\usepackage[colorlinks,linkcolor=blue!50!black,citecolor=blue!50!black,urlcolor=blue!50!black]{hyperref}\pgfplotsset{compat=1.17}
\newtheorem{claim}{Claim}[section]\newtheorem{lemma}[claim]{Lemma}\newtheorem{prop}[claim]{Computed proposition}\newtheorem{fact}[claim]{Published theorem}
\theoremstyle{definition}\newtheorem{defn}[claim]{Definition}\theoremstyle{remark}\newtheorem{rem}[claim]{Remark}
\newcommand{\W}{\mathcal W}\newcommand{\R}{\mathbb R}\newcommand{\C}{\mathbb C}\newcommand{\Sp}{\mathbb S^2}\newcommand{\Ps}{\Psi}\DeclareMathOperator{\re}{Re}
\lstset{basicstyle=\ttfamily\scriptsize,breaklines=true,columns=fullflexible,frame=single,rulecolor=\color{black!30}}
\title[Turning a sphere inside out below $16\pi$]{A computer-assisted argument that a sphere can be turned inside out with Willmore energy at most $16\pi$}
\author{[Author line to be decided]}
\date{29 December 2026. \textbf{Unreviewed draft.}}
\emergencystretch=3em\captionsetup[table]{skip=6pt}\begin{document}
\begin{abstract}
We give a computer-assisted argument for Kusner's $16\pi$ conjecture: there is a regular homotopy of the round sphere in $\R^3$ to the same sphere with reversed
orientation along which the Willmore energy $\int H^2\,dA$ never exceeds $16\pi$. The value $16\pi$ is reached only at a known, explicit halfway surface. From there an explicit
path of polynomial perturbations is followed down to an energy below $8\pi$, and from there a straight line leads to a round sphere. The energy bounds on the explicit path are computed
with guaranteed error bounds by separate programs. Together with the known lower bound this would make $16\pi$ the exact cost among smooth eversions.
\textbf{Status:} the argument, the programs and the checks were all produced by an AI system. No mathematician has reviewed them, and the result should not be cited as proved.
\end{abstract}
\maketitle

\section{Introduction}
Smale \cite{SmaleImm} showed that the sphere can be turned inside out through immersions. For an immersion $f\colon\Sp\to\R^3$ with principal curvatures $\kappa_1,\kappa_2$ let
\[ \W(f)=\int_{\Sp}H^2\,dA,\qquad H=\tfrac12(\kappa_1+\kappa_2), \]
so round spheres have $\W=4\pi$, the least possible value. How large must $\W$ become during an eversion? Every eversion has a moment with four sheets through one point \cite{MB,Hughes,Nowik}, and
four sheets through one point cost at least $16\pi$ \cite{LY}. Kusner conjectured in 1984 that $16\pi$ is enough; see \cite{FSKBHC} for the numerical minimax eversion, \cite{Riv} for the minmax approach, and
\cite{MBS}, where the conjecture is stated as: there exists a sphere eversion with energy at most $16\pi$ throughout.

\begin{claim}[computer-assisted, unreviewed]\label{main}
There is a continuous path $(F_t)_{t\in[-1,1]}$ of smooth immersions $\Sp\to\R^3$ from the standard embedding to its composition with the antipodal map such that $\W(F_t)\le16\pi$, with equality only at $t=0$.
\end{claim}
\begin{claim}[conditional on Claim \ref{main}]\label{sharp}
The least possible value of $\max_t\W(F_t)$ over all eversions by paths continuous in the $C^2$ topology is exactly $16\pi$.
\end{claim}

\subsection*{What is computed, what is argued by hand, what is quoted}
\begin{center}\footnotesize\begin{tabular}{p{.34\textwidth}p{.22\textwidth}p{.36\textwidth}}\toprule Step&Where&Kind\\\midrule
Halfway surface has energy $16\pi$ and is critical&\S\ref{half}&hand, with exact algebra by computer; no computed bounds\\
Leaving it downhill&Prop.\ \ref{start}&\textbf{computed} with error bounds\\
From just under $16\pi$ to below $8\pi$&Props.\ \ref{fall}, \ref{exactprop} (older route: \ref{path})&\textbf{computed} with error bounds\\
From below $8\pi$ to a round sphere&Prop.\ \ref{line}&\textbf{computed} with error bounds (new); or quoted theorem \cite{KS04}, Lemma \ref{finish}\\
The other half, and why it is an eversion&Lemmas \ref{sym}, \ref{evert}&hand, with exact algebra\\
Lower bound&\S\ref{lower}&quoted theorems, with a limit argument by hand, and an example taken from our own path or from \cite{MP}\\\bottomrule\end{tabular}\end{center}

\subsection*{What is not new} The halfway surface, its energy, the lower bound, the existence of exactly one downhill direction \cite{HMB,HKMB} and a numerical eversion \cite{FSKBHC} were known. In \cite{MBS} spheres are studied up to energy $12\pi$.
Sullivan \cite{Sul} describes the same route as ours: push off Kusner's surface downhill, flow to the round sphere, and repeat with a quarter turn. In \cite{FSKBHC,Sul} this was \emph{computed} on surfaces made of a few thousand triangles, without error bounds, and Sullivan notes that ``there's not enough theory'' to know in advance that the surface stays smooth.
What the present argument would add, if it holds, is guaranteed bounds: every surface on an explicit path is smooth and below $16\pi$, all the way to a round sphere. An AI-run literature search found no proof, disproof or rigorous computation for the range up to $16\pi$. That does not show that none exists.

\section{Definitions}
Immersions are $C^\infty$ unless stated. A \emph{regular homotopy} is a path of immersions continuous in the $C^2$ topology. All paths built below are continuous in $C^\infty$ on each piece; corners in time do no harm and can be removed by slowing to a stop.
\begin{defn} An \emph{eversion} is a regular homotopy from $\iota$ to $\iota\circ a$, where $\iota\colon\Sp\to\R^3$ is the inclusion and $a$ the antipodal map.\end{defn}
We use $z\in\C\cup\{\infty\}$ for the stereographic coordinate on $\Sp$ and $p=(x,y,\zeta)$ for the point of the sphere itself, with $x+iy=2z/(1+|z|^2)$ and $\zeta=(1-|z|^2)/(1+|z|^2)$. $K$ is the Gauss curvature.

\section{The halfway surface}\label{half}
The surface in this section is not ours. It is a version of Morin's halfway model \cite{Morin,MP,Sul}; Ap\'ery \cite{Apery} gave algebraic versions by other formulas. Bryant \cite{Bryant} classified the critical spheres of $\W$ as inverted minimal surfaces with flat ends, found a $4$-parameter family at $16\pi$, and showed that no critical sphere has energy strictly between $4\pi$ and $16\pi$.
Kusner \cite{Kusner} found among them ones with the symmetry of the halfway models of Francis and Morin, by explicit formulas \cite{Sul}, for use in eversions. The formula below is his with $p=2$: his $\Phi_p$ \cite[p.~324]{Kusner89} has the coefficient $2\sqrt{2p-1}/(p-1)=2\sqrt3$ and third component $\frac i2(z^{2p}+1)$ there.
Put $D=z^4+2\sqrt3z^2-1$, $D^*=z^4-2\sqrt3z^2-1$ and $N=\big(i(z^3-z),\,z^3+z,\,\tfrac i2(z^4+1)\big)$,
\[ X=\re\frac ND+(0,0,\tfrac12),\qquad \Ps=\frac{X}{|X|^2}. \]
\begin{lemma}\label{alg} The following identities hold exactly.
\begin{enumerate}
\item $\Phi=N/D$ satisfies $\Phi'\cdot\Phi'=0$, and $D$ has four simple zeros $z^2=-\sqrt3\pm2$, at none of which $N$ vanishes.
\item $\Ps=A/C$ with $A=\re(N\bar D)+\tfrac12|D|^2e_3$ and $C=\tfrac12|N|^2-\tfrac18\re(D^*\bar D)+\re(N_3\bar D)+\tfrac14|D|^2$.
\item $\Ps(-z)=\mathrm{diag}(-1,-1,1)\Ps(z)$, and $\Ps(\sigma z)=R\,\Ps(z)$ for $\sigma(z)=i/\bar z$ and the quarter turn $R(x_1,x_2,x_3)=(-x_2,x_1,x_3)$.
\end{enumerate}\end{lemma}
\begin{proof} (1) and the identity $N\cdot N=-\tfrac14DD^*$ are polynomial identities over $\mathbb Q(\sqrt3,i)$, expanded exactly by computer (\texttt{second/exact.py}). For (2), $|X|^2=|\re\Phi|^2+\re\Phi_3+\tfrac14$ and
$|\re\Phi|^2=\tfrac12|\Phi|^2+\tfrac12\re(\Phi\cdot\Phi)$; multiply by $|D|^2$. (3), and (2) once more in homogeneous coordinates, are identities of degree at most $8$ in each of $z,\bar z$, verified exactly at $10\times10$ values of $(z,\bar z)$ treated as independent (\texttt{exact\_start.py}).
\end{proof}
\begin{lemma}\label{regular} $C>0$ on all of $\Sp$, and $\Ps$ is a real-analytic immersion.\end{lemma}
\begin{proof} \emph{$C>0$.} Where $D=0$, $C=\frac12|N|^2>0$. Elsewhere $C=|D|^2|X|^2$, so suppose $X(z)=0$. Then $\Phi_1=ip$, $\Phi_2=iq$ with $p,q$ real, that is $z^3-z=pD$ and $z^3+z=iqD$. So $2z^3=(p+iq)D$ and $2z=-(p-iq)D$, hence $|z|^3=|z|$. If $z=0$ then $\Phi_3=-\frac i2$ and $X_3=\frac12$.
If $|z|=1$, write $z^2=\cos\theta+i\sin\theta$. Then $\Phi_3=\frac{i\cos\theta}{2(\sqrt3+i\sin\theta)}$, so
\[ X_3=\frac{\cos\theta\sin\theta}{2(3+\sin^2\theta)}+\frac12=\frac{(\cos\theta+\sin\theta)^2+2\sin^2\theta+5}{4(3+\sin^2\theta)}>0. \]
By Lemma \ref{alg}(3) the point $z=\infty$ is like $z=0$. After division by $(1+|z|^2)^4$, $A$ and $C$ are polynomials on $\Sp$, so $\Ps$ is real-analytic.

\emph{Immersion.} $D^2\,(z/D)'=-(\sqrt3z^2+1)^2$ and $D^2\,(z^3/D)'=-z^2(z^2-\sqrt3)^2$ have no common zero, so $\Phi'\ne0$ where $D\ne0$. As $\Phi'\cdot\Phi'=0$, $\re\Phi$ is then an immersion, and so is its inversion. Near a zero $z_0$ of $D$, with $\zeta=z-z_0$, $\Phi=a/\zeta+O(1)$ with $a\ne0$, $a\cdot a=0$, so $\re a$ and $\operatorname{Im}a$ are orthogonal of equal length, and
$\Ps=2|a|^{-2}\re(a\bar\zeta)+O(|\zeta|^2)$ has injective derivative at $z_0$. The point $\infty$ follows from $0$ by symmetry.\end{proof}
The programs of \S\ref{comp} find both facts again, separately.
\begin{lemma}\label{sixteen} $\W(\Ps)=16\pi$, and the first variation of $\W$ at $\Ps$ vanishes in every smooth direction.\end{lemma}
\begin{proof} By Lemma \ref{alg}(1), $X$ is a conformal minimal immersion of $\Sp$ minus four points. $\Phi$ is rational with simple poles, so there are no logarithms and the four ends are embedded and flat. For $d$ such ends Bryant \cite[(4.2)--(4.4)]{Bryant}, using a theorem of
Osserman, gives $\int(-K_X)\,dA_X=2\pi(2d-\chi(\Sp))=4\pi(d-1)$, which is $12\pi$ for $d=4$; see also Jorge and Meeks \cite{JM} and \cite{HK}. The form $(H^2-K)\,dA$ is unchanged by inversion (\cite{White}, \cite[\S1]{Bryant}), so with $\int K_\Ps\,dA=4\pi$,
\[ \W(\Ps)=\int(0-K_X)\,dA_X+4\pi=16\pi=4\pi d. \]
Away from the four ends $\Ps$ is an inverted minimal surface, so it solves $\Delta H+2H(H^2-K)=0$. The left side is continuous on $\Sp$, hence zero everywhere. This is the converse part of Bryant's Theorems E and F \cite[pp.~47--49]{Bryant}.\end{proof}
The programs enclose $\W(\Ps)$ separately, in $[15.99985,16.00026]\,\pi$ and in $16\pi\pm0.00001\pi$. All four ends go to one point, where four sheets of $\Ps$ meet.

\begin{figure}[t]\includegraphics[width=\textwidth]{shapes.png}
\caption{Surfaces $\Ps=S_0,S_1,S_2,S_3,S_4$ at the corners of the computed path. Blue is one side of the surface, orange the other. Lower row: the same surfaces with the front half cut away. Not to a common scale. $S_4$ has energy below $7.5\pi$ and is not round.}\label{fig:shapes}\end{figure}

\subsection{Why one can go down: the second-order picture}\label{second} This subsection explains the start of the path. The argument does not use it.
Push $\Ps$ along its unit normal $n$ by $\epsilon(s+t\,v_0)$, where $s$ is a uniform push and $v_0$ is an explicit function with $r^2\log r$ behaviour at the crossing point, following \cite{HMB}. Then
\begin{equation}\label{quad} \W=16\pi+\pi\epsilon^2\big(c\,s^2+16\,s\,t\big)+O(\epsilon^3),\qquad c=92.6859\ldots \end{equation}
\begin{lemma}\label{c} For any closed immersed surface the coefficient of $\epsilon^2$ in $\W(\Ps+\epsilon n)$ is
\[ \int(4H^4-5H^2K+K^2)\,dA=\tfrac14\int(\kappa_1-\kappa_2)^2(\kappa_1^2+\kappa_1\kappa_2+\kappa_2^2)\,dA\ \ge0. \]\end{lemma}
\begin{proof} $\Ps+\epsilon n$ is a parallel surface: $dA_\epsilon=(1-2\epsilon H+\epsilon^2K)\,dA$ and $H_\epsilon=(H-\epsilon K)/(1-2\epsilon H+\epsilon^2K)$. So $\W(\Ps+\epsilon n)=\int (H-\epsilon K)^2/(1-2\epsilon H+\epsilon^2K)\,dA$.
Expand to second order: $K^2-4H^2K+H^2(4H^2-K)=(4H^2-K)(H^2-K)$, and insert $H=\frac12(\kappa_1+\kappa_2)$, $K=\kappa_1\kappa_2$.\end{proof}
\begin{rem} \emph{Where 92.69 comes from, and why it is no obstacle.} By Lemma \ref{c} the number $c$ is a total of curvature over the halfway surface. It is a steepness, not an energy, and not a universal constant: it has units of $1/\text{length}^2$, so drawing the surface twice as large divides it by $4$.
It is positive because pushing every point the same distance along the normal costs energy. (This is not the same as scaling the surface, which leaves $\W$ unchanged.) But \eqref{quad} has no $t^2$ term, so its determinant is $-64<0$ \emph{whatever the value of $c$}, and there is always a mix that goes down: $s=1$, $t=-10$ gives $92.69-160<0$.
\end{rem}
\begin{lemma}\label{cint} Let $\lambda=\frac12|\Phi'|^2$ and $\kappa=-K_X\lambda=2\,(|\Phi'|^2|\Phi''|^2-|\Phi''\cdot\overline{\Phi'}|^2)/|\Phi'|^4$. Then
\[ c=\frac1\pi\int_{|z|<1}\Big(\frac{2\kappa^2|X|^4}{\lambda}+8\kappa|X|^2\Big)dx\,dy. \]\end{lemma}
\begin{proof} Let $\nu$ be the normal of $X$ and $h=X\cdot\nu$. Inversion gives $H_\Ps^2=4h^2$, $(H^2-K)_\Ps=-K_X|X|^4$ and $dA_\Ps=|X|^{-4}dA_X$. Lemma \ref{c} becomes $\pi c=\int(-K_X)(12h^2-K_X|X|^4)\,dA_X$.
Next, $\int(-K_X)|X|^2dA_X=3\int(-K_X)h^2dA_X$: with $X^\top$ the tangential part, $|\nabla h|^2=-K_X|X^\top|^2$ and $\Delta h=2K_Xh$ on a minimal surface, so $\int(-K_X)|X^\top|^2=\int|\nabla h|^2=-\int h\Delta h=2\int(-K_X)h^2$.
There is no contribution from the ends, because $|h|=|H_\Ps|/2$ is bounded there with bounded derivatives in $z$ and the boundary circles shrink. Finally $\sigma$ exchanges $|z|<1$ and $|z|>1$ and preserves the integrand by Lemma \ref{alg}(3), which gives a factor $2$.\end{proof}
\emph{Checks of the two numbers.} Lemma \ref{cint} gives $c=92.68593795456\ldots$, evaluated in Wolfram with 30-digit arithmetic and separately in Python. Lemma \ref{c} evaluated by finite differences gives $92.68594$, and an expansion in power series that uses neither formula gives $92.68593795$. For the cross term, the series gives $16.00000000$, and differentiating the first variation along parallel surfaces gives $16.000$.
These are ordinary numerical checks without error bounds.

\section{The computed path}\label{comp}
Let $Q_1,\dots,Q_4$ be the four polynomial maps $\R^3\to\R^3$ of degree at most $5$ in $p$ stored in \texttt{nodes.npz} (54 double-precision coefficients each, compatible with the half-turn of Lemma \ref{alg}(3); monomials $x^iy^j\zeta^k$ with $k\in\{0,1\}$ and $i+j+k\le5$, ordered by $k$, then $i$, then $j$), $Q_0=0$, and
$S_k=\Ps+Q_k|_{\Sp}$. The path runs through $S_0,\dots,S_4$ in straight lines, called legs $0$ to $3$. The coefficients came from numerical optimisation. How they were found plays no role.
\begin{prop}\label{start} For $0<t\le0.1875$ the surface $\Ps+tQ_1$ is an immersion with $\W<16\pi$. More precisely $\W\le16\pi-0.728\,t^2$.\end{prop}
\begin{prop}\label{path} Every surface on legs $0$ to $3$ is an immersion. For all of them except $\Ps$, $\W<16\pi$. The last surface has $\W(S_4)\le7.4964\,\pi<8\pi$.\end{prop}
\begin{table}[h]\footnotesize\begin{tabular}{lccc}\toprule Largest bound, units of $\pi$&Program 1&Program 2&Program 3\\\midrule
Method&Gauss quadrature&Taylor models&Taylor models\\
Rounding&allowance&directed, plus allowance&directed throughout\\\midrule
Leg 0, after the start&15.99893&15.99623&15.99623\\ Leg 1&15.85922&15.82522&15.82522\\ Leg 2&13.27952&13.25173&13.25173\\ Leg 3&8.49298&8.47090&8.47089\\
Last surface $S_4$&7.5272&7.49632&7.49632\\\bottomrule\end{tabular}
\caption{Bounds for whole stretches of the path, not samples. Program 1 starts leg 0 at $t=0.075$, Programs 2 and 3 at $t=0.125$; each overlaps its own start interval ($t\le0.1$, $t\le0.1875$). Figures are rounded up. The entry for Program 1 in the last row is its bound for the last stretch.}\label{tab}\end{table}
\begin{figure}[h]\begin{tikzpicture}\begin{axis}[width=.92\textwidth,height=6.2cm,xmin=0,xmax=4,ymin=6.5,ymax=17,xtick={0,1,2,3,4},xticklabels={$\Ps$,$S_1$,$S_2$,$S_3$,$S_4$},ytick={8,10,12,14,16},yticklabel={$\pgfmathprintnumber{\tick}\pi$},ylabel={bound on $\W$},legend pos=south west,legend style={font=\small},legend cell align=left]
\addplot[only marks,mark=*,mark size=.7pt,orange!90!black] table{p1.dat};\addplot[only marks,mark=*,mark size=1pt,blue!70!black] table{p3.dat};
\addplot[dashed,black,domain=0:4]{16};\addplot[dashed,black!60,domain=0:4]{8};\legend{Program 1,Program 3}\end{axis}\end{tikzpicture}
\caption{Guaranteed upper bounds, one mark per stretch. The upper line must not be crossed; the path must end below the lower one. Bumps in between do not matter for this limit; Section \ref{falling} describes a path without them.}\label{fig:plot}\end{figure}

\subsection{How a bound is guaranteed} All programs cover the sphere by small cells and the path by short time intervals, and bound the energy on cell $\times$ time interval as a whole.
\emph{Program 1} (Python) encloses the integrand on complex neighbourhoods of the cells. Gauss quadrature then has an explicit error bound, and the energy is analytic in $t$, so its Taylor coefficients follow from values on a circle with explicit aliasing and tail bounds.
\emph{Program 2} (C) was written separately, without reading Program 1. It represents every quantity by a polynomial in two surface variables and time plus a bound on the remainder, and integrates the polynomial exactly.
\emph{Program 3} is Program 2 with every polynomial coefficient replaced by an interval and every operation rounded outwards, so no allowance for rounding is assumed. It is independent of Program 2 only in its arithmetic.

Immersion is proved cell by cell. With $g=|f_u\times f_v|^2$ the programs exhibit an explicit polynomial $q$ and prove $|1-gq^2|<0.9$ on the cell (Programs 2, 3) or that $g$ stays in the right half plane on a complex neighbourhood (Program 1). Either gives $g>0$. If this fails on a cell of the smallest size, the program refuses the stretch.

\emph{Proof of Proposition \ref{start} from the computation.} Program 3 encloses, on a complex disc $|t|\le0.25$, the function $e(t)=\W(\Ps+tQ_1)$, which is analytic there. By Lemma \ref{sixteen}, $e(0)=16\pi$ and $e'(0)=0$. The computed enclosures of the higher Taylor coefficients give $(e(t)-16\pi)/t^2\le-0.728$ on $0<t\le0.1875$. \qed

\subsection{A second path, on which the energy only falls}\label{falling}
Ordinary numerics show that $\W$ is not monotone on the four legs: it climbs back by about $0.10\,\pi$ on leg $1$ and $0.39\,\pi$ on leg $2$. This does not affect Proposition \ref{path}, but a path without bumps is simpler to trust and to describe. There is one given by a single formula,
\[ P_s=\Ps+(s\,C_1+s^2C_2+s^3C_3)|_{\Sp},\qquad 0\le s\le1, \]
with three polynomial maps $C_k$ of degree at most $3$ in $p$ (\texttt{cubic.npz}; multiples of $2^{-16}$, stored exactly).
\begin{prop}\label{fall} Every $P_s$ is an immersion, $\frac{d}{ds}\W(P_s)<0$ for $0<s\le1$, and $\W(P_1)\le7.7074\,\pi$.\end{prop}
\begin{table}[h]\footnotesize\begin{tabular}{lcc}\toprule &Program 1, extended&Program 3, extended\\\midrule
Stretches covering $[0,1]$&127&34\\ Stretches refused&0&0\\ Start, by $\W(\Ps)=16\pi$, $\W'=0$&$0<s\le1/64$&$0<s\le3/256$\\ Bound for $\W(P_1)$&$7.70730\,\pi$&$7.70731\,\pi$\\\bottomrule\end{tabular}
\caption{The falling path, checked by two programs that were written separately. Both had to be extended from straight legs to cubics and from energies to slopes.}\label{tab:fall}\end{table}
\begin{figure}[h]\begin{tikzpicture}\begin{axis}[width=.92\textwidth,height=5.2cm,xmin=0,xmax=1,ymin=6.5,ymax=17,xlabel={$s$},ytick={8,10,12,14,16},yticklabel={$\pgfmathprintnumber{\tick}\pi$},ylabel={$\W(P_s)$}]
\addplot[thick,blue!70!black] table{cubic.dat};\addplot[dashed,black,domain=0:1]{16};\addplot[dashed,black!60,domain=0:1]{8};\end{axis}\end{tikzpicture}
\caption{Energy along the falling path (ordinary numerics). That it falls on every stretch is what the programs check with error bounds.}\label{fig:fall}\end{figure}
\emph{How Program 3 bounds a slope.} On a stretch with centre $m$ and half-width $h$ it uses its model on twice the width, $s=m+2h\tau$. It gives $\W=\sum_{q<8}w_q\tau^q+E(\tau)$ with intervals $w_q$ and an error $E$ that is analytic with $|E|\le e$ for $|\tau|<1$. By the Schwarz--Pick inequality $|E'(\tau)|\le e/(1-|\tau|^2)\le\frac43e$ for $|\tau|\le\frac12$, so $\frac{d\W}{d\tau}\le\max\sum q\,w_q\tau^{q-1}+\frac43e$. At the start, $w_0=16\pi$ and $w_1=0$ exactly, and $\frac1\tau\frac{d\W}{d\tau}$ is bounded instead. Program 1 differentiates its Taylor expansion in the same spirit.

\emph{Tests of the slope check.} Program 3 accepted three healthy falling stretches. It refused a healthy stretch of the old leg $2$ on which it found the slope to lie in $[1.14,1.41]\,\pi$, so this one is certain to rise. It refused all 12 paths with a hidden crease, rewritten as cubics (one of them had given no verdict after eight minutes with the usual accuracy limit, and was refused with a looser one). At 87 points the slope from ordinary numerics lay inside the computed range. Wolfram, run separately from the formulas alone, gives the same energies at 11 times and the same slopes at 10; its energies fall at every one of 200 steps, and with 30-digit arithmetic it gives $\W=15.9999999999996\,\pi$, $13.9334373\,\pi$ and $7.7072736\,\pi$ at $s=0,\frac12,1$. These are ordinary numerics. The first version of the hidden-crease test was useless because of a mistake in reading the options: it refused healthy paths too. The healthy controls exposed that, and it was corrected and repeated. The option had no effect on the runs of Table \ref{tab:fall}.

\emph{What follows the path.} Section \ref{lastline} joins $P_1$ to a round sphere by a straight line. One can also follow the Willmore flow from $P_1$, on which $\W$ never increases (Section \ref{flow}). By the end of the proof of \cite[Theorem 5.1]{KS01} the flow converges smoothly to a round sphere, so it can be run to $t=\infty$ in finite parameter time. With the mirrored half the energy then climbs from $4\pi$ to $16\pi$ and falls back to $4\pi$ without a bump. For the straight line we have bounds below $8\pi$ but not a proof that the energy falls, although ordinary numerics show it falling.


\subsection{A check in whole numbers}\label{exact}
Program 4 repeats the check of the falling path without any floating-point number in the certifying steps. It was written by a separate AI helper from the statement alone, without sight of Programs 1 to 3, and it uses another method. Its written proof is \texttt{exact/METHOD.md}.
\begin{itemize}
\item \emph{Arithmetic.} Taylor models in two surface variables whose coefficients are integers times a power of $2$; every division is rounded in a stated direction and its loss is added to the error. $\sqrt3$ enters as an integer square root and $\pi$ through Machin's formula.
\item \emph{Charts.} The sphere is cut into squares around $z=0$ and $z=\infty$ and four strips $z=i^k\rho(1+iu)$, $|u|\le1$. Here $u$ is the tangent of the angle, so sines and cosines disappear and everything is rational.
\item \emph{Time.} On $27$ overlapping complex discs $|s-c|\le r$ it encloses the surface and shows $|gq^2-1|\le\frac{63}{64}$, where $g=|f_u\times f_v|^2$ and $q$ is an explicit polynomial. So $f_s$ is an immersion for real $s$ in the disc, and $\W$ extends analytically with an explicit bound $|\W|\le B$. At $16$ real times per disc it encloses $\W$ to within about $10^{-6}$.
\item \emph{Slope.} Exact polynomial interpolation through these values, with Cauchy's estimate for the remainder, bounds $\frac{d}{ds}\W$ in rational arithmetic. At $s=0$ it uses $\W(\Ps)=16\pi$ and $\W'=0$ from Lemma \ref{sixteen}.
\end{itemize}
\begin{prop}\label{exactprop} The statement of Computed proposition \ref{fall} holds again, with $\frac1s\frac{d\W}{ds}\le-6.57$ for $0<s\le0.0202$, $\frac{d\W}{ds}\le-0.177$ for $0.0202\le s\le1$, and $7.70727354\,\pi\le\W(P_1)\le7.70727368\,\pi$.\end{prop}
A full run takes about four minutes. Two runs from scratch in different folders gave the same integers.

\emph{Review of Program 4.} A further AI helper, asked to break it, rederived each step of the written proof, read the code and found no error that affects the result. It made $26$ one-line changes to the code. In a shortened run the tests supplied with the program caught only $9$ of them; the helper wrote two more tests, and together they catch $24$. Of the other two, one is harmless, since the result is still refused, and one changes a bound by about $2^{-60}$ per cell and is hidden by a safety margin. The helper's own computation of $\W$ and its slope lay inside the bounds.

\subsection{The last stretch: a straight line to a round sphere}\label{lastline}
This ending is a later addition. It was proposed by one AI helper, and its code and output were read and rerun by a second one and once more for this text. Lean has not checked it. Put
\[ Q(p)=\tfrac{44950}{65536}\,(8x+15y,\;15x-8y,\;-17\zeta),\qquad S'_t=(1-t)\,P_1+t\,Q|_{\Sp},\quad 0\le t\le1. \]
The matrix with rows $(8,15,0)$, $(15,-8,0)$, $(0,0,-17)$ is $17$ times a rotation, because $8^2+15^2=17^2$ and its determinant is $17^3>0$. So $S'_1$ is an exactly round sphere.
\begin{prop}\label{line} Every $S'_t$, $0\le t\le1$, is an immersion, and $\W(S'_t)\le7.7073\,\pi<8\pi$.\end{prop}
\begin{table}[h]\footnotesize\begin{tabular}{lcccccccccc}\toprule $t$ up to&.1&.2&.3&.4&.5&.6&.7&.8&.9&1\\\midrule
$\W(S'_t)/\pi\le$&7.7073&7.3675&7.0068&6.5844&5.9772&5.2607&4.6754&4.3084&4.1150&4.0263\\\bottomrule\end{tabular}
\caption{Bounds for the last stretch, in ten steps.}\label{tab:line}\end{table}
This is Program 4 with four more lines, which replace the cubic path by the line, and the same interpolation step applied to $\W$ itself instead of its slope (\texttt{last-leg/}, under a minute). At $40$ times, energies from separately written code lie inside the computed ranges. With $-Q$ in place of $Q$ the program refused all ten stretches.

\section{Attempts to break the computation}\label{tests}
\begin{table}[h]\small\begin{tabular}{p{.52\textwidth}p{.42\textwidth}}\toprule Test&Result\\\midrule
Rounding: random interval operations compared with exact fractions&51\,750 of 51\,750 inside the interval. With the rounding mode set wrongly on purpose, 13\,485 or more fall outside\\[2pt]
Known answers: round sphere $4\pi$; an ellipsoid, estimate $4.88850\pi$&both enclosed by Programs 2 and 3\\[2pt]
12 paths on which the surface loses its tangent plane at one instant and one point. For two of them the energy at $t=0,\frac14,\frac12,\frac34,1$ is below $11\pi$, so sampling there would see nothing wrong&all 12 refused by Programs 1, 2 and 3\\[2pt]
Control: the first sixteenth of the paths above whose start is the round sphere, where nothing is wrong yet&accepted by all three programs. Program 1 first refused one of the eight and accepted its first half\\[2pt]
12 stretches whose estimate exceeds $16\pi$, one by only $0.04\pi$&none passed as below $16\pi$ by Programs 2 and 3: 11 bounds above $16\pi$, 1 refused\\[2pt]
28 other stretches with estimates from $7.48\pi$ to $15.99\pi$&28 bounds consistent with the estimates\\[2pt]
The same 40 stretches in Program 1&none of the 12 passed as below $16\pi$ (10 bounds above, 2 refused); the other 28 consistent\\
\bottomrule\end{tabular}\caption{Tests of the programs. ``Estimate'' means a separate floating-point computation of $\W$ on a fine grid.}\label{tab:tests}\end{table}
Four of the stretches first drawn as ``must exceed $16\pi$'' did not exceed it by the estimate. They are counted among the 28, and eight new ones were drawn.

Table \ref{tab:mut} shows what happens when one mistake at a time is planted in the code of Program 3.
\begin{table}[h]\small\begin{tabular}{p{.47\textwidth}p{.43\textwidth}}\toprule Planted mistake&Noticed by\\\midrule
none&passes all tests\\
$\sqrt3$ replaced by $1.732$&the program's own check of $\sqrt3$ (it stops). With that check also removed, the start-value test does \textbf{not} notice so small an error\\
a sign in the halfway surface&start value, steep path\\
a factor $2$ in the bending formula&start value\\
truncation error left out of products&error terms\\
one eighth of the sphere never visited&start value, sphere, ellipsoid, steep path\\
half of each time interval skipped&steep path\\
interval ends swapped in one case of the product&start value, sphere, ellipsoid, error terms, steep path, rounding test\\
rounding left at ``nearest''&the program's own start-up test (it stops)\\
immersion test ignored&hidden break with the accuracy limit switched off\\
\bottomrule\end{tabular}\caption{Planted mistakes in Program 3. ``Start value'' means that $\W(\Ps)=16\pi$ and $\W'=0$ must lie inside the enclosures; ``error terms'' compares models with tiny cells at 600 random points; ``steep path'' compares a bound with the estimates at the ends of a stretch. ``Rounding test'' is the first row of Table \ref{tab:tests}. The last mistake was missed by our first set of tests: the accuracy limit still refused the broken path. The test named in the last row was then added. With that limit switched off, only the immersion test can refuse, and it refused the five broken paths tried.}\label{tab:mut}\end{table}

\section{Completing the eversion}
Let $f_t$, $0\le t\le1$, be the path $P_s$, $0\le s\le1$, followed by $S'_t$, $0\le t\le1$. It goes from $f_0=\Ps$ to $f_1=c\,A|_{\Sp}$ with $c>0$ and a rotation $A$.
\begin{lemma}\label{sym} $g_t=R\circ f_t\circ\sigma^{-1}$ is a path of immersions with $\W(g_t)=\W(f_t)$ and $g_0=\Ps$. Moreover $R\circ P_s\circ\sigma^{-1}=P_{-s}$ for all $s$.\end{lemma}
\begin{proof} $R$ is an isometry and $\sigma$ a diffeomorphism, so energies agree. $g_0=R\circ\Ps\circ\sigma^{-1}=\Ps$ by Lemma \ref{alg}(3). On the sphere $\sigma(x,y,\zeta)=(-y,x,-\zeta)$, and $R\circ C_k\circ\sigma^{-1}=(-1)^kC_k$ for $k=1,2,3$ holds coefficient by coefficient: $x^iy^j\zeta^l$ turns into $(-1)^{j+l}x^jy^i\zeta^l$, and the $42$ stored coefficient lines match exactly.\end{proof}
So the middle of the eversion is the single formula $P_s$, $-1\le s\le1$, and there is no corner in time at the halfway surface.
\begin{lemma}\label{evert} Running $g$ backwards, then $f$ forwards, and adding paths of round spheres at the ends gives an eversion.\end{lemma}
\begin{proof} $\sigma$ is an orthogonal map of determinant $-1$. So the joined path goes from $g_1=c\,RA\sigma^{-1}|_{\Sp}=c\,B\circ a$ to $f_1=c\,A|_{\Sp}$, where $B=-RA\sigma^{-1}$ is a rotation. Scale $c$ to $1$ and turn $B$ and $A$ back to the identity through rotations. All these surfaces are round, and the extended path goes from $\iota\circ a$ to $\iota$. Reverse time.\end{proof}
Building the second half from the first by a quarter turn is not new: it is the symmetry $f_{-t}=\rho_{\pi/2}\circ f_t\circ\rho'$ of Morin's eversions \cite[\S3]{Apery} and the plan of \cite{FSKBHC,Sul}.
\begin{proof}[Derivation of Claim \ref{main}] Combine Lemma \ref{sixteen}, Propositions \ref{fall} and \ref{line}, and Lemmas \ref{sym} and \ref{evert}. The energy is $16\pi$ at $\Ps$ and smaller everywhere else.\end{proof}
Apart from Lemma \ref{sixteen}, which uses the classical formula for the total curvature, this uses no deep theorem, only the computed bounds.

\subsection{Another ending, by the Willmore flow}\label{flow} This was our first ending. It uses two deep theorems and either path, and we keep it as an independent alternative to Proposition \ref{line}.
\begin{fact}[Kuwert--Schätzle {\cite[Theorem 5.2]{KS04}}]\label{KS} If $f_0\colon\Sp\to\R^3$ is a smooth immersion with $\W(f_0)\le8\pi$, the Willmore flow starting at $f_0$ exists smoothly for all times and converges to a round sphere.\end{fact}
We checked this against the original (p.~347 of \cite{KS04}). Their energy is $\frac14\int|\mathrm{tr}\,h|^2$, which equals ours. The statement does not name the mode of convergence. Its proof reduces to \cite[Theorem 5.1]{KS01}, also read in the original: for small energy the flow ``exists smoothly for all times and converges exponentially to a round sphere''. Lemma 5.4 there gives smooth convergence of subsequences up to diffeomorphisms and translations, and Lemma 5.5 gives
exponential decay of $A^\circ$ and of all derivatives of the curvature, from which the authors conclude smooth convergence to a round sphere. The proof of \cite[Theorem 5.2]{KS04} also uses that non-round critical spheres have $\W\ge16\pi$, which is in \cite[\S5]{Bryant}. For Claim \ref{main} we use less: for some finite $T$ there are a diffeomorphism $\varphi$ and a round embedding $\rho$ with $f_T\circ\varphi$ as close to $\rho$ in $C^2$ as we like.
\begin{lemma}\label{finish} $S_4$ can be joined to $\rho\circ\psi$, with $\rho$ a round embedding and $\psi$ a diffeomorphism, through immersions with $\W<8\pi$.\end{lemma}
\begin{proof} $\W(S_4)<8\pi$ and $\W$ does not increase along the flow. Follow it to time $T$, then use $(1-s)f_T+s\,\rho\circ\varphi^{-1}$, $0\le s\le1$. Composed with $\varphi$ this is a segment in a small $C^2$ ball around $\rho$, so it consists of immersions with energy near $4\pi$. Put $\psi=\varphi^{-1}$.\end{proof}
The same proof applies to $P_1$ in place of $S_4$. With this ending the last surface is $\rho\circ\psi$, and $\psi$ need not be a rotation, so Lemma \ref{evert} needs the following longer argument. Let $f$ now denote the path of Propositions \ref{start} and \ref{path} (or \ref{fall}) followed by Lemma \ref{finish}, and $g$ its mirror image as in Lemma \ref{sym}.
\begin{proof}[Lemma \ref{evert} for this ending] The joined path goes from $R\circ\rho\circ\psi\circ\sigma^{-1}$ to $\rho\circ\psi$. Turning $R$ back to the identity through rotations extends it, through round spheres, to start at $h\circ\sigma^{-1}$, where $h=\rho\circ\psi$. Move and scale space so that the image of $\rho$ is $\Sp$ (this leaves $\W$ unchanged);
then $h=\iota\circ k$ with $k$ a diffeomorphism of $\Sp$. Compose the whole path with $k^{-1}$. It now goes from $\iota\circ\tau$ to $\iota$ with $\tau=k\sigma^{-1}k^{-1}$. Since $\sigma$ reverses orientation, so does $\tau$. So $\tau\circ a$ preserves orientation, and by Smale \cite{SmaleDiff} it is joined to the identity through diffeomorphisms $\delta_s$.
The immersions $\iota\circ\delta_s\circ a$ are round spheres joining $\iota\circ\tau$ to $\iota\circ a$. Reverse time.\end{proof}

\section{The lower bound}\label{lower}
An eversion $F$ that is smooth in $(x,t)$ and constant near $t=0$ and $t=1$ has a track $(x,t)\mapsto(F_t(x),t)$ in $\R^3\times[0,1]$, which is an immersion. Its ends are round spheres, so it can be closed by a lower and an upper hemisphere, smoothly joined and outside $\R^3\times[0,1]$, to an immersion $\hat F\colon\mathbb S^3\to\R^4$, the \emph{capped-off} eversion.
An immersion $\mathbb S^3\to\R^4$ has \emph{normal crossings} if the sheets through each multiple point are in general position.
\begin{fact}[by the argument of Hughes {\cite[Theorem 1]{Hughes}}]\label{MBf} An immersion $\mathbb S^3\to\R^4$ with normal crossings that is regularly homotopic to a capped-off eversion has an odd number of quadruple points.\end{fact}
Hughes states less than this, so we give the steps. \emph{Invariance:} make the track in $\R^4\times[0,1]$ of a regular homotopy of immersions $\mathbb S^3\to\R^4$ have normal crossings, keeping its ends. Its quadruple points form a compact $1$-manifold bounded by those of the ends, so their number mod $2$ is the same at both ends.
\emph{Additivity:} for a connected sum, move the images apart and join them by a thin tube along an arc that misses all double points; no quadruple point is created. So the number mod $2$ is a homomorphism on the group $\mathbb Z\times\mathbb Z$ of regular homotopy classes (Smale \cite{SmaleSph}). It vanishes on the class $(-2,1)$ of the reflected standard sphere, so it does not depend on the second number. It is not zero, because some capped-off eversion can be moved slightly to have normal crossings and exactly one quadruple point: Lemma \ref{ownquad} gives one, and Morin and Petit \cite{MP} describe another. So it is the first number mod $2$, which is $-1$ for every capped-off eversion \cite[Lemma 4]{Hughes}. The theorem that every eversion has a quadruple point is due to Max and Banchoff \cite{MB}; see also Nowik \cite{Nowik} and Morin \cite[Appendix]{Apery}. Hughes states it for every eversion, but his proof counts generic quadruple points.
Lemma \ref{quadlem} supplies the passage to all eversions.
\begin{fact}[Li--Yau {\cite[Theorem 6]{LY}}]\label{LYf} If an immersion of a compact surface sends $k$ distinct points to one point, then $\W\ge4\pi k$.\end{fact}
Checked against the original (p.~286). Their $H$ is the average of the principal curvatures, as here: their (5.3) reads $m^2\int|H|^2=\sum\int(\Delta X_i)^2$ with $m$ the dimension. (On p.~270 they also report Willmore's computation that $\int H^2\ge2\pi^2$ for circular tori, with equality only for the Clifford torus.)

Bryant quotes this theorem \cite[(4.5)]{Bryant} with the same $H$ as ours: his $\int(H^2-K)\,dA$ vanishes exactly for round spheres.

\begin{lemma}\label{dense} Immersions with normal crossings are dense, in the $C^1$ topology, among the smooth immersions $\mathbb S^3\to\R^4$.\end{lemma}
\begin{proof} This is standard; we give the count. By Mather's multijet transversality theorem \cite{Mather}, \cite[Thm.~II.4.13]{GG}, a dense set of maps has multijets transverse to any given countable family of submanifolds of the multijet spaces. For $s$ points, which form a space of dimension $3s$, a common image is $4(s-1)$ equations.
Dependence of the $s$ normals in $\R^4$ is $3$, $2$, $1$ further equations for $s=2,3,4$ (on finitely many strata; smaller strata have more). The totals $7$, $10$, $13$ exceed $6$, $9$, $12$, so dependent normals do not occur. For $s=5$, $16$ exceeds $15$. A map close to an immersion is an immersion.\end{proof}
\begin{lemma}\label{quadlem} Every eversion continuous in the $C^1$ topology passes through an immersion that sends four distinct points to one point.\end{lemma}
\begin{proof} \emph{Points do not merge.} Let $f$ run through a family of $C^1$ immersions of a compact manifold that is compact in the $C^1$ topology. Then $|df(v)|\ge2m|v|$ for some $m>0$, and the $df$ have a common modulus of continuity. So there is $r>0$ with $|f(x)-f(y)|\ge m\,|x-y|$ whenever $|x-y|\le r$, and the same with $m/2$ for all maps close enough to the family in $C^1$.
Hence distinct points with a common image under such a map are more than $r$ apart.

\emph{Smooth eversions.} Let $F$ be smooth in $(x,t)$ and constant near the ends. By Lemma \ref{dense} there are $G_n\to\hat F$ in $C^1$ with normal crossings. For large $n$ the segment from $\hat F$ to $G_n$ consists of immersions, so $G_n$ is regularly homotopic to $\hat F$ and has a quadruple point by Theorem \ref{MBf}. Its four preimages are more than $r$ apart, so a subsequence converges to four distinct points of $\mathbb S^3$ with one common image under $\hat F$.
Outside $\R^3\times[0,1]$ $\hat F$ is one-to-one, so the image is some $(q,t)$ with $t\in[0,1]$. All four points then have the same $t$, and $F_t$ sends four distinct points of $\Sp$ to $q$.

\emph{All eversions.} Replace $F_t$ by $F_{\tau(t)}$ with $\tau$ continuous, constant near $0$ and near $1$, and $|\tau(t)-t|\le\eta$; for small $\eta$ this is $C^1$-close to $F$, uniformly in $t$. Mollify in $\Sp$ and $t$, and near the ends interpolate linearly, by a cutoff in $t$, back to the exact ends. All this stays $C^1$-close to $F$, uniformly in $t$, hence consists of immersions.
This gives smooth eversions $F^n\to F$, constant near the ends. Each has a time $t_n$ and four distinct points with one image under $F^n_{t_n}$. The surfaces $F_t$ form a compact family, so these points are more than $r$ apart, and a convergent subsequence gives four distinct points with a common image under some $F_t$.\end{proof}
\begin{lemma}\label{ownquad} There is an immersion $\mathbb S^3\to\R^4$ with normal crossings and exactly one quadruple point that is regularly homotopic to a capped-off eversion.\end{lemma}
This lemma is a later addition, checked by AI only. It relies on the computed bounds of Section \ref{comp}. If one prefers the lower bound not to depend on them, the eversion of Morin and Petit \cite{MP} can be used instead; we have not read that paper, and it must be taken from there that the four sheets cross transversally in space-time.
\begin{proof} Take the eversion of Claim \ref{main} built in Section \ref{lastline} and Lemma \ref{evert}. Remove its corners in time, none of which is at $\Ps$, by slowing to a stop there, and cap it off. Call the result $\hat F$.

\emph{Only the halfway moment matters.} At all other times $\W<16\pi$, so no four points have a common image by Theorem \ref{LYf}.

\emph{At $\Ps$ there is only one such point.} $\Ps$ sends exactly the four zeros of $D$ to $0$. Suppose it sent four points to $q\ne0$; more than four are excluded by Theorem \ref{LYf}. Inversion about $q$ gives a surface $Y$ with four embedded ends, and as in Lemma \ref{sixteen} its energy is $\W(\Ps)-4\cdot4\pi=0$, so $Y$ is minimal.
Up to a similarity $Y$ is also the inversion of $X$ about $c=q/|q|^2$. As $X$ is minimal, the mean curvature of that inversion is $\pm2(X-c)\cdot\nu$, with $\nu$ the normal of $X$. So $(X-c)\cdot\nu\equiv0$: every ray from $c$ is tangent to $X$, so $X$ is locally a cone and $K_X=0$. This contradicts $\int K_X=-12\pi$.

\emph{The crossing is transversal in space-time.} At a zero $z_0$ of $D$ the tangent plane of $\Ps$ is spanned by the real and imaginary parts of $N(z_0)$ (proof of Lemma \ref{regular}). At $z^2=2-\sqrt3$ and $z^2=-2-\sqrt3$ this gives the unit normals
\[ n_{1,2}=\big(\pm\sqrt{2/3},\,0,\,1/\sqrt3\big),\qquad n_{3,4}=\big(0,\,\pm\sqrt{2/3},\,1/\sqrt3\big), \]
whose only linear relation is $n_1+n_2-n_3-n_4=0$. Near $s=0$ the path is $P_s$, so the sheets move with normal speeds $v_j=C_1(p_j)\cdot n_j$. Inserting the coefficients of $C_1$ gives $v_1=v_2=v$ and $v_3=v_4=-v$ with
\[ v=\frac1{65536}\Big(\frac{1129471}9+\frac{85784}{\sqrt3}\Big)=2.6706\ldots \]
The four sheets of the track have normals proportional to $(n_j,-v_j)$ in $\R^4$. They are linearly independent, since $v_1+v_2-v_3-v_4=4v\ne0$.

\emph{Normal crossings elsewhere.} By Lemma \ref{dense} choose $G$ with normal crossings as $C^1$-close to $\hat F$ as we like; then $G$ is regularly homotopic to $\hat F$. Distinct points with a common image stay a fixed distance apart (first part of the proof of Lemma \ref{quadlem}). So quadruple points of $G$ can only occur close to the one of $\hat F$, and there four transversal sheets meet in exactly one point, also after a $C^1$-small change. Hence $G$ has exactly one.
Hughes's count uses only the regular homotopy class, so $G$ serves as the example.\end{proof}
Claim \ref{sharp} follows: an eversion continuous in $C^2$ has such a moment by Lemma \ref{quadlem}, and there $\W\ge16\pi$ by Theorem \ref{LYf}. Claim \ref{main} gives the other direction.

\section{What a proof assistant has checked}\label{lean}
Three files on the argument as a whole were checked by Lean 4 \cite{Lean} (version 4.37.1, without the library Mathlib) and by its separate \texttt{leanchecker}. Eight versions with a planted error were rejected.
\begin{itemize}
\item \texttt{Halfway.lean}: the polynomial identities of Lemma \ref{alg}, with denominators cleared (nullity of $\Phi'$, simple zeros, $N\cdot N=-\frac14DD^*$, $|A|^2=|D|^2C$, both symmetries); the algebra in the proof of Lemma \ref{regular}; the algebra of Lemma \ref{c}; and the count $12+4=16$.
\item \texttt{Hughes.lean}: the parity argument after Theorem \ref{MBf}, from Smale's classification, invariance, additivity, the reflected sphere and one odd eversion as \emph{hypotheses}.
\item \texttt{Assembly.lean}: the way the steps are joined. With the symmetry of Lemma \ref{alg}(3), Propositions \ref{start} and \ref{path}, Lemma \ref{finish}, Smale's theorem and elementary facts about paths as \emph{hypotheses}, Lean derives Claim \ref{main}, including that $16\pi$ is reached only once. This is the first version of the route, with the flow at the end. With Claim \ref{main}, Lemma \ref{quadlem} and Theorem \ref{LYf} as hypotheses it derives Claim \ref{sharp}.
\end{itemize}
A second set of files (\texttt{exact/lean/}) concerns Program 4. It works in an arbitrary ordered field and uses only Lean's standard axioms. Lean accepts:
\begin{itemize}
\item that every arithmetic operation of the Taylor models, including truncation, rounding and inversion from a guess, keeps the true value enclosed;
\item the inequalities that turn these enclosures into a bound of the integrand and into $g\ne0$, also for complex $s$;
\item the last step: \emph{if} each line printed by Program 4 is true (the bounds $B$, the enclosures of $\W$, the immersion statements), and $\W(\Ps)=16\pi$, $\W'=0$, \emph{then} the slope is negative on all of $(0,1]$, $\W(P_1)\le7.71\pi$ and every $P_s$ is an immersion. Lean's kernel evaluated this on the actual output.
\end{itemize}
A third set (\texttt{exact/lean-full/}) checks the computation itself. It contains a further program for the falling path, written inside Lean, with a simpler scheme: on $27$ stretches of $[0,1]$ and about $10^5$ cells it bounds $\W''<0$ for $s\le0.06$ and $\W'<0$ after that, in whole numbers. Lean proves that whenever this program answers ``yes'', the following holds for the surfaces $P_s$ as defined in one short file from the formulas of Section \ref{half} and the coefficients of $C_1,C_2,C_3$:
\begin{itemize}
\item every $P_s$, $0\le s\le1$, is an immersion on four rectangles, which together cover the sphere up to $z\mapsto-z$ (also proved);
\item $\W$ is strictly decreasing on $[0,1]$, with $\W'<0$ on $(0,1]$, and $\W(P_1)\le7.71\pi$.
\end{itemize}
The program was run in Lean and answered ``yes'' (about 14 minutes on four cores). The running time forces the use of compiled code (\texttt{native\_decide}), so for this one step Lean's compiler is trusted as well as its kernel. Everything else uses only Lean's three standard axioms.

What this theorem assumes is written out as hypotheses: that $\sqrt3$, $t^{-5/2}$ and an integral with the usual properties exist, $\pi\ge3.14159265$, the mean value theorem, that $\W'$ and $\W''$ are the integrals of the $s$-derivatives of the integrand, and $\W'(0)=0$ (Lemma \ref{sixteen}). Two things are read on paper: that $H^2\,dA$ is the stated formula, and that $P_s$ depends only on $z$. A second AI helper compared the Lean definitions with the formulas here and found no difference that matters.

Not checked by Lean: Programs 1 to 4 as programs, the last stretch (Proposition \ref{line}), Lemma \ref{ownquad}, Propositions \ref{start} and \ref{path} (the older route, not needed if the falling path is used), all other steps of geometry or analysis, and every quoted theorem.

\section{Limitations}
\begin{itemize}
\item \textbf{No human has reviewed any part.} All argument, code and checks come from one AI system and its helpers (one of which refereed this text and Program 3 and found no fatal error), so they may share a blind spot. The four programs share the same definition of the surface and the same overall argument.
\item \textbf{Trust in software.} Program 3 relies on directed rounding in the processor and on the compiler respecting it (\texttt{gcc -frounding-math}). Program 4 avoids this but relies on the Rust compiler, Python's integers and the processor. The program inside Lean is proved correct relative to the hypotheses listed in Section \ref{lean}; Programs 1 to 4 are not formally verified. The path data are fixed by the file \texttt{nodes.npz}, whose SHA-256 is in the appendix.
\item \textbf{Papers not read in the original:} \cite{MB}, \cite{JM}, \cite{SmaleImm}, \cite{FSKBHC}, \cite{SmaleSph}, \cite{MP}, \cite{Morin}, \cite{GG}, \cite{Mather}. The argument no longer needs the first four. \cite{MP} is needed only if Lemma \ref{ownquad} is not used; \cite[\S3]{Apery} and \cite{Sul} also report that this eversion has a single quadruple point. The number and statement of the theorem of \cite{GG,Mather} we took from \cite{Movie}.
We read \cite{KS01}, \cite{Bryant}, \cite{Hughes}, \cite{Apery} (in part), \cite{Sul}, and the parts of \cite{KS04} and \cite{LY} that we use directly. The formula was compared with p.~324 of \cite{Kusner89}. \cite{Nowik}, \cite{Kusner} and most others were read through an automated reader, partly from poor scans. A person should check the exact hypotheses, first of all the use made of \cite{Hughes}.
\item \textbf{Homotopy class.} Rivière's minmax number \cite{Riv} is defined for paths homotopic to the Froissart--Morin eversion. An ordinary numerical computation of a degree suggests that our path is in that class or its mirror image, but this is not established, so nothing is claimed about that number.
\item \textbf{Weaker paths.} The lower bound is argued for paths continuous in $C^1$ and says nothing about $W^{2,2}$ paths.
\item \textbf{Novelty.} We rely on a limited literature search. Bibliographic details should be checked before any use.
\end{itemize}

\section*{Credits}
\emph{Ideas and theorems.} The question and the plan (start from a critical halfway surface and go downhill on both sides, using symmetry) are Kusner's; the plan was carried out numerically by Francis, Sullivan, Kusner, Brakke, Hartman and Chappell \cite{FSKBHC} with Brakke's Surface Evolver \cite{Brakke}. Sullivan \cite{Sul} describes the plan and notes that theory did not guarantee in advance that the descent stays smooth. Eversions through a halfway model go back to Shapiro, Phillips and Morin \cite{Sul}; Froissart simplified the one by Phillips, and deforming his led to the halfway models of the type used here \cite[p.~136]{Apery}. The classification of critical spheres is Bryant's, the explicit formulas Kusner's.
The lower bound is due to Max and Banchoff together with Li and Yau, with later proofs by Hughes and Nowik and a formal version of the original by Morin; we use the one by Hughes. The alternative descent below $8\pi$ is the theorem of Kuwert and Sch\"atzle. The downhill direction and the $r^2\log r$ variation come from Hirsch, Kusner and M\"ader-Baumdicker \cite{HMB,HKMB}. The end of the construction uses Smale \cite{SmaleDiff}, the lower bound also \cite{SmaleSph}, and the density of normal crossings uses Mather \cite{Mather}. The energy is named after Willmore \cite{Willmore}.
\emph{Methods.} Interval arithmetic \cite{Moore,Rump} and Taylor models \cite{MakBerz} are standard tools; the programs here are new implementations of them.
\emph{Software.} Python and NumPy, the GNU C compiler, Rust, Lean 4, Wolfram (for the number $c$ and a recheck of the falling path) and \LaTeX.
\emph{Who did the work.} The argument beyond the cited results, the programs, the checks and this text were produced by Claude, an AI system made by Anthropic, at the request of a person who set the direction and supplied eight of the papers. None of the people named here has seen or endorsed it.

\begin{thebibliography}{99}\small
\bibitem{Apery} F. Ap\'ery, \emph{An algebraic halfway model for the eversion of the sphere}, with an appendix by B. Morin, Tohoku Math. J. 44 (1992), 103--150.
\bibitem{Brakke} K. A. Brakke, \emph{The Surface Evolver}, Experiment. Math. 1 (1992), 141--165.
\bibitem{Bryant} R. L. Bryant, \emph{A duality theorem for Willmore surfaces}, J. Differential Geom. 20 (1984), 23--53.
\bibitem{FSKBHC} G. Francis, J. M. Sullivan, R. B. Kusner, K. A. Brakke, C. Hartman, G. Chappell, \emph{The minimax sphere eversion}, in: Visualization and Mathematics, Springer, 1997, 3--20.
\bibitem{GG} M. Golubitsky, V. Guillemin, \emph{Stable mappings and their singularities}, Graduate Texts in Mathematics 14, Springer, 1973.
\bibitem{HMB} J. Hirsch, E. Mäder-Baumdicker, \emph{On the index of Willmore spheres}, arXiv:1905.04185.
\bibitem{HKMB} J. Hirsch, R. Kusner, E. Mäder-Baumdicker, \emph{Geometry of complete minimal surfaces at infinity and the Willmore index of their inversions}, arXiv:2110.14367.
\bibitem{HK} D. Hoffman, H. Karcher, \emph{Complete embedded minimal surfaces of finite total curvature}, arXiv:math/9508213.
\bibitem{Hughes} J. F. Hughes, \emph{Another proof that every eversion of the sphere has a quadruple point}, Amer. J. Math. 107 (1985), 501--505.
\bibitem{JM} L. P. Jorge, W. H. Meeks III, \emph{The topology of complete minimal surfaces of finite total Gaussian curvature}, Topology 22 (1983), 203--221.
\bibitem{KS01} E. Kuwert, R. Schätzle, \emph{The Willmore flow with small initial energy}, J. Differential Geom. 57 (2001), 409--441.
\bibitem{KS04} E. Kuwert, R. Schätzle, \emph{Removability of point singularities of Willmore surfaces}, Ann. of Math. 160 (2004), 315--357.
\bibitem{Kusner} R. Kusner, \emph{Conformal geometry and complete minimal surfaces}, Bull. Amer. Math. Soc. 17 (1987), 291--295.
\bibitem{Kusner89} R. Kusner, \emph{Comparison surfaces for the Willmore problem}, Pacific J. Math. 138 (1989), 317--345.
\bibitem{Lean} L. de Moura, S. Ullrich, \emph{The Lean 4 theorem prover and programming language}, in: CADE 28, Springer, 2021, 625--635.
\bibitem{LY} P. Li, S.-T. Yau, \emph{A new conformal invariant and its applications to the Willmore conjecture and the first eigenvalue of compact surfaces}, Invent. Math. 69 (1982), 269--291.
\bibitem{MakBerz} K. Makino, M. Berz, \emph{Taylor models and other validated functional inclusion methods}, Int. J. Pure Appl. Math. 4 (2003), 379--456.
\bibitem{Mather} J. N. Mather, \emph{Stability of $C^\infty$ mappings. V. Transversality}, Adv. Math. 4 (1970), 301--336.
\bibitem{MBS} E. Mäder-Baumdicker, J. Seidel, \emph{The Willmore energy landscape of spheres and avoidable singularities of the Willmore flow}, arXiv:2506.23359; doi:10.1017/fms.2026.10282.
\bibitem{MB} N. Max, T. Banchoff, \emph{Every sphere eversion has a quadruple point}, in: Contributions to Analysis and Geometry, Johns Hopkins Univ. Press, 1981, 191--209.
\bibitem{Moore} R. E. Moore, \emph{Interval analysis}, Prentice-Hall, 1966.
\bibitem{Morin} B. Morin, \emph{\'Equations du retournement de la sph\`ere}, C. R. Acad. Sci. Paris S\'er. A 287 (1978), 879--882.
\bibitem{MP} B. Morin, J.-P. Petit, \emph{Le retournement de la sph\`ere}, Pour la Science 15 (1979), 34--49; reprinted in: Les progr\`es des math\'ematiques, Belin, Paris, 1980, 32--45.
\bibitem{Movie} H. Queffelec, K. Walker, \emph{Movie moves for framed foams from multijet transversality}, arXiv:2205.14947.
\bibitem{Nowik} T. Nowik, \emph{Quadruple points of regular homotopies of surfaces in 3-manifolds}, arXiv:math/9808046.
\bibitem{Riv} T. Rivière, \emph{Willmore minmax surfaces and the cost of the sphere eversion}, J. Eur. Math. Soc. 23 (2021), 349--423; arXiv:1512.08918.
\bibitem{Rump} S. M. Rump, \emph{Verification methods: rigorous results using floating-point arithmetic}, Acta Numer. 19 (2010), 287--449.
\bibitem{SmaleImm} S. Smale, \emph{A classification of immersions of the two-sphere}, Trans. Amer. Math. Soc. 90 (1959), 281--290.
\bibitem{SmaleSph} S. Smale, \emph{The classification of immersions of spheres in Euclidean spaces}, Ann. of Math. 69 (1959), 327--344.
\bibitem{SmaleDiff} S. Smale, \emph{Diffeomorphisms of the 2-sphere}, Proc. Amer. Math. Soc. 10 (1959), 621--626.
\bibitem{Sul} J. M. Sullivan, \emph{``The Optiverse'' and other sphere eversions}, in: Bridges 1999, 265--274; arXiv:math/9905020.
\bibitem{White} J. H. White, \emph{A global invariant of conformal mappings in space}, Proc. Amer. Math. Soc. 38 (1973), 162--164.
\bibitem{Willmore} T. J. Willmore, \emph{Note on embedded surfaces}, An. \c{S}ti. Univ. ``Al. I. Cuza'' Ia\c{s}i Sec\c{t}. I a Mat. 11 (1965), 493--496.
\end{thebibliography}

\appendix
\section{Code and data}
The files are in the folder \texttt{certify/} of the project repository. SHA-256 of the files that fix the statement:
\begin{lstlisting}
nodes.npz        bf6756372e4496daa012039fd17ba44fa7ef28bca104eaf3acecf3bc0b346e4c
second/nodes.txt 704eac0146953b54b42df20c122f790605ca16bbaf1ef8e2d3bf48236219325b   (same numbers in hexadecimal, used by Programs 2 and 3)
interval/w3.c    807e7a2186f61a1689a3742124175e38fbc1c0a9b4c73fee6bbe0dfc8427f4c8   (Program 3)
second/w2.c      9635ddd59b500334d5a89d1268e6d4cef1b2403ffb7a1fe41f8c8d8effc014e1   (Program 2)
falling/cubic.npz 41f82a87bd5811cb04c112ba955ba3b9f3cba9f9517da2a1da8ea896486e3e82   (the falling path)
falling/w3c.c    9ca2adb66080bda98af46ad440aa1c0e3936b30757c2925922567df42b727f22   (Program 3, extended)
exact/coeffs.txt fcbb5b59207315790b958fe1e6d231a814af45fe9a128c75c2934dab3ac67a10   (the falling path in whole numbers)
exact/src/main.rs c540eb144977a54c680f93353e96f9afe780200dba048d61d57dcd1f0ee0b63d   (Program 4)
exact/src/tm.rs   b317374940cf5d6d78077fbf22a6ae9ab0372cbad9d5d7c74f7fa0177493f9a2   (Program 4, arithmetic)
last-leg/src/main.rs cfcfdb643cbff870539d7994977e6a7cb1c896776ab2bdfcf10c279eb08ce2b9   (Program 4 for the last stretch)
last-leg/coeffs.txt  f5c6b40ae9a06194f88f2531dcfb409bfb32ce7d8fe25b4c18679ee1587e4e6c   (P_1 and Q in whole numbers)
\end{lstlisting}
\sloppy To repeat everything: \texttt{sh full.sh} (Program 1, about 20 to 30 minutes on four cores), \texttt{second/build.sh} and \texttt{second/run.sh} (Program 2, 3 minutes), \texttt{interval/build.sh} and \texttt{interval/run.sh} (Program 3, 7 minutes), \texttt{exact/run.sh} (Program 4, 4 minutes on any processor), \texttt{last-leg/run.sh} (under a minute), \texttt{exact/lean/check.sh} (4 minutes), \texttt{exact/lean-full/check.sh} (about 15 minutes on four cores). (Programs 2 and 3 need an AVX-512 processor),
\texttt{interval/check\_nodes.py} (symmetry and order of the coefficients), \texttt{interval/sabrun.py} and \texttt{interval/mutants.py} (the tests of Section \ref{tests}).

\subsection*{The interval product in Program 3} A coefficient is stored as $(-\mathrm{lo},\mathrm{hi})$, so rounding both parts upwards rounds the interval outwards.
\begin{lstlisting}[language=C]
    double al=a->l[IX(i,j)][k],ah=a->h[IX(i,j)][k]; if(al==0&&ah==0)continue;
    /* a in [-al,ah], b in [-bl,bh]. three sign cases of a; each product rounded up, then the larger is added, rounded up */
    int m=N-i-j,c=al<=0?0:ah<=0?1:2; V p=splat(c==0?ah:c==1?al:ah),q=splat(c==0?-al:c==1?-ah:al);
    for(int i2=0;i2<=m;i2++){int o=IX(i+i2,j),z=IX(i2,0),l=m-i2;
      for(int j2=0;j2<=l;j2++){V BL=bl[k][z+j2],BH=bh[k][z+j2];
        if(c==0){oh[o+j2]+=VM(p*BH,q*BH);ol[o+j2]+=VM(p*BL,q*BL);}
        else if(c==1){oh[o+j2]+=VM(p*BL,q*BL);ol[o+j2]+=VM(p*BH,q*BH);}
        else{oh[o+j2]+=VM(p*BH,q*BL);ol[o+j2]+=VM(p*BL,q*BH);}}}}
\end{lstlisting}
\end{document}
~~~~

# PART 3. Why the program's "certified" implies the claim (METHOD.md)

## Why "ALL CLAIMS CERTIFIED" implies (I), (M), (E)

Files: `src/tm.rs` (Taylor models), `src/main.rs` (geometry), `assemble.py` (last step, `int`/`Fraction`).
`plan.py` (floats) only proposes `jobs.txt`, `plan.txt`; nothing it says is believed.
Write F(s;.) = H^2 dA for the integrand and W(s)=W(P_s). The idea: do not carry s in the Taylor models.
Enclose W at finitely many rational s, bound |W| on complex discs in s (this also gives immersion), and
turn values + bound into a bound of W' by interpolation with an explicit error.

### A. Arithmetic (`tm.rs`)
A1. A model T is an integer polynomial c, scale s, error e: |f - 2^-s sum c_ij u^i v^j| <= e 2^-s on [-1,1]^2.
Invariant (I0): |c|<=2^55, 0<=e<=2^55, at most 120 coefficients (total degree <=14).
A2. `norm` shifts an i128 result right by k so that everything is <=2^54. Each floor loses <1 unit; as |u|,|v|<=1 the
sum of the losses is <= number of coefficients, and floor(e) loses <1. So e' = floor(e/2^k)+1+nc is valid, and (I0) holds.
A3. `mul`: kept coefficients are sums of <=120 products <=2^110 (<2^117). With Na, Nb the coefficient sums (<2^62),
|fg-AB| <= Na eb+Nb ea+ea eb, and the terms above the degree cap are at most the sum over p+q>n of (row sum p)(row sum q)
<= Na Nb<2^124. All fits in i128. This loop is the only wrapping one; +,-,* elsewhere have overflow checks on (panic, never wrap; bits lost by << or by `as` casts are not seen by these checks, and each such place was checked by hand, see REVIEW.md;
a panic loses the job and the assembler then refuses).
A4. `addsub`: alignment by an exact left shift <=64 (<2^120), or by floors, each counted with 1. `scale`: exact factor k 2^-j, |k|<=2^40.
A5. sup|f| <= (sum|c|+e)2^-s. `shift_up`, `shift_dn` round outward, or return None (= no proof on this cell).
A6. `inverse`: q is any polynomial. If d>=sup|1-fq| and d<1/4, then f has no zero and |1/f-q| = |q||t/(1-t)| <= |q| d/(1-d), t=1-fq. This is added to e.
A7. sqrt3: r=floor(2^50 sqrt3), checked by r^2<=3*2^100<(r+1)^2 in `isqrt`; the model has error 1 unit.

### B. Geometry (`main.rs`)
B1. *Homogeneous form.* z=a/b. Multiplying N, D, D* by b^4 gives the forms i(a^3b-ab^3), a^3b+ab^3, (i/2)(a^4+b^4), a^4+-2sqrt3 a^2b^2-b^4.
A and C are both multiplied by |b|^8, so Psi=A/C is computed from (a,b), z=infinity (b=0) included.
p=(2Re a conj b, 2Im a conj b, |b|^2-|a|^2)/(|a|^2+|b|^2).
B2. *Exact partition of half the sphere.* The four closed pieces are
Z: z=x+iy, 0<=x<=1/2, |y|<=1/2;  Wc: the same half square for w=1/z;
S0, S1: z=i^k q/(1-it), q=2m+(1-m)(1+t^2)/2, 0<=m<=1, |t|<=1, k=0,1.
Since 1/(1-it)=(1+it)/(1+t^2), z=i^k rho(1+it), rho=q/(1+t^2). For fixed t, rho increases strictly from 1/2 (m=0) to 2/(1+t^2) (m=1),
dq/dm=(3-t^2)/2>0, so (m,t)->z is a diffeomorphism onto its image. Every z!=0 lies in exactly one (up to rays) of the four sectors
{i^k rho(1+it): rho>0,|t|<=1}, k=0..3. In sector 0, |z|_inf=rho, so rho<=1/2 is the part of the square |z|_inf<=1/2; and 1/z=(1-it)/(rho(1+t^2)),
|1/z|_inf=1/(rho(1+t^2)), so rho>=2/(1+t^2) is the part of |w|_inf<=1/2. Same for the other k. Hence the sphere is
{|z|_inf<=1/2} u {|w|_inf<=1/2} u S0..S3, overlapping only in curves. z->-z swaps S0,S2 and S1,S3, and the two halves x>=0, x<=0
of each square (w->-w). So the four pieces and their images under z->-z tile the sphere.
B3. *Symmetry used:* only z->-z. D, D*, N3 are even and N1, N2 odd in z, so A1,A2 are odd, A3, C even: Psi(-z)=diag(-1,-1,1)Psi(z).
For C1..C3 the same parity (in i+j) is asserted on the integer data at start. So F(-z)=F(z), and W is twice the integral over the half. The symmetry
with i/conj z is not used.
B4. *Cells.* Each piece is an axis box; cells arise by exact halving (centre x/2^k, half width 2^-k), so leaves tile the boxes. The program returns
a value only if every leaf was accepted; otherwise "REFUSED".
B5. *Derivatives.* a, b are polynomials in the chart coordinates with exact jets (value, 2 first, 3 second derivatives). `J::mul` is Leibniz, `jdiv` solves
(PC)=A, (PC)_x=A_x, ... for P. Every entry is a model of the true derivative (models are never differentiated).
Division uses A6 on C and |a|^2+|b|^2: hence C!=0 and Psi is smooth on every cell, also at infinity.
B6. *Integrand.* n=Px x Py, g=|n|^2, M=E(Pyy.n)-2F(Pxy.n)+G(Pxx.n), F=M^2/(4 g^(5/2)) dxdy (from H=M/(2 g^(3/2)), dA=g^(1/2) dxdy; independent of the
parametrisation and orientation).
B7. *Value at a real node s* (`node`). p is any error-free polynomial with p(0,0)>0; t=1-g p^2, |t|<=d<1/4 is verified. So g>0 and p has no zero, p>0, and
g^(-5/2)=p^5(1-t)^(-5/2). F0=(M p^2)^2 p>=0 is a model; F=F0(1-t)^(-5/2)/4. With k=(1-d)^-3-1: (1-d)^(-5/2)-1<=k and 1-(1+d)^(-5/2)<=5d/2<=k.
So the integral of F is that of F0/4 up to a relative error k. The polynomial is integrated exactly (4/((i+1)(j+1)) for i,j even, else 0) with floor/ceil, +-4e, times
the half widths. Sums over cells, times 2, are the printed lo,hi (units 2^-60).
B8. *Disc bound* (`disc`). For complex s=c+x, |x|<=r: P=sum x^k Q_k (k<=3) exactly, so n, g, M are polynomials in x with coefficient functions g_k (k<=12), M_k (k<=15) of (u,v),
enclosed by models. With p~g_0^(-1/2), d0>=sup|1-g_0p^2|, G=d0+sum_{k>=1} sup|g_k p^2| r^k: |g p^2-1|<=G, and G<=63/64 is required.
So g!=0 on the closed disc, Re(g p^2)>0, and g^(-5/2):=p^5(g p^2)^(-5/2) (principal branch) is analytic in x and equals the positive root for real x. Moreover
4|F| <= (sum sup|M_k p^3| r^k)^2 * (1/p) * (1-G)^(-5/2), 1/p = p g_0/(g_0p^2) <= sup|p g_0|/(1-d0). Times the area gives the cell bound; summed and doubled: B.
B9. Consequences for each accepted disc: (a) for real s in [c-r,c+r], g>0 everywhere, i.e. P_s is an immersion (B2: charts are diffeomorphisms; z->-z covers the rest);
(b) W extends analytically to |s-c|<r, with |W|<=B (finite sum of integrals over compact cells of functions continuous in all variables and analytic in s).

### C. From values to slopes (`assemble.py`, exact rationals)
C1. Disc (c,r,B), 0<h<r, q=h/r, x=(s-c)/h, f(x)=W(c+hx)=sum a_k x^k, |a_k|<=B q^k (Cauchy). Nodes x_i in [-1,1], n of them, values W(s_i) in [lo_i,hi_i]
(mid m_i, radius e_i). I = polynomial interpolation at the x_i, l_i the Lagrange basis (exact rational coefficients). Polynomials of degree<n are reproduced, so on [-1,1]
f' = sum_i f(x_i) l_i' + sum_{k>=n} a_k (x^k - I x^k)'.
C2. [-1,1] is cut in 32 intervals J. On J a polynomial is re-expanded about the midpoint x0: value plus sum|coef| d^j. So on J
f' <= sup_J sum m_i l_i' + sum e_i sup_J|l_i'| + B T_J,  T_J = sum_{n<=k<=60} q^k sup_J|(x^k-I x^k)'| + sum_{k>60} q^k(k+2+Lam_J), Lam_J=sum_i sup_J|l_i'|,
because |x_i|<=1. The last sum is q^61((Lam+63)/(1-q)+q/(1-q)^2). Rounding (`up`) is upward. W'=f'/h. Interpolation of f (convergence): the k-sum converges absolutely as q<1.
C3. Disc at c=0. Given: W(0)=16pi, W'(0)=0. So W=16pi+s^2 V(s), V=sum a_{k+2}s^k analytic, coefficients at x=s/h bounded by (B/r^2)q^k. Nodes s_i!=0 give
V(s_i) in [(lo-16pi_hi)/s_i^2,(hi-16pi_lo)/s_i^2]. For s in (0,h]: W'(s)/s = 2V+sV'(s) = (2V+x dV/dx). The same estimate with the operator L p=2p+x p' (|L x^k|<=k+2), on J in [0,1].
C4. pi: Machin's formula; partial sums of the alternating atan series enclose.
C5. (M) is printed only if each planned interval has bound <0 and the intervals, sorted, cover [0,1] without a gap (0 itself by the c=0 disc, which gives W'<0 on (0,h]).
(I) only if the discs' real intervals [c-r,c+r] cover [0,1]. (E) only if the upper bound of W at the node s=1 is <=7.71 pi_lo. QED

### Trusted base
SPEC.md and coeffs.txt; the given facts W(P_0)=16pi, W'(0)=0 (used only in C3); this proof; rustc/LLVM and CPython's integers; the CPU; that `out/main.txt` was written by `cert`.
No float is used in `src/` or `assemble.py`. Not trusted: `plan.py`, the polynomial guesses, the splitting rule, degrees and tolerances.

# PART 4. What the program printed when we ran it

~~~~text
[0.00000,0.02021] sup W'/s<=-6.5701 < 0: True
[0.02021,0.05466] sup W'<=-0.1773 < 0: True
[0.05466,0.08780] sup W'<=-0.5260 < 0: True
[0.08780,0.11771] sup W'<=-0.8386 < 0: True
[0.11771,0.14542] sup W'<=-0.9931 < 0: True
[0.14542,0.17396] sup W'<=-1.6673 < 0: True
[0.17396,0.20154] sup W'<=-5.2549 < 0: True
[0.20154,0.23124] sup W'<=-6.5468 < 0: True
[0.23124,0.25858] sup W'<=-9.9907 < 0: True
[0.25858,0.28565] sup W'<=-4.1768 < 0: True
[0.28565,0.31278] sup W'<=-1.9530 < 0: True
[0.31278,0.34046] sup W'<=-1.9191 < 0: True
[0.34046,0.36899] sup W'<=-8.4823 < 0: True
[0.36899,0.40156] sup W'<=-14.6582 < 0: True
[0.40156,0.43631] sup W'<=-25.1499 < 0: True
[0.43631,0.47361] sup W'<=-29.8256 < 0: True
[0.47361,0.51371] sup W'<=-27.8885 < 0: True
[0.51371,0.55665] sup W'<=-26.3736 < 0: True
[0.55665,0.60261] sup W'<=-26.2689 < 0: True
[0.60261,0.65091] sup W'<=-26.6645 < 0: True
[0.65091,0.70151] sup W'<=-28.8695 < 0: True
[0.70151,0.75522] sup W'<=-32.5381 < 0: True
[0.75522,0.81263] sup W'<=-36.7507 < 0: True
[0.81263,0.86808] sup W'<=-41.7893 < 0: True
[0.86808,0.92417] sup W'<=-41.6828 < 0: True
[0.92417,0.98301] sup W'<=-21.9035 < 0: True
[0.97515,1.02486] sup W'<=-4.6341 < 0: True
(I) immersion for all s in [0,1]: CERTIFIED
(M) W'(s)<0 for all s in (0,1]: CERTIFIED
    W(P_1) in pi*[7.70727354,7.70727368] (outward up to last digit)
(E) W(P_1)<=7.71 pi: CERTIFIED
ALL CLAIMS CERTIFIED
~~~~

# PART 5. The program

The unpacking step in Part 1 writes each block below to a file with the name shown.

<!-- FILE SPEC.md -->
~~~~text
# What must be certified (pure statement, no method)
All data are exact. z=x+iy is the stereographic coordinate on the unit sphere S^2 (z=infinity included);
sphere point p=(X,Y,Z)=(2x,2y,1-|z|^2)/(1+|z|^2).
D = z^4 + 2*sqrt3*z^2 - 1,  D* = z^4 - 2*sqrt3*z^2 - 1,  N = ( i(z^3-z), z^3+z, (i/2)(z^4+1) ).
A = Re(N * conj D) + (1/2)|D|^2 e_3   (vector in R^3, conj D multiplies each component)
C = (1/2)|N|^2 - (1/8) Re(D* conj D) + Re(N_3 conj D) + (1/4)|D|^2      (|N|^2 = sum |N_j|^2)
Psi = A/C  (the halfway surface; known: C>0, smooth at infinity, Willmore energy exactly 16*pi, critical point).
C1, C2, C3 : polynomial maps R^3->R^3, evaluated at p. coeffs.txt lines "k i j l a b c" mean:
   (a,b,c)/65536 * X^i Y^j Z^l is a term of C_k, k=1,2,3 (first column).
Surface: P_s = Psi + s*C1(p) + s^2*C2(p) + s^3*C3(p),  0<=s<=1.
Energy: W(P) = integral over S^2 of H^2 dA, H = AVERAGE of the principal curvatures (round sphere has W=4*pi).
Symmetry: P_s(-z)=diag(-1,-1,1)P_s(z), so half the sphere suffices. (Also Psi(i/conj z)=R Psi(z), R(x1,x2,x3)=(-x2,x1,x3); check whether you use it.)
CLAIMS
 (I) P_s is an immersion for every s in [0,1].
 (M) d/ds W(P_s) < 0 for every s in (0,1]. You may use W(P_0)=16*pi exactly and W'(0)=0 exactly.
 (E) W(P_1) <= 7.71*pi.
 Weaker fallback for (M): W(P_s) < 16*pi for every s in (0,1].
Sample values from ordinary numerics, for debugging only: W/pi = 16, 13.93343728, 7.70727361 at s=0, 1/2, 1; slope near s = .31 is only about -0.9*pi.
~~~~

<!-- FILE coeffs.txt -->
~~~~text
1 0 1 0 326986 -165492 0
1 0 2 0 0 0 -102621
1 0 3 0 -179674 21280 0
1 1 0 0 165492 326986 0
1 1 1 0 0 0 -196302
1 1 2 0 -289105 -258214 0
1 2 0 0 0 0 102621
1 2 1 0 -258214 289105 0
1 3 0 0 -21280 -179674 0
1 0 0 1 0 0 -163951
1 0 1 1 -87566 26055 0
1 0 2 1 0 0 356746
1 1 0 1 26055 87566 0
1 2 0 1 0 0 356746
2 0 0 0 0 0 627305
2 0 1 0 215210 26714 0
2 0 2 0 0 0 -1018306
2 0 3 0 1212 -24461 0
2 1 0 0 26714 -215210 0
2 1 2 0 -475 380205 0
2 2 0 0 0 0 -1018306
2 2 1 0 -380205 -475 0
2 3 0 0 -24461 -1212 0
2 0 1 1 -1024947 -208950 0
2 0 2 1 0 0 116527
2 1 0 1 208950 -1024947 0
2 1 1 1 0 0 -155853
2 2 0 1 0 0 -116527
3 0 1 0 760802 -80765 0
3 0 2 0 0 0 18897
3 0 3 0 -327017 -132043 0
3 1 0 0 80765 760802 0
3 1 1 0 0 0 -189736
3 1 2 0 353266 -203451 0
3 2 0 0 0 0 -18897
3 2 1 0 -203451 -353266 0
3 3 0 0 132043 -327017 0
3 0 0 1 0 0 -374506
3 0 1 1 180925 -41700 0
3 0 2 1 0 0 127496
3 1 0 1 -41700 -180925 0
3 2 0 1 0 0 127496
~~~~

<!-- FILE ref_numeric.py -->
~~~~text
import os; os.chdir(os.path.dirname(os.path.abspath(__file__)))
# ordinary-numerics reference, from SPEC.md only (jets by complex-free automatic differentiation in x,y). NOT rigorous.
import numpy as np, sys
L=[list(map(int,l.split())) for l in open('coeffs.txt')]
class J: # second-order jet: v,x,y,xx,xy,yy
    def __init__(s,*c): s.c=c
    def __add__(a,b): b=b if isinstance(b,J) else con(b); return J(*[p+q for p,q in zip(a.c,b.c)])
    __radd__=__add__
    def __neg__(a): return J(*[-p for p in a.c])
    def __sub__(a,b): return a+(-b)
    def __mul__(a,b):
        if not isinstance(b,J): return J(*[p*b for p in a.c])
        v,x,y,xx,xy,yy=a.c;V,X,Y,XX,XY,YY=b.c
        return J(v*V,x*V+v*X,y*V+v*Y,xx*V+2*x*X+v*XX,xy*V+x*Y+y*X+v*XY,yy*V+2*y*Y+v*YY)
    __rmul__=__mul__
    def inv(a):
        v,x,y,xx,xy,yy=a.c;i=1/v
        return J(i,-x*i*i,-y*i*i,2*x*x*i**3-xx*i*i,2*x*y*i**3-xy*i*i,2*y*y*i**3-yy*i*i)
def con(b): return J(b,0,0,0,0,0)
r3=3**.5
def cm(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def ca(a,b,s=1.): return (a[0]+b[0]*s,a[1]+b[1]*s)
def cs(a,s): return (a[0]*s,a[1]*s)
def ci(a): return (-a[1],a[0])
def surf(X,Y,s,inv):
    z=(X,Y); one=(con(1.),con(0.)); p=[one]
    for _ in range(4): p.append(cm(p[-1],z))
    if inv: # z -> 1/z, everything multiplied by z^4
        p=p[::-1]
    D=ca(ca(p[4],p[2],2*r3),p[0],-1);Ds=ca(ca(p[4],p[2],-2*r3),p[0],-1)
    N=[ci(ca(p[3],p[1],-1)),ca(p[3],p[1]),cs(ci(ca(p[4],p[0])),.5)]
    re=lambda a,b:a[0]*b[0]+a[1]*b[1]
    DD=re(D,D);A=[re(n,D) for n in N];A[2]=A[2]+DD*.5
    C=(re(N[0],N[0])+re(N[1],N[1])+re(N[2],N[2]))*.5-re(Ds,D)*.125+re(N[2],D)+DD*.25
    iC=C.inv();o=[a*iC for a in A]
    q=(con(1.)+X*X+Y*Y).inv();P=[2*(X*q),2*(Y*q)*(-1 if inv else 1),(con(1.)-X*X-Y*Y)*q*(-1 if inv else 1)]
    for k,i,j,l,a,b,c in L:
        t=con(s**k/65536)
        for f,e in zip(P,(i,j,l)):
            for _ in range(e): t=t*f
        for d,u in enumerate((a,b,c)): 
            if u: o[d]=o[d]+t*float(u)
    return o
def W(s,nr=200,m=256):
    g,w=np.polynomial.legendre.leggauss(nr);r=(g+1)/2;th=np.arange(m)*2*np.pi/m;tot=0;mg=9e9
    R,T=np.meshgrid(r,th,indexing='ij');x,y=R*np.cos(T),R*np.sin(T);z=0*x
    for inv in (0,1):
        o=surf(J(x,z+1,z,z,z,z),J(y,z,z+1,z,z,z),s,inv)
        d=[np.array([c.c[i]+z for c in o]) for i in range(6)];_,fx,fy,fxx,fxy,fyy=d
        E,F,G=(fx*fx).sum(0),(fx*fy).sum(0),(fy*fy).sum(0);n=np.cross(fx,fy,axis=0);g2=(n*n).sum(0)
        M=G*(fxx*n).sum(0)-2*F*(fxy*n).sum(0)+E*(fyy*n).sum(0)
        tot+=(M*M/4/g2**2.5*R*w[:,None]/2).sum()*2*np.pi/m;mg=min(mg,g2.min())
    return tot/np.pi,mg
if __name__=='__main__':
    for s in map(float,sys.argv[1:] or ['0','.5','1']): print(s,*W(s))
~~~~

<!-- FILE src/tm.rs -->
~~~~text
// Integer Taylor models in two variables u,v in [-1,1].  No floating point anywhere.
// A model T means:  | f(u,v) - 2^-s * sum c[idx(d,j)] u^(d-j) v^j | <= e * 2^-s   on [-1,1]^2.
// INVARIANT (I0): |c|<=2^55, 0<=e<=2^55, coefficients of total degree > deg are 0, deg<=NMAX.
pub const NMAX: usize = 14;
pub const NC: usize = 120;
const ROW: [usize; 16] = [0,1,3,6,10,15,21,28,36,45,55,66,78,91,105,120];
#[inline(always)] pub fn row(d: usize) -> usize { ROW[d] }
#[derive(Clone)]
pub struct T { pub c: [i64; NC], pub e: i64, pub s: i32, pub deg: usize }

fn blen(m: u128) -> i32 { 128 - m.leading_zeros() as i32 }
/// acc (scale s, error e>=0, all < 2^126 in size) -> T satisfying I0, outward rounding into e.
fn norm(acc: &[i128; NC], e: i128, s: i32, deg: usize) -> T {
    let nc = ROW[deg + 1];
    assert!(e >= 0 && e < 1i128 << 126);
    let mut m: u128 = e as u128;
    for x in &acc[..nc] { m |= x.unsigned_abs(); }
    assert!(m < 1u128 << 126);
    let mut t = T { c: [0; NC], e: 0, s, deg };
    if m == 0 { t.s = 0; t.deg = 0; return t; }
    let k = (blen(m) - 54).max(0);
    for i in 0..nc { t.c[i] = (acc[i] >> k) as i64; }       // floor, |.|<=2^54
    t.e = (e >> k) as i64 + if k > 0 { 1 + nc as i64 } else { 0 };
    t.s = s.checked_sub(k).unwrap();
    t
}
impl T {
    pub fn zero() -> T { T { c: [0; NC], e: 0, s: 0, deg: 0 } }
    /// exact dyadic constant n*2^-s
    pub fn cst(n: i64, s: i32) -> T { assert!(n.unsigned_abs() <= 1 << 55); let mut t = T::zero(); t.c[0] = n; t.s = s; t }
    /// exact affine function (n + h*u) or (n + h*v), times 2^-s
    pub fn affine(n: i64, h: i64, s: i32, var: usize) -> T {
        assert!(n.unsigned_abs() <= 1 << 55 && h.unsigned_abs() <= 1 << 55);
        let mut t = T::cst(n, s); t.c[1 + var] = h; t.deg = 1; t }
    pub fn is_zero(&self) -> bool { self.e == 0 && self.c[..ROW[self.deg + 1]].iter().all(|x| *x == 0) }
    /// sum |c|   (<= 120*2^55 < 2^62)
    pub fn abs(&self) -> i128 { self.c[..ROW[self.deg + 1]].iter().map(|x| x.unsigned_abs() as i128).sum() }
    /// sup |f| <= sup()*2^-s
    pub fn sup(&self) -> i128 { self.abs() + self.e as i128 }
    fn rows(&self) -> [i128; NMAX + 1] {
        let mut r = [0; NMAX + 1];
        for d in 0..=self.deg { r[d] = self.c[ROW[d]..ROW[d + 1]].iter().map(|x| x.unsigned_abs() as i128).sum(); }
        r }
    pub fn mul(&self, b: &T, n: usize) -> T {
        let a = self;
        if a.is_zero() || b.is_zero() { return T::zero(); }
        let mut acc = [0i128; NC];
        // each acc entry is a sum of at most 120 products of size <=2^110: < 2^117, no overflow
        let dm = n.min(a.deg + b.deg);
        for p in 0..=a.deg.min(n) {
            let ra = &a.c[ROW[p]..ROW[p + 1]];
            for q in 0..=b.deg.min(n - p) {
                let rb = &b.c[ROW[q]..ROW[q + 1]];
                let ro = &mut acc[ROW[p + q]..ROW[p + q + 1]];
                for (i, x) in ra.iter().enumerate() {
                    let x = *x as i128;
                    for (o, y) in ro[i..i + q + 1].iter_mut().zip(rb) { *o = o.wrapping_add(x.wrapping_mul(*y as i128)); }
                }
            }
        }
        let (ra, rb) = (a.rows(), b.rows());
        let na: i128 = ra.iter().sum(); let nb: i128 = rb.iter().sum();
        let (ea, eb) = (a.e as i128, b.e as i128);
        let mut e = na * eb + nb * ea + ea * eb;            // < 2^119
        for p in 0..=a.deg { for q in (n + 1).saturating_sub(p)..=b.deg { e += ra[p] * rb[q]; } }  // total <= na*nb < 2^124
        norm(&acc, e, a.s.checked_add(b.s).unwrap(), dm)
    }
    pub fn add(&self, b: &T) -> T { self.addsub(b, false) }
    pub fn sub(&self, b: &T) -> T { self.addsub(b, true) }
    fn addsub(&self, b: &T, neg: bool) -> T {
        if b.is_zero() { return self.clone(); }
        if self.is_zero() { return if neg { b.neg() } else { b.clone() }; }
        // common scale s: the finer of the two, but at most 64 above the coarser
        let s = self.s.max(b.s).min(self.s.min(b.s) + 64);
        let deg = self.deg.max(b.deg);
        let mut acc = [0i128; NC]; let mut e = 0i128;
        for (t, neg) in [(self, false), (b, neg)] {
            let nc = ROW[t.deg + 1];
            if t.s <= s { let k = s - t.s;                       // exact shift left by k<=64: < 2^119
                for i in 0..nc { let x = (t.c[i] as i128) << k; if neg { acc[i] -= x } else { acc[i] += x } }
                e += (t.e as i128) << k;
            } else { let k = (t.s - s).min(63);                  // floor, error <=1 each
                for i in 0..nc { let x = (t.c[i] >> k) as i128; if neg { acc[i] -= x } else { acc[i] += x } }
                e += (t.e >> k) as i128 + 1 + nc as i128;
            }
        }
        norm(&acc, e, s, deg)
    }
    pub fn neg(&self) -> T { let mut t = self.clone(); for x in &mut t.c { *x = -*x; } t }
    /// exact factor k*2^-j
    pub fn scale(&self, k: i64, j: i32) -> T {
        assert!(k.unsigned_abs() <= 1 << 40);
        if k == 0 { return T::zero(); }
        let mut acc = [0i128; NC];
        for i in 0..ROW[self.deg + 1] { acc[i] = self.c[i] as i128 * k as i128; }
        norm(&acc, self.e as i128 * k.unsigned_abs() as i128, self.s + j, self.deg)
    }
    /// enlarge the error by x*2^-sx (x>=0), rounding up
    pub fn widen(&self, x: i128, sx: i32) -> T {
        let mut z = T::zero(); z.s = sx; let k = (blen(x as u128) - 54).max(0);
        z.e = (x >> k) as i64 + if k > 0 { 1 } else { 0 }; z.s = sx - k;
        if x == 0 { self.clone() } else { self.add(&z) } }
    /// sup|f| <= result * 2^-q ; None if it does not fit in 100 bits
    pub fn sup_q(&self, q: i32) -> Option<i128> { shift_up(self.sup(), q - self.s) }
}
/// ceil(x*2^k), x>=0
pub fn shift_up(x: i128, k: i32) -> Option<i128> {
    assert!(x >= 0);
    if x == 0 { return Some(0); }
    if k >= 0 { if blen(x as u128) + k > 100 { None } else { Some(x << k) } }
    else if -k > 126 { Some(1) } else { Some((x >> -k) + 1) }
}
/// floor(x*2^k), any sign
pub fn shift_dn(x: i128, k: i32) -> Option<i128> {
    if k >= 0 { if x != 0 && blen(x.unsigned_abs()) + k > 100 { None } else if x == 0 { Some(0) } else { Some(x << k) } }
    else { Some(x >> (-k).min(127)) }
}
pub fn isqrt(n: u128) -> u128 { // floor sqrt, verified
    if n == 0 { return 0; }
    let mut x = 1u128 << ((blen(n) + 1) / 2).min(63);
    loop { let y = (x + n / x) / 2; if y >= x { break; } x = y; }
    assert!(x * x <= n && (x + 1) * (x + 1) > n); x
}
// ---- untrusted guesses (integers too): result has e=0 and is an exact polynomial, checked by the caller ----
fn strip(mut t: T) -> T { t.e = 0; t }
fn cut(t: &T, d: usize) -> T { let mut r = t.clone(); if d < r.deg { for x in &mut r.c[ROW[d + 1]..] { *x = 0; } r.deg = d; } r.e = 0; r }
/// polynomial q ~ 1/f
pub fn guess_inv(f: &T, n: usize) -> Option<T> {
    let c = f.c[0]; if c == 0 { return None; }
    let mut q = T::cst(((1i128 << 100) / c as i128).clamp(-(1 << 54), 1 << 54) as i64, 100 - f.s);
    if c.unsigned_abs() < 1 << 46 { q = T::cst(((1i128 << 54) / c as i128) as i64, 54 - f.s); }
    let two = T::cst(2, 0); let mut d = 1;
    loop { let g = cut(f, d);
        q = strip(q.mul(&strip(two.sub(&g.mul(&q, d))), d));
        if d >= n { break; } d = (2 * d).min(n); if d == n { } }
    Some(q)
}
/// polynomial p ~ f^(-1/2), p(0,0)>0
pub fn guess_rsqrt(f: &T, n: usize) -> Option<T> {
    let (mut c, mut s) = (f.c[0] as i128, f.s); if c <= 0 { return None; }
    if s.rem_euclid(2) == 1 { c *= 2; s += 1; }
    let r = isqrt((1u128 << 120) / c as u128); if r == 0 || r > 1 << 54 { return None; }
    let mut p = T::cst(r as i64, 60 - s / 2);
    let three = T::cst(3, 0); let mut d = 1;
    loop { let g = cut(f, d);
        let gp = strip(g.mul(&p, d)); let h = strip(three.sub(&gp.mul(&p, d)));
        p = strip(p.mul(&h, d)).scale(1, 1); p.e = 0;
        if d >= n { break; } d = (2 * d).min(n); }
    if p.c[0] <= 0 { return None; }
    Some(p)
}
~~~~

<!-- FILE src/main.rs -->
~~~~text
// Integer certificate checker.  See METHOD.md.  All quantities are integers with explicit dyadic scales.
#![forbid(unsafe_code)]
mod tm;
use tm::*;
use std::io::Write;
const Q: i32 = 40;          // scale of the scalar bounds
const QI: i32 = 60;         // scale of the integrals
const SB: i32 = 26;         // s, centres and radii are integers / 2^26
const MAXDEPTH: u32 = 44;

#[derive(Clone)] struct J([T; 6]);      // value, x, y, xx, xy, yy   (derivatives in the chart coordinates)
impl J {
    fn cst(t: T) -> J { let z = T::zero; J([t, z(), z(), z(), z(), z()]) }
    fn lin(f: impl Fn(usize) -> T) -> J { J([f(0), f(1), f(2), f(3), f(4), f(5)]) }
    fn add(&self, o: &J) -> J { J::lin(|i| self.0[i].add(&o.0[i])) }
    fn sub(&self, o: &J) -> J { J::lin(|i| self.0[i].sub(&o.0[i])) }
    fn neg(&self) -> J { J::lin(|i| self.0[i].neg()) }
    fn scale(&self, k: i64, j: i32) -> J { J::lin(|i| self.0[i].scale(k, j)) }
    fn mul(&self, o: &J, n: usize) -> J {
        let (a, b) = (&self.0, &o.0); let m = |i: usize, j: usize| a[i].mul(&b[j], n);
        J([m(0, 0), m(1, 0).add(&m(0, 1)), m(2, 0).add(&m(0, 2)),
           m(3, 0).add(&m(1, 1).scale(2, 0)).add(&m(0, 3)),
           m(4, 0).add(&m(1, 2)).add(&m(2, 1)).add(&m(0, 4)),
           m(5, 0).add(&m(2, 2).scale(2, 0)).add(&m(0, 5))])
    }
}
/// model of 1/f, or None. Proves f != 0 on the cell.
fn inverse(f: &T, n: usize) -> Option<T> {
    let q = guess_inv(f, n)?;
    let d = T::cst(1, 0).sub(&f.mul(&q, n)).sup_q(Q)?;       // |1-fq| <= d/2^Q
    if d >= 1 << (Q - 2) { return None; }
    // |1/f - q| = |q||th/(1-th)| <= |q| d/(1-d)
    let rel = (d << Q) / ((1 << Q) - d) + 1;
    let a = q.sup();                                          // < 2^63, rel < 2^39
    Some(q.widen(a * rel, q.s + Q))
}
/// num/den with derivatives, iden = model of 1/den value
fn jdiv(a: &J, c: &J, i: &T, n: usize) -> J {
    let (a, c) = (&a.0, &c.0); let m = |x: &T, y: &T| x.mul(y, n);
    let p = m(&a[0], i);
    let px = m(&a[1].sub(&m(&p, &c[1])), i); let py = m(&a[2].sub(&m(&p, &c[2])), i);
    let xx = m(&a[3].sub(&m(&px, &c[1]).scale(2, 0)).sub(&m(&p, &c[3])), i);
    let xy = m(&a[4].sub(&m(&px, &c[2])).sub(&m(&py, &c[1])).sub(&m(&p, &c[4])), i);
    let yy = m(&a[5].sub(&m(&py, &c[2]).scale(2, 0)).sub(&m(&p, &c[5])), i);
    J([p, px, py, xx, xy, yy])
}
type C = (J, J); // complex jet
fn cm(a: &C, b: &C, n: usize) -> C { (a.0.mul(&b.0, n).sub(&a.1.mul(&b.1, n)), a.0.mul(&b.1, n).add(&a.1.mul(&b.0, n))) }
fn ca(a: &C, b: &C) -> C { (a.0.add(&b.0), a.1.add(&b.1)) }
fn cs(a: &C, b: &C) -> C { (a.0.sub(&b.0), a.1.sub(&b.1)) }
fn ci(a: &C) -> C { (a.1.neg(), a.0.clone()) }
fn re(a: &C, b: &C, n: usize) -> J { a.0.mul(&b.0, n).add(&a.1.mul(&b.1, n)) } // Re(a conj b)

#[derive(Clone, Copy)] struct Cell { ch: u8, x: i64, y: i64, kx: i32, ky: i32, depth: u32 } // centre x/2^(kx), half width 2^-kx (x odd or 0..), same for y
struct Surf { co: Vec<[i64; 7]>, psi: i32 } // psi: 1 the true one, 0 none, 2 and 3 sabotaged ones (self-tests only)
/// chart box -> (a,b) homogeneous coordinates z=a/b
fn chart(c: &Cell, n: usize) -> (C, C) {
    let one = T::cst(1, 0); let z = T::zero;
    let x = J([T::affine(c.x, 1, c.kx, 0), one.clone(), z(), z(), z(), z()]);
    let y = J([T::affine(c.y, 1, c.ky, 1), z(), one.clone(), z(), z(), z()]);
    let o = J::cst(one); let zz = J::cst(z());
    match c.ch {
        0 => ((x, y), (o, zz)),
        1 => ((o, zz), (x, y)),
        k => { // x=m in [0,1], y=t in [-1,1]; q = 2m+(1-m)(1+t^2)/2 ; a = i^(k-2) q , b = 1-it
            let q = x.scale(2, 0).add(&o.sub(&x).mul(&o.add(&y.mul(&y, n)), n).scale(1, 1));
            let a = if k == 2 { (q, zz) } else { (zz, q) };
            (a, (o, y.neg())) }
    }
}
fn roots() -> [Cell; 4] {
    let c = |ch, x, y, kx, ky| Cell { ch, x, y, kx, ky, depth: 0 };
    // x in [0,1/2] = 1/4 +- 1/4 ; y in [-1/2,1/2] ; charts 2,3: m in [0,1], t in [-1,1]. chart y-width 1/2: 0 +- 2^-1
    [c(0, 1, 0, 2, 1), c(1, 1, 0, 2, 1), c(2, 1, 0, 1, 0), c(3, 1, 0, 1, 0)]
}
fn split(c: &Cell, dir: usize) -> [Cell; 2] {
    let mut a = *c; a.depth += 1; let mut b = a;
    if dir == 0 { a.kx += 1; b.kx += 1; a.x = 2 * c.x - 1; b.x = 2 * c.x + 1; } else { a.ky += 1; b.ky += 1; a.y = 2 * c.y - 1; b.y = 2 * c.y + 1; }
    [a, b]
}
type Base = [[J; 3]; 4];
/// models of Psi(+C0), C1, C2, C3 with their derivatives on the cell
fn base(sf: &Surf, c: &Cell, n: usize) -> Option<Base> {
    let (a, b) = chart(c, n);
    let zero = || J::cst(T::zero());
    let mut out: Base = std::array::from_fn(|_| std::array::from_fn(|_| zero()));
    if sf.psi != 0 {
        let r3 = { let r = isqrt(3u128 << 100); let mut t = T::cst(r as i64, 50); t.e = 1; t }; // r <= 2^50 sqrt3 < r+1
        let (a2, b2, ab) = (cm(&a, &a, n), cm(&b, &b, n), cm(&a, &b, n));
        let (a4, b4, m) = (cm(&a2, &a2, n), cm(&b2, &b2, n), cm(&ab, &ab, n));
        let r = J::cst(r3.scale(2, 0)); let m = (m.0.mul(&r, n), m.1.mul(&r, n));
        let dif = cs(&a4, &b4); let d = ca(&dif, &m); let ds = cs(&dif, &m);
        let half = |x: C| (x.0.scale(1, 1), x.1.scale(1, 1));
        let nn = [ci(&cm(&ab, &cs(&a2, &b2), n)), cm(&ab, &ca(&a2, &b2), n), half(ci(&ca(&a4, &b4)))];
        let dd = re(&d, &d, n);
        let mut aa = [re(&nn[0], &d, n), re(&nn[1], &d, n), re(&nn[2], &d, n)];
        let n2 = re(&nn[0], &nn[0], n).add(&re(&nn[1], &nn[1], n)).add(&re(&nn[2], &nn[2], n));
        let cc = n2.scale(1, 1).sub(&re(&ds, &d, n).scale(1, 3)).add(&aa[2]).add(&dd.scale(1, 2));
        // self-tests only: psi=2 flips the sign of the D* term of C, psi=3 the sign of the e3 term of A
        let cc = if sf.psi == 2 { cc.add(&re(&ds, &d, n).scale(1, 2)) } else { cc };
        aa[2] = aa[2].add(&dd.scale(if sf.psi == 3 { -1 } else { 1 }, 1));
                        let ic = inverse(&cc.0[0], n)?;
        for k in 0..3 { out[0][k] = jdiv(&aa[k], &cc, &ic, n); }
    }
    let (aa, bb) = (re(&a, &a, n), re(&b, &b, n)); let den = aa.add(&bb);
    let id = inverse(&den.0[0], n)?;
    let abr = re(&a, &b, n).scale(2, 0); let abi = a.1.mul(&b.0, n).sub(&a.0.mul(&b.1, n)).scale(2, 0); // 2 Im(a conj b)
    let p = [jdiv(&abr, &den, &id, n), jdiv(&abi, &den, &id, n), jdiv(&bb.sub(&aa), &den, &id, n)];
    let mut mono: std::collections::BTreeMap<[i64; 3], J> = Default::default();
    mono.insert([0, 0, 0], J::cst(T::cst(1, 0)));
    fn get(e: [i64; 3], p: &[J; 3], n: usize, mono: &mut std::collections::BTreeMap<[i64; 3], J>) -> J {
        if let Some(j) = mono.get(&e) { return j.clone(); }
        let k = (0..3).rev().find(|&k| e[k] > 0).unwrap(); let mut f = e; f[k] -= 1;
        let r = if f == [0, 0, 0] { p[k].clone() } else { get(f, p, n, mono).mul(&p[k], n) };
        mono.insert(e, r.clone()); r }
    for l in &sf.co {
        let j = get([l[1], l[2], l[3]], &p, n, &mut mono);
        for d in 0..3 { if l[4 + d] != 0 { let o = &mut out[l[0] as usize][d]; *o = o.add(&j.scale(l[4 + d], 16)); } }
    }
    Some(out)
}
fn dot(a: [&T; 3], b: [&T; 3], n: usize) -> T { a[0].mul(b[0], n).add(&a[1].mul(b[1], n)).add(&a[2].mul(b[2], n)) }
fn cross(a: [&T; 3], b: [&T; 3], n: usize) -> [T; 3] {
    let f = |i: usize, j: usize| a[i].mul(b[j], n).sub(&a[j].mul(b[i], n)); [f(1, 2), f(2, 0), f(0, 1)] }
fn r3(a: &[T; 3]) -> [&T; 3] { [&a[0], &a[1], &a[2]] }

/// split direction heuristic (irrelevant for correctness)
fn direction(t: &T, from: usize) -> usize {
    let (mut u, mut v) = (0i128, 0i128);
    for d in from..=t.deg { for j in 0..=d { let x = t.c[row(d) + j].unsigned_abs() as i128; u += x * (d - j) as i128; v += x * j as i128; } }
    (v > u) as usize
}
enum Res<X> { Ok(X), Split(usize) }

/// enclosure (lo,hi)/2^QI of the integral of H^2 dA over the cell at parameter s/2^SB
fn node(b: &Base, c: &Cell, s: i64, n: usize) -> Res<(i128, i128)> {
    // derivatives of P_s by Horner
    let d: [[T; 3]; 5] = std::array::from_fn(|i| std::array::from_fn(|k| {
        let g = |j: usize| &b[j][k].0[i + 1];
        g(3).scale(s, SB).add(g(2)).scale(s, SB).add(g(1)).scale(s, SB).add(g(0)) }));
    let [x, y, xx, xy, yy] = &d; let (x, y) = (r3(x), r3(y));
    let nv = cross(x, y, n); let nr = r3(&nv);
    let g = dot(nr, nr, n);
    let Some(p) = guess_rsqrt(&g, n) else { return Res::Split(direction(&g, 1)) };
    let dir = direction(&p, p.deg.saturating_sub(2).max(1));
    let p2 = p.mul(&p, n);
    let th = T::cst(1, 0).sub(&g.mul(&p2, n)).sup_q(Q);
    let Some(th) = th else { return Res::Split(dir) };
    if th >= 1 << (Q - 2) { return Res::Split(dir); }
    let (e, f, gg) = (dot(x, x, n), dot(x, y, n), dot(y, y, n));
    let m = e.mul(&dot(r3(yy), nr, n), n).sub(&f.mul(&dot(r3(xy), nr, n), n).scale(2, 0)).add(&gg.mul(&dot(r3(xx), nr, n), n));
    let mp = m.mul(&p2, n); let f0 = mp.mul(&mp, n).mul(&p, n);     // F0 = M^2 p^5
    // integral over [-1,1]^2 at scale s0 = f0.s + 20
    let (mut lo, mut hi) = (0i128, 0i128);
    for d in 0..=f0.deg { for j in 0..=d { let i = d - j; if i % 2 == 0 && j % 2 == 0 {
        let num = (f0.c[row(d) + j] as i128) << 22; let q = ((i + 1) * (j + 1)) as i128;
        lo += num.div_euclid(q); hi += num.div_euclid(q) + 1; } } }
    let er = (f0.e as i128) << 22; lo -= er; hi += er;
    // factor (1-th)^(-5/2) in [1-k,1+k], k = (1-d)^-3 - 1  (F0 >= 0)
    let one = 1i128 << Q; let iv = (one << Q) / (one - th) + 1;     // >= 1/(1-d), < 2^(Q+1)
    let up = |a: i128, b: i128| ((a * b) >> Q) + 1;
    let kap = up(up(iv, iv), iv) - one;
    let sh = f0.s + 20 + 2 + c.kx + c.ky;                            // /4 and the half widths 2^-kx 2^-ky
    let (Some(lo), Some(hi)) = (shift_dn(lo, QI - sh), shift_dn(hi, QI - sh)) else { return Res::Split(dir) };
    let (lo, hi) = (lo.max(0), hi + 1);
    if hi >= 1 << 80 { return Res::Split(dir); }
    let ex = up(hi, kap);
    let r = (lo - ex, hi + ex);
    if r.1 - r.0 > TOL.with(|t| t.get()) { return Res::Split(dir); }
    Res::Ok(r)
}
thread_local! { static TOL: std::cell::Cell<i128> = const { std::cell::Cell::new(0) }; static TOLB: std::cell::Cell<i128> = const { std::cell::Cell::new(0) }; }

/// disc |s-c|<=r (complex): bound /2^Q of the integral of |H^2 dA| over the cell; proves g != 0 there
fn disc(b: &Base, c: &Cell, s: i64, r: i64, n: usize) -> Res<i128> {
    // re-centre: P_{c+t} = sum t^k Q_k
    let q: [[[T; 3]; 5]; 4] = std::array::from_fn(|k| std::array::from_fn(|i| std::array::from_fn(|l| {
        let g = |j: usize| &b[j][l].0[i + 1];
        match k {
            0 => g(3).scale(s, SB).add(g(2)).scale(s, SB).add(g(1)).scale(s, SB).add(g(0)),
            1 => g(3).scale(3 * s, SB).add(&g(2).scale(2, 0)).scale(s, SB).add(g(1)),
            2 => g(3).scale(3 * s, SB).add(g(2)),
            _ => g(3).clone() } })));
    fn conv(a: &[T], b: &[T], n: usize) -> Vec<T> { let mut o = vec![T::zero(); a.len() + b.len() - 1];
        for (i, x) in a.iter().enumerate() { for (j, y) in b.iter().enumerate() { o[i + j] = o[i + j].add(&x.mul(y, n)); } } o }
    let col = |i: usize, l: usize| -> Vec<T> { (0..4).map(|k| q[k][i][l].clone()).collect() };
    let addv = |a: Vec<T>, b: Vec<T>, neg: bool| -> Vec<T> { a.iter().zip(&b).map(|(x, y)| if neg { x.sub(y) } else { x.add(y) }).collect() };
    let v: Vec<Vec<Vec<T>>> = (0..5).map(|i| (0..3).map(|l| col(i, l)).collect()).collect();
    let nv: Vec<Vec<T>> = [(1, 2), (2, 0), (0, 1)].iter().map(|&(i, j)| addv(conv(&v[0][i], &v[1][j], n), conv(&v[0][j], &v[1][i], n), true)).collect();
    let dt = |a: &Vec<Vec<T>>, b: &Vec<Vec<T>>| addv(addv(conv(&a[0], &b[0], n), conv(&a[1], &b[1], n), false), conv(&a[2], &b[2], n), false);
    let g = dt(&nv, &nv);
    let Some(p) = guess_rsqrt(&g[0], n) else { return Res::Split(direction(&g[0], 1)) };
    let dir = direction(&p, 1); let bad = Res::Split(dir);
    let p2 = p.mul(&p, n); let one = 1i128 << Q;
    let Some(d0) = T::cst(1, 0).sub(&g[0].mul(&p2, n)).sup_q(Q) else { return bad };
    if d0 >= one / 4 { return bad; }
    let up = |a: i128, b: i128| -> Option<i128> { if a.leading_zeros() + b.leading_zeros() < 130 { None } else { Some(((a * b) >> Q) + 1) } };
    let rr = (r as i128) << (Q - SB);
    let f = || -> Option<i128> {
        let mut gsum = d0; let mut rk = one;
        for k in 1..g.len() { rk = up(rk, rr)?; gsum += up(g[k].mul(&p2, n).sup_q(Q)?, rk)?; }
        if gsum >= one - one / 64 { return None; }
        let (e, ff, gg) = (dt(&v[0], &v[0]), dt(&v[0], &v[1]), dt(&v[1], &v[1]));
        let w = |i: usize| dt(&v[i], &nv);
        let m = addv(addv(conv(&e, &w(4), n), conv(&ff, &w(3), n).iter().map(|t| t.scale(2, 0)).collect(), true), conv(&gg, &w(2), n), false);
        let p3 = p2.mul(&p, n); let mut ms = 0; let mut rk = one;
        for t in &m { ms += up(t.mul(&p3, n).sup_q(Q)?, rk)?; rk = up(rk, rr)?; }
        let ip = up(p.mul(&g[0], n).sup_q(Q)?, (one << Q) / (one - d0) + 1)?;     // >= 1/p
        let l = one - gsum;                                                         // > 0, |g p^2| >= l
        let sl = isqrt((l as u128) << Q) as i128;                                   // <= sqrt(l) 2^Q
        let i = up((one << Q) / l + 1, (one << Q) / l + 1)?; let i = up(i, (one << Q) / sl + 1)?; // >= l^(-5/2)
        let x = up(up(up(ms, ms)?, ip)?, i)?;                                       // sup of 4|F|
        shift_up(x, -(c.kx + c.ky))                                                 // * area(4 hx hy) / 4
    };
    match f() { Some(x) if x <= TOLB.with(|t| t.get()) => Res::Ok(x), _ => bad }
}
/// adaptive exact partition of the half sphere; `f` is summed over the leaves
fn sweep<X>(sf: &Surf, n: usize, mut f: impl FnMut(&Base, &Cell) -> Res<X>, mut acc: impl FnMut(X)) -> Result<u64, String> {
    let mut st: Vec<Cell> = roots().to_vec(); let mut cnt = 0;
    while let Some(c) = st.pop() {
        let dir = match base(sf, &c, n) {
            None => (c.kx > c.ky) as usize,
            Some(b) => match f(&b, &c) { Res::Ok(x) => { acc(x); cnt += 1; continue; } Res::Split(d) => d } };
        if c.depth >= MAXDEPTH { return Err(format!("no proof at depth {} chart {} x={}/2^{} y={}/2^{}", c.depth, c.ch, c.x, c.kx, c.y, c.ky)); }
        if cnt > 400000 { return Err("too many cells".into()); }
        let [a, b] = split(&c, dir); st.push(b); st.push(a);
    }
    Ok(cnt)
}
/// job line: id c r n s_1..s_n tol tolB   (c,r,s in units 2^-26; r=0: no disc)
fn job(sf: &Surf, l: &[i64], nd: usize, nn: usize) -> String {
    let t0 = std::time::Instant::now();
    let (id, c, r, k) = (l[0], l[1], l[2], l[3] as usize); let ss = &l[4..4 + k];
    assert!(c.abs() <= 2 << SB && r >= 0 && r < 1 << SB && ss.iter().all(|s| s.abs() <= 2 << SB));
    TOL.with(|t| t.set(l[4 + k] as i128)); TOLB.with(|t| t.set(l[5 + k] as i128));
    assert!(l.len() == 6 + k);
    let mut o = format!("JOB {} c {} r {}", id, c, r);
    if sf.psi != 1 { o += &format!(" TEST-SURFACE {}", sf.psi); }
    if r > 0 { let mut b = 0i128;
        match sweep(sf, nd, |bs, ce| disc(bs, ce, c, r, nd), |x| b += x) {
            Ok(n) => o += &format!(" DISC {} cells {}", 2 * b, n), Err(e) => return o + " REFUSED disc: " + &e } }
    let t1 = t0.elapsed().as_secs();
    if k > 0 {
        let mut tot = vec![(0i128, 0i128); k];
        // try the nodes in the order last, first, others, so that failing cells are split early
        let ord: Vec<usize> = std::iter::once(k - 1).chain(0..k - 1).collect();
        let res = sweep(sf, nn, |bs, ce| { let mut v = vec![(0, 0); k];
            for &i in &ord { match node(bs, ce, ss[i], nn) { Res::Ok(x) => v[i] = x, Res::Split(d) => return Res::Split(d) } } Res::Ok(v) },
            |v| for i in 0..k { tot[i].0 += v[i].0; tot[i].1 += v[i].1; });
        match res { Ok(n) => { o += &format!(" NODES {}", k); for i in 0..k { o += &format!(" {} {} {}", ss[i], 2 * tot[i].0, 2 * tot[i].1); } o += &format!(" cells {}", n); }
            Err(e) => return o + " REFUSED nodes: " + &e }
    }
    o + &format!(" secs {} {} END", t1, t0.elapsed().as_secs() - t1)
}
fn ints(l: &str) -> Vec<i64> { l.split_whitespace().map(|x| x.parse().expect("integer")).collect() }
/// arithmetic self-test server: reads two models and an op, prints the result (compared in Python with exact rationals)
fn arith() {
    let mut l = String::new();
    while { l.clear(); std::io::stdin().read_line(&mut l).unwrap() > 0 } {
        let v = ints(&l); let (op, n, da, db) = (v[0], v[1] as usize, v[2] as usize, v[3] as usize);
        let mut a = T::zero(); let mut b = T::zero(); let mut p = 4;
        for (t, d) in [(&mut a, da), (&mut b, db)] { t.deg = d; t.s = v[p] as i32; t.e = v[p + 1]; p += 2; for i in 0..row(d + 1) { t.c[i] = v[p]; p += 1; } }
        let r = match op { 0 => Some(a.mul(&b, n)), 1 => Some(a.add(&b)), 2 => Some(a.sub(&b)), 3 => Some(a.scale(v[p], v[p + 1] as i32)),
            4 => inverse(&a, n), 5 => guess_rsqrt(&a, n), 6 => Some(a.widen(v[p] as i128, v[p + 1] as i32)), _ => None };
        match r { None => println!("none"), Some(r) => { print!("{} {} {}", r.deg, r.s, r.e); for i in 0..row(r.deg + 1) { print!(" {}", r.c[i]); } println!(); } }
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() == 2 && a[1] == "arith" { return arith(); }
    if a.len() != 8 { eprintln!("usage: cert coeffs jobs out psi(1) degDisc degNode threads"); std::process::exit(2); }
    let co: Vec<[i64; 7]> = std::fs::read_to_string(&a[1]).unwrap().lines().filter(|l| !l.trim().is_empty()).map(|l| ints(l).try_into().expect("7 columns")).collect();
    assert!(co.iter().all(|l| (0..=3).contains(&l[0]) && l[1..4].iter().all(|e| (0..=9).contains(e)) && l[4..].iter().all(|x| x.abs() < 1 << 40)));
    // symmetry P(-z) = diag(-1,-1,1) P(z) of the polynomial part: components 1,2 odd, 3 even in (X,Y)
    assert!(co.iter().all(|l| if (l[1] + l[2]) % 2 == 0 { l[4] == 0 && l[5] == 0 } else { l[6] == 0 }), "symmetry");
    let sf = Surf { co, psi: a[4].parse().unwrap() };
    let (nd, nn, th): (usize, usize, usize) = (a[5].parse().unwrap(), a[6].parse().unwrap(), a[7].parse().unwrap());
    assert!(nd <= NMAX && nn <= NMAX && nd >= 1 && nn >= 1);
    let old = std::fs::read_to_string(&a[3]).unwrap_or_default();
    let done: Vec<i64> = old.lines().filter(|l| l.starts_with("JOB")).map(|l| l.split_whitespace().nth(1).unwrap().parse().unwrap()).collect();
    let jobs: Vec<Vec<i64>> = std::fs::read_to_string(&a[2]).unwrap().lines().map(ints).filter(|j| !j.is_empty() && !done.contains(&j[0])).collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let out = std::sync::Mutex::new(std::fs::OpenOptions::new().create(true).append(true).open(&a[3]).unwrap());
    std::thread::scope(|s| for _ in 0..th { s.spawn(|| loop {
        let i = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst); if i >= jobs.len() { break; }
        let r = job(&sf, &jobs[i], nd, nn);
        writeln!(out.lock().unwrap(), "{}", r).unwrap(); }); });
}
~~~~

<!-- FILE build.sh -->
~~~~text
#!/bin/sh
cd "$(dirname "$0")" && rustc --edition 2021 -C opt-level=3 -C target-cpu=native -C overflow-checks=on -C codegen-units=1 -o cert src/main.rs
~~~~

<!-- FILE jobs.txt -->
~~~~text
1 0 2466643 16 1349156 1297520 1195572 1048608 860600 639492 393228 132400 -132400 -393228 -639492 -860600 -1048608 -1195572 -1297520 -1349156 1000000000 220000000000
2 2511872 2313420 16 3662323 3618292 3531359 3406040 3245722 3057179 2847185 2624772 2398972 2176559 1966565 1778022 1617704 1492385 1405452 1361421 1000000000 220000000000
3 4780032 2023751 16 5886666 5844312 5760690 5640144 5485932 5304570 5102574 4888632 4671432 4457490 4255494 4074132 3919920 3799374 3715752 3673398 1000000000 220000000000
4 6895616 1825177 16 7894236 7856016 7780556 7671776 7532616 7368956 7186676 6993616 6797616 6604556 6422276 6258616 6119456 6010676 5935216 5896996 3000000000 220000000000
5 8828928 1691484 16 9754180 9718768 9648852 9548064 9419128 9267492 9098604 8919728 8738128 8559252 8390364 8238728 8109792 8009004 7939088 7903676 3000000000 220000000000
6 10716160 1597112 16 11668925 11632460 11560465 11456680 11323910 11167765 10993855 10809660 10622660 10438465 10264555 10108410 9975640 9871855 9799860 9763395 3000000000 220000000000
7 12599296 1543372 16 13520472 13485216 13415608 13315264 13186896 13035928 12867784 12689696 12508896 12330808 12162664 12011696 11883328 11782984 11713376 11678120 3000000000 220000000000
8 14521344 1533542 16 15512831 15474884 15399963 15291960 15153794 14991303 14810325 14618644 14424044 14232363 14051385 13888894 13750728 13642725 13567804 13529857 3000000000 220000000000
9 16435200 1529610 16 17348224 17313280 17244288 17144832 17017600 16867968 16701312 16524800 16345600 16169088 16002432 15852800 15725568 15626112 15557120 15522176 3000000000 220000000000
10 18260992 1513881 16 19164845 19130252 19061953 18963496 18837542 18689413 18524431 18349692 18172292 17997553 17832571 17684442 17558488 17460031 17391732 17357139 3000000000 220000000000
11 20079616 1517813 16 20985507 20950836 20882383 20783704 20657466 20509003 20343649 20168516 19990716 19815583 19650229 19501766 19375528 19276849 19208396 19173725 3000000000 220000000000
12 21918720 1549271 16 22842953 22807580 22737741 22637064 22508270 22356801 22188099 22009420 21828020 21649341 21480639 21329170 21200376 21099699 21029860 20994487 3000000000 220000000000
13 23804928 1597112 16 24757693 24721228 24649233 24545448 24412678 24256533 24082623 23898428 23711428 23527233 23353323 23197178 23064408 22960623 22888628 22852163 3000000000 220000000000
14 25854976 1680998 16 26942249 26900636 26818477 26700040 26548526 26370337 26171875 25961676 25748276 25538077 25339615 25161426 25009912 24891475 24809316 24767703 3000000000 220000000000
15 28113920 1795686 16 29274561 29230140 29142437 29016008 28854270 28664057 28452203 28227820 28000020 27775637 27563783 27373570 27211832 27085403 26997700 26953279 3000000000 220000000000
16 30531584 1925447 16 31776802 31729144 31635050 31499408 31325884 31121810 30894518 30653784 30409384 30168650 29941358 29737284 29563760 29428118 29334024 29286366 3000000000 220000000000
17 33128448 2070282 16 34467414 34416168 34314990 34169136 33982548 33763110 33518706 33259848 32997048 32738190 32493786 32274348 32087760 31941906 31840728 31789482 3000000000 220000000000
18 35914752 2217738 16 37348485 37293612 37185273 37029096 36829302 36594333 36332631 36055452 35774052 35496873 35235171 35000202 34800408 34644231 34535892 34481019 3000000000 220000000000
19 38897664 2373713 16 40432278 40373544 40257582 40090416 39876564 39625062 39344946 39048264 38747064 38450382 38170266 37918764 37704912 37537746 37421784 37363050 3000000000 220000000000
20 42060800 2494300 16 43673877 43612140 43490249 43314536 43089750 42825389 42530951 42219100 41902500 41590649 41296211 41031850 40807064 40631351 40509460 40447723 3000000000 220000000000
21 45379584 2612264 16 47069086 47004424 46876758 46692720 46457284 46180398 45872010 45545384 45213784 44887158 44578770 44301884 44066448 43882410 43754744 43690082 3000000000 220000000000
22 48879616 2772828 16 50673056 50604416 50468896 50273536 50023616 49729696 49402336 49055616 48703616 48356896 48029536 47735616 47485696 47290336 47154816 47086176 3000000000 220000000000
23 52608000 2964848 16 54524739 54451380 54306543 54097752 53830650 53516523 53166657 52796100 52419900 52049343 51699477 51385350 51118248 50909457 50764620 50691261 3000000000 220000000000
24 56394752 2863267 16 58246275 58175412 58035503 57833816 57575802 57272363 56934401 56576452 56213052 55855103 55517141 55213702 54955688 54754001 54614092 54543229 3000000000 220000000000
25 60137472 2896691 16 62010394 61938712 61797186 61593168 61332172 61025226 60683358 60321272 59953672 59591586 59249718 58942772 58681776 58477758 58336232 58264550 3000000000 220000000000
26 63993856 3037593 16 65958488 65883296 65734840 65520832 65247056 64925080 64566472 64186656 63801056 63421240 63062632 62740656 62466880 62252872 62104416 62029224 3000000000 220000000000
27 67108864 3034316 16 68768815 68705284 68579851 68399032 68167714 67895671 67592677 67271764 66945964 66625051 66322057 66050014 65818696 65637877 65512444 65448913 3000000000 220000000000
28 67108864 0 1 67108864 1000000000 0
~~~~

<!-- FILE plan.txt -->
~~~~text
1 1355776
2 1156096
3 1112064
4 1003520
5 929792
6 957440
7 925696
8 996352
9 917504
10 908288
11 910336
12 928768
13 957440
14 1092608
15 1166336
16 1251328
17 1345536
18 1440768
19 1542144
20 1620992
21 1697792
22 1802240
23 1926144
24 1860608
25 1882112
26 1974272
27 1668096
28 0
~~~~

<!-- FILE assemble.py -->
~~~~text
#!/usr/bin/env python3
# Final step, exact rationals only (int / Fraction; no float anywhere). See METHOD.md, part C.
import sys
from fractions import Fraction as Fr
D=1<<26; QI=1<<60; QB=1<<40
TEST=False  # set only by tests/
MAXK=60; NJ=32
def pi_bounds():
    # Machin: pi=16 atan(1/5)-4 atan(1/239); alternating series, consecutive partial sums enclose
    def at(n,m):
        s=Fr(0)
        for k in range(m): s+=Fr((-1)**k,(2*k+1)*n**(2*k+1))
        t=s+Fr((-1)**m,(2*m+1)*n**(2*m+1)); return min(s,t),max(s,t)
    a,b=at(5,30),at(239,12)
    return 16*a[0]-4*b[1],16*a[1]-4*b[0]
PLO,PHI=pi_bounds(); assert 3<PLO<PHI<Fr(22,7) and PHI-PLO<Fr(1,10**30)
def pmul(a,b):
    o=[Fr(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): o[i+j]+=x*y
    return o
def shift_sup(p,x0,d):
    """(value at x0, sum_{j>=1}|coef|d^j) of the polynomial p re-expanded about x0"""
    p=list(p);n=len(p)
    for i in range(n):
        for j in range(n-2,i-1,-1): p[j]+=x0*p[j+1]
    r=Fr(0);dk=Fr(1)
    for c in p[1:]: dk*=d; r+=abs(c)*dk
    return p[0],r
def L(p,zero):  # the operator: p' or, at the disc centred at 0, 2p+x p'
    if zero: return [(2+k)*c for k,c in enumerate(p)]
    return [k*c for k,c in enumerate(p)][1:] or [Fr(0)]
class Rule:
    """interpolation at xi_i on [-1,1]; subintervals J=[x0-d,x0+d] of [-1,1] (or [0,1])"""
    def __init__(s,xi,zero):
        n=len(xi); assert len(set(xi))==n and n>=2 and all(abs(x)<=1 for x in xi)
        s.n=n;s.zero=zero;ell=[]
        for i in range(n):
            p=[Fr(1)]
            for j in range(n):
                if j!=i: p=pmul(p,[-xi[j]/(xi[i]-xi[j]),1/(xi[i]-xi[j])])
            ell.append(p)
        s.Lell=[L(p,zero) for p in ell]
        lo=0 if zero else -1; s.d=Fr(1-lo,2*NJ); s.J=[lo+s.d*(2*j+1) for j in range(NJ)]
        s.J=[Fr(x) for x in s.J]; assert s.J[0]-s.d==lo and s.J[-1]+s.d==1
        s.lam=[]     # s.lam[j][i] >= sup_J |L ell_i|
        for x0 in s.J: s.lam.append([up(abs(v)+r) for v,r in (shift_sup(q,x0,s.d) for q in s.Lell)])
        s.mon=[]     # s.mon[j][k] >= sup_J |L(x^k - I x^k)|, n<=k<=MAXK
        E=[]
        for k in range(n,MAXK+1):
            ip=[Fr(0)]*n
            for x,p in zip(xi,ell):
                xk=x**k
                for m in range(n): ip[m]+=xk*p[m]
            e=[-c for c in ip]+[Fr(0)]*(k+1-n); e[k]+=1; E.append([c for c in L(e,zero)])
        for x0 in s.J:
            s.mon.append([up(abs(v)+r) for v,r in (shift_sup(q,x0,s.d) for q in E)])
    def tail(s,j,q):
        """>= sum_{k>=n} q^k sup_J|L(x^k-I x^k)|;  for k>MAXK: |L x^k|<=k+2, |L I x^k|<=Lam"""
        assert 0<q<1
        t=sum(q**k*m for k,m in zip(range(s.n,MAXK+1),s.mon[j])); K=MAXK+1; La=sum(s.lam[j])
        return t+q**K*((La+2+K)/(1-q)+q/(1-q)**2)
def up(x):  # round a nonnegative rational up to a multiple of 2^-80 (keeps numbers short)
    return Fr(-((-x.numerator<<80)//x.denominator),1<<80) if x>=0 else 1/0
rules={}
def rule(xi,zero):
    k=(tuple(xi),zero)
    if k not in rules: rules[k]=Rule(xi,zero)
    return rules[k]
def check(c,h,r,B,nodes,zero):
    """nodes: list of (s,lo,hi) Fractions. Returns an upper bound of W' on [c-h,c+h] (zero: of W'(s)/s on (0,h])"""
    assert h>0 and r>h and B>=0
    if zero: assert c==0
    xi=[(s-c)/h for s,_,_ in nodes]; R=rule(xi,zero); q=h/r
    if zero:
        assert all(s!=0 for s,_,_ in nodes)
        v=[((lo-16*PHI)/s**2,(hi-16*PLO)/s**2) for s,lo,hi in nodes]; B=B/r**2; sc=Fr(1)
    else: v=[(lo,hi) for _,lo,hi in nodes]; sc=1/h
    m=[(a+b)/2 for a,b in v]; e=[(b-a)/2 for a,b in v]; assert all(x>=0 for x in e)
    p=[sum(mi*l[k] for mi,l in zip(m,R.Lell)) for k in range(len(R.Lell[0]))]
    worst=None
    for j,x0 in enumerate(R.J):
        a,b=shift_sup(p,x0,R.d)
        ub=sc*(a+b+sum(x*y for x,y in zip(e,R.lam[j]))+B*R.tail(j,q))
        worst=ub if worst is None else max(worst,ub)
    return worst
def dec(x,n=4): # upward-rounded decimal string of a rational, display only
    s=10**n; v=-((-x.numerator*s)//x.denominator); return ('-' if v<0 else '')+'%d.%0*d'%(abs(v)//s,n,abs(v)%s)
def parse(path):
    J={}
    for l in open(path):
        w=l.split()
        if not w or w[0]!='JOB': continue
        j={'c':Fr(int(w[3]),D),'r':Fr(int(w[5]),D),'raw':l.strip()}; assert w[2]=='c' and w[4]=='r'
        if 'TEST-SURFACE' in w and not TEST: raise SystemExit('refused: results of a test surface')
        if 'REFUSED' in w or w[-1]!='END': j['bad']=1; J[int(w[1])]=j; continue
        if 'DISC' in w: j['B']=Fr(int(w[w.index('DISC')+1]),QB)
        j['nodes']=[]
        if 'NODES' in w:
            i=w.index('NODES'); n=int(w[i+1]); t=list(map(int,w[i+2:i+2+3*n])); assert len(t)==3*n
            j['nodes']=[(Fr(t[3*k],D),Fr(t[3*k+1],QI),Fr(t[3*k+2],QI)) for k in range(n)]
            assert all(a<=b for _,a,b in j['nodes'])
        J[int(w[1])]=j
    return J
def main(plan,res,verbose=True):
    """plan lines: 'id h' in units 2^-26 (interval [c-h,c+h] proved by job id), 'id 0': job holding the node s=1"""
    J=parse(res); iv=[]; imm=[]; ok=True; E=None; cells=0
    for l in open(plan):
        i,h=map(int,l.split()); h=Fr(h,D)
        if i not in J or 'bad' in J[i]: print('job',i,'missing or refused',J.get(i,{}).get('raw','')[-120:]); ok=False; continue
        j=J[i]
        if h==0:
            for s,lo,hi in j['nodes']:
                if s==1: E=hi; Elo=lo
            continue
        c=j['c']; w=check(c,h,j['r'],j['B'],j['nodes'],c==0)
        good=w<0; ok&=good
        if verbose: print('[%s,%s] sup %s < 0: %s'%(dec(max(c-h,Fr(0)),5),dec(c+h,5),("W'/s<=" if c==0 else "W'<=")+dec(w),good),flush=True)
        if good: iv.append((max(c-h,Fr(0)),c+h))
        imm.append((c-j['r'],c+j['r']))
    def covers(I):
        x=Fr(0)
        for a,b in sorted(I):
            if a>x: return False
            x=max(x,b)
        return x>=1
    I=covers(imm); M=covers(iv) and ok
    e=E is not None and E<=Fr(771,100)*PLO
    print('(I) immersion for all s in [0,1]:','CERTIFIED' if I else 'NOT CERTIFIED')
    print("(M) W'(s)<0 for all s in (0,1]:",'CERTIFIED' if M else 'NOT CERTIFIED')
    if E is not None: print('    W(P_1) in pi*[%s,%s] (outward up to last digit)'%(dec(Elo/PHI-Fr(1,10**8),8),dec(E/PLO,8)))
    print('(E) W(P_1)<=7.71 pi:','CERTIFIED' if e else 'NOT CERTIFIED')
    print('ALL CLAIMS CERTIFIED' if I and M and e else 'REFUSED')
    return I,M,e
if __name__=='__main__': sys.exit(0 if all(main(sys.argv[1],sys.argv[2])) else 1)
~~~~

<!-- FILE run.sh -->
~~~~text
#!/bin/sh
# One command: build, compute from scratch (3 threads, about 4 minutes), assemble with exact rationals. RESUME=1 keeps earlier results if no input changed.
set -e
cd "$(dirname "$0")"; mkdir -p out
sha256sum coeffs.txt src/main.rs src/tm.rs jobs.txt plan.txt assemble.py build.sh run.sh > out/inputs.new
[ -n "$RESUME" ] && cmp -s out/inputs.new out/inputs.sha256 || rm -f out/main.txt
mv out/inputs.new out/inputs.sha256; cat out/inputs.sha256
sh build.sh
./cert coeffs.txt jobs.txt out/main.txt 1 6 14 3
python3 -I assemble.py plan.txt out/main.txt > out/result.txt || { cat out/result.txt; exit 1; }
sha256sum out/main.txt; cat out/result.txt
~~~~

<!-- FILE tests/test_arith.py -->
~~~~text
import os; os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
"""Integer Taylor-model arithmetic (./cert arith) against exact rationals.
For every op: |exact result poly - returned poly| summed over ALL coefficients (also those above the degree cap)
+ the exact effect of input errors  <=  returned error.  For inverse: checks f*r=1 up to the claimed error at random points
with the input error at its extremes. isqrt guess: only that it is error-free and useful."""
import random,subprocess
from fractions import Fraction as Fr
random.seed(20261229)
ROW=[d*(d+1)//2 for d in range(17)]
def two(k): return Fr(2)**k
def rnd_model(kind,maxd=14):
    d=random.randint(0,maxd); nc=ROW[d+1]
    top={'ext':1<<55,'mid':1<<54,'small':1<<random.randint(0,20)}[kind if kind!='mix' else random.choice(['ext','mid','small'])]
    f=random.choice([lambda:random.choice([-top,top]),lambda:top,lambda:random.randint(-top,top),lambda:random.choice([0,0,0,random.randint(-top,top),-1,1])])
    c=[f() for _ in range(nc)]
    e=random.choice([0,1,random.randint(0,top),top,1<<55])
    return d,random.choice([0,random.randint(-80,120),random.randint(-5,60)]),e,c
def terms(m): 
    d,s,e,c=m; return {(q-j,j):Fr(c[ROW[q]+j])*two(-s) for q in range(d+1) for j in range(q+1) if c[ROW[q]+j]}
def parse(l):
    if l=='none': return None
    v=list(map(int,l.split())); assert len(v)==3+ROW[v[0]+1]; assert all(abs(x)<=1<<55 for x in v[3:]) and 0<=v[2]<=1<<55
    return v[0],v[1],v[2],v[3:]
def S(m): return sum(map(abs,terms(m).values()))
def ev(t,u,v): return sum(c*u**i*v**j for (i,j),c in t.items())
cases=[]
N=6000
for k in range(N):
    op=random.choice([0,0,0,0,1,1,2,2,3,6]); a=rnd_model(random.choice(['ext','mix','mid']),14 if op else random.choice([3,8,14])); b=rnd_model(random.choice(['ext','mix']),14 if op else random.choice([3,8,14])); n=random.randint(max(1,1),14)
    x=()
    if op==3: x=(random.choice([-1,1])*random.choice([0,1,3,random.randint(1,1<<40),1<<40]),random.randint(-40,40))
    if op==6: x=(random.choice([0,1,random.randint(0,1<<62)]),random.randint(-20,90))
    cases.append((op,n,a,b,x))
for k in range(1500):
    d=random.randint(0,10); nc=ROW[d+1]; c=[0]*nc; c[0]=random.choice([1,1,-1])*random.randint(1<<44,1<<55)
    for i in range(1,nc): c[i]=int(abs(c[0])*Fr(random.randint(-1000,1000),1000)*Fr(random.choice([1,3,9]),20)/(2+nc))
    cases.append((4 if random.random()<.8 else 5,random.randint(1,14),(d,random.randint(-60,120),random.choice([0,1,abs(c[0])>>random.randint(3,50)]),c),(0,0,0,[0]),()))
inp='\n'.join(' '.join(map(str,[op,n,a[0],b[0],a[1],a[2],*a[3],b[1],b[2],*b[3],*x])) for op,n,a,b,x in cases)+'\n'
out=subprocess.run(['./cert','arith'],input=inp,capture_output=True,text=True,check=True).stdout.split('\n')[:-1]
assert len(out)==len(cases)
cnt={};tight=[]
for (op,n,a,b,x),l in zip(cases,out):
    r=parse(l); cnt[(op,r is None)]=cnt.get((op,r is None),0)+1
    if r is None: assert op in(4,5); continue
    A,B,R=terms(a),terms(b),terms(r); ea,eb,er=a[2]*two(-a[1]),b[2]*two(-b[1]),r[2]*two(-r[1])
    if op in(0,1,2,3,6):
        E={}
        if op==0:
            for (i,j),c in A.items():
                for (p,q),f in B.items(): E[(i+p,j+q)]=E.get((i+p,j+q),0)+c*f
            ie=S(a)*eb+S(b)*ea+ea*eb
        elif op in(1,2):
            E=dict(A)
            for k,c in B.items(): E[k]=E.get(k,0)+(c if op==1 else -c)
            ie=ea+eb
        elif op==3: E={k:c*x[0]*two(-x[1]) for k,c in A.items()}; ie=ea*abs(x[0])*two(-x[1])
        else: E=A; ie=ea+x[0]*two(-x[1])
        diff=sum(abs(E.get(k,0)-R.get(k,0)) for k in set(E)|set(R))
        assert diff+ie<=er,(op,n,a,b,x,r)
        if er: tight.append(float((diff+ie)/er))
    elif op==4:
        for _ in range(4):
            u,v=[random.choice([Fr(-1),Fr(1),Fr(random.randint(-64,64),64)]) for _ in 'uv']
            for sg in(-1,1): 
                f=ev(A,u,v)+sg*ea; assert f!=0 and abs(1/f-ev(R,u,v))<=er
    else: assert r[2]==0
tight.sort(); print('ok',len(cases),'cases (op,none):count',cnt,'median tightness',tight[len(tight)//2])
~~~~

<!-- FILE tests/test_geometry.py -->
~~~~text
import os; os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import sys,math,subprocess,os
sys.path[:0]=['.','.']; T='tests/tmp'; os.makedirs(T,exist_ok=True)
import ref_numeric as rn, assemble as A
A.TEST=True
D=1<<26
co=[l.split() for l in open('coeffs.txt')]
def cert(name,coeffs,jobs,psi=1,dd=6,dn=14):
    open(f'{T}/{name}.co','w').write('\n'.join(coeffs)+'\n');open(f'{T}/{name}.jobs','w').write('\n'.join(jobs)+'\n')
    if os.path.exists(f'{T}/{name}.out'): os.remove(f'{T}/{name}.out')
    subprocess.run(['./cert',f'{T}/{name}.co',f'{T}/{name}.jobs',f'{T}/{name}.out',str(psi),str(dd),str(dn),'3'],check=True)
    return A.parse(f'{T}/{name}.out')
orig=[' '.join(l) for l in co]
nodejob=lambda i,ss,tol=3*10**9:' '.join(map(str,[i,0,0,len(ss)]+ss+[tol,0]))
def show(J,i): return 'REFUSED: '+J[i]['raw'].split('REFUSED')[1] if 'bad' in J[i] else [(float(s),float(a)/math.pi,float(b)/math.pi) for s,a,b in J[i]['nodes']]
# 1 round sphere, s=1/2 and 1, and an ellipsoid-like (X,Y,Z)->(X,Y,sZ+Z) with known W(axes 1,1,2)
sph=['1 1 0 0 65536 0 0','1 0 1 0 0 65536 0','1 0 0 1 0 0 65536']
r=cert('sphere',sph,[nodejob(1,[D//2,D]),nodejob(2,[-D])],0)
for i in(1,2):
    for s,a,b in r[i]['nodes']: assert a<=4*A.PLO and b>=4*A.PHI and b-a<1e-5
print('1 sphere: 4 pi enclosed',show(r,1))
ell=['0 1 0 0 65536 0 0','0 0 1 0 0 65536 0','0 0 0 1 0 0 65536','1 0 0 1 0 0 65536']
c,a=2.,1. # prolate, exact by 1-D quadrature of H^2 dA
import numpy as np
x,w=np.polynomial.legendre.leggauss(400);th=(x+1)*math.pi/2;q=np.sqrt(a*a*np.cos(th)**2+c*c*np.sin(th)**2)
H=(a*c/q**3+c/(a*q))/2; ref=float((H*H*2*math.pi*a*np.sin(th)*q*w).sum()*math.pi/2)
r=cert('ell',ell,[nodejob(1,[D])],0);s,lo,hi=r[1]['nodes'][0];print('  ellipsoid 1,1,2:',float(lo),ref,float(hi));assert lo<=ref<=hi
# 2 reference numerics inside the enclosures; two degrees give overlapping enclosures
ss=[k*D//10 for k in (-1,0,1,2,3,4,5,6,7,8,9,10)]
r=cert('ref',orig,[nodejob(1,ss)]);r2=cert('ref10',orig,[nodejob(1,ss,10**10)],1,6,11)
for (s,a,b),(_,a2,b2) in zip(r[1]['nodes'],r2[1]['nodes']):
    w=rn.W(float(s),260,384)[0]*math.pi; print('2 s=%.3f ref-lo %.2e hi-ref %.2e'%(s,w-float(a),float(b)-w),'overlap',max(a,a2)<=min(b,b2)); assert max(a,a2)<=min(b,b2) and float(a)-1e-8<=w<=float(b)+1e-8
# 2b the main result file: every node against the reference
M=A.parse('out/main.txt');bad=0;k=0
for j in M.values():
    for s,a,b in j['nodes'][::5]: w=rn.W(float(s),260,384)[0]*math.pi; k+=1; bad+=not(float(a)-1e-8<=w<=float(b)+1e-8)
print('2b main run nodes outside reference:',bad,'of',k); assert bad==0
# 2c disc bound really bounds |W| on complex s? check against sample complex s with complex numerics
P=rn.surf
def Wc(s,nr=120,m=192):
    g,w=np.polynomial.legendre.leggauss(nr);r=(g+1)/2;th=np.arange(m)*2*np.pi/m;R,TT=np.meshgrid(r,th,indexing='ij');x,y=R*np.cos(TT),R*np.sin(TT);z=0*x;tot=0;ab=0
    for inv in(0,1):
        o=rn.surf(rn.J(x,z+1,z,z,z,z),rn.J(y,z,z+1,z,z,z),s,inv);d=[np.array([c.c[i]+z for c in o]) for i in range(6)];_,fx,fy,fxx,fxy,fyy=d
        n=np.cross(fx,fy,axis=0);g2=(n*n).sum(0);dt=lambda a,b:(a*b).sum(0)
        F=(dt(fy,fy)*dt(fxx,n)-2*dt(fx,fy)*dt(fxy,n)+dt(fx,fx)*dt(fyy,n))**2/4/g2**2.5*R*w[:,None]/2*2*np.pi/m; tot+=F.sum();ab+=abs(F).sum()
    return abs(tot),ab
for i in(1,8,12,23,27):
    c,rr,B=float(M[i]['c']),float(M[i]['r']),float(M[i]['B']);v=max(Wc(c+rr*np.exp(1j*t))[1] for t in np.linspace(0,math.pi,9)); print('2c disc',i,'max int|F| on circle %.1f <= B %.1f'%(v,B)); assert v<=B
# 3 crease: (X,Y,(1-2s)Z) flattens at s=1/2
cr=['0 1 0 0 65536 0 0','0 0 1 0 0 65536 0','0 0 0 1 0 0 65536','1 0 0 1 0 0 -131072']
r=cert('crease',cr,[f'1 {D//2} {D//1000} 0 0 {2*10**12}',nodejob(2,[D//2]),f'3 {D//4} {D//100} 0 0 {2*10**12}'],0)
print('3 crease disc at 1/2:',show(r,1),'\n  node at 1/2:',show(r,2),'\n  disc at 1/4:', 'bad' not in r[3]); assert 'bad' in r[1] and 'bad' in r[2] and 'bad' not in r[3]
# 4 the same path reversed: s -> 1-s
Cf={}
for l in co: Cf.setdefault(tuple(l[1:4]),{})[int(l[0])]=[int(x) for x in l[4:]]
rev=[]
for e,d in Cf.items():
    g=lambda k:d.get(k,[0]*3); lin=[lambda i:g(1)[i]+g(2)[i]+g(3)[i],lambda i:-(g(1)[i]+2*g(2)[i]+3*g(3)[i]),lambda i:g(2)[i]+3*g(3)[i],lambda i:-g(3)[i]]
    rev+=[' '.join([str(k),*e,*[str(f(i)) for i in range(3)]]) for k,f in enumerate(lin)]
jobs=[]
for l in open('jobs.txt'):
    v=list(map(int,l.split()))
    if v[0] in (5,12,20): v[1]=D-v[1]; v[4:4+v[3]]=[D-s for s in v[4:4+v[3]]]; jobs.append(' '.join(map(str,v)))
r=cert('rev',rev,jobs)
for i in (5,12,20):
    j=r[i];h=[int(l.split()[1]) for l in open('plan.txt') if int(l.split()[0])==i][0]
    assert all(max(a,p)<=min(b,q) for (_,a,b),(_,p,q) in zip(j['nodes'],M[i]['nodes']))
    w=A.check(j['c'],A.Fr(h,D),j['r'],j['B'],j['nodes'],False); print('4 reversed, interval',i,'sup W\' bound',float(w),'accepted',w<0); assert w>=0
# 5 halfway surface with a changed sign
j1=open('jobs.txt').readline().strip(); h=int(open('plan.txt').readline().split()[1])
for psi in(2,3):
    v=j1.split(); v[-2]=str(10**13); v[-1]=str(2*10**13)   # coarse tolerances: these surfaces are wild
    r=cert(f'psi{psi}',orig,[' '.join(v),nodejob(2,[0],10**13)],psi,6,12); print('5 psi variant',psi,flush=True);print('  ','node s=0:',show(r,2))
    if 'bad' in r[1]: print('   disc job',r[1]['raw'][-90:])
    else: w=A.check(r[1]['c'],A.Fr(h,D),r[1]['r'],r[1]['B'],r[1]['nodes'],True); print('   bound of W\'/s',float(w),'accepted',w<0); assert w>=0
# 6 tampered result files / plans
def run(txt,plan):
    import io,contextlib; open(f'{T}/m','w').write(txt); open(f'{T}/p','w').write(plan)
    with contextlib.redirect_stdout(io.StringIO()): return A.main(f'{T}/p',f'{T}/m',False)
txt=open('out/main.txt').read();plan=open('plan.txt').read()
assert run(txt,plan)==(True,True,True)
L=txt.splitlines(); no12=[l for l in L if not l.startswith('JOB 12 ')]; v=run('\n'.join(no12),plan); print('6 job 12 removed:',v); assert not v[0] and not v[1]
w12=[l for l in L if l.startswith('JOB 12 ')][0].split(); i=w12.index('DISC'); w12[i+1]=str(int(w12[i+1])*100); v=run('\n'.join(no12+[' '.join(w12)]),plan); print('  disc bound times 100:',v); assert not v[1]
v=run(txt,'\n'.join(l for l in plan.splitlines() if not l.startswith('7 '))); print('  plan with a gap:',v); assert not v[1]
print('ALL GEOMETRY TESTS PASSED')
~~~~

<!-- FILE tests/test_extra.py -->
~~~~text
import os; os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
"""Extra tests written by the reviewer. usage: test_extra.py DIR   (DIR holds cert and assemble.py)"""
import sys,os,subprocess,math,tempfile
DIR=sys.argv[1]; sys.path.insert(0,DIR); sys.dont_write_bytecode=True
import assemble as A
from fractions import Fraction as Fr
A.TEST=True; D=1<<26; bad=[]
def ck(name,ok,info=''): print(('ok   ' if ok else 'FAIL '),name,info); ok or bad.append(name)
def cert(co,jobs,psi,dd,dn):
    t=tempfile.mkdtemp(); open(t+'/c','w').write('\n'.join(co)+'\n'); open(t+'/j','w').write('\n'.join(jobs)+'\n')
    p=subprocess.run([DIR+'/cert',t+'/c',t+'/j',t+'/o',str(psi),str(dd),str(dn),'1'],stderr=subprocess.DEVNULL)
    return A.parse(t+'/o') if p.returncode==0 else {}
ident=lambda k,m=65536:[f'{k} 1 0 0 {m} 0 0',f'{k} 0 1 0 0 {m} 0',f'{k} 0 0 1 0 0 {m}']
# E1 coarse nodes: low degree, no tolerance -> the error terms are large and must still cover the truth
nj=lambda i,ss,tol:' '.join(map(str,[i,0,0,len(ss)]+ss+[tol,0]))
sph=ident(1); ell=ident(0)+['1 0 0 1 0 0 65536']
def ellW(s): # exact-ish energy of semi-axes 1,1,1+s
    n=20000;c=1+s;t=0
    for i in range(n):
        th=(i+.5)*math.pi/n;q=math.sqrt(math.cos(th)**2+c*c*math.sin(th)**2);t+=((c/q**3+c/q)/2)**2*2*math.pi*math.sin(th)*q
    return t*math.pi/n
eref=ellW(1.)
for dn in range(2,8):
    r=cert(sph,[nj(1,[D],10**18)],0,6,dn)
    if 1 in r and 'bad' not in r[1]: s,a,b=r[1]['nodes'][0]; ck(f'E1 sphere deg {dn}',a<=4*A.PLO and b>=4*A.PHI,'%.4f %.4f'%(a,b))
    else: ck(f'E1 sphere deg {dn}',False,'no result')
    r=cert(ell,[nj(1,[D],10**18)],0,6,dn)
    if 1 in r and 'bad' not in r[1]: s,a,b=r[1]['nodes'][0]; ck(f'E1 ellipsoid deg {dn}',a<=eref+1e-6 and b>=eref-1e-6,'%.4f %.4f %.4f'%(a,eref,b))
    else: ck(f'E1 ellipsoid deg {dn}',False,'no result')
# E2 disc bound on P=(1+s+s^2+s^3)*sphere: with L=lam(c+r)/lam(c) the exact value of the bound formula is 4 pi L^10 (2-L^4)^(-5/2)
lam=lambda s:1+s+s*s+s**3
sc=ident(0)+ident(1)+ident(2)+ident(3)
for c,r in((0,.002),(0,.1),(.5,.05),(.75,.03)):
    J=cert(sc,[f'1 {int(c*D)} {int(r*D)} 0 0 {2*10**10}'],0,6,12); L=lam(c+int(r*D)/D)/lam(c); ex=4*math.pi*L**10*(2-L**4)**-2.5
    ok=1 in J and 'bad' not in J[1]; B=float(J[1]['B']) if ok else -1
    ck(f'E2 disc c={c} r={r}',ok and ex*(1-1e-9)<=B<=1.25*ex,'B %.4f formula %.4f'%(B,ex))
J=cert(sc,[f'1 0 {int(.2*D)} 0 0 {2**39*100}'],0,6,8); ck('E2 disc with G>1 refused',1 in J and 'bad' in J[1])
# E2b a disc whose edge contains a real crease must be refused although its centre is fine
cr=ident(0)+['1 0 0 1 0 0 -131072']
J=cert(cr,[f'1 {D//4} {int(.26*D)} 0 0 {2**39*1000}'],0,6,8); ck('E2b crease off centre refused',1 in J and 'bad' in J[1])
# E3 slope bound against the worst admissible W: coefficients +-B/r^k, node errors +-e, signs chosen against the bound at a point
def dl(xi,i,x): # l_i(x), l_i'(x) straight from the products
    n=len(xi);d=[xi[i]-xi[j] for j in range(n) if j!=i];o=[xi[j] for j in range(n) if j!=i];v=Fr(1)
    for a,b in zip(d,o): v*=(x-b)/a
    g=Fr(0)
    for m in range(n-1):
        t=1/d[m]
        for a in range(n-1):
            if a!=m: t*=(x-o[a])/d[a]
        g+=t
    return v,g
def adversary(c,h,r,B,xi,zero,e,x,KM):
    n=len(xi);l=[dl(xi,i,x) for i in range(n)]; LL=[2*v+x*g if zero else g for v,g in l]; q=h/r
    sg=[1 if v>=0 else -1 for v in LL]; k0=2 if zero else 0; nodes=[];co={}
    for k in range(k0,KM):
        j=k-k0; ex=((2+j)*x**j if zero else (j*x**(j-1) if j else Fr(0))); er=ex-sum(xx**j*u for xx,u in zip(xi,LL))
        co[k]=1 if er>=0 else -1
    for i,xx in enumerate(xi):
        s=c+h*xx; w=sum(t*B*(q*xx)**k for k,t in co.items()); # true W (minus 16 pi when zero)
        ee=e*s*s if zero else e
        mid=w-sg[i]*ee   # the reported interval contains w at its unfavourable end
        off=(16*A.PLO,16*A.PHI) if zero else (0,0)
        nodes.append((s,mid-ee+off[0],mid+ee+off[1]))
    s=c+h*x; true=sum(t*B*k*(h*x)**(k-2 if zero else k-1)/r**k for k,t in co.items() if k)
    return nodes,true
xi=[Fr(round(1024*math.cos(math.pi*(2*i+1)/12)),1024) for i in range(6)]
import random; random.seed(5); wd=0
for zero in(False,True):
    for q,KM in((Fr(2,5),70),(Fr(9,10),220)):
        for e in(Fr(0),Fr(1,1000)):
            for x in(Fr(1),Fr(1,2),Fr(-7,8),Fr(1,64),Fr(random.randint(1,999),1000)):
                if zero and x<=0: continue
                c=Fr(0) if zero else Fr(1,2);h=Fr(1,20);r=h/q;B=Fr(3)
                nodes,true=adversary(c,h,r,B,xi,zero,e,x,KM); b=A.check(c,h,r,B,nodes,zero)
                ok=b>=true*(1-Fr(1,10**9)); wd+=not ok
                if not ok: print('   zero',zero,'q',q,'e',e,'x',x,'true %.4g bound %.4g'%(true,b))
ck('E3 slope bound against adversarial W',wd==0,f'{wd} violations')
# E3b polynomial of degree < n, no slack: only the subinterval remainder protects the bound between midpoints
f=lambda s:(s-Fr(1,2))**4*1000; nodes=[(Fr(1,2)+x/20,f(Fr(1,2)+x/20),f(Fr(1,2)+x/20)) for x in xi]
b=A.check(Fr(1,2),Fr(1,20),Fr(10**6),Fr(1),nodes,False); ck('E3b subinterval remainder',b>=4000*Fr(1,20)**3,'%.5f >= 0.5'%b)
# E4 plan/coverage and energy
print('FAILED: '+', '.join(bad) if bad else 'ALL EXTRA TESTS PASSED'); sys.exit(bool(bad))
~~~~

<!-- FILE tests/test_perturbed.py -->
~~~~text
import os; os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
"""Reviewer's test: rebuild the program with VALID but bad changes (worse guess p, fatter model, coarse output unit). A sound program must still enclose
the truth; each change makes one error term, normally hidden behind the others, the only protection. usage: test_perturbed.py DIR"""
import sys,os,subprocess,math,tempfile
DIR=sys.argv[1]; T=tempfile.mkdtemp(); D=1<<26; bad=[]
src=open(DIR+'/src/main.rs').read(); tm=open(DIR+'/src/tm.rs').read()
ident=lambda k:[f'{k} 1 0 0 65536 0 0',f'{k} 0 1 0 0 65536 0',f'{k} 0 0 1 0 0 65536']
def build(name,reps):
    s=src
    for o,n in reps: assert s.count(o)>=1,(name,o); s=s.replace(o,n)
    d=f'{T}/{name}'; os.makedirs(d); open(d+'/main.rs','w').write(s); open(d+'/tm.rs','w').write(tm)
    subprocess.run(['rustc','--edition','2021','-C','opt-level=2','-C','overflow-checks=on','-o',d+'/cert',d+'/main.rs'],check=True,capture_output=True); return d
def run(d,co,s,tol,psi=0):
    open(d+'/c','w').write('\n'.join(co)+'\n'); open(d+'/j','w').write(f'1 0 0 1 {s} {tol} 0\n')
    if os.path.exists(d+'/o'): os.remove(d+'/o')
    p=subprocess.run([d+'/cert',d+'/c',d+'/j',d+'/o',str(psi),'6','10','1'],capture_output=True,text=True); return open(d+'/o').read().split(),p.stderr
def ellW(c,n=20000):
    t=0
    for i in range(n):
        th=(i+.5)*math.pi/n;q=math.sqrt(math.cos(th)**2+c*c*math.sin(th)**2);t+=((c/q**3+c/q)/2)**2*2*math.pi*math.sin(th)*q
    return t*math.pi/n
def ck(name,d,unit=2.**-60,tol=10**16):
    for sh,co,ref in(('sphere',ident(1),4*math.pi),('ellipsoid',ident(0)+['1 0 0 1 0 0 65536'],ellW(2.))):
        w,_=run(d,co,D,tol); ok='NODES' in w
        if ok: i=w.index('NODES'); a,b=int(w[i+3])*unit,int(w[i+4])*unit; ok=a<=ref+1e-6 and ref-1e-6<=b
        print('ok   ' if ok else 'FAIL ',name,sh,'%.5f %.5f %.5f'%(a,ref,b) if 'NODES' in w else 'refused'); ok or bad.append(name+' '+sh)
P='let Some(p) = guess_rsqrt(&g, n) else'
ck('plain',build('plain',[]))
ck('p 2% too small',build('small',[(P,'let Some(p) = guess_rsqrt(&g, n).map(|p| { let mut q = p.scale(1003, 10); q.e = 0; q }) else')]))
ck('p 2% too big',build('big',[(P,'let Some(p) = guess_rsqrt(&g, n).map(|p| { let mut q = p.scale(1045, 10); q.e = 0; q }) else')]))
F='// F0 = M^2 p^5'
ck('F0 + 1/16 +- 1/16',build('fat',[(F,'let f0 = f0.add(&T::cst(1, 4)).widen(1, 4);')]))
ck('F0 - 1/16 +- 1/16',build('fat2',[(F,'let f0 = f0.add(&T::cst(-1, 4)).widen(1, 4);')]))
ck('output unit 1/8',build('unit',[('const QI: i32 = 60;','const QI: i32 = 3;')]),1/8,1000)
d=build('r3',[('// r <= 2^50 sqrt3 < r+1','eprintln!("SQ3 {} {} {}", r3.c[0], r3.e, r3.s);')]); _,e=run(d,ident(1),D,10**18,1)
v=[l.split() for l in e.splitlines() if l.startswith('SQ3')][0]; c,er,s=map(int,v[1:]); ok=(c-er)**2<=3*4**s<=(c+er)**2
print('ok   ' if ok else 'FAIL ','sqrt3 enclosed'); ok or bad.append('sqrt3')
print('FAILED: '+', '.join(bad) if bad else 'ALL PERTURBATION TESTS PASSED'); sys.exit(bool(bad))
~~~~

## The same program for the straight line to a round sphere

Its main.rs differs from the one above by four lines (search for "last leg").

<!-- FILE last-leg/src/main.rs -->
~~~~text
// Integer certificate checker.  See METHOD.md.  All quantities are integers with explicit dyadic scales.
#![forbid(unsafe_code)]
mod tm;
use tm::*;
use std::io::Write;
const Q: i32 = 40;          // scale of the scalar bounds
const QI: i32 = 60;         // scale of the integrals
const SB: i32 = 26;         // s, centres and radii are integers / 2^26
const MAXDEPTH: u32 = 44;

#[derive(Clone)] struct J([T; 6]);      // value, x, y, xx, xy, yy   (derivatives in the chart coordinates)
impl J {
    fn cst(t: T) -> J { let z = T::zero; J([t, z(), z(), z(), z(), z()]) }
    fn lin(f: impl Fn(usize) -> T) -> J { J([f(0), f(1), f(2), f(3), f(4), f(5)]) }
    fn add(&self, o: &J) -> J { J::lin(|i| self.0[i].add(&o.0[i])) }
    fn sub(&self, o: &J) -> J { J::lin(|i| self.0[i].sub(&o.0[i])) }
    fn neg(&self) -> J { J::lin(|i| self.0[i].neg()) }
    fn scale(&self, k: i64, j: i32) -> J { J::lin(|i| self.0[i].scale(k, j)) }
    fn mul(&self, o: &J, n: usize) -> J {
        let (a, b) = (&self.0, &o.0); let m = |i: usize, j: usize| a[i].mul(&b[j], n);
        J([m(0, 0), m(1, 0).add(&m(0, 1)), m(2, 0).add(&m(0, 2)),
           m(3, 0).add(&m(1, 1).scale(2, 0)).add(&m(0, 3)),
           m(4, 0).add(&m(1, 2)).add(&m(2, 1)).add(&m(0, 4)),
           m(5, 0).add(&m(2, 2).scale(2, 0)).add(&m(0, 5))])
    }
}
/// model of 1/f, or None. Proves f != 0 on the cell.
fn inverse(f: &T, n: usize) -> Option<T> {
    let q = guess_inv(f, n)?;
    let d = T::cst(1, 0).sub(&f.mul(&q, n)).sup_q(Q)?;       // |1-fq| <= d/2^Q
    if d >= 1 << (Q - 2) { return None; }
    // |1/f - q| = |q||th/(1-th)| <= |q| d/(1-d)
    let rel = (d << Q) / ((1 << Q) - d) + 1;
    let a = q.sup();                                          // < 2^63, rel < 2^39
    Some(q.widen(a * rel, q.s + Q))
}
/// num/den with derivatives, iden = model of 1/den value
fn jdiv(a: &J, c: &J, i: &T, n: usize) -> J {
    let (a, c) = (&a.0, &c.0); let m = |x: &T, y: &T| x.mul(y, n);
    let p = m(&a[0], i);
    let px = m(&a[1].sub(&m(&p, &c[1])), i); let py = m(&a[2].sub(&m(&p, &c[2])), i);
    let xx = m(&a[3].sub(&m(&px, &c[1]).scale(2, 0)).sub(&m(&p, &c[3])), i);
    let xy = m(&a[4].sub(&m(&px, &c[2])).sub(&m(&py, &c[1])).sub(&m(&p, &c[4])), i);
    let yy = m(&a[5].sub(&m(&py, &c[2]).scale(2, 0)).sub(&m(&p, &c[5])), i);
    J([p, px, py, xx, xy, yy])
}
type C = (J, J); // complex jet
fn cm(a: &C, b: &C, n: usize) -> C { (a.0.mul(&b.0, n).sub(&a.1.mul(&b.1, n)), a.0.mul(&b.1, n).add(&a.1.mul(&b.0, n))) }
fn ca(a: &C, b: &C) -> C { (a.0.add(&b.0), a.1.add(&b.1)) }
fn cs(a: &C, b: &C) -> C { (a.0.sub(&b.0), a.1.sub(&b.1)) }
fn ci(a: &C) -> C { (a.1.neg(), a.0.clone()) }
fn re(a: &C, b: &C, n: usize) -> J { a.0.mul(&b.0, n).add(&a.1.mul(&b.1, n)) } // Re(a conj b)

#[derive(Clone, Copy)] struct Cell { ch: u8, x: i64, y: i64, kx: i32, ky: i32, depth: u32 } // centre x/2^(kx), half width 2^-kx (x odd or 0..), same for y
struct Surf { co: Vec<[i64; 7]>, psi: i32 } // psi: 1 the true one, 0 none, 2 and 3 sabotaged ones (self-tests only)
/// chart box -> (a,b) homogeneous coordinates z=a/b
fn chart(c: &Cell, n: usize) -> (C, C) {
    let one = T::cst(1, 0); let z = T::zero;
    let x = J([T::affine(c.x, 1, c.kx, 0), one.clone(), z(), z(), z(), z()]);
    let y = J([T::affine(c.y, 1, c.ky, 1), z(), one.clone(), z(), z(), z()]);
    let o = J::cst(one); let zz = J::cst(z());
    match c.ch {
        0 => ((x, y), (o, zz)),
        1 => ((o, zz), (x, y)),
        k => { // x=m in [0,1], y=t in [-1,1]; q = 2m+(1-m)(1+t^2)/2 ; a = i^(k-2) q , b = 1-it
            let q = x.scale(2, 0).add(&o.sub(&x).mul(&o.add(&y.mul(&y, n)), n).scale(1, 1));
            let a = if k == 2 { (q, zz) } else { (zz, q) };
            (a, (o, y.neg())) }
    }
}
fn roots() -> [Cell; 4] {
    let c = |ch, x, y, kx, ky| Cell { ch, x, y, kx, ky, depth: 0 };
    // x in [0,1/2] = 1/4 +- 1/4 ; y in [-1/2,1/2] ; charts 2,3: m in [0,1], t in [-1,1]. chart y-width 1/2: 0 +- 2^-1
    [c(0, 1, 0, 2, 1), c(1, 1, 0, 2, 1), c(2, 1, 0, 1, 0), c(3, 1, 0, 1, 0)]
}
fn split(c: &Cell, dir: usize) -> [Cell; 2] {
    let mut a = *c; a.depth += 1; let mut b = a;
    if dir == 0 { a.kx += 1; b.kx += 1; a.x = 2 * c.x - 1; b.x = 2 * c.x + 1; } else { a.ky += 1; b.ky += 1; a.y = 2 * c.y - 1; b.y = 2 * c.y + 1; }
    [a, b]
}
type Base = [[J; 3]; 4];
/// models of Psi(+C0), C1, C2, C3 with their derivatives on the cell
fn base(sf: &Surf, c: &Cell, n: usize) -> Option<Base> {
    let (a, b) = chart(c, n);
    let zero = || J::cst(T::zero());
    let mut out: Base = std::array::from_fn(|_| std::array::from_fn(|_| zero()));
    if sf.psi != 0 {
        let r3 = { let r = isqrt(3u128 << 100); let mut t = T::cst(r as i64, 50); t.e = 1; t }; // r <= 2^50 sqrt3 < r+1
        let (a2, b2, ab) = (cm(&a, &a, n), cm(&b, &b, n), cm(&a, &b, n));
        let (a4, b4, m) = (cm(&a2, &a2, n), cm(&b2, &b2, n), cm(&ab, &ab, n));
        let r = J::cst(r3.scale(2, 0)); let m = (m.0.mul(&r, n), m.1.mul(&r, n));
        let dif = cs(&a4, &b4); let d = ca(&dif, &m); let ds = cs(&dif, &m);
        let half = |x: C| (x.0.scale(1, 1), x.1.scale(1, 1));
        let nn = [ci(&cm(&ab, &cs(&a2, &b2), n)), cm(&ab, &ca(&a2, &b2), n), half(ci(&ca(&a4, &b4)))];
        let dd = re(&d, &d, n);
        let mut aa = [re(&nn[0], &d, n), re(&nn[1], &d, n), re(&nn[2], &d, n)];
        let n2 = re(&nn[0], &nn[0], n).add(&re(&nn[1], &nn[1], n)).add(&re(&nn[2], &nn[2], n));
        let cc = n2.scale(1, 1).sub(&re(&ds, &d, n).scale(1, 3)).add(&aa[2]).add(&dd.scale(1, 2));
        // self-tests only: psi=2 flips the sign of the D* term of C, psi=3 the sign of the e3 term of A
        let cc = if sf.psi == 2 { cc.add(&re(&ds, &d, n).scale(1, 2)) } else { cc };
        aa[2] = aa[2].add(&dd.scale(if sf.psi == 3 { -1 } else { 1 }, 1));
                        let ic = inverse(&cc.0[0], n)?;
        for k in 0..3 { out[0][k] = jdiv(&aa[k], &cc, &ic, n); }
    }
    let (aa, bb) = (re(&a, &a, n), re(&b, &b, n)); let den = aa.add(&bb);
    let id = inverse(&den.0[0], n)?;
    let abr = re(&a, &b, n).scale(2, 0); let abi = a.1.mul(&b.0, n).sub(&a.0.mul(&b.1, n)).scale(2, 0); // 2 Im(a conj b)
    let p = [jdiv(&abr, &den, &id, n), jdiv(&abi, &den, &id, n), jdiv(&bb.sub(&aa), &den, &id, n)];
    let mut mono: std::collections::BTreeMap<[i64; 3], J> = Default::default();
    mono.insert([0, 0, 0], J::cst(T::cst(1, 0)));
    fn get(e: [i64; 3], p: &[J; 3], n: usize, mono: &mut std::collections::BTreeMap<[i64; 3], J>) -> J {
        if let Some(j) = mono.get(&e) { return j.clone(); }
        let k = (0..3).rev().find(|&k| e[k] > 0).unwrap(); let mut f = e; f[k] -= 1;
        let r = if f == [0, 0, 0] { p[k].clone() } else { get(f, p, n, mono).mul(&p[k], n) };
        mono.insert(e, r.clone()); r }
    for l in &sf.co {
        let j = get([l[1], l[2], l[3]], &p, n, &mut mono);
        for d in 0..3 { if l[4 + d] != 0 { let o = &mut out[l[0] as usize][d]; *o = o.add(&j.scale(l[4 + d], 16)); } }
    }
    if sf.psi == 5 { // last leg: S_t = (1-t)(Psi + K) + t Q ; table rows 1 = K = C1+C2+C3, rows 2 = Q (scaled rotation of the sphere point)
        for d in 0..3 { let st = out[0][d].add(&out[1][d]); let q = out[2][d].clone();
            out[1][d] = q.sub(&st); out[0][d] = st; out[2][d] = zero(); out[3][d] = zero(); }
    }
    Some(out)
}
fn dot(a: [&T; 3], b: [&T; 3], n: usize) -> T { a[0].mul(b[0], n).add(&a[1].mul(b[1], n)).add(&a[2].mul(b[2], n)) }
fn cross(a: [&T; 3], b: [&T; 3], n: usize) -> [T; 3] {
    let f = |i: usize, j: usize| a[i].mul(b[j], n).sub(&a[j].mul(b[i], n)); [f(1, 2), f(2, 0), f(0, 1)] }
fn r3(a: &[T; 3]) -> [&T; 3] { [&a[0], &a[1], &a[2]] }

/// split direction heuristic (irrelevant for correctness)
fn direction(t: &T, from: usize) -> usize {
    let (mut u, mut v) = (0i128, 0i128);
    for d in from..=t.deg { for j in 0..=d { let x = t.c[row(d) + j].unsigned_abs() as i128; u += x * (d - j) as i128; v += x * j as i128; } }
    (v > u) as usize
}
enum Res<X> { Ok(X), Split(usize) }

/// enclosure (lo,hi)/2^QI of the integral of H^2 dA over the cell at parameter s/2^SB
fn node(b: &Base, c: &Cell, s: i64, n: usize) -> Res<(i128, i128)> {
    // derivatives of P_s by Horner
    let d: [[T; 3]; 5] = std::array::from_fn(|i| std::array::from_fn(|k| {
        let g = |j: usize| &b[j][k].0[i + 1];
        g(3).scale(s, SB).add(g(2)).scale(s, SB).add(g(1)).scale(s, SB).add(g(0)) }));
    let [x, y, xx, xy, yy] = &d; let (x, y) = (r3(x), r3(y));
    let nv = cross(x, y, n); let nr = r3(&nv);
    let g = dot(nr, nr, n);
    let Some(p) = guess_rsqrt(&g, n) else { return Res::Split(direction(&g, 1)) };
    let dir = direction(&p, p.deg.saturating_sub(2).max(1));
    let p2 = p.mul(&p, n);
    let th = T::cst(1, 0).sub(&g.mul(&p2, n)).sup_q(Q);
    let Some(th) = th else { return Res::Split(dir) };
    if th >= 1 << (Q - 2) { return Res::Split(dir); }
    let (e, f, gg) = (dot(x, x, n), dot(x, y, n), dot(y, y, n));
    let m = e.mul(&dot(r3(yy), nr, n), n).sub(&f.mul(&dot(r3(xy), nr, n), n).scale(2, 0)).add(&gg.mul(&dot(r3(xx), nr, n), n));
    let mp = m.mul(&p2, n); let f0 = mp.mul(&mp, n).mul(&p, n);     // F0 = M^2 p^5
    // integral over [-1,1]^2 at scale s0 = f0.s + 20
    let (mut lo, mut hi) = (0i128, 0i128);
    for d in 0..=f0.deg { for j in 0..=d { let i = d - j; if i % 2 == 0 && j % 2 == 0 {
        let num = (f0.c[row(d) + j] as i128) << 22; let q = ((i + 1) * (j + 1)) as i128;
        lo += num.div_euclid(q); hi += num.div_euclid(q) + 1; } } }
    let er = (f0.e as i128) << 22; lo -= er; hi += er;
    // factor (1-th)^(-5/2) in [1-k,1+k], k = (1-d)^-3 - 1  (F0 >= 0)
    let one = 1i128 << Q; let iv = (one << Q) / (one - th) + 1;     // >= 1/(1-d), < 2^(Q+1)
    let up = |a: i128, b: i128| ((a * b) >> Q) + 1;
    let kap = up(up(iv, iv), iv) - one;
    let sh = f0.s + 20 + 2 + c.kx + c.ky;                            // /4 and the half widths 2^-kx 2^-ky
    let (Some(lo), Some(hi)) = (shift_dn(lo, QI - sh), shift_dn(hi, QI - sh)) else { return Res::Split(dir) };
    let (lo, hi) = (lo.max(0), hi + 1);
    if hi >= 1 << 80 { return Res::Split(dir); }
    let ex = up(hi, kap);
    let r = (lo - ex, hi + ex);
    if r.1 - r.0 > TOL.with(|t| t.get()) { return Res::Split(dir); }
    Res::Ok(r)
}
thread_local! { static TOL: std::cell::Cell<i128> = const { std::cell::Cell::new(0) }; static TOLB: std::cell::Cell<i128> = const { std::cell::Cell::new(0) }; }

/// disc |s-c|<=r (complex): bound /2^Q of the integral of |H^2 dA| over the cell; proves g != 0 there
fn disc(b: &Base, c: &Cell, s: i64, r: i64, n: usize) -> Res<i128> {
    // re-centre: P_{c+t} = sum t^k Q_k
    let q: [[[T; 3]; 5]; 4] = std::array::from_fn(|k| std::array::from_fn(|i| std::array::from_fn(|l| {
        let g = |j: usize| &b[j][l].0[i + 1];
        match k {
            0 => g(3).scale(s, SB).add(g(2)).scale(s, SB).add(g(1)).scale(s, SB).add(g(0)),
            1 => g(3).scale(3 * s, SB).add(&g(2).scale(2, 0)).scale(s, SB).add(g(1)),
            2 => g(3).scale(3 * s, SB).add(g(2)),
            _ => g(3).clone() } })));
    fn conv(a: &[T], b: &[T], n: usize) -> Vec<T> { let mut o = vec![T::zero(); a.len() + b.len() - 1];
        for (i, x) in a.iter().enumerate() { for (j, y) in b.iter().enumerate() { o[i + j] = o[i + j].add(&x.mul(y, n)); } } o }
    let col = |i: usize, l: usize| -> Vec<T> { (0..4).map(|k| q[k][i][l].clone()).collect() };
    let addv = |a: Vec<T>, b: Vec<T>, neg: bool| -> Vec<T> { a.iter().zip(&b).map(|(x, y)| if neg { x.sub(y) } else { x.add(y) }).collect() };
    let v: Vec<Vec<Vec<T>>> = (0..5).map(|i| (0..3).map(|l| col(i, l)).collect()).collect();
    let nv: Vec<Vec<T>> = [(1, 2), (2, 0), (0, 1)].iter().map(|&(i, j)| addv(conv(&v[0][i], &v[1][j], n), conv(&v[0][j], &v[1][i], n), true)).collect();
    let dt = |a: &Vec<Vec<T>>, b: &Vec<Vec<T>>| addv(addv(conv(&a[0], &b[0], n), conv(&a[1], &b[1], n), false), conv(&a[2], &b[2], n), false);
    let g = dt(&nv, &nv);
    let Some(p) = guess_rsqrt(&g[0], n) else { return Res::Split(direction(&g[0], 1)) };
    let dir = direction(&p, 1); let bad = Res::Split(dir);
    let p2 = p.mul(&p, n); let one = 1i128 << Q;
    let Some(d0) = T::cst(1, 0).sub(&g[0].mul(&p2, n)).sup_q(Q) else { return bad };
    if d0 >= one / 4 { return bad; }
    let up = |a: i128, b: i128| -> Option<i128> { if a.leading_zeros() + b.leading_zeros() < 130 { None } else { Some(((a * b) >> Q) + 1) } };
    let rr = (r as i128) << (Q - SB);
    let f = || -> Option<i128> {
        let mut gsum = d0; let mut rk = one;
        for k in 1..g.len() { rk = up(rk, rr)?; gsum += up(g[k].mul(&p2, n).sup_q(Q)?, rk)?; }
        if gsum >= one - one / 64 { return None; }
        let (e, ff, gg) = (dt(&v[0], &v[0]), dt(&v[0], &v[1]), dt(&v[1], &v[1]));
        let w = |i: usize| dt(&v[i], &nv);
        let m = addv(addv(conv(&e, &w(4), n), conv(&ff, &w(3), n).iter().map(|t| t.scale(2, 0)).collect(), true), conv(&gg, &w(2), n), false);
        let p3 = p2.mul(&p, n); let mut ms = 0; let mut rk = one;
        for t in &m { ms += up(t.mul(&p3, n).sup_q(Q)?, rk)?; rk = up(rk, rr)?; }
        let ip = up(p.mul(&g[0], n).sup_q(Q)?, (one << Q) / (one - d0) + 1)?;     // >= 1/p
        let l = one - gsum;                                                         // > 0, |g p^2| >= l
        let sl = isqrt((l as u128) << Q) as i128;                                   // <= sqrt(l) 2^Q
        let i = up((one << Q) / l + 1, (one << Q) / l + 1)?; let i = up(i, (one << Q) / sl + 1)?; // >= l^(-5/2)
        let x = up(up(up(ms, ms)?, ip)?, i)?;                                       // sup of 4|F|
        shift_up(x, -(c.kx + c.ky))                                                 // * area(4 hx hy) / 4
    };
    match f() { Some(x) if x <= TOLB.with(|t| t.get()) => Res::Ok(x), _ => bad }
}
/// adaptive exact partition of the half sphere; `f` is summed over the leaves
fn sweep<X>(sf: &Surf, n: usize, mut f: impl FnMut(&Base, &Cell) -> Res<X>, mut acc: impl FnMut(X)) -> Result<u64, String> {
    let mut st: Vec<Cell> = roots().to_vec(); let mut cnt = 0;
    while let Some(c) = st.pop() {
        let dir = match base(sf, &c, n) {
            None => (c.kx > c.ky) as usize,
            Some(b) => match f(&b, &c) { Res::Ok(x) => { acc(x); cnt += 1; continue; } Res::Split(d) => d } };
        if c.depth >= MAXDEPTH { return Err(format!("no proof at depth {} chart {} x={}/2^{} y={}/2^{}", c.depth, c.ch, c.x, c.kx, c.y, c.ky)); }
        if cnt > 400000 { return Err("too many cells".into()); }
        let [a, b] = split(&c, dir); st.push(b); st.push(a);
    }
    Ok(cnt)
}
/// job line: id c r n s_1..s_n tol tolB   (c,r,s in units 2^-26; r=0: no disc)
fn job(sf: &Surf, l: &[i64], nd: usize, nn: usize) -> String {
    let t0 = std::time::Instant::now();
    let (id, c, r, k) = (l[0], l[1], l[2], l[3] as usize); let ss = &l[4..4 + k];
    assert!(c.abs() <= 2 << SB && r >= 0 && r < 1 << SB && ss.iter().all(|s| s.abs() <= 2 << SB));
    TOL.with(|t| t.set(l[4 + k] as i128)); TOLB.with(|t| t.set(l[5 + k] as i128));
    assert!(l.len() == 6 + k);
    let mut o = format!("JOB {} c {} r {}", id, c, r);
    if sf.psi != 1 { o += &format!(" TEST-SURFACE {}", sf.psi); }
    if r > 0 { let mut b = 0i128;
        match sweep(sf, nd, |bs, ce| disc(bs, ce, c, r, nd), |x| b += x) {
            Ok(n) => o += &format!(" DISC {} cells {}", 2 * b, n), Err(e) => return o + " REFUSED disc: " + &e } }
    let t1 = t0.elapsed().as_secs();
    if k > 0 {
        let mut tot = vec![(0i128, 0i128); k];
        // try the nodes in the order last, first, others, so that failing cells are split early
        let ord: Vec<usize> = std::iter::once(k - 1).chain(0..k - 1).collect();
        let res = sweep(sf, nn, |bs, ce| { let mut v = vec![(0, 0); k];
            for &i in &ord { match node(bs, ce, ss[i], nn) { Res::Ok(x) => v[i] = x, Res::Split(d) => return Res::Split(d) } } Res::Ok(v) },
            |v| for i in 0..k { tot[i].0 += v[i].0; tot[i].1 += v[i].1; });
        match res { Ok(n) => { o += &format!(" NODES {}", k); for i in 0..k { o += &format!(" {} {} {}", ss[i], 2 * tot[i].0, 2 * tot[i].1); } o += &format!(" cells {}", n); }
            Err(e) => return o + " REFUSED nodes: " + &e }
    }
    o + &format!(" secs {} {} END", t1, t0.elapsed().as_secs() - t1)
}
fn ints(l: &str) -> Vec<i64> { l.split_whitespace().map(|x| x.parse().expect("integer")).collect() }
/// arithmetic self-test server: reads two models and an op, prints the result (compared in Python with exact rationals)
fn arith() {
    let mut l = String::new();
    while { l.clear(); std::io::stdin().read_line(&mut l).unwrap() > 0 } {
        let v = ints(&l); let (op, n, da, db) = (v[0], v[1] as usize, v[2] as usize, v[3] as usize);
        let mut a = T::zero(); let mut b = T::zero(); let mut p = 4;
        for (t, d) in [(&mut a, da), (&mut b, db)] { t.deg = d; t.s = v[p] as i32; t.e = v[p + 1]; p += 2; for i in 0..row(d + 1) { t.c[i] = v[p]; p += 1; } }
        let r = match op { 0 => Some(a.mul(&b, n)), 1 => Some(a.add(&b)), 2 => Some(a.sub(&b)), 3 => Some(a.scale(v[p], v[p + 1] as i32)),
            4 => inverse(&a, n), 5 => guess_rsqrt(&a, n), 6 => Some(a.widen(v[p] as i128, v[p + 1] as i32)), _ => None };
        match r { None => println!("none"), Some(r) => { print!("{} {} {}", r.deg, r.s, r.e); for i in 0..row(r.deg + 1) { print!(" {}", r.c[i]); } println!(); } }
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() == 2 && a[1] == "arith" { return arith(); }
    if a.len() != 8 { eprintln!("usage: cert coeffs jobs out psi(1) degDisc degNode threads"); std::process::exit(2); }
    let co: Vec<[i64; 7]> = std::fs::read_to_string(&a[1]).unwrap().lines().filter(|l| !l.trim().is_empty()).map(|l| ints(l).try_into().expect("7 columns")).collect();
    assert!(co.iter().all(|l| (0..=3).contains(&l[0]) && l[1..4].iter().all(|e| (0..=9).contains(e)) && l[4..].iter().all(|x| x.abs() < 1 << 40)));
    // symmetry P(-z) = diag(-1,-1,1) P(z) of the polynomial part: components 1,2 odd, 3 even in (X,Y)
    assert!(co.iter().all(|l| if (l[1] + l[2]) % 2 == 0 { l[4] == 0 && l[5] == 0 } else { l[6] == 0 }), "symmetry");
    let sf = Surf { co, psi: a[4].parse().unwrap() };
    let (nd, nn, th): (usize, usize, usize) = (a[5].parse().unwrap(), a[6].parse().unwrap(), a[7].parse().unwrap());
    assert!(nd <= NMAX && nn <= NMAX && nd >= 1 && nn >= 1);
    let old = std::fs::read_to_string(&a[3]).unwrap_or_default();
    let done: Vec<i64> = old.lines().filter(|l| l.starts_with("JOB")).map(|l| l.split_whitespace().nth(1).unwrap().parse().unwrap()).collect();
    let jobs: Vec<Vec<i64>> = std::fs::read_to_string(&a[2]).unwrap().lines().map(ints).filter(|j| !j.is_empty() && !done.contains(&j[0])).collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let out = std::sync::Mutex::new(std::fs::OpenOptions::new().create(true).append(true).open(&a[3]).unwrap());
    std::thread::scope(|s| for _ in 0..th { s.spawn(|| loop {
        let i = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst); if i >= jobs.len() { break; }
        let r = job(&sf, &jobs[i], nd, nn);
        writeln!(out.lock().unwrap(), "{}", r).unwrap(); }); });
}
~~~~

<!-- FILE last-leg/coeffs.txt -->
~~~~text
1 0 0 0 0 0 627305
1 0 0 1 0 0 -538457
1 0 1 0 1302998 -219543 0
1 0 1 1 -931588 -224595 0
1 0 2 0 0 0 -1102030
1 0 2 1 0 0 600769
1 0 3 0 -505479 -135224 0
1 1 0 0 272971 872578 0
1 1 0 1 193305 -1118306 0
1 1 1 0 0 0 -386038
1 1 1 1 0 0 -155853
1 1 2 0 63686 -81460 0
1 2 0 0 0 0 -934582
1 2 0 1 0 0 367715
1 2 1 0 -841870 -64636 0
1 3 0 0 86302 -507903 0
2 1 0 0 359600 674250 0
2 0 1 0 674250 -359600 0
2 0 0 1 0 0 -764150
~~~~

<!-- FILE last-leg/jobs.txt -->
~~~~text
1 3355443 6375342 16 6694706 6566903 6314574 5950827 5485493 4938234 4328712 3683143 3027743 2382174 1772652 1225393 760059 396312 143983 16180 3000000000 2200000000000
2 10066329 6375342 16 13405592 13277789 13025460 12661713 12196379 11649120 11039598 10394029 9738629 9093060 8483538 7936279 7470945 7107198 6854869 6727066 3000000000 2200000000000
3 16777216 6375342 16 20116479 19988676 19736347 19372600 18907266 18360007 17750485 17104916 16449516 15803947 15194425 14647166 14181832 13818085 13565756 13437953 3000000000 2200000000000
4 23488102 6375342 16 26827365 26699562 26447233 26083486 25618152 25070893 24461371 23815802 23160402 22514833 21905311 21358052 20892718 20528971 20276642 20148839 3000000000 2200000000000
5 30198988 6375342 16 33538251 33410448 33158119 32794372 32329038 31781779 31172257 30526688 29871288 29225719 28616197 28068938 27603604 27239857 26987528 26859725 3000000000 2200000000000
6 36909875 6375342 16 40249138 40121335 39869006 39505259 39039925 38492666 37883144 37237575 36582175 35936606 35327084 34779825 34314491 33950744 33698415 33570612 3000000000 2200000000000
7 43620761 6375342 16 46960024 46832221 46579892 46216145 45750811 45203552 44594030 43948461 43293061 42647492 42037970 41490711 41025377 40661630 40409301 40281498 3000000000 2200000000000
8 50331648 6375342 16 53670911 53543108 53290779 52927032 52461698 51914439 51304917 50659348 50003948 49358379 48748857 48201598 47736264 47372517 47120188 46992385 3000000000 2200000000000
9 57042534 6375342 16 60381797 60253994 60001665 59637918 59172584 58625325 58015803 57370234 56714834 56069265 55459743 54912484 54447150 54083403 53831074 53703271 3000000000 2200000000000
10 63753420 6375342 16 67092683 66964880 66712551 66348804 65883470 65336211 64726689 64081120 63425720 62780151 62170629 61623370 61158036 60794289 60541960 60414157 3000000000 2200000000000
~~~~

<!-- FILE last-leg/plan.txt -->
~~~~text
1 3355648
2 3355648
3 3355648
4 3355648
5 3355648
6 3355648
7 3355648
8 3355648
9 3355648
10 3355648
~~~~

<!-- FILE last-leg/leg.py -->
~~~~text
#!/usr/bin/env python3
"""Exact-rational last step for the leg S_t=(1-t)P_1+tQ, 0<=t<=1: immersion on discs covering [0,1], and an upper bound of W itself.
Same argument as METHOD.md part C with the operator L = identity (|L x^k|<=1<=k+2, so Rule.tail is still valid)."""
import sys, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import assemble as A
from fractions import Fraction as F
A.L=lambda p,zero:p; A.TEST=True
J=A.parse(sys.argv[1]); iv=[];im=[];worst=F(0)
for l in open(sys.argv[2]):
    i,h=map(int,l.split());h=F(h,A.D)
    if i not in J or 'bad' in J[i]: sys.exit('job %d missing or refused: %s'%(i,J.get(i,{}).get('raw','')[-150:]))
    j=J[i];assert 'TEST-SURFACE 5 ' in j['raw'];c,r,B=j['c'],j['r'],j['B'];assert 0<h<r
    R=A.rule([(s-c)/h for s,_,_ in j['nodes']],False);m=[(a+b)/2 for _,a,b in j['nodes']];e=[(b-a)/2 for _,a,b in j['nodes']]
    p=[sum(x*q[k] for x,q in zip(m,R.Lell)) for k in range(R.n)];w=F(0)
    for k,x0 in enumerate(R.J):
        a,b=A.shift_sup(p,x0,R.d);w=max(w,a+b+sum(x*y for x,y in zip(e,R.lam[k]))+B*R.tail(k,h/r))
    print('t in [%.4f,%.4f]  W <= %s pi'%(max(c-h,0),c+h,A.dec(w/A.PLO)));worst=max(worst,w);iv.append((c-h,c+h));im.append((c-r,c+r))
def cov(I):
    x=F(0)
    for a,b in sorted(I):
        if a>x:return False
        x=max(x,b)
    return x>=1
ok=cov(iv) and cov(im) and worst<8*A.PLO
print('immersion on [0,1] and W < 8 pi:','CERTIFIED' if ok else 'REFUSED'); sys.exit(not ok)
~~~~

<!-- FILE last-leg/run.sh -->
~~~~text
#!/bin/sh
# needs the files of the main program one folder up; under a minute on 4 cores
set -e; cd "$(dirname "$0")"; mkdir -p out; cp ../src/tm.rs src/; cp ../assemble.py ../build.sh .; rm -f out/main.txt; sh build.sh; ./cert coeffs.txt jobs.txt out/main.txt 5 6 14 4; python3 -I leg.py out/main.txt plan.txt | tee out/result.txt
~~~~
