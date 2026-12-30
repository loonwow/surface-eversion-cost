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

# PART 2. The full argument (LaTeX source of the draft)

Pictures and data files named in it are not included; nothing depends on them.

~~~~latex
\documentclass[11pt]{amsart}
\usepackage[T1]{fontenc}\usepackage{lmodern}\usepackage[margin=1in]{geometry}\usepackage{microtype,amssymb,booktabs,caption,graphicx,pgfplots,xcolor,listings,longtable}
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
orientation along which the Willmore energy $\int H^2\,dA$ never exceeds $16\pi$. The whole eversion is one explicit formula, a polynomial in the time $s\in[-1,1]$. At $s=0$ it passes through a known halfway surface with energy exactly $16\pi$, and from there the energy falls at every moment to the value $4\pi$ of a round sphere. That it falls, and that every surface is smooth, is computed with guaranteed error bounds by two programs. One of them is run and proved sound inside the proof assistant Lean, relative to stated hypotheses; for the last $2\,\%$ of the time it shows only that the energy stays below $7.71\,\pi$. Together with the known lower bound this would make $16\pi$ the exact cost among smooth eversions.
\textbf{Status:} the argument, the programs and the checks were all produced by an AI system. No mathematician has reviewed them, and the result should not be cited as proved.
\end{abstract}
\maketitle

\section{Introduction}
Smale \cite{SmaleImm} showed that the sphere can be turned inside out through immersions. For an immersion $f\colon\Sp\to\R^3$ with principal curvatures $\kappa_1,\kappa_2$ let
\[ \W(f)=\int_{\Sp}H^2\,dA,\qquad H=\tfrac12(\kappa_1+\kappa_2), \]
so round spheres have $\W=4\pi$, the least possible value. How large must $\W$ become during an eversion? Every eversion has a moment with four sheets through one point (Max and Banchoff; proofs in \cite{Hughes,Nowik}), and
four sheets through one point cost at least $16\pi$ \cite{LY}. Kusner conjectured in 1984 that $16\pi$ is enough; see \cite{Sul} for the numerical eversion, \cite{Riv} for the minmax approach, and
\cite{MBS}, where the conjecture is stated as: there exists a sphere eversion with energy at most $16\pi$ throughout.

\begin{claim}[computer-assisted, unreviewed]\label{main}
There is a continuous path $(E_s)_{s\in[-1,1]}$ of smooth immersions $\Sp\to\R^3$ from the antipodal map $p\mapsto-p$ to the inclusion $p\mapsto p$ such that $\W(E_s)\le16\pi$, with equality only at $s=0$.
\end{claim}
\begin{claim}[conditional on Claim \ref{main}]\label{sharp}
The least possible value of $\max_s\W(E_s)$ over all eversions by paths continuous in the $C^2$ topology is exactly $16\pi$.
\end{claim}

\begin{figure}[h]\includegraphics[width=\textwidth]{flip.png}\\[-2pt]
{\footnotesize\begin{tabular*}{\textwidth}{@{\extracolsep{\fill}}ccccccc}$s=-1$&$-0.6$&$-0.3$&$0$&$0.3$&$0.6$&$1$\end{tabular*}}
\begin{tikzpicture}\begin{axis}[width=\textwidth,height=5cm,xmin=-1,xmax=1,ymin=3,ymax=17.5,xlabel={time $s$},ytick={4,8,12,16},yticklabel={$\pgfmathprintnumber{\tick}\pi$},ylabel={bending energy $\W$}]
\addplot[thick,blue!70!black] table{flip.dat};\addplot[dashed,black!70,domain=-1:1]{16};\addplot[dashed,black!40,domain=-1:1]{4};\end{axis}\end{tikzpicture}
\caption{The whole flip. \emph{Top:} the surfaces at seven times, computed from the formula. One side is blue, the other orange. \emph{Middle:} the same surfaces with the front half cut away, so the inside shows. Each picture is scaled to fill its frame. \emph{Bottom:} the energy, from ordinary numerics at $201$ times. What the programs check, with error bounds, is that this curve falls on the whole right half. The left half is its mirror image, exactly.}\label{fig:flip}\end{figure}

\subsection*{What is computed, what is argued by hand, what is quoted}
\begin{center}\footnotesize\begin{tabular}{p{.36\textwidth}p{.18\textwidth}p{.40\textwidth}}\toprule Step&Where&Kind\\\midrule
Halfway surface: smooth, energy $16\pi$&\S\ref{half}&hand, with exact algebra by computer\\
The energy falls from $16\pi$ to $4\pi$ and no surface has a crease&Prop.\ \ref{fall}&\textbf{computed} with error bounds, by two programs (the fall after $s=0.98$ by one)\\
The second half, and why it is an eversion&Lemma \ref{sym}&hand, exact algebra (also checked by Lean)\\
Every eversion has four sheets through a point&\S\ref{lower}&quoted: Hughes's counting argument and Smale's classification; the example it needs is our own path, and a limit argument is by hand\\
Four sheets cost $16\pi$&Thm.\ \ref{LYf}&quoted: Li and Yau\\\bottomrule\end{tabular}\end{center}

\subsection*{What is not new} The halfway surface, its energy, the lower bound, the existence of exactly one downhill direction \cite{HMB,HKMB} and a numerical eversion \cite{Sul} were known. In \cite{MBS} spheres are studied up to energy $12\pi$.
Sullivan \cite{Sul} describes the same route as ours: push off Kusner's surface downhill, flow to the round sphere, and repeat with a quarter turn. He reports that Francis, Kusner, Brakke, Hartman, Chappell and he \emph{computed} this on surfaces made of a few thousand triangles, without error bounds, and notes that ``there's not enough theory'' to know in advance that the surface stays smooth.
What the present argument would add, if it holds, is guaranteed bounds: every surface on an explicit path is smooth and below $16\pi$, all the way to a round sphere. An AI-run literature search found no proof, disproof or rigorous computation for the range up to $16\pi$. That does not show that none exists.

\section{Definitions}
Immersions are $C^\infty$ unless stated. A \emph{regular homotopy} is a path of immersions continuous in the $C^2$ topology.
\begin{defn} An \emph{eversion} is a regular homotopy from $\iota$ to $\iota\circ a$, or back, where $\iota\colon\Sp\to\R^3$ is the inclusion and $a(p)=-p$ the antipodal map.\end{defn}
We use $z\in\C\cup\{\infty\}$ for the stereographic coordinate on $\Sp$ and $p=(x,y,\zeta)$ for the point of the sphere itself, with $x+iy=2z/(1+|z|^2)$ and $\zeta=(1-|z|^2)/(1+|z|^2)$. $K$ is the Gauss curvature.

\section{The halfway surface}\label{half}
The surface in this section is not ours. It is a version of Morin's halfway model \cite{MP,Sul}; Ap\'ery \cite{Apery} gave algebraic versions by other formulas. Bryant \cite{Bryant} classified the critical spheres of $\W$ as inverted minimal surfaces with flat ends, found a $4$-parameter family at $16\pi$, and showed that no critical sphere has energy strictly between $4\pi$ and $16\pi$.
Kusner \cite{Kusner} found among them ones with the symmetry of the halfway models of Francis and Morin, by explicit formulas \cite{Sul}, for use in eversions. The formula below is his with $p=2$: his $\Phi_p$ \cite[p.~324]{Kusner89} has the coefficient $2\sqrt{2p-1}/(p-1)=2\sqrt3$ and third component $\frac i2(z^{2p}+1)$ there. We compared the formula with that page.
Put $D=z^4+2\sqrt3z^2-1$, $D^*=z^4-2\sqrt3z^2-1$ and $N=\big(i(z^3-z),\,z^3+z,\,\tfrac i2(z^4+1)\big)$,
\[ X=\re\frac ND+(0,0,\tfrac12),\qquad \Ps=\frac{X}{|X|^2}. \]
$X$ is a minimal surface with four flat ends going to infinity. The inversion $X\mapsto X/|X|^2$ brings the four ends to the single point $0$, and that is how four sheets come to meet there.
\begin{lemma}\label{alg} The following identities hold exactly.
\begin{enumerate}
\item $\Phi=N/D$ satisfies $\Phi'\cdot\Phi'=0$, and $D$ has four simple zeros $z^2=-\sqrt3\pm2$, at none of which $N$ vanishes.
\item $\Ps=A/C$ with $A=\re(N\bar D)+\tfrac12|D|^2e_3$ and $C=\tfrac12|N|^2-\tfrac18\re(D^*\bar D)+\re(N_3\bar D)+\tfrac14|D|^2$.
\item $\Ps(-z)=\mathrm{diag}(-1,-1,1)\Ps(z)$, and $\Ps(\sigma z)=R\,\Ps(z)$ for $\sigma(z)=i/\bar z$ and the quarter turn $R(x_1,x_2,x_3)=(-x_2,x_1,x_3)$.
\end{enumerate}\end{lemma}
\begin{proof} (1) and the identity $N\cdot N=-\tfrac14DD^*$ are polynomial identities over $\mathbb Q(\sqrt3,i)$, expanded exactly by computer (\texttt{second/exact.py}). For (2), $|X|^2=|\re\Phi|^2+\re\Phi_3+\tfrac14$ and
$|\re\Phi|^2=\tfrac12|\Phi|^2+\tfrac12\re(\Phi\cdot\Phi)$; multiply by $|D|^2$. (3), and (2) once more in homogeneous coordinates, are identities of degree at most $8$ in each of $z,\bar z$, checked exactly at $10\times10$ values of $(z,\bar z)$ treated as independent (\texttt{exact\_start.py}). That is a proof and not a sample: a polynomial of degree at most $9$ in each of two variables that vanishes on a $10\times10$ grid is $0$. Lean has the same identities for all $z$, without a grid (\texttt{Halfway.lean} and \texttt{OF.lean}, Section \ref{lean}).
\end{proof}
\begin{lemma}\label{regular} $C>0$ on all of $\Sp$, and $\Ps$ is a real-analytic immersion.\end{lemma}
\begin{proof} \emph{$C>0$.} Where $D=0$, $C=\frac12|N|^2>0$. Elsewhere $C=|D|^2|X|^2$, so suppose $X(z)=0$. Then $\Phi_1=ip$, $\Phi_2=iq$ with $p,q$ real, that is $z^3-z=pD$ and $z^3+z=iqD$. So $2z^3=(p+iq)D$ and $2z=-(p-iq)D$, hence $|z|^3=|z|$. If $z=0$ then $\Phi_3=-\frac i2$ and $X_3=\frac12$.
If $|z|=1$, write $z^2=\cos\theta+i\sin\theta$. Then $\Phi_3=\frac{i\cos\theta}{2(\sqrt3+i\sin\theta)}$, so
\[ X_3=\frac{\cos\theta\sin\theta}{2(3+\sin^2\theta)}+\frac12=\frac{(\cos\theta+\sin\theta)^2+2\sin^2\theta+5}{4(3+\sin^2\theta)}>0. \]
By Lemma \ref{alg}(3) the point $z=\infty$ is like $z=0$. After division by $(1+|z|^2)^4$, $A$ and $C$ are polynomials on $\Sp$, so $\Ps$ is real-analytic.

\emph{Immersion.} $D^2\,(z/D)'=-(\sqrt3z^2+1)^2$ and $D^2\,(z^3/D)'=-z^2(z^2-\sqrt3)^2$ have no common zero, so $\Phi'\ne0$ where $D\ne0$. As $\Phi'\cdot\Phi'=0$, $\re\Phi$ is then an immersion, and so is its inversion. Near a zero $z_0$ of $D$, with $\zeta=z-z_0$, $\Phi=a/\zeta+O(1)$ with $a\ne0$, $a\cdot a=0$, so $\re a$ and $\operatorname{Im}a$ are orthogonal of equal length, and
$\Ps=2|a|^{-2}\re(a\bar\zeta)+O(|\zeta|^2)$ has injective derivative at $z_0$. The point $\infty$ follows from $0$ by symmetry.\end{proof}
The programs of \S\ref{comp} find both facts again, separately.
\begin{lemma}\label{sixteen} $\W(\Ps)=16\pi$.\end{lemma}
\begin{proof} \emph{Total curvature of $X$.} Write $\varphi=\Phi'$. Expanding gives three complete products:
\[ \varphi_1-i\varphi_2=\frac{2i(\sqrt3z^2+1)^2}{D^2},\qquad \varphi_1+i\varphi_2=\frac{-2i\,z^2(z^2-\sqrt3)^2}{D^2},\qquad \varphi_3=\frac{2i\,z(z^2-\sqrt3)(\sqrt3z^2+1)}{D^2}. \]
The unit normal of $X=\re\Phi+\mathrm{const}$, seen in the stereographic coordinate, is $g=\varphi_3/(\varphi_1-i\varphi_2)$ up to orientation, the usual formula for minimal surfaces. Here
\[ g(z)=\frac{z\,(z^2-\sqrt3)}{\sqrt3\,z^2+1}, \]
a rational function of degree $3$, since top and bottom have no common zero. So the normal covers the unit sphere exactly three times, always with the same sense, and $\int(-K_X)\,dA_X=3\cdot4\pi=12\pi$. (Gauss--Bonnet gives the same: near each of the four ends $X$ is close to a plane, so cutting off the ends leaves $\int K_X\,dA_X+4\cdot2\pi=2\pi(2-4)$. Compare \cite[(4.2)--(4.4)]{Bryant}.)

\emph{Inversion.} Let $\nu$ be the normal of $X$, $h=X\cdot\nu$ and $\rho(v)=v-2X(X\cdot v)/|X|^2$. Then $d\Ps=|X|^{-2}\rho\,dX$, and $\nu'=\rho\nu=\nu-2hX/|X|^2$ is a unit normal of $\Ps$. If $d\nu=-k\,dX$ in a principal direction, then $d\nu'=-(k+2h/|X|^2)\,\rho\,dX=-(|X|^2k+2h)\,d\Ps$. So the principal curvatures $k_1,k_2$ become $|X|^2k_1+2h$ and $|X|^2k_2+2h$, while $dA_\Ps=|X|^{-4}dA_X$. Hence $H^2-K=\frac14(k_1-k_2)^2$ gives
\[ (H^2-K)_\Ps\,dA_\Ps=(H^2-K)_X\,dA_X. \]
This is a classical fact (\cite{White}, \cite[\S1]{Bryant}). With $\int K_\Ps\,dA=4\pi$ (Gauss--Bonnet on the smooth closed surface $\Ps$; the four points over $0$ do not matter for the integral) and $H_X=0$,
\[ \W(\Ps)=\int(0-K_X)\,dA_X+4\pi=12\pi+4\pi=16\pi.\qedhere \]\end{proof}
The older programs of \S\ref{earlier} enclose $\W(\Ps)$ separately, in $16\pi\pm0.00001\pi$, and so does Program B (\S\ref{comp}), which integrates $H^2\,dA$ and does not use this lemma. $\Ps$ is also a critical point of $\W$ (the converse part of Bryant's Theorems E and F \cite[pp.~47--49]{Bryant}). Earlier versions of this argument needed that; the present one does not, by Lemma \ref{sym}(3).

\subsection{Why one can go down: the second-order picture}\label{second} This subsection explains why the path can start downhill. The argument does not use it.
Push $\Ps$ along its unit normal $n$ by $\epsilon(s+t\,v_0)$, where $s$ is a uniform push and $v_0$ is an explicit function with $r^2\log r$ behaviour at the crossing point, following \cite{HMB}. Then
\begin{equation}\label{quad} \W=16\pi+\pi\epsilon^2\big(c\,s^2+16\,s\,t\big)+O(\epsilon^3),\qquad c=92.6859\ldots \end{equation}
\begin{lemma}\label{c} For any closed immersed surface the coefficient of $\epsilon^2$ in $\W(\Ps+\epsilon n)$ is
\[ \int(4H^4-5H^2K+K^2)\,dA=\tfrac14\int(\kappa_1-\kappa_2)^2(\kappa_1^2+\kappa_1\kappa_2+\kappa_2^2)\,dA\ \ge0. \]\end{lemma}
\begin{proof} $\Ps+\epsilon n$ is a parallel surface: $dA_\epsilon=(1-2\epsilon H+\epsilon^2K)\,dA$ and $H_\epsilon=(H-\epsilon K)/(1-2\epsilon H+\epsilon^2K)$. So $\W(\Ps+\epsilon n)=\int (H-\epsilon K)^2/(1-2\epsilon H+\epsilon^2K)\,dA$.
Expand to second order: $K^2-4H^2K+H^2(4H^2-K)=(4H^2-K)(H^2-K)$, and insert $H=\frac12(\kappa_1+\kappa_2)$, $K=\kappa_1\kappa_2$.\end{proof}
\begin{rem} \emph{Where 92.69 comes from, and why it is no obstacle.} By Lemma \ref{c} the number $c$ is a total of curvature over the halfway surface. It is a steepness, not an energy, and not a universal constant: it has units of $1/\text{length}^2$, so drawing the surface twice as large divides it by $4$.
It is positive because pushing every point the same distance along the normal costs energy. (This is not the same as scaling the surface, which leaves $\W$ unchanged.) But \eqref{quad} has no $t^2$ term, so its determinant is $c\cdot0-8^2=-64<0$ \emph{whatever the value of $c$}, and there is always a mix that goes down: $s=1$, $t=-10$ gives $92.69-160<0$.
\end{rem}
\begin{lemma}\label{cint} Let $\lambda=\frac12|\Phi'|^2$ and $\kappa=-K_X\lambda=2\,(|\Phi'|^2|\Phi''|^2-|\Phi''\cdot\overline{\Phi'}|^2)/|\Phi'|^4$. Then
\[ c=\frac1\pi\int_{|z|<1}\Big(\frac{2\kappa^2|X|^4}{\lambda}+8\kappa|X|^2\Big)dx\,dy. \]\end{lemma}
\begin{proof} Let $\nu$ be the normal of $X$ and $h=X\cdot\nu$. Inversion gives $H_\Ps^2=4h^2$, $(H^2-K)_\Ps=-K_X|X|^4$ and $dA_\Ps=|X|^{-4}dA_X$. Lemma \ref{c} becomes $\pi c=\int(-K_X)(12h^2-K_X|X|^4)\,dA_X$.
Next, $\int(-K_X)|X|^2dA_X=3\int(-K_X)h^2dA_X$: with $X^\top$ the tangential part, $|\nabla h|^2=-K_X|X^\top|^2$ and $\Delta h=2K_Xh$ on a minimal surface, so $\int(-K_X)|X^\top|^2=\int|\nabla h|^2=-\int h\Delta h=2\int(-K_X)h^2$.
There is no contribution from the ends, because $|h|=|H_\Ps|/2$ is bounded there with bounded derivatives in $z$ and the boundary circles shrink. Finally $\sigma$ exchanges $|z|<1$ and $|z|>1$ and preserves the integrand by Lemma \ref{alg}(3), which gives a factor $2$.\end{proof}
\emph{Checks of the two numbers.} Lemma \ref{cint} gives $c=92.68593795456\ldots$, evaluated in Wolfram with 30-digit arithmetic and separately in Python. Lemma \ref{c} evaluated by finite differences gives $92.68594$, and an expansion in power series that uses neither formula gives $92.68593795$. For the cross term, the series gives $16.00000000$, and differentiating the first variation along parallel surfaces gives $16.000$.
These are ordinary numerical checks without error bounds.

\section{One formula for the whole flip}\label{comp}
Let $C_1,C_2,C_3$ be the three polynomial maps of degree at most $3$ in $p$ listed in Table \ref{tab:coef}, and
\[ P_u=\Ps+(u\,C_1+u^2C_2+u^3C_3)|_{\Sp}. \]
This path leaves the halfway surface downhill. The flip is
\begin{equation}\label{flip} F_s(p)=(1-s^2)\,P_{\frac32s}(p)+6\,s^5\,(y,x,-\zeta),\qquad -1\le s\le1. \end{equation}
The first term follows $P_u$ and fades out; the second fades in and is a round sphere. $M(x,y,\zeta)=(y,x,-\zeta)$ is a half turn (about the axis $x=y$, $\zeta=0$), so it only relabels a round sphere by a rotation. Put $E_s=\frac16M\circ F_s$, the same surface turned and shrunk. As $M^2=1$, $E_1(p)=p$.
\begin{lemma}\label{sym}\begin{enumerate}
\item $F_0=\Ps$, $F_1=6M$ and $F_{-1}=-6M$. So $E_{-1}(p)=-p$ and $E_1(p)=p$.
\item $F_{-s}\circ\sigma=R\circ F_s$ for all $s$, with $\sigma,R$ from Lemma \ref{alg}. So $F_{-s}$ is the surface $F_s$ after a quarter turn, and $\W(F_{-s})=\W(F_s)$.
\item $\frac{d}{ds}\W(F_s)=0$ at $s=0$ and at $s=1$.
\end{enumerate}\end{lemma}
\begin{proof} (1) is read off from \eqref{flip}. (2) On the sphere $\sigma(x,y,\zeta)=(-y,x,-\zeta)$. For $\Ps$ this is Lemma \ref{alg}(3). $C_k\circ\sigma=(-1)^kR\circ C_k$ holds coefficient by coefficient: $x^iy^j\zeta^l$ turns into $(-1)^{i+l}x^jy^i\zeta^l$, and with this rule the $42$ stored lines match exactly. Finally $M\circ\sigma=(x,-y,\zeta)=-R\circ M$. As $\sigma$ is a diffeomorphism and $R$ an isometry, the energies agree. (3) At $s=0$ the energy is an even function by (2). At $s=1$ the surface is a round sphere, where $\W$ takes its least value $4\pi$.\end{proof}
Building the second half from the first by a quarter turn is not new: Morin and Petit \cite[p.~38]{MP} explain it for the central model, where a quarter turn exchanges the two colours, it is the symmetry $f_{-t}=\rho_{\pi/2}\circ f_t\circ\rho'$ of Morin's eversions \cite[\S3]{Apery}, and it is the plan described in \cite{Sul}. Here it becomes the sign of $s$.

\begin{prop}\label{fall} For $0\le s\le1$ every $F_s$ is an immersion, and $\frac{d}{ds}\W(F_s)<0$ for $0<s<1$.\end{prop}
\begin{proof}[Derivation of Claim \ref{main}] $\W(F_0)=16\pi$ by Lemma \ref{sixteen}. By Proposition \ref{fall} $\W(F_s)<16\pi$ for $0<s\le1$, and by Lemma \ref{sym}(2) also for $-1\le s<0$, where the surfaces are immersions as well. $E_s$ has the same energy as $F_s$, and by Lemma \ref{sym}(1) it runs from $a$ to $\iota$. It is a polynomial in $s$, so it has no corner in time.\end{proof}
This uses no published theorem beyond textbook geometry (Gauss--Bonnet and the normal of a minimal surface), only exact algebra and Proposition \ref{fall}.

\subsection{Where every number comes from}\label{numbers}
Only the numbers marked \emph{forced} are needed as they stand. The others were chosen, and many other choices work, because Proposition \ref{fall} consists of strict inequalities. Statements about freedom marked (n) come from ordinary numerics on a grid, without error bounds.
\begin{center}\footnotesize\begin{longtable}{p{.15\textwidth}p{.80\textwidth}}\toprule Number&Origin and freedom\\\midrule\endhead
$16\pi$&\emph{Forced.} Four sheets, each costing $4\pi$, the energy of a round sphere (Theorem \ref{LYf}). For the surface itself: $4\pi$ for each of its four flat ends (Lemma \ref{sixteen}).\\[2pt]
$2\sqrt3$&\emph{Forced} by the choice of surface. Kusner's family has the coefficient $2\sqrt{2p-1}/(p-1)$; four ends means $p=2$. It is the value that makes $\Phi'\cdot\Phi'=0$, so that the surface before inversion is minimal.\\[2pt]
$\frac12$ in $X$&The inversion must be centred on the axis, or the quarter-turn symmetry is lost, and off the surface. The height $\frac12$ is our choice. Other heights give other halfway surfaces, also with $16\pi$.\\[2pt]
$C_1,C_2,C_3$&Found by numerical optimisation: a search for a cubic path on which the energy falls from $16\pi$ to well below $8\pi$. They have no further meaning and are not unique. What is needed is that the computation succeeds with them.\\[2pt]
$65536=2^{16}$&The coefficients were rounded to multiples of $1/65536$. A power of $2$ is exact in a computer, so the checked path is exactly the stated one.\\[2pt]
$\frac32$&How far $P_u$ is followed before it has faded out. At $u=1$ its energy is $7.707\,\pi$. With $\frac54$ and $\frac43$ in place of $\frac32$ the energy also falls all the way (n).\\[2pt]
$1-s^2$, $s^5$&The first factor must be even and the second odd in $s$, or the symmetry of Lemma \ref{sym}(2) is lost; the first must vanish and the second be $1$ at $s=1$. $s^3$ also works with smaller spheres (n). $s^5$ is so flat near $0$ that it leaves the start alone.\\[2pt]
$6$&The radius of the final sphere, close to the size of the surfaces on the way. With $\frac32$ and $s^5$, all of $2,3,4,6,8$ work (n).\\[2pt]
$(y,x,-\zeta)$&A half turn. The final sphere must be turned roughly the way $P_1$ already lies. The best fit of $P_1$ by a linear map is a stretched version of such a turn, at angle $65^\circ$ in place of $90^\circ$. Turning by $25^\circ$ from there is harmless (Figure \ref{fig:turn}), and $90^\circ$ needs no constants at all.\\\bottomrule
\end{longtable}\end{center}
\begin{figure}[h]\begin{minipage}{.48\textwidth}\begin{tikzpicture}\begin{axis}[width=\textwidth,height=5cm,xmin=0,xmax=1,ymin=3,ymax=8.8,xlabel={$t$},ytick={4,6,8},yticklabel={$\pgfmathprintnumber{\tick}\pi$},ylabel={energy}]
\addplot[thick,blue!70!black] table{line.dat};\addplot[dashed,black!70,domain=0:1]{8};\addplot[dashed,black!40,domain=0:1]{4};\end{axis}\end{tikzpicture}\end{minipage}\hfill
\begin{minipage}{.48\textwidth}\begin{tikzpicture}\begin{axis}[width=\textwidth,height=5cm,xmin=0,xmax=130,ymin=7,ymax=16.5,xlabel={angle of the final sphere (degrees)},ytick={8,12,16},yticklabel={$\pgfmathprintnumber{\tick}\pi$},ylabel={highest energy},restrict y to domain=0:16.5]
\addplot[thick,mark=*,mark size=1pt,blue!70!black] table{turn.dat};\addplot[dashed,black!70,domain=0:130]{8};\addplot[only marks,mark=o,mark size=3pt,red!80!black] coordinates{(61.93,7.7073)(90,7.7073)};\end{axis}\end{tikzpicture}\end{minipage}
\caption{The last stretch as a straight line from $P_1$ to a round sphere (an earlier version, \S\ref{earlier}). \emph{Left:} the energy along the line. \emph{Right:} the highest energy on the line, against the angle of the final sphere. The bottom is flat from about $22^\circ$ to $102^\circ$: there the line starts at its highest point, so the angle does not matter. Red circles: the old choice, $61.9^\circ$, and the present one, $90^\circ$. Ordinary numerics.}\label{fig:turn}\end{figure}
\emph{The numbers $8$, $15$, $17$ and $44950$ of earlier versions.} The first version of the last stretch ended at $\frac{44950}{65536}(8x+15y,\,15x-8y,\,-17\zeta)$. A turn by an angle $\theta$ has $\cos\theta$ and $\sin\theta$ in it, and for exact arithmetic these should be fractions. $8^2+15^2=17^2$ gives the fractions $\frac8{17},\frac{15}{17}$ and the angle $61.9^\circ$, near the best fit of $65^\circ$. The factor $44950/65536$ made the radius $11.660$; the best-fit radius is $11.661$. The records do not say how it was found, but this fits to all the digits it has. It turns out not to matter: for any $q>0$ the lines from $P_1$ to $Q$ and to $qQ$ pass through the same shapes, since
\[ (1-t)P_1+t\,qQ=\lambda\big((1-t')P_1+t'Q\big),\qquad \lambda=1-t+tq,\quad t'=tq/\lambda, \]
and $\W$ ignores the size $\lambda$. All four numbers are gone from \eqref{flip}.
\begin{table}[h]\scriptsize\setlength{\tabcolsep}{4pt}\begin{tabular}[t]{lrrr}\toprule $C_1$&1st&2nd&3rd\\\midrule
$y$ & $326986$ & $-165492$ & $0$ \\
$y^{2}$ & $0$ & $0$ & $-102621$ \\
$y^{3}$ & $-179674$ & $21280$ & $0$ \\
$x$ & $165492$ & $326986$ & $0$ \\
$xy$ & $0$ & $0$ & $-196302$ \\
$xy^{2}$ & $-289105$ & $-258214$ & $0$ \\
$x^{2}$ & $0$ & $0$ & $102621$ \\
$x^{2}y$ & $-258214$ & $289105$ & $0$ \\
$x^{3}$ & $-21280$ & $-179674$ & $0$ \\
$\zeta $ & $0$ & $0$ & $-163951$ \\
$y\zeta $ & $-87566$ & $26055$ & $0$ \\
$y^{2}\zeta $ & $0$ & $0$ & $356746$ \\
$x\zeta $ & $26055$ & $87566$ & $0$ \\
$x^{2}\zeta $ & $0$ & $0$ & $356746$\\\bottomrule\end{tabular}\hfill
\begin{tabular}[t]{lrrr}\toprule $C_2$&1st&2nd&3rd\\\midrule
$1$ & $0$ & $0$ & $627305$ \\
$y$ & $215210$ & $26714$ & $0$ \\
$y^{2}$ & $0$ & $0$ & $-1018306$ \\
$y^{3}$ & $1212$ & $-24461$ & $0$ \\
$x$ & $26714$ & $-215210$ & $0$ \\
$xy^{2}$ & $-475$ & $380205$ & $0$ \\
$x^{2}$ & $0$ & $0$ & $-1018306$ \\
$x^{2}y$ & $-380205$ & $-475$ & $0$ \\
$x^{3}$ & $-24461$ & $-1212$ & $0$ \\
$y\zeta $ & $-1024947$ & $-208950$ & $0$ \\
$y^{2}\zeta $ & $0$ & $0$ & $116527$ \\
$x\zeta $ & $208950$ & $-1024947$ & $0$ \\
$xy\zeta $ & $0$ & $0$ & $-155853$ \\
$x^{2}\zeta $ & $0$ & $0$ & $-116527$\\\bottomrule\end{tabular}\hfill
\begin{tabular}[t]{lrrr}\toprule $C_3$&1st&2nd&3rd\\\midrule
$y$ & $760802$ & $-80765$ & $0$ \\
$y^{2}$ & $0$ & $0$ & $18897$ \\
$y^{3}$ & $-327017$ & $-132043$ & $0$ \\
$x$ & $80765$ & $760802$ & $0$ \\
$xy$ & $0$ & $0$ & $-189736$ \\
$xy^{2}$ & $353266$ & $-203451$ & $0$ \\
$x^{2}$ & $0$ & $0$ & $-18897$ \\
$x^{2}y$ & $-203451$ & $-353266$ & $0$ \\
$x^{3}$ & $132043$ & $-327017$ & $0$ \\
$\zeta $ & $0$ & $0$ & $-374506$ \\
$y\zeta $ & $180925$ & $-41700$ & $0$ \\
$y^{2}\zeta $ & $0$ & $0$ & $127496$ \\
$x\zeta $ & $-41700$ & $-180925$ & $0$ \\
$x^{2}\zeta $ & $0$ & $0$ & $127496$\\\bottomrule\end{tabular}
\caption{The coefficients, times $65536$. A row means that the monomial contributes these three numbers to the three components of $C_k$. $C_1$ and $C_3$ change sign under the quarter turn of Lemma \ref{sym}(2) and $C_2$ does not, which is why the entries come in pairs.}\label{tab:coef}\end{table}

\subsection{How the bounds are guaranteed}
Sampling the energy at many times, as in Figure \ref{fig:flip}, proves nothing about the times in between. Both programs cut the sphere into small cells and the time interval into short stretches, and bound the energy or its slope on a whole cell and a whole stretch at once (Figure \ref{fig:bound}).
\begin{figure}[h]\centering\begin{tikzpicture}[x=1cm,y=1cm]
\begin{scope}\draw[->](0,0)--(5.4,0)node[below]{$s$};\draw[->](0,0)--(0,2.7)node[left]{$\W$};\draw[thick,blue!70!black]plot[smooth,domain=0.2:5](\x,{2.3-.33*\x+.09*sin(200*\x)});
\foreach \x in {.4,1.4,2.4,3.4,4.4}\fill[red!80!black](\x,{2.3-.33*\x+.09*sin(200*\x)})circle(2pt);\node at(2.7,-.75){\small samples: nothing known in between};\end{scope}
\begin{scope}[xshift=7.6cm]\draw[->](0,0)--(5.4,0)node[below]{$s$};\draw[->](0,0)--(0,2.7)node[left]{$\W$};
\foreach \a in {0,1,2,3}{\fill[blue!15](.2+1.2*\a,{2.5-.396*\a})--(1.4+1.2*\a,{2.5-.396*(\a+1)+.08})--(1.4+1.2*\a,{2.12-.396*(\a+1)-.08})--(.2+1.2*\a,{2.12-.396*\a})--cycle;\draw[black!50](.2+1.2*\a,0)--(.2+1.2*\a,.12);}
\draw[thick,blue!70!black]plot[smooth,domain=0.2:5](\x,{2.3-.33*\x+.09*sin(200*\x)});\node at(2.7,-.75){\small guaranteed bands: the curve cannot leave them};\end{scope}\end{tikzpicture}
\caption{Schematic, not data. A picture samples; the programs bound whole stretches.}\label{fig:bound}\end{figure}

\emph{Program A} runs inside the proof assistant Lean 4. Every quantity is a polynomial in the two surface variables, with whole-number coefficients and a whole-number error bound. On $41$ stretches it bounds $\W''<0$ for $s\le0.04$, $\W'<0$ from there to $s=0.988$, and $\W\le7.71\,\pi$ for $0.978\le s\le1$. Lean proves that a ``yes'' of this program implies the following, under the hypotheses of Section \ref{lean}: every $F_s$ is an immersion, the energy falls from $s=0$ to $s=0.98$, and after that it stays below $7.71\,\pi$. That is enough for Claim \ref{main}. That the energy also falls during the last $2\,\%$, where the surface is already nearly round, is shown by Program B only: the slope tends to $0$ there, and with Program A's method its sign would cost far too many cells.

\emph{Program B} was written separately, in Rust and Python, by a different method. It uses whole numbers and exact fractions only. On $32$ overlapping complex discs $|s-c|\le r$ it encloses the surface and shows $|gq^2-1|\le\frac{63}{64}$, where $g=|f_u\times f_v|^2$ and $q$ is an explicit polynomial. So $F_s$ is an immersion for real $s$ in the disc, and $\W$ extends analytically with an explicit bound $|\W|\le B$. At $16$ real times per disc it encloses $\W$. Exact interpolation through these values, with Cauchy's estimate for the remainder, bounds the slope. Near $s=0$ it uses only that $\W$ is an even function of $s$, Lemma \ref{sym}(2), so an error in the value $16\pi$ could not affect it. Near $s=1$ it uses that $F_1$ is a round sphere, with $\W=4\pi$, the least value. As a check it also integrates $H^2\,dA$ at both ends: the results are $16\pi$ and $4\pi$, each within $0.00001\,\pi$. The written justification is \texttt{one-formula/METHOD.md}.

Programs A and B share no code. They share the definition of the surface, the formula \eqref{flip}, and their author, an AI system. The numbers of stretches and discs, the $16$ times per disc and the limit $\frac{63}{64}$ are choices about running time. A bad choice makes a program refuse; it cannot make it accept something false.


\emph{Results.} Program A answered ``yes'' on all $41$ stretches. Program B accepted all $32$ discs: $\frac1s\W'\le-20.05$ for $0<s\le0.0123$, $\W'\le-0.236$ for $0.0123\le s\le0.9971$ and $\frac1{1-s}\W'\le-683$ for $0.9967\le s<1$ (Figure \ref{fig:slope}). These are plain numbers, as the program prints them. In units of $\pi$, as in the figures and tables, they are $-6.38\,\pi$, $-0.075\,\pi$ and $-217\,\pi$.
\begin{figure}[h]\begin{tikzpicture}\begin{axis}[width=.95\textwidth,height=5.2cm,xmin=0,xmax=1,ymin=-31,ymax=4,xlabel={time $s$},yticklabel={$\pgfmathprintnumber{\tick}\pi$},ylabel={slope of the energy},unbounded coords=jump,legend pos=south west,legend style={font=\small},legend cell align=left]
\addplot[thick,blue!70!black] table{slope.dat};\addplot[very thick,red!75!black] table{bound.dat};\addplot[dashed,black!60,domain=0:1]{0};\legend{slope (ordinary numerics),guaranteed ceiling (Program B)}\end{axis}\end{tikzpicture}
\caption{The slope $\frac{d}{ds}\W(F_s)$. The red steps are ceilings that Program B guarantees for whole stretches. They stay below $0$, so the energy falls. The first and the last short stretch use the bounds on $\frac1s\W'$ and $\frac1{1-s}\W'$ given in the text, because the slope itself is $0$ at both ends.}\label{fig:slope}\end{figure}

\subsection{Earlier versions of the path}\label{earlier} The formula \eqref{flip} is the fourth version. The others remain in the repository with their programs and their own tests, and they do not enter the argument any more.
\begin{enumerate}
\item \emph{Four straight legs}, with energy below $16\pi$ and an end at $7.4964\,\pi$, checked by three programs (Table \ref{tab}). The energy climbs back twice on the way, by about $0.10\,\pi$ and $0.39\,\pi$ (ordinary numerics). From there the Willmore flow leads to a round sphere by a theorem of Kuwert and Sch\"atzle \cite[Theorem 5.2]{KS04}, and Smale's theorem on diffeomorphisms of the sphere was needed to join the halves.
\item \emph{The cubic path} $P_u$, $0\le u\le1$, with falling energy and $\W(P_1)\le7.7073\,\pi$, checked by three programs and by Lean, followed by the same flow.
\item \emph{A straight line} from $P_1$ to a round sphere in place of the flow (Figure \ref{fig:turn}), with energy below $8\pi$, checked by the ancestor of Program B and now also by Lean.
\end{enumerate}
\begin{table}[h]\footnotesize\begin{tabular}{lccc}\toprule Largest bound on version 1, units of $\pi$&Program 1&Program 2&Program 3\\\midrule
Method&Gauss quadrature&Taylor models&Taylor models\\
Rounding&allowance&directed, plus allowance&directed throughout\\\midrule
Leg 0, after the start&15.99893&15.99623&15.99623\\ Leg 1&15.85922&15.82522&15.82522\\ Leg 2&13.27952&13.25173&13.25173\\ Leg 3&8.49298&8.47090&8.47089\\\bottomrule\end{tabular}
\caption{The first version of the path. Programs 1 and 2 were written separately; Program 3 is Program 2 with interval coefficients and outward rounding. Close to the start all three use $\W(\Ps)=16\pi$ and $\W'=0$, as here.}\label{tab}\end{table}

\section{Attempts to break the computation}\label{tests}
\emph{Program B on the one formula.} It encloses the energy at $512$ times. We compared $64$ of these with separately written code for ordinary numerics, and all $64$ values agree with the enclosures to $2\cdot10^{-6}$. Four wrong formulas were tried on four of the $32$ stretches: the final sphere replaced by its negative, $C_1$ replaced by $-C_1$, the final sphere replaced by an ellipsoid, and one coefficient of $C_1$ tripled. All four were refused. In each case there was a stretch on which the program could not rule out a crease, and in the last two the energy also came out wrong at the end or rising.

\emph{The Lean files.} We changed one coefficient of the final sphere by $1/65536$ inside the program, left out one stretch, claimed falling energy up to $s=0.99$, and changed a factor in the statement that the integrand is $H^2\,dA$. All four were rejected: three proofs fail, and the missing stretch makes the program answer ``no''. The unchanged files pass.

\emph{A failure on the way.} The first full Lean run answered ``no''. Near $s=1$ it tried to bound $\W''$ with an error allowance that was too large, so it could not tell the sign. It did not find a rising energy, and Program B had certified that stretch. The last stretches were then replaced by the test described above, and one hypothesis, $\W'=0$ at $s=1$, was no longer needed.

\emph{A separate script.} \texttt{audit\_independent.py} uses only Python's standard library and none of the programs' code. It compares the tables of coefficients in the three places where they are stored, checks the two symmetries and the speeds of Lemma \ref{ownquad} exactly, and computes with ordinary numerics $\W(F_0)=16.000000\,\pi$, $\W(F_{1/2})=11.2012\,\pi$, $\W(F_1)=4.000000\,\pi$ and $\W''(0)=-6.70\,\pi$, starting from the definition of the principal curvatures. At about $47\,000$ sample points it finds no crease. This script was suggested by a review that another AI system, Google's Gemini, wrote of an earlier version of this draft.

\emph{A later review.} Two more reviews by an AI system asked why Program B needed the value $16\pi$ near $s=0$. It does not need it any more. The new step was tested on energies turned upside down, on constant energies and with a bound $B$ that was $10\,000$ times too large: all were refused. For a known function its bound was correct.


\emph{Older programs.} The programs of \S\ref{earlier} were tested more widely. We list this because Program B and the Lean program descend from the same definitions. Programs 1 to 3 were given $12$ paths on which the surface loses its tangent plane at one instant and one point; all three refused all $12$. They accepted the healthy controls. Of $12$ stretches whose energy exceeds $16\pi$, one by only $0.04\,\pi$, none passed as below $16\pi$. $51\,750$ random interval operations of Program 3 all contained the exact value. Of nine mistakes planted in Program 3 the first tests caught eight, and a test added later caught the ninth. In the ancestor of Program B a second AI helper planted $26$ one-line mistakes; the tests catch $24$, one of the others is harmless, and one changes a bound by about $2^{-60}$ per cell. Details are in the folders of the programs.

\section{The lower bound}\label{lower}
An eversion $F$ that is smooth in $(x,t)$ and constant near $t=0$ and $t=1$ has a track $(x,t)\mapsto(F_t(x),t)$ in $\R^3\times[0,1]$, which is an immersion. Its ends are round spheres, so it can be closed by a lower and an upper hemisphere, smoothly joined and outside $\R^3\times[0,1]$, to an immersion $\hat F\colon\mathbb S^3\to\R^4$, the \emph{capped-off} eversion.
An immersion $\mathbb S^3\to\R^4$ has \emph{normal crossings} if the sheets through each multiple point are in general position.
\begin{fact}[by the argument of Hughes {\cite[Theorem 1]{Hughes}}]\label{MBf} An immersion $\mathbb S^3\to\R^4$ with normal crossings that is regularly homotopic to a capped-off eversion has an odd number of quadruple points.\end{fact}
Hughes states less than this, so we give the steps. \emph{Invariance:} make the track in $\R^4\times[0,1]$ of a regular homotopy of immersions $\mathbb S^3\to\R^4$ have normal crossings, keeping its ends (as in Lemma \ref{dense}, with a perturbation that is switched off near the ends). Its quadruple points form a compact $1$-manifold bounded by those of the ends, so their number mod $2$ is the same at both ends.
\emph{Additivity:} for a connected sum, move the images apart and join them by a thin tube along an arc that misses all double points; no quadruple point is created. So the number mod $2$ is a homomorphism on the group $\mathbb Z\times\mathbb Z$ of regular homotopy classes (Smale \cite{SmaleSph}). It vanishes on the class $(-2,1)$ of the reflected standard sphere, so it does not depend on the second number. It is not zero, because some capped-off eversion can be moved slightly to have normal crossings and exactly one quadruple point, by Lemma \ref{ownquad}. So it is the first number mod $2$, which is $-1$ for every capped-off eversion \cite[Lemma 4]{Hughes}. The theorem that every eversion has a quadruple point is due to Max and Banchoff; see also Nowik \cite{Nowik} and Morin \cite[Appendix]{Apery}. Hughes states it for every eversion, but his proof counts generic quadruple points.
Lemma \ref{quadlem} supplies the passage to all eversions.
\begin{fact}[Li--Yau {\cite[Theorem 6]{LY}}]\label{LYf} If an immersion of a compact surface sends $k$ distinct points to one point, then $\W\ge4\pi k$.\end{fact}
Checked against the original (p.~286). Their $H$ is the average of the principal curvatures, as here: their (5.3) reads $m^2\int|H|^2=\sum\int(\Delta X_i)^2$ with $m$ the dimension. (On p.~270 they also report Willmore's computation that $\int H^2\ge2\pi^2$ for circular tori, with equality only for the Clifford torus.)

Bryant quotes this theorem \cite[(4.5)]{Bryant} with the same $H$ as ours: his $\int(H^2-K)\,dA$ vanishes exactly for round spheres.

\begin{lemma}\label{dense} Every smooth immersion $f\colon\mathbb S^3\to\R^4$ can be moved as little as we like, in the $C^1$ topology, to one with normal crossings.\end{lemma}
\begin{proof} Earlier versions quoted Mather's multijet transversality theorem here. Sard's theorem is enough. Regard $\mathbb S^3$ as the unit sphere in $\R^4$, and let $V$ be the finite-dimensional space of polynomial maps $q\colon\R^4\to\R^4$ of degree at most $4$. For small $q$ the map $f_q=f+q$ is an immersion close to $f$.

Let $2\le m\le5$, let $T_m$ be the manifold of $m$-tuples of distinct points of $\mathbb S^3$, of dimension $3m$, and let $\Delta\subset(\R^4)^m$ be the set of $m$-tuples of equal points, of codimension $4(m-1)$. The map $e(x_1,\dots,x_m,q)=(f_q(x_1),\dots,f_q(x_m))$ is a submersion on $T_m\times V$, already in the direction of $V$: for distinct $x_1,\dots,x_m$ the product of $m-1$ affine functions, each zero at one $x_j$ and $1$ at $x_i$, is a polynomial of degree at most $4$ that is $1$ at $x_i$ and $0$ at the others.
So $e^{-1}(\Delta)$ is a manifold. By Sard's theorem almost every $q\in V$ is a regular value of its projection to $V$, and for these $q$ the map $(x_1,\dots,x_m)\mapsto(f_q(x_1),\dots,f_q(x_m))$ is transversal to $\Delta$. Choose one small $q$ that is good for $m=2,3,4,5$.

For $m=5$ the dimension $15$ is less than the codimension $16$, so no five points have the same image. For $m\le4$ let $x_1,\dots,x_m$ have the same image, with unit normals $n_i$. Transversality says that the products of the $m$ tangent hyperplanes together with $\Delta$ span $(\R^4)^m$. A linear form that vanishes on both is $(a_1n_1,\dots,a_mn_m)$ with $\sum a_in_i=0$. So the normals are linearly independent, which is normal crossing.\end{proof}
\begin{lemma}\label{quadlem} Every eversion continuous in the $C^1$ topology passes through an immersion that sends four distinct points to one point.\end{lemma}
\begin{proof} \emph{Points do not merge.} Let $f$ run through a family of $C^1$ immersions of a compact manifold that is compact in the $C^1$ topology. Then $|df(v)|\ge2m|v|$ for some $m>0$, and the $df$ have a common modulus of continuity. So there is $r>0$ with $|f(x)-f(y)|\ge m\,|x-y|$ whenever $|x-y|\le r$, and the same with $m/2$ for all maps close enough to the family in $C^1$: if $|df'-df|<m$ then $|df'(v)|\ge2m|v|-m|v|=m|v|$, so $f'$ is still an immersion, with the same kind of bound.
Hence distinct points with a common image under such a map are more than $r$ apart.

\emph{Smooth eversions.} Let $F$ be smooth in $(x,t)$ and constant near the ends. By Lemma \ref{dense} there are $G_n\to\hat F$ in $C^1$ with normal crossings. For large $n$ the segment from $\hat F$ to $G_n$ consists of immersions, so $G_n$ is regularly homotopic to $\hat F$ and has a quadruple point by Theorem \ref{MBf}. Its four preimages are more than $r$ apart, so a subsequence converges to four distinct points of $\mathbb S^3$ with one common image under $\hat F$.
Outside $\R^3\times[0,1]$ $\hat F$ is one-to-one, so the image is some $(q,t)$ with $t\in[0,1]$. All four points then have the same $t$, and $F_t$ sends four distinct points of $\Sp$ to $q$.

\emph{All eversions.} Replace $F_t$ by $F_{\tau(t)}$ with $\tau$ continuous, constant near $0$ and near $1$, and $|\tau(t)-t|\le\eta$; for small $\eta$ this is $C^1$-close to $F$, uniformly in $t$. Mollify in $\Sp$ and $t$, and near the ends interpolate linearly, by a cutoff in $t$, back to the exact ends. All this stays $C^1$-close to $F$, uniformly in $t$. The surfaces $F_t$, $0\le t\le1$, are a compact family, so the number $m$ above serves for all of them at once, and closer than $m$ means immersion. This covers the mollified surfaces and also the interpolated ones near the ends, because there both surfaces that are mixed are close to the same $F_t$: fix the cutoff first and then choose the mollification fine enough. Only derivatives along $\Sp$ matter here. The speed in $t$, with the derivative of the cutoff in it, may be large without harm. The track of a smooth family of immersions is an immersion, since time is one of its coordinates.
This gives smooth eversions $F^n\to F$, constant near the ends. Each has a time $t_n$ and four distinct points with one image under $F^n_{t_n}$. The surfaces $F_t$ form a compact family, so these points are more than $r$ apart, and a convergent subsequence gives four distinct points with a common image under some $F_t$.\end{proof}
\begin{lemma}\label{ownquad} There is an immersion $\mathbb S^3\to\R^4$ with normal crossings and exactly one quadruple point that is regularly homotopic to a capped-off eversion.\end{lemma}
This lemma supplies the example that the parity count needs. A reader who accepts the theorem of \cite{Hughes} as published, for every generic eversion, can skip it. It relies on the computed bounds of Section \ref{comp}, so the lower bound does too. We know no way around that without a published eversion whose single quadruple point is proved to be clean, meaning that the four sheets cross transversally in space-time. We found three candidates, and none settles this. Morin and Petit \cite{MP} describe such an eversion but, in their words, do not prove it. Sauvaget \cite{Sauv} constructs one with a unique quadruple point, partly by figures, and does not discuss whether the crossing is transversal. He reports that Ap\'ery proved uniqueness for the Froissart--Morin eversion in a preprint of 1994, by a simplicial argument whose smoothing is left to the reader; we could not see that preprint.
\begin{proof} Take the eversion $E_s$ of Claim \ref{main}. Slow it to a stop near $s=\pm1$ only, so that it is constant there, and cap it off. Call the result $\hat F$. The factor $\frac16M$ between $E_s$ and $F_s$ does not affect crossings, so we compute with $F_s$.

\emph{Only the halfway moment matters.} At all other times $\W<16\pi$, so no four points have a common image by Theorem \ref{LYf}.

\emph{At $\Ps$ there is only one such point.} $\Ps$ sends exactly the four zeros of $D$ to $0$. Suppose it sent four points to $q\ne0$; more than four are excluded by Theorem \ref{LYf}. Inversion about $q$ gives a surface $Y$ with four embedded ends, and as in Lemma \ref{sixteen} its energy is $\W(\Ps)-4\cdot4\pi=0$, so $Y$ is minimal.
Up to a similarity $Y$ is also the inversion of $X$ about $c=q/|q|^2$. As $X$ is minimal, the mean curvature of that inversion is $\pm2(X-c)\cdot\nu$, with $\nu$ the normal of $X$. So $(X-c)\cdot\nu\equiv0$: every ray from $c$ is tangent to $X$, so $X$ is locally a cone and $K_X=0$. This contradicts $\int K_X=-12\pi$.

\emph{The crossing is transversal in space-time.} At a zero $z_0$ of $D$ the tangent plane of $\Ps$ is spanned by the real and imaginary parts of $N(z_0)$ (proof of Lemma \ref{regular}). At $z^2=2-\sqrt3$ and $z^2=-2-\sqrt3$ this gives the unit normals
\[ n_{1,2}=\big(\pm\sqrt{2/3},\,0,\,1/\sqrt3\big),\qquad n_{3,4}=\big(0,\,\pm\sqrt{2/3},\,1/\sqrt3\big), \]
whose only linear relation is $n_1+n_2-n_3-n_4=0$. By \eqref{flip}, $\frac{d}{ds}F_s=\frac32C_1$ at $s=0$, so the sheets move with normal speeds $v_j=\frac32\,C_1(p_j)\cdot n_j$, where $p_j$ is the point of the sphere that belongs to the $j$-th zero.

\emph{Where the number comes from.} At $z^2=2-\sqrt3$ the point is $p_1=(\sqrt{2/3},\,0,\,1/\sqrt3)$, the same three numbers as $n_1$. So $v_1$ only needs the six entries of $C_1$ in Table \ref{tab:coef} that do not contain $y$, with $x^2=\frac23$ and $\zeta^2=\frac13$:
\[ 65536\;C_1(p_1)\cdot n_1=\underbrace{\tfrac23\,165492-\tfrac49\,21280-\tfrac13\,163951+\tfrac29\,356746}_{=\,1129471/9}+\underbrace{\tfrac1{\sqrt3}\big(\tfrac23\,102621+\tfrac23\,26055\big)}_{=\,85784/\sqrt3}. \]
So this number has no meaning of its own. It is the speed that our coefficients happen to give, and all that matters is that it is not $0$. (Lean checks this number too, see \texttt{Cross.lean} in Section \ref{lean}.) The second zero $-z$ gives the same value, and the other two give its negative by Lemma \ref{sym}(2). Hence $v_1=v_2=v$ and $v_3=v_4=-v$ with
\[ v=\frac32\cdot\frac1{65536}\Big(\frac{1129471}9+\frac{85784}{\sqrt3}\Big)=4.0059\ldots \]
The four sheets of the track have normals proportional to $(n_j,-v_j)$ in $\R^4$. They are linearly independent, since $v_1+v_2-v_3-v_4=4v\ne0$. In plain words (Figure \ref{fig:four}): two sheets move one way and two the other, so they really cross and do not just touch.

\begin{figure}[h]\centering\begin{tikzpicture}[scale=.95]
\foreach \k/\o/\l in {0/-.45/{just before},1/0/{halfway},2/.45/{just after}}{\begin{scope}[xshift=4.6cm*\k]
\draw[thick,blue!70!black](-1.5,{-1.06+\o})--(1.5,{1.06+\o});\draw[thick,blue!70!black](-1.5,{1.06+\o})--(1.5,{-1.06+\o});
\draw[thick,orange!90!black](-1.5,{-.42-\o})--(1.5,{.42-\o});\draw[thick,orange!90!black](-1.5,{.42-\o})--(1.5,{-.42-\o});
\node at(0,-1.95){\small\l};\end{scope}}
\draw[->,blue!70!black](1.9,-.35)--(1.9,.35);\draw[->,orange!90!black](2.4,.35)--(2.4,-.35);\end{tikzpicture}
\caption{Schematic, not data, and one dimension down: four lines instead of four sheets. Two move up and two move down. They have one common point at exactly one moment. Four sheets through one point cost at least $4\cdot4\pi=16\pi$, which is why that moment sets the price.}\label{fig:four}\end{figure}

\emph{Normal crossings elsewhere.} By Lemma \ref{dense} choose $G$ with normal crossings as $C^1$-close to $\hat F$ as we like; then $G$ is regularly homotopic to $\hat F$. Distinct points with a common image stay a fixed distance apart (first part of the proof of Lemma \ref{quadlem}). So quadruple points of $G$ can only occur close to the one of $\hat F$, and there four transversal sheets meet in exactly one point, also after a $C^1$-small change. Hence $G$ has exactly one.
Hughes's count uses only the regular homotopy class, so $G$ serves as the example.\end{proof}
Claim \ref{sharp} follows: an eversion continuous in $C^2$ has such a moment by Lemma \ref{quadlem}, and there $\W\ge16\pi$ by Theorem \ref{LYf}. Claim \ref{main} gives the other direction.

\section{What a proof assistant has checked}\label{lean}
Lean 4 \cite{Lean} (version 4.37.1, without the library Mathlib) accepts a proof only if every step follows from its axioms. It says nothing about whether the statement is the one we want, nor about hypotheses.

\emph{The path} (\texttt{exact/lean-full/}). One short file defines $\Ps$, the coefficients of Table \ref{tab:coef} and $F_s$. For the surfaces so defined Lean accepts:
\begin{itemize}
\item every $F_s$, $0\le s\le1$, is an immersion on four rectangles, which together cover the sphere up to $z\mapsto-z$ (the covering is proved in Lean too; that this gives an immersion of the whole sphere is read on paper: whether a derivative is injective does not depend on the chart);
\item $\W'<0$ for $0<s\le0.98$, $\W$ is strictly decreasing on $[0,0.98]$, and $\W\le7.71\,\pi$ for $0.98\le s\le1$;
\item the integrand is $H^2\,dA$: with $k_1,k_2$ the solutions of $\det(\mathrm{II}-k\,\mathrm{I})=0$ and $w$ the area element, it equals $(\frac{k_1+k_2}2)^2w$;
\item $F_s$ depends only on the point $z$, $F_s(-z)=\mathrm{diag}(-1,-1,1)F_s(z)$, $F_0=\Ps$, $F_1=6M$, $F_{-1}=-F_1$ and $F_{-s}\circ\sigma=R\circ F_s$, for all $s$;
\item (\texttt{Main.lean}) the pieces join: if in addition $\W(F_0)=16\pi$ and $\W(F_{-s})=\W(F_s)$, then $\W(F_s)\le16\pi$ on $[-1,1]$, with equality only at $s=0$. If moreover every eversion has four sheets through a point at some time, and that costs $16\pi$, then $16\pi$ is the least possible peak;
\item (\texttt{Price.lean}) the same as one theorem about $F_s$ itself, not about abstract objects: that $F_0$ sends four different points of the sphere to one point and that $F_{\pm1}$ are round spheres with opposite points is proved, and $\W$ is a function of the surface;
\item (\texttt{Cross.lean}) the exact numbers of Lemma \ref{ownquad}: the four zeros of $D$, the normals there, the speeds $v,v,-v,-v$ with $v>4$, and that the four normals in space-time are linearly independent;
\item the same kind of statement for the earlier versions 2 and 3 of \S\ref{earlier}: $\W$ falls along $P_u$ to at most $7.71\,\pi$, and stays at most $7.71\,\pi$ on the straight line.
\end{itemize}
Lean proves that whenever Program A answers ``yes'' the first two statements hold, and then runs it. For the runs Lean's compiler is trusted as well as its kernel. Everything else uses only Lean's three standard axioms, and the build script prints the axioms of every theorem. One page, \texttt{exact/lean-full/TRUST.md}, lists what is proved, what is assumed, and which built-in operations of Lean the runs trust.

\emph{Why the compiler is trusted.} The one place is the theorem \texttt{computedFlip : Cert.checkOne 30 = true}, proved by \texttt{native\_decide}. It evaluates the instance \texttt{instDecidableEqBool (Cert.checkOne 30) true}: it runs the program and compares its answer with \texttt{true}. The kernel alone could not do this. In a test it needed about $0.6$ milliseconds for one fixed-point multiplication step, by our estimate some $10^5$ times as long as compiled code, and the compiled run takes more than an hour of processor time. The subdivision into cells is already adaptive, so fewer cells would not close that gap.

\emph{What this assumes}, written out as hypotheses: that $\sqrt3$, $t^{-5/2}$ and an integral with the usual properties exist, $\pi\ge3.14159265$ (for the bounds $7.71\,\pi$ only), the mean value theorem, that $\W'$ and $\W''$ are the integrals of the $s$-derivatives of the integrand, and $\W'=0$ at $s=0$ (Lemma \ref{sym}(3)). The derivatives are two-sided also at $s=0$ and $s=1$. That is justified on paper: being an immersion is an open condition on a compact surface, so $F_s$ is still one for $s$ slightly outside $[0,1]$; Program B certifies it for $-0.024\le s\le1.006$. \texttt{Main.lean} and \texttt{Price.lean} assume further that $\W$ ignores a relabelling of the sphere and a rotation of space, the value $16\pi$ (Lemma \ref{sixteen}), and the theorems of Section \ref{lower}. A second AI helper compared the definitions of the earlier path with the formulas here; the definitions of $F_s$ were compared only by the AI that wrote them.

\emph{Smaller files.} \texttt{Halfway.lean}: the polynomial identities of Lemma \ref{alg} with denominators cleared, the three products in the proof of Lemma \ref{sixteen} and that $g$ there has no common zero, the algebra in the proof of Lemma \ref{regular}, and the algebra of Lemma \ref{c}. \texttt{Hughes.lean}: the parity argument after Theorem \ref{MBf}, from Smale's classification, invariance, additivity, the reflected sphere and one odd eversion as \emph{hypotheses}. \texttt{Assembly.lean}: how the steps of version 1 fit together, with every step as a hypothesis. For the present route \texttt{Main.lean} replaces it, without the Willmore flow and without Smale's theorem on diffeomorphisms. \texttt{exact/lean/}: the arithmetic rules of the ancestor of Program B and its last step.

\emph{Not checked by Lean:} Program B; the geometry in Lemma \ref{sixteen}, that is, the value $16\pi$; Section \ref{lower}, except the parity count and the exact numbers of Lemma \ref{ownquad}; that the energy falls between $s=0.98$ and $s=1$; and every quoted theorem.

\section{Limitations}
\begin{itemize}
\item \textbf{No human has reviewed any part.} All argument, code and checks come from one AI system and its helpers, so they may share a blind spot. The one-formula path, Lemma \ref{dense} in its present form and Lemma \ref{ownquad} are recent, as are the Lean files \texttt{Bridge}, \texttt{Cross}, \texttt{Main} and \texttt{Price}, and no second helper has read them.
\item \textbf{Trust in software.} Program B relies on the Rust compiler, Python's integers and the processor. Program A is proved correct relative to the hypotheses listed in Section \ref{lean} and relies on Lean's kernel and compiler. The data are fixed by the files whose SHA-256 is in the appendix.
\item \textbf{Homotopy class.} Rivière's minmax number \cite{Riv} is defined for paths homotopic to the Froissart--Morin eversion. An ordinary numerical computation of a degree, done for the earlier cubic path, suggests that it is in that class or its mirror image. This is not established and was not repeated for \eqref{flip}, so nothing is claimed about that number.
\item \textbf{Weaker paths.} The lower bound is argued for paths continuous in $C^1$ and says nothing about $W^{2,2}$ paths.
\item \textbf{Novelty.} We rely on a limited literature search. Bibliographic details should be checked before any use.
\end{itemize}

\section{Which sources were read, and what rests on them}\label{sources}
``Read'' here means read by an AI system. A person should check the exact hypotheses of the quoted results, first of all the use made of \cite{Hughes}.
\begin{itemize}
\item \textbf{The argument rests on these.} \cite{LY} (pp.~269--291), \cite{Hughes} (all) and \cite{Bryant} (all) were read in the original. \cite{SmaleSph} was read only through an automated reader that summarises scanned pages, and its classification is used as Hughes states and uses it.
\item \textbf{Read in the original; for the formula, history or comparison.} \cite{Kusner89}, \cite{Sul}, \cite{KS04}, \cite{MP}, \cite{Sauv} (its text without the figures), and \cite{Apery} (the text; its algebra was not checked).
\item \textbf{Read through an automated reader only; nothing rests on them.} \cite{HK}, \cite{HMB}, \cite{HKMB}, \cite{Kusner}, \cite{Lean}, \cite{MBS}, \cite{Nowik}, \cite{Riv}, \cite{SmaleImm}, and in part \cite{Rump,MakBerz}. Of \cite{White} we saw only the abstract; the invariance it is cited for is proved here, in Lemma \ref{sixteen}.
\end{itemize}
\emph{What Morin and Petit say.} Their article describes an eversion in $14$ elementary steps, of which exactly one is a quadruple point, at the central model (p.~49), and states that every eversion has at least one (p.~45). They stress that they ``proved nothing'' there and only illustrate an existing proof (p.~49). So the article supports the picture, and we do not use it as a proof.

\emph{Credited but not seen.} The following works are part of the history. We could not open them, take their content from the source named, and rest nothing on them.
\begin{itemize}
\item N. Max and T. Banchoff, \emph{Every sphere eversion has a quadruple point} (1981): the first proof, as reported by \cite{Hughes}.
\item G. Francis, J. M. Sullivan, R. B. Kusner, K. A. Brakke, C. Hartman and G. Chappell, \emph{The minimax sphere eversion} (1997): the numerical eversion, as reported by \cite{Sul}. 
\item B. Morin, \emph{\'Equations du retournement de la sph\`ere} (1978): the first equations, as reported by \cite{Apery}.
\item F. Ap\'ery, \emph{Le retournement du cubocta\`edre} (preprint IRMA 1994/003, Strasbourg): uniqueness of the quadruple point of the Froissart--Morin eversion, as reported by \cite{Sauv}.
\item T. J. Willmore, \emph{Note on embedded surfaces} (1965): the energy, as reported by \cite{LY}. R. E. Moore, \emph{Interval analysis} (1966), as reported by \cite{Rump}. The theorem of R. Osserman on total curvature, as reported by \cite{Bryant}.
\end{itemize}

\section*{Credits}
\emph{Ideas and theorems.} The question and the plan (start from a critical halfway surface and go downhill on both sides, using symmetry) are Kusner's; the plan was carried out numerically by Francis, Sullivan, Kusner, Brakke, Hartman and Chappell with Brakke's Surface Evolver \cite{Sul}. Sullivan notes that theory did not guarantee in advance that the descent stays smooth. Eversions through a halfway model go back to Shapiro, Phillips and Morin \cite{Sul,MP}; Froissart simplified the one by Phillips, and a symmetric version of his led to the halfway models of the type used here (\cite[pp.~38--42]{MP}, \cite[p.~136]{Apery}). The classification of critical spheres is Bryant's, the explicit formulas Kusner's.
The lower bound is due to Max and Banchoff together with Li and Yau, with later proofs of the first part by Hughes and Nowik and a formal version of the original by Morin in \cite{Apery}; we use the one by Hughes. The downhill direction and the $r^2\log r$ variation come from Hirsch, Kusner and M\"ader-Baumdicker \cite{HMB,HKMB}. The energy is named after Willmore.
\emph{Methods.} Interval arithmetic \cite{Rump} and Taylor models \cite{MakBerz} are standard tools; the programs here are new implementations of them.
\emph{Software.} Python and NumPy, the GNU C compiler, Rust, Lean 4, Wolfram (for the number $c$ and a recheck of the earlier cubic path) and \LaTeX. Google's Gemini reviewed an earlier version; its questions led to \texttt{Bridge.lean}, \texttt{Cross.lean}, \texttt{Main.lean} and the separate script; later AI reviews led to \texttt{Price.lean}, and one by another Claude session, which wrote its own code and derivations, found two mistakes in the text (a sign in the proof of Lemma \ref{sym} and the number $\W''(0)$), now corrected.
\emph{Who did the work.} The argument beyond the cited results, the programs, the checks and this text were produced by Claude, an AI system made by Anthropic, at the request of a person who set the direction, asked for the simplifications and for the origin of every number, and supplied nine of the papers. None of the people named here has seen or endorsed it.

\begin{thebibliography}{99}\small
\bibitem{Apery} F. Ap\'ery, \emph{An algebraic halfway model for the eversion of the sphere}, with an appendix by B. Morin, Tohoku Math. J. 44 (1992), 103--150.
\bibitem{Bryant} R. L. Bryant, \emph{A duality theorem for Willmore surfaces}, J. Differential Geom. 20 (1984), 23--53.
\bibitem{HMB} J. Hirsch, E. Mäder-Baumdicker, \emph{On the index of Willmore spheres}, arXiv:1905.04185.
\bibitem{HKMB} J. Hirsch, R. Kusner, E. Mäder-Baumdicker, \emph{Geometry of complete minimal surfaces at infinity and the Willmore index of their inversions}, arXiv:2110.14367.
\bibitem{HK} D. Hoffman, H. Karcher, \emph{Complete embedded minimal surfaces of finite total curvature}, arXiv:math/9508213.
\bibitem{Hughes} J. F. Hughes, \emph{Another proof that every eversion of the sphere has a quadruple point}, Amer. J. Math. 107 (1985), 501--505.
\bibitem{KS04} E. Kuwert, R. Schätzle, \emph{Removability of point singularities of Willmore surfaces}, Ann. of Math. 160 (2004), 315--357.
\bibitem{Kusner} R. Kusner, \emph{Conformal geometry and complete minimal surfaces}, Bull. Amer. Math. Soc. 17 (1987), 291--295.
\bibitem{Kusner89} R. Kusner, \emph{Comparison surfaces for the Willmore problem}, Pacific J. Math. 138 (1989), 317--345.
\bibitem{Lean} L. de Moura, S. Ullrich, \emph{The Lean 4 theorem prover and programming language}, in: CADE 28, Springer, 2021, 625--635.
\bibitem{LY} P. Li, S.-T. Yau, \emph{A new conformal invariant and its applications to the Willmore conjecture and the first eigenvalue of compact surfaces}, Invent. Math. 69 (1982), 269--291.
\bibitem{MakBerz} K. Makino, M. Berz, \emph{Taylor models and other validated functional inclusion methods}, Int. J. Pure Appl. Math. 4 (2003), 379--456.
\bibitem{MBS} E. Mäder-Baumdicker, J. Seidel, \emph{The Willmore energy landscape of spheres and avoidable singularities of the Willmore flow}, arXiv:2506.23359; doi:10.1017/fms.2026.10282.
\bibitem{MP} B. Morin, J.-P. Petit, \emph{Le retournement de la sph\`ere}, Pour la Science 15 (1979), 34--49; reprinted in: Les progr\`es des math\'ematiques, Belin, Paris, 1980, 32--45.
\bibitem{Nowik} T. Nowik, \emph{Quadruple points of regular homotopies of surfaces in 3-manifolds}, arXiv:math/9808046.
\bibitem{Riv} T. Rivière, \emph{Willmore minmax surfaces and the cost of the sphere eversion}, J. Eur. Math. Soc. 23 (2021), 349--423; arXiv:1512.08918.
\bibitem{Rump} S. M. Rump, \emph{Verification methods: rigorous results using floating-point arithmetic}, Acta Numer. 19 (2010), 287--449.
\bibitem{Sauv} D. Sauvaget, \emph{A simple eversion of the $2$-sphere with a unique quadruple point}, arXiv:2209.01865 (2022).
\bibitem{SmaleImm} S. Smale, \emph{A classification of immersions of the two-sphere}, Trans. Amer. Math. Soc. 90 (1959), 281--290.
\bibitem{SmaleSph} S. Smale, \emph{The classification of immersions of spheres in Euclidean spaces}, Ann. of Math. 69 (1959), 327--344.
\bibitem{Sul} J. M. Sullivan, \emph{``The Optiverse'' and other sphere eversions}, in: Bridges 1999, 265--274; arXiv:math/9905020.
\bibitem{White} J. H. White, \emph{A global invariant of conformal mappings in space}, Proc. Amer. Math. Soc. 38 (1973), 162--164.
\end{thebibliography}

\appendix
\section{Code and data}
The files are in the folder \texttt{certify/} of the project repository. SHA-256 of the files that fix the statement:
\begin{lstlisting}
one-formula/coeffs.txt
  d9a9309d72431e43b172866ca009b18407e680deb544c04a31ef15613de49dc9
one-formula/src/main.rs
  7a431aaa73eced3229238d45a95baa1b02178ec9ccb74706c6c63c7e72382566
one-formula/src/tm.rs
  1ad1cc479d0d3f587c635f97447fd98ace592074b92997dad35add5daf11c790
one-formula/onepath.py
  43732444142630702a2fe510bb8e6f4cbeb4c846b5e957965f386a0c71b82989
one-formula/assemble.py
  97e9f24081c832367721106ebe8c3be9ef377cbb66419b823370d8ee4b011300
exact/lean-full/src/Spec.lean
  f42b8742a6dd647bf4e3b004de9ed822669fd796c94fae712ff86d38bdb0cbff
exact/lean-full/src/Statement2.lean
  efd98a26fb5ffd3b8ea4bc601ce347d2841203dc1ef511b57019e768ad693213
exact/lean-full/src/Main.lean
  d477a61233c7514fb0609349c1626ea4878a346932f121b73448b1aa911e8091
exact/lean-full/src/Price.lean
  a1f1a1b52452ce26d2441e3c595330984d29c2a7a3edb1d100dd6c48c381c022
exact/lean-full/src/One.lean
  3cd67c9346b998cf715872c0a9a8a9c88405de53109f72254cf3ddb9167434f0
\end{lstlisting}
\sloppy To repeat the argument's computation: \texttt{one-formula/run.sh} (Program B, about 5 minutes on 4 cores) and \texttt{exact/lean-full/check.sh} (Program A and all Lean theorems on the path, about 45 minutes on 4 cores). The earlier versions: \texttt{full.sh}, \texttt{second/run.sh}, \texttt{interval/run.sh}, \texttt{falling/}, \texttt{exact/run.sh}, \texttt{last-leg/run.sh}; their hashes are in the folders.
\end{document}
~~~~

# PART 3. Why the program's "certified" implies the claim (METHOD.md)

## Why the two lines "CERTIFIED" imply (I) and (M) of SPEC.md

Written for the one formula F_s (29 Dec 2026). It replaces ../exact/METHOD.md, which is about the earlier cubic path.

Files: `src/tm.rs` (Taylor models), `src/main.rs` (geometry), `onepath.py` with the tools in `assemble.py` (last step, `int`/`Fraction`).
`plan.py`, `mkjobs.py` (floats) only propose `jobs.txt`, `plan.txt`; nothing they say is believed. In detail: the program `cert` prints the disc (c, r) and the times s
it really used next to each result, and the last step takes them from there. `plan.txt` only says which stretch to claim from which disc; the claim is then computed, and
the stretches must cover [0,1]. A wrong job or plan can lead to a refusal, not to a false "CERTIFIED". `coeffs.txt` is data that defines the surface: a change there changes the
statement. `audit/audit_independent.py` compares it with the two other copies.
Write F(s;.) = H^2 dA for the integrand and W(s)=W(F_s). The idea: do not carry s in the Taylor models.
Enclose W at finitely many rational s, bound |W| on complex discs in s (this also gives the immersion property), and
turn values + bound into a bound of W' by interpolation with an explicit error.
Units: energies and slopes printed by the program are plain numbers unless the line says "/pi". The figures and tables of the paper are in units of pi: -20.05 is -6.38 pi.

### A. Arithmetic (`tm.rs`)
A1. A model T is an integer polynomial c, scale s, error e: |f - 2^-s sum c_ij u^i v^j| <= e 2^-s on [-1,1]^2.
Invariant (I0): |c|<=2^55, 0<=e<=2^55, at most 120 coefficients (total degree <=14).
A2. `norm` shifts an i128 result right by k so that everything is <=2^54. Each floor loses <1 unit; as |u|,|v|<=1 the
sum of the losses is <= number of coefficients, and floor(e) loses <1. So e' = floor(e/2^k)+1+nc is valid, and (I0) holds.
A3. `mul`: kept coefficients are sums of <=120 products <=2^110 (<2^117). With Na, Nb the coefficient sums (<2^62),
|fg-AB| <= Na eb+Nb ea+ea eb, and the terms above the degree cap are at most the sum over p+q>n of (row sum p)(row sum q)
<= Na Nb<2^124. All fits in i128. No arithmetic wraps: this loop uses checked operations, and +,-,* elsewhere have overflow checks on (panic, never wrap; the conversions of results to 64 bits in `norm` and `widen` are checked too; bits lost by << or by the other `as` casts are not seen by these checks, and each such place was checked by hand, see ../exact/REVIEW.md;
a panic loses the job and the assembler then refuses).
A4. `addsub`: alignment by an exact left shift <=64 (<2^120), or by floors, each counted with 1. A right shift by more than 63 is done as a shift by 63. That is safe: every number shifted is at most 2^55 in size, so the true value is below 1 in size, the floor gives 0 or -1, and the 1 counted for it covers the difference. `scale`: exact factor k 2^-j, |k|<=2^40.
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
For C1..C3 and the final sphere Q=6(Y,X,-Z) the same parity (in i+j) is asserted on the integer data at start. So the integrand F(-z)=F(z), and W is twice the integral over the half. The symmetry
with i/conj z is used only in C3.
B4. *Cells.* Each piece is an axis box; cells arise by exact halving (centre x/2^k, half width 2^-k), so leaves tile the boxes. The program returns
a value only if every leaf was accepted; otherwise "REFUSED".
B5. *Derivatives.* a, b are polynomials in the chart coordinates with exact jets (value, 2 first, 3 second derivatives). `J::mul` is Leibniz, `jdiv` solves
(PC)=A, (PC)_x=A_x, ... for P. Every entry is a model of the true derivative (models are never differentiated).
Division uses A6 on C and |a|^2+|b|^2: hence C!=0 and Psi is smooth on every cell, also at infinity.
B5a. *The formula in powers of s.* F_s=(1-s^2)(Psi+(3s/2)C1+(3s/2)^2C2+(3s/2)^3C3)+s^5Q = sum_{k<=5} s^k T_k with
T0=Psi, T1=(3/2)C1, T2=(9/4)C2-Psi, T3=(27/8)C3-(3/2)C1, T4=-(9/4)C2, T5=Q-(27/8)C3. The end of `base` builds exactly these.
B6. *Integrand.* n=Px x Py, g=|n|^2, M=E(Pyy.n)-2F(Pxy.n)+G(Pxx.n), F=M^2/(4 g^(5/2)) dxdy (from H=M/(2 g^(3/2)), dA=g^(1/2) dxdy; independent of the
parametrisation and orientation; H is the average of the principal curvatures, so a round sphere gives 4pi).
B7. *Value at a real node s* (`node`). p is any error-free polynomial with p(0,0)>0; t=1-g p^2, |t|<=d<1/4 is verified. So g>0 and p has no zero, p>0, and
g^(-5/2)=p^5(1-t)^(-5/2). F0=(M p^2)^2 p>=0 is a model; F=F0(1-t)^(-5/2)/4. With k=(1-d)^-3-1: (1-d)^(-5/2)-1<=k and 1-(1+d)^(-5/2)<=5d/2<=k.
So the integral of F is that of F0/4 up to a relative error k. The polynomial is integrated exactly (4/((i+1)(j+1)) for i,j even, else 0) with floor/ceil, +-4e, times
the half widths. Sums over cells, times 2, are the printed lo,hi (units 2^-60).
B8. *Disc bound* (`disc`). For complex s=c+x, |x|<=r: F_{c+x}=sum x^k Q_k (k<=5) exactly (re-centring by repeated synthetic division), so n, g, M are polynomials in x with coefficient functions g_k (k<=20), M_k (k<=25) of (u,v),
enclosed by models. With p~g_0^(-1/2), d0>=sup|1-g_0p^2|, G=d0+sum_{k>=1} sup|g_k p^2| r^k: |g p^2-1|<=G, and G<=63/64 is required.
So g!=0 on the closed disc, Re(g p^2)>0, and g^(-5/2):=p^5(g p^2)^(-5/2) (principal branch) is analytic in x and equals the positive root for real x. Moreover
4|F| <= (sum sup|M_k p^3| r^k)^2 * (1/p) * (1-G)^(-5/2), 1/p = p g_0/(g_0p^2) <= sup|p g_0|/(1-d0). 
Here F on the disc is the analytic function M^2 p^5 (gp^2)^(-5/2)/4 itself, for complex s, and the program bounds its absolute value at every point of the cell and of the disc.
The area of a cell is 4 hx hy with hx=2^-kx, hy=2^-ky, so |integral of F over the cell| <= sup(4|F|) hx hy; that is the factor 2^-(kx+ky) in the code. The sum over the
cells covers half the sphere, so |W(s)| <= 2*sum =: B for every complex s in the disc. This is the hypothesis Cauchy's estimate needs in C1; no real-line bound is used in its place.
All factors in these products are bounds of absolute values. The code stops if one were negative (`assert`), and refuses if a product could overflow.
B9. Consequences for each accepted disc: (a) for real s in [c-r,c+r], g>0 everywhere, i.e. F_s is an immersion (B2: charts are diffeomorphisms; z->-z covers the rest);
(b) W extends analytically to |s-c|<r, with |W|<=B (finite sum of integrals over compact cells of functions continuous in all variables and analytic in s).

### C. From values to slopes (`assemble.py`, exact rationals)
C1. Disc (c,r,B), 0<h<r, q=h/r, x=(s-c)/h, f(x)=W(c+hx)=sum a_k x^k, |a_k|<=B q^k (Cauchy). Nodes x_i in [-1,1], n of them, values W(s_i) in [lo_i,hi_i]
(mid m_i, radius e_i). I = polynomial interpolation at the x_i, l_i the Lagrange basis (exact rational coefficients). Polynomials of degree<n are reproduced, so on [-1,1]
f' = sum_i f(x_i) l_i' + sum_{k>=n} a_k (x^k - I x^k)'.
C2. [-1,1] is cut in 32 intervals J. On J a polynomial is re-expanded about the midpoint x0: value plus sum|coef| d^j. So on J
f' <= sup_J sum m_i l_i' + sum e_i sup_J|l_i'| + B T_J,  T_J = sum_{n<=k<=60} q^k sup_J|(x^k-I x^k)'| + sum_{k>60} q^k(k+2+Lam_J), Lam_J=sum_i sup_J|l_i'|,
because |x_i|<=1. The last sum is q^61((Lam+63)/(1-q)+q/(1-q)^2). Rounding (`up`) is upward. W'=f'/h. Interpolation of f (convergence): the k-sum converges absolutely as q<1.
C3. Disc at c=0. By F_{-s}(i/conj z)=R F_s(z), exact, W is even: W(hx)=sum_k a_{2k}x^{2k}=:g(y), y=x^2, coefficients |b_k|<=B Q^k, Q=q^2. The nodes come in pairs +-s_i; both
enclosures hold for the same number, so they are intersected, which leaves 8 nodes y_i in (0,1]. dW/ds=(2s/h^2)g'(y). C2 with g, Q, and J in [0,1] bounds 2g'(y)/h^2, which is W'(s)/s,
on (0,h]. Neither W(0)=16pi nor W'(0)=0 is put in. (Until 29 Dec 2026 this step divided W-16pi by s^2 and so used the value 16pi.)
As a cross-check the same interpolation at y=0 gives an enclosure of W(0), with error sum e_i|l_i(0)| + B La Q^n/(1-Q), La=sum|l_i(0)|, because y^k is 0 at y=0 and |I y^k|<=La for k>=n.
It has to contain 16pi. A second one comes from direct integration at s=0 and s=1, printed at the end.
C3a. Disc at c=1. F_1 is an exactly round sphere, so W(1)=4pi, the least value of W, and W'(1)=0. With t=1-s, W=4pi+t^2V, V analytic, V=sum c_k x^k in x=t/h with |c_k|<=(B/r^2)q^k.
Nodes give V(s_i) in [(lo-4pi_hi)/t_i^2,(hi-4pi_lo)/t_i^2]. dW/ds=-dW/dt=-(2tV+t^2 dV/dt)=-t(2V+x dV/dx). The program bounds -(2V+x dV/dx) from above on J in [0,1], with the
operator L p=2p+x p' (|L x^k|<=k+2). If the bound is negative, W'<0 on [1-h,1).
C4. pi: Machin's formula; partial sums of the alternating atan series enclose.
C5. (M) is printed only if each planned stretch has bound <0 and the stretches, cut to [0,1] and sorted, cover [0,1] without a gap; the first gives W'<0 on (0,h], the last on [1-h,1).
(I) only if the discs' real intervals [c-r,c+r] cover [0,1]. QED

### Trusted base
SPEC.md and coeffs.txt; the evenness of W, and that F_1 is a round sphere with least energy 4pi (used only in C3, C3a); this proof; rustc/LLVM and CPython's integers; the CPU;
that `out/main.txt` was written by `cert` (`run.sh` deletes it and makes it anew). That W(0)=16pi is needed for the claim W<=16pi, not for (I) or (M): paper, Lemma 3.3.
No float is used in `src/`, `assemble.py`, `onepath.py`. Not trusted: `plan.py`, `mkjobs.py`, the polynomial guesses, the splitting rule, degrees and tolerances.

# PART 4. What the program printed when we ran it

Slopes here are plain numbers. Divide by pi to compare with the figures and tables of Part 2 (-20.05 is -6.38 pi).

~~~~text
s in [0.00000,0.01231]  W'/s <= -20.0503  ok
s in [0.01231,0.03786]  W' <= -0.2366  ok
s in [0.03786,0.06224]  W' <= -0.8154  ok
s in [0.06224,0.08418]  W' <= -1.2849  ok
s in [0.08418,0.10454]  W' <= -1.7351  ok
s in [0.10454,0.12566]  W' <= -4.0816  ok
s in [0.12566,0.14641]  W' <= -11.4910  ok
s in [0.14641,0.16725]  W' <= -16.6267  ok
s in [0.16725,0.18794]  W' <= -6.9757  ok
s in [0.18794,0.20699]  W' <= -3.4591  ok
s in [0.20699,0.22652]  W' <= -3.4617  ok
s in [0.22652,0.24883]  W' <= -11.2914  ok
s in [0.24883,0.27272]  W' <= -31.5772  ok
s in [0.27272,0.29881]  W' <= -47.1866  ok
s in [0.29881,0.32762]  W' <= -50.3551  ok
s in [0.32762,0.35957]  W' <= -46.5840  ok
s in [0.35957,0.39528]  W' <= -44.8548  ok
s in [0.39528,0.43822]  W' <= -37.4960  ok
s in [0.43822,0.48695]  W' <= -42.4441  ok
s in [0.48695,0.54353]  W' <= -56.6408  ok
s in [0.54353,0.59636]  W' <= -76.2641  ok
s in [0.59636,0.64952]  W' <= -36.0039  ok
s in [0.64952,0.70280]  W' <= -29.5783  ok
s in [0.70280,0.77547]  W' <= -30.1177  ok
s in [0.77547,0.83424]  W' <= -34.9022  ok
s in [0.83424,0.89113]  W' <= -35.0922  ok
s in [0.89113,0.93562]  W' <= -31.1399  ok
s in [0.93562,0.96187]  W' <= -19.0208  ok
s in [0.96187,0.97835]  W' <= -13.3915  ok
s in [0.97835,0.99052]  W' <= -6.3720  ok
s in [0.99052,0.99712]  W' <= -2.2663  ok
s in [0.99666,1.00000]  W'/(1-s) <= -683.2879  ok
cross-check, not used above: W(0)/pi lies in [15.996498504, 16.003501496], which contains 16
cross-check, direct integral: W(0)/pi lies in [15.999999268, 16.000000732], which contains 16
cross-check, direct integral: W(1)/pi lies in [3.999996513, 4.000003487], which contains 4
immersion for all s in [0,1]: CERTIFIED
W'(s) < 0 for all s in (0,1): CERTIFIED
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
Psi = A/C  (the halfway surface; known: C>0, smooth at infinity, Willmore energy exactly 16*pi).
C1, C2, C3 : polynomial maps R^3->R^3, evaluated at p. coeffs.txt lines "k i j l a b c" mean:
   (a,b,c)/65536 * X^i Y^j Z^l is a term of C_k, k=1,2,3 (first column). The three lines with k=4 are the final sphere, 6*(Y,X,-Z).
Path:  P_u = Psi + u*C1(p) + u^2*C2(p) + u^3*C3(p)
Flip:  F_s = (1-s^2)*P_{3s/2} + 6*s^5*(Y,X,-Z),  -1<=s<=1.      F_0=Psi, F_1=6*(Y,X,-Z), F_{-1}=-F_1.
Energy: W(P) = integral over S^2 of H^2 dA, H = AVERAGE of the principal curvatures (round sphere has W=4*pi).
Symmetries: F_s(-z)=diag(-1,-1,1)F_s(z), so half the sphere suffices. With sigma(z)=i/conj(z), R(x1,x2,x3)=(-x2,x1,x3):
   F_{-s}(sigma z) = R F_s(z), so W(F_{-s})=W(F_s) and 0<=s<=1 suffices.
CLAIMS
 (I) F_s is an immersion for every s in [0,1].
 (M) d/ds W(F_s) < 0 for every s in (0,1). You may use that W is even in s, and W(F_1)=4*pi, dW/ds=0 at s=1 (round sphere, the minimum).
With W(F_0)=16*pi (by hand, paper Lemma 3.3) W(F_s) <= 16*pi for -1<=s<=1, with equality only at s=0, and the path goes from the sphere to the same sphere with every point sent to its opposite.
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
4 0 1 0 393216 0 0
4 1 0 0 0 393216 0
4 0 0 1 0 0 -393216
~~~~

<!-- FILE check_numeric.py -->
~~~~text
import os; os.chdir(os.path.dirname(os.path.abspath(__file__)))
# ordinary numerics for the one formula F_s, from SPEC.md only (automatic differentiation in x,y). NOT rigorous.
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
    iC=C.inv();o=[a*iC*(1-s*s) for a in A]
    q=(con(1.)+X*X+Y*Y).inv();P=[2*(X*q),2*(Y*q)*(-1 if inv else 1),(con(1.)-X*X-Y*Y)*q*(-1 if inv else 1)]
    for k,i,j,l,a,b,c in L:
        t=con((s**5 if k==4 else (1-s*s)*(1.5*s)**k)/65536)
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
    for i in 0..nc { t.c[i] = i64::try_from(acc[i] >> k).unwrap(); }       // floor, |.|<=2^54
    t.e = i64::try_from(e >> k).unwrap() + if k > 0 { 1 + nc as i64 } else { 0 };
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
        // each acc entry is a sum of at most 120 products of size <=2^110: < 2^117, no overflow (and checked: the program stops if one occurred)
        let dm = n.min(a.deg + b.deg);
        for p in 0..=a.deg.min(n) {
            let ra = &a.c[ROW[p]..ROW[p + 1]];
            for q in 0..=b.deg.min(n - p) {
                let rb = &b.c[ROW[q]..ROW[q + 1]];
                let ro = &mut acc[ROW[p + q]..ROW[p + q + 1]];
                for (i, x) in ra.iter().enumerate() {
                    let x = *x as i128;
                    for (o, y) in ro[i..i + q + 1].iter_mut().zip(rb) { *o = o.checked_add(x.checked_mul(*y as i128).unwrap()).unwrap(); }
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
        assert!(x >= 0);
        let mut z = T::zero(); z.s = sx; let k = (blen(x as u128) - 54).max(0);
        z.e = i64::try_from(x >> k).unwrap() + if k > 0 { 1 } else { 0 }; z.s = sx - k;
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
const ND: usize = 6; // F_s has degree 5 in s
type Base = [[J; 3]; ND];
/// models of Psi(+C0), C1, C2, C3 with their derivatives on the cell
fn base(sf: &Surf, c: &Cell, n: usize) -> Option<Base> {
    let (a, b) = chart(c, n);
    let zero = || J::cst(T::zero());
    let mut out: [[J; 3]; 5] = std::array::from_fn(|_| std::array::from_fn(|_| zero()));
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
    // F_s = (1-s^2)(Psi + (3s/2)C1 + (3s/2)^2 C2 + (3s/2)^3 C3) + s^5 Q, by powers of s; table rows 4 are Q
    let [ps, c1, c2, c3, q] = &out;
    Some(std::array::from_fn(|k| std::array::from_fn(|d| match k {
        0 => ps[d].clone(),
        1 => c1[d].scale(3, 1),
        2 => c2[d].scale(9, 2).sub(&ps[d]),
        3 => c3[d].scale(27, 3).sub(&c1[d].scale(3, 1)),
        4 => c2[d].scale(-9, 2),
        _ => q[d].sub(&c3[d].scale(27, 3)) })))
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
        let mut t = g(ND - 1).clone(); for j in (0..ND - 1).rev() { t = t.scale(s, SB).add(g(j)); } t }));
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
    // repeated synthetic division: coefficients of P_{c+t} in t
    let mut q: Vec<Vec<Vec<T>>> = (0..ND).map(|j| (0..5).map(|i| (0..3).map(|l| b[j][l].0[i + 1].clone()).collect()).collect()).collect();
    for i in 0..ND - 1 { for j in (i..ND - 1).rev() { for d in 0..5 { for l in 0..3 { let t = q[j + 1][d][l].scale(s, SB); q[j][d][l] = q[j][d][l].add(&t); } } } }
    fn conv(a: &[T], b: &[T], n: usize) -> Vec<T> { let mut o = vec![T::zero(); a.len() + b.len() - 1];
        for (i, x) in a.iter().enumerate() { for (j, y) in b.iter().enumerate() { o[i + j] = o[i + j].add(&x.mul(y, n)); } } o }
    let col = |i: usize, l: usize| -> Vec<T> { (0..ND).map(|k| q[k][i][l].clone()).collect() };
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
    let up = |a: i128, b: i128| -> Option<i128> { assert!(a >= 0 && b >= 0, "sign"); if a.leading_zeros() + b.leading_zeros() < 130 { None } else { Some(((a * b) >> Q) + 1) } };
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
    assert!(co.iter().all(|l| (0..=4).contains(&l[0]) && l[1..4].iter().all(|e| (0..=9).contains(e)) && l[4..].iter().all(|x| x.abs() < 1 << 40)));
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
1 0 1653866 16 822333 790860 728721 639144 524550 389781 239679 80700 -80700 -239679 -389781 -524550 -639144 -728721 -790860 -822333 1000000000 220000000000
2 1683456 1715732 16 2536359 2503716 2439267 2346360 2227506 2087727 1932045 1767156 1599756 1434867 1279185 1139406 1020552 927645 863196 830553 1000000000 220000000000
3 3358720 1489371 16 4172901 4141740 4080217 3991528 3878070 3744637 3596023 3438620 3278820 3121417 2972803 2839370 2725912 2637223 2575700 2544539 1000000000 220000000000
4 4913152 1339424 16 5645813 5617772 5562409 5482600 5380502 5260429 5126695 4985052 4841252 4699609 4565875 4445802 4343704 4263895 4208532 4180491 1000000000 220000000000
5 6332416 1242824 16 7012089 6986076 6934717 6860680 6765966 6654577 6530515 6399116 6265716 6134317 6010255 5898866 5804152 5730115 5678756 5652743 1000000000 220000000000
6 7724032 1182269 16 8429180 8402192 8348908 8272096 8173832 8058268 7929556 7793232 7654832 7518508 7389796 7274232 7175968 7099156 7045872 7018884 1000000000 220000000000
7 9128960 1160642 16 9821880 9795360 9743000 9667520 9570960 9457400 9330920 9196960 9060960 8927000 8800520 8686960 8590400 8514920 8462560 8436040 1000000000 220000000000
8 10524672 1166409 16 11220649 11194012 11141421 11065608 10968622 10854561 10727523 10592972 10456372 10321821 10194783 10080722 9983736 9907923 9855332 9828695 1000000000 220000000000
9 11918336 1157758 16 12609218 12582776 12530570 12455312 12359036 12245810 12119702 11986136 11850536 11716970 11590862 11477636 11381360 11306102 11253896 11227454 1000000000 220000000000
10 13251584 1163526 16 13887440 13863104 13815056 13745792 13657184 13552976 13436912 13313984 13189184 13066256 12950192 12845984 12757376 12688112 12640064 12615728 1000000000 220000000000
11 14545920 1192361 16 15198080 15173120 15123840 15052800 14961920 14855040 14736000 14609920 14481920 14355840 14236800 14129920 14039040 13968000 13918720 13893760 1000000000 220000000000
12 15949824 1248591 16 16694713 16666204 16609917 16528776 16424974 16302897 16166931 16022924 15876724 15732717 15596751 15474674 15370872 15289731 15233444 15204935 1000000000 220000000000
13 17500160 1337982 16 18298037 18267500 18207209 18120296 18009110 17878349 17732711 17578460 17421860 17267609 17121971 16991210 16880024 16793111 16732820 16702283 1000000000 220000000000
14 19177472 1460535 16 20048717 20015372 19949537 19854632 19733222 19590437 19431407 19262972 19091972 18923537 18764507 18621722 18500312 18405407 18339572 18306227 3000000000 220000000000
15 21019648 1611923 16 21981584 21944768 21872080 21767296 21633248 21475600 21300016 21114048 20925248 20739280 20563696 20406048 20272000 20167216 20094528 20057712 3000000000 220000000000
16 23058432 1787822 16 24125325 24084492 24003873 23887656 23738982 23564133 23369391 23163132 22953732 22747473 22552731 22377882 22229208 22112991 22032372 21991539 3000000000 220000000000
17 25328640 1998323 16 26520870 26475240 26385150 26255280 26089140 25893750 25676130 25445640 25211640 24981150 24763530 24568140 24402000 24272130 24182040 24136410 3000000000 220000000000
18 27967488 2217476 16 29401221 29346348 29238009 29081832 28882038 28647069 28385367 28108188 27826788 27549609 27287907 27052938 26853144 26696967 26588628 26533755 3000000000 220000000000
19 31043584 2515927 16 32670927 32608644 32485675 32308408 32081634 31814935 31517893 31203284 30883884 30569275 30272233 30005534 29778760 29601493 29478524 29416241 3000000000 220000000000
20 34577408 2921070 16 36466634 36394328 36251570 36045776 35782508 35472890 35128046 34762808 34392008 34026770 33681926 33372308 33109040 32903246 32760488 32688182 3000000000 220000000000
21 38248448 2727870 16 40012337 39944828 39811541 39619400 39373598 39084521 38762555 38421548 38075348 37734341 37412375 37123298 36877496 36685355 36552068 36484559 3000000000 220000000000
22 41804800 2745171 16 43579898 43511960 43377826 43184464 42937100 42646186 42322174 41979000 41630600 41287426 40963414 40672500 40425136 40231774 40097640 40029702 3000000000 220000000000
23 45376512 2750939 16 47155686 47087592 46953150 46759344 46511412 46219830 45895074 45551112 45201912 44857950 44533194 44241612 43993680 43799874 43665432 43597338 3000000000 220000000000
24 49602560 3751542 16 52028799 51935940 51752603 51488312 51150210 50752583 50309717 49840660 49364460 48895403 48452537 48054910 47716808 47452517 47269180 47176321 3000000000 220000000000
25 54012928 3034972 16 55975522 55900408 55752106 55538320 55264828 54943186 54584950 54205528 53820328 53440906 53082670 52761028 52487536 52273750 52125448 52050334 3000000000 220000000000
26 57893888 2936930 16 59793304 59720608 59577080 59370176 59105488 58794200 58447496 58080288 57707488 57340280 56993576 56682288 56417600 56210696 56067168 55994472 3000000000 220000000000
27 61295616 2489974 16 62781318 62724456 62612190 62450352 62243316 61999830 61728642 61441416 61149816 60862590 60591402 60347916 60140880 59979042 59866776 59809914 3000000000 220000000000
28 63669248 1467744 16 64545588 64512048 64445828 64350368 64228248 64084628 63924668 63755248 63583248 63413828 63253868 63110248 62988128 62892668 62826448 62792908 3000000000 220000000000
29 65102848 1006370 16 65653108 65632048 65590468 65530528 65453848 65363668 65263228 65156848 65048848 64942468 64842028 64751848 64675168 64615228 64573648 64552588 3000000000 220000000000
30 66064384 743964 16 66470965 66455404 66424681 66380392 66323734 66257101 66182887 66104284 66024484 65945881 65871667 65805034 65748376 65704087 65673364 65657803 3000000000 220000000000
31 66694144 569507 16 66914248 66905824 66889192 66865216 66834544 66798472 66758296 66715744 66672544 66629992 66589816 66553744 66523072 66499096 66482464 66474040 3000000000 220000000000
32 67108864 408158 16 67332025 67323484 67306621 67282312 67251214 67214641 67173907 67130764 67086964 67043821 67003087 66966514 66935416 66911107 66894244 66885703 1000000000 220000000000
~~~~

<!-- FILE plan.txt -->
~~~~text
1 826368
2 857088
3 818176
4 736256
5 683008
6 708608
7 696320
8 699392
9 694272
10 638976
11 655360
12 748544
13 801792
14 875520
15 966656
16 1072128
17 1198080
18 1440768
19 1635328
20 1898496
21 1772544
22 1783808
23 1787904
24 2438144
25 1972224
26 1908736
27 1492992
28 880640
29 552960
30 408576
31 221184
32 224256
~~~~

<!-- FILE ends.txt -->
~~~~text
1 0 0 1 0 20000000000 220000000000
2 67108864 0 1 67108864 20000000000 220000000000
~~~~

<!-- FILE assemble.py -->
~~~~text
#!/usr/bin/env python3
# Tools for the final step, onepath.py. Exact rationals only (int / Fraction; no float anywhere). See METHOD.md, part C.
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
def L(p,zero):  # the operator: p' or 2p+x p'. zero='even': p' again, but on [0,1]
    if zero and zero!='even': return [(2+k)*c for k,c in enumerate(p)]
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
def check(c,h,r,B,nodes):
    """nodes: list of (s,lo,hi) Fractions. Returns an upper bound of W' on [c-h,c+h]"""
    assert h>0 and r>h and B>=0
    xi=[(s-c)/h for s,_,_ in nodes]; R=rule(xi,False); q=h/r
    v=[(lo,hi) for _,lo,hi in nodes]; sc=1/h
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
~~~~

<!-- FILE onepath.py -->
~~~~text
#!/usr/bin/env python3
"""Exact-rational last step for the one-formula path F_s, 0<=s<=1. See METHOD.md, part C.
At s=0: only that W is even in s (exact symmetry). The value W(0)=16pi is NOT used; an enclosure of it is printed as a cross-check.
At s=1: W=4pi, W'=0 (exactly round sphere, the minimum)."""
import sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import assemble as A
from fractions import Fraction as F
def evencheck(h,r,B,nodes):
    """W(s)=g(y), y=(s/h)^2, |coef k of g|<=B (h/r)^(2k). dW/ds = s*2g'(y)/h^2. Returns (bound of 2g'/h^2 on [0,1], enclosure of W(0))."""
    assert 0<h<r and B>=0
    d={}
    for s,lo,hi in nodes:                                   # W(-s)=W(s): both enclosures hold, so intersect
        assert 0<abs(s)<=h; y=(s/h)**2; a,b=d.get(y,(lo,hi)); d[y]=(max(a,lo),min(b,hi)); assert d[y][0]<=d[y][1]
    ys=sorted(d); R=A.rule(ys,'even'); q=(h/r)**2; n=len(ys)
    m=[(d[y][0]+d[y][1])/2 for y in ys]; e=[(d[y][1]-d[y][0])/2 for y in ys]
    p=[sum(x*l[k] for x,l in zip(m,R.Lell)) for k in range(len(R.Lell[0]))]; w=None
    for j,x0 in enumerate(R.J):
        a,b=A.shift_sup(p,x0,R.d); u=a+b+sum(x*y for x,y in zip(e,R.lam[j]))+B*R.tail(j,q)
        w=u if w is None else max(w,u)
    l0=[]                                                   # Lagrange basis at y=0
    for i in range(n):
        x=F(1)
        for j in range(n):
            if j!=i: x*=-ys[j]/(ys[i]-ys[j])
        l0.append(x)
    v=sum(x*l for x,l in zip(m,l0)); La=sum(map(abs,l0))
    err=sum(x*abs(l) for x,l in zip(e,l0))+B*La*q**n/(1-q)  # y^k-I(y^k) at 0 is at most La, k>=n
    return 2*w/h**2,(v-err,v+err)
def endcheck(h,r,B,nodes):
    """x=(1-s)/h, W=4pi+(1-s)^2 V, dW/ds=-(1-s)(2V+x dV/dx), so 2V+x V_x>0 on [0,1] gives W'<0"""
    assert 0<h<r and B>=0 and all(s!=1 for s,_,_ in nodes)
    R=A.rule([(1-s)/h for s,_,_ in nodes],True)
    v=[((4*A.PLO-hi)/(1-s)**2,(4*A.PHI-lo)/(1-s)**2) for s,lo,hi in nodes]   # encloses -V
    m=[(a+b)/2 for a,b in v]; e=[(b-a)/2 for a,b in v]; assert all(x>=0 for x in e)
    p=[sum(x*l[k] for x,l in zip(m,R.Lell)) for k in range(len(R.Lell[0]))]; w=None
    for j,x0 in enumerate(R.J):
        a,b=A.shift_sup(p,x0,R.d); u=a+b+sum(x*y for x,y in zip(e,R.lam[j]))+B/r**2*R.tail(j,h/r)
        w=u if w is None else max(w,u)
    return w                                                                  # >= sup of -(2V+x V_x)
def main(res,plan,ends=None):
    J=A.parse(res); iv=[]; im=[]; ok=True; W0=None
    for l in open(plan):
        i,h=map(int,l.split()); h=F(h,A.D)
        if i not in J or 'bad' in J[i]: print('job %d missing or refused: %s'%(i,J.get(i,{}).get('raw','')[-150:])); ok=False; continue
        j=J[i]; c,r=j['c'],j['r']
        if c==0: w,W0=evencheck(h,r,j['B'],j['nodes'])
        else: w=endcheck(h,r,j['B'],j['nodes']) if c==1 else A.check(c,h,r,j['B'],j['nodes'])
        t="W'/s" if c==0 else "W'/(1-s)" if c==1 else "W'"
        print('s in [%.5f,%.5f]  %s <= %s  %s'%(max(c-h,0),min(c+h,1),t,A.dec(w),'ok' if w<0 else 'FAILS')); ok&=w<0
        if w<0: iv.append((max(c-h,F(0)),min(c+h,F(1))))
        im.append((c-r,c+r))
    def cov(I):
        x=F(0)
        for a,b in sorted(I):
            if a>x: return False
            x=max(x,b)
        return x>=1
    I=cov(im); M=ok and cov(iv)
    if W0: print('cross-check, not used above: W(0)/pi lies in [%s, %s], which %s 16'%(A.dec(W0[0]/A.PHI-F(1,10**9),9),A.dec(W0[1]/A.PLO,9),'contains' if W0[0]<=16*A.PHI and W0[1]>=16*A.PLO else 'DOES NOT CONTAIN'))
    if ends:
        for s,lo,hi in [x for j in A.parse(ends).values() for x in j['nodes']]:
            v=16 if s==0 else 4; assert s in (0,1)
            print('cross-check, direct integral: W(%d)/pi lies in [%s, %s], which %s %d'%(s,A.dec(lo/A.PHI-F(1,10**9),9),A.dec(hi/A.PLO,9),'contains' if lo<=v*A.PHI and hi>=v*A.PLO else 'DOES NOT CONTAIN',v))
    print('immersion for all s in [0,1]:','CERTIFIED' if I else 'REFUSED')
    print("W'(s) < 0 for all s in (0,1):",'CERTIFIED' if M else 'REFUSED')
    return I and M
if __name__=='__main__': sys.exit(not main(*sys.argv[1:4]))
~~~~

<!-- FILE run.sh -->
~~~~text
#!/bin/sh
# about 5 minutes on 4 cores
set -e; cd "$(dirname "$0")"; mkdir -p out; rm -f out/main.txt out/ends.out; sh build.sh
./cert coeffs.txt jobs.txt out/main.txt 1 6 14 4
./cert coeffs.txt ends.txt out/ends.out 1 6 14 2
python3 -I onepath.py out/main.txt plan.txt out/ends.out | tee out/result.txt
~~~~
