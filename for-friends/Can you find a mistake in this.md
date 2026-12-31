# Can you find a mistake in this?

31 December 2026. One self-contained text file: the claim, the argument, a short numerical check, and the Lean files that say what was proved.
**Status: a draft made entirely by an AI (Claude). No mathematician has checked it, so please do not treat or cite it as proved.** Finding a mistake would be a useful result.

# PART 1. Start here

## The claim in plain words
A sphere can be turned inside out if it may pass through itself but never crease. Bending costs energy, W = the integral of H² over the surface, where H is the average of the two principal curvatures. A round sphere costs 4π.

- **Known, from published work:** every way of turning the sphere inside out must at some moment cost at least 16π.
- **Conjectured by Rob Kusner in the 1980s:** 16π is enough.
- **What this draft argues:** there is a route that never costs more than 16π.

The route is one short formula with time s:

> F_s = Ψ + s U₁ + s² U₂ + s³ U₃

Ψ is a known halfway shape that costs exactly 16π (due to Morin, Bryant and Kusner). For a point of the sphere with w = x + iy and height ζ, written as (complex number, height),

> U₁ = ( (7 - 5|w|²) w̄ + w³/4 , 4ζ - Im(w²)/2 ),  U₂ = ( -3i w̄ ζ , -5|w|² ),  U₃ = ( i w̄ , -ζ ).

U₃ is a round sphere and wins for large s. For s going to minus infinity the same sphere appears inside out. Size does not matter for this energy. In the 1990s Francis, Sullivan, Kusner and others computed a flip from the same halfway shape numerically, by letting the energy run downhill. This route is a different one, a fixed formula. Its energy does not fall all the way: ordinary numerics show a small rise from 15.357π to 15.383π near s = 1/2. What this would add is guaranteed error bounds.

## What rests on what
| Step | Rests on |
|---|---|
| The halfway shape costs 16π | Short argument, Part 2 Lemma 3.3. Lean has checked it |
| For s > 0 the surface never creases and costs less than 16π | **A computation whose every step was accepted by the core of the proof assistant Lean**, starting from the definition of the energy, with nothing assumed |
| Negative s is the mirrored half, and the whole is a real inside-out turn | Short algebra, Part 2 Lemma 4.1; also in Lean |
| No route can do better than 16π | Published theorems (Max and Banchoff; Hughes; Nowik; Li and Yau) plus a short argument by hand that any route could be nudged until those theorems apply. Lean has also checked that four sheets cost 16π (Li and Yau). The theorem that every flip has four sheets meeting is taken as given; it uses a known example of a flip; the computed route could take its place |

An older, longer formula reached the same claim. It was checked by Lean in the same way, and by two programs outside Lean.

## Ways to check it. Pick any one
You do not need Lean, and you do not need to read the whole file.

### A. With only Claude (or another AI chat)
Attach this file to a new chat and paste this:

> Attached is an unreviewed, AI-made draft argument. Try to break it. Do not trust its own statements about how well it was checked. First restate the claim precisely. Then go through Part 2 (sections 3, 4 and 5) step by step, and re-derive each step yourself instead of agreeing with it. Check that each published theorem is quoted with its real hypotheses. Compare Spec.lean in Part 4 with the formulas in Part 2: do they describe the same surface and the same energy? If you can run code, compute the energy W at a few values of s with code you write yourself, and check that it is 16 pi at s = 0, below 16 pi for other s, and close to 4 pi for large s. Finish with: (1) errors that break the claim, (2) gaps that need filling, (3) what you could not check.

An AI finding nothing wrong is weak evidence, since an AI also wrote it. A specific mistake is worth a lot, and so is a person following one of the steps.

### B. With Python (about a minute)
This is an ordinary numerical check, without guaranteed bounds. It needs Python 3 and numpy. Save the block in Part 3 as `path.py` and run

```
python3 path.py -2 -0.5 0 0.5 1 2 10
```

Each line shows s and then W divided by π. It should be 16 at s = 0, the same at -0.5 and 0.5, and close to 4 for large s. A stronger version: write your own code from Part 2 alone and compare.

### C. With Lean (optional): the strongest check of the computed part
Lean is a free program that checks proofs. Its core, the kernel, accepts a proof only if every step follows. The separate zip `Lean check.zip` holds the whole proof. Download Lean 4.37.1 from github.com/leanprover/lean4, unpack the zip and run `./check.sh` (about 22 minutes on four cores, about 9 GB of memory). `SECOND=1 ./check.sh` also runs nanoda, a checker written separately, which comes with Lean.

- **You only need to read** `Spec.lean` (what the surface, a crease, the energy and a regular homotopy are) and the statements of the two final theorems in `Result.lean`. Both are in Part 4.
- **The first theorem** (this route never costs more than 16π) assumes nothing. **The second** (no route does better) takes one published theorem as given, as a visible assumption: every flip has a moment with four sheets through one point. `TRUST.md` in Part 4 explains this.

A Lean user could help most by checking that `Spec.lean` really describes this surface and this energy.

## Where a mistake is most likely to hide
1. Between `Spec.lean` and the real surface: does the file say what the draft says?
2. The definitions `energy` and `Regular` in `Spec.lean`: are they the usual Willmore energy and the usual regular homotopies? They are written on six faces that cover the sphere.
3. Part 2, lower bound (section 5): is the theorem on four sheets quoted with its real conditions, and can every route really be nudged to meet them (Lemmas 5.3 and 5.4)?
4. Part 2, Lemma 4.1: does changing the sign of s really give a true inside-out turn and not a loop back to the start?
5. Whether the claim is already in print somewhere. An AI search found nothing, which is weak evidence.

## Useful things to send back
The place (part and step), what you think is wrong, and why. "I checked step X by hand and it holds" helps too.

# PART 2. The full argument (LaTeX source of the draft)

Pictures and data files named in it are not included; nothing depends on them.

~~~~latex
\documentclass[11pt]{amsart}
\usepackage[T1]{fontenc}\usepackage{lmodern}\usepackage[margin=1in]{geometry}\usepackage{microtype,amssymb,booktabs,caption,graphicx,pgfplots,xcolor}
\usepackage[colorlinks,linkcolor=blue!50!black,citecolor=blue!50!black,urlcolor=blue!50!black]{hyperref}\pgfplotsset{compat=1.17}
\newtheorem{claim}{Claim}[section]\newtheorem{lemma}[claim]{Lemma}\newtheorem{prop}[claim]{Computed proposition}\newtheorem{fact}[claim]{Published theorem}
\theoremstyle{definition}\newtheorem{defn}[claim]{Definition}\theoremstyle{remark}\newtheorem{rem}[claim]{Remark}
\newcommand{\W}{\mathcal W}\newcommand{\R}{\mathbb R}\newcommand{\C}{\mathbb C}\newcommand{\Sp}{\mathbb S^2}\newcommand{\Ps}{\Psi}\DeclareMathOperator{\re}{Re}\DeclareMathOperator{\im}{Im}
\title[Turning a sphere inside out below $16\pi$]{A computer-assisted argument that a sphere can be turned inside out with Willmore energy at most $16\pi$}
\author{[Author line to be decided]}
\date{31 December 2026. \textbf{Unreviewed draft.}}
\emergencystretch=3em\captionsetup[table]{skip=6pt}\begin{document}
\begin{abstract}
We give a computer-assisted argument for Kusner's $16\pi$ conjecture: there is a regular homotopy of the round sphere in $\R^3$ to the same sphere with reversed
orientation along which the Willmore energy $\int H^2\,dA$ never exceeds $16\pi$. The whole eversion is $F_s=\Ps+sU_1+s^2U_2+s^3U_3$, where $\Ps$ is a known halfway surface with energy exactly $16\pi$ and $U_1,U_2,U_3$ are short polynomials with small whole numbers and simple fractions as coefficients. That every surface is smooth, and that the energy is below $16\pi$ for $s\ne0$, is a computation with guaranteed error bounds. Its arithmetic is checked line by line by the kernel of the proof assistant Lean, which accepts the whole statement about this path without further hypotheses. Together with the known lower bound this would make $16\pi$ the exact cost among smooth eversions.
\textbf{Status:} the argument, the programs and the checks were all produced by an AI system. No mathematician has reviewed them, and the result should not be cited as proved.
\end{abstract}
\maketitle

\section{Introduction}
Smale \cite{SmaleImm} showed that the sphere can be turned inside out through immersions. For an immersion $f\colon\Sp\to\R^3$ with principal curvatures $\kappa_1,\kappa_2$ let
\[ \W(f)=\int_{\Sp}H^2\,dA,\qquad H=\tfrac12(\kappa_1+\kappa_2), \]
so round spheres have $\W=4\pi$, the least possible value. How large must $\W$ become during an eversion? Every eversion has a moment with four sheets through one point (Max and Banchoff; see \cite{Hughes,Nowik}), and
four sheets through one point cost at least $16\pi$ \cite{LY}. Kusner conjectured in 1984 that $16\pi$ is enough; see \cite{Sul} for the numerical eversion, \cite{Riv} for the minmax approach, and
\cite{MBS}, where the conjecture is stated as: there exists a sphere eversion with energy at most $16\pi$ throughout.

\begin{claim}[computer-assisted, unreviewed]\label{main}
There is a continuous path $(E_\theta)$, $-\frac\pi2\le\theta\le\frac\pi2$, of smooth immersions $\Sp\to\R^3$ from the antipodal map $p\mapsto-p$ to the inclusion $p\mapsto p$ such that $\W(E_\theta)\le16\pi$, with equality only at $\theta=0$.
\end{claim}
\begin{claim}[conditional on Claim \ref{main}]\label{sharp}
The least possible value of $\sup_\theta\W(E_\theta)$ over all eversions is exactly $16\pi$.
\end{claim}

\begin{figure}[h]\includegraphics[width=\textwidth]{flip.png}\\[-2pt]
{\footnotesize\begin{tabular*}{\textwidth}{@{\extracolsep{\fill}}ccccccc}$s=-\infty$&$-2$&$-\frac23$&$0$&$\frac23$&$2$&$\infty$\end{tabular*}}
\begin{tikzpicture}\begin{axis}[width=\textwidth,height=5cm,xmin=-1,xmax=1,ymin=3,ymax=17.5,xlabel={time $s$ (drawn at $s/(1+|s|)$)},xtick={-1,-.6667,-.5,-.3333,0,.3333,.5,.6667,1},xticklabels={$-\infty$,$-2$,$-1$,$-\frac12$,$0$,$\frac12$,$1$,$2$,$\infty$},ytick={4,8,12,16},yticklabel={$\pgfmathprintnumber{\tick}\pi$},ylabel={bending energy $\W$}]
\addplot[thick,blue!70!black] table{flip.dat};\addplot[dashed,black!70,domain=-1:1]{16};\addplot[dashed,black!40,domain=-1:1]{4};\end{axis}\end{tikzpicture}
\caption{The whole flip. \emph{Top:} the surfaces at seven times, computed from the formula. One side is blue, the other orange. \emph{Middle:} the same surfaces with the front half cut away, so the inside shows. Each picture is scaled to fill its frame. \emph{Bottom:} the energy, from ordinary numerics at $201$ times. The curve has a small dip and rise near $s=\pm\frac12$, from $15.357\pi$ to $15.383\pi$. What is checked with error bounds is that it stays below $16\pi$ on the whole right half. The left half is its mirror image, exactly.}\label{fig:flip}\end{figure}

\subsection*{What is computed, what is argued by hand, what is quoted}
\begin{center}\footnotesize\begin{tabular}{p{.36\textwidth}p{.18\textwidth}p{.40\textwidth}}\toprule Step&Where&Kind\\\midrule
Halfway surface: smooth, energy $16\pi$&\S\ref{half}&hand; also checked by Lean (\S\ref{lean})\\
For $s>0$ the energy is below $16\pi$ and no surface has a crease&Prop.\ \ref{below}&\textbf{computed} with error bounds, checked by Lean's kernel\\
The second half, and why it is an eversion&Lemma \ref{sym}&hand, exact algebra (the identity also checked by Lean)\\
Every eversion has four sheets through a point&\S\ref{lower}&quoted: Max and Banchoff, Hughes, Nowik, for eversions with clean crossings; that every eversion is a limit of such ones is by hand\\
Four sheets cost $16\pi$&Thm.\ \ref{LYf}&quoted: Li and Yau; for spheres also checked by Lean (\S\ref{lean})\\\bottomrule\end{tabular}\end{center}

\subsection*{What is not new} The halfway surface, its energy, the lower bound, the existence of exactly one downhill direction \cite{HMB,HKMB} and a numerical eversion \cite{Sul} were known. In \cite{MBS} spheres are studied up to energy $12\pi$.
Sullivan \cite{Sul} starts from the same surface and uses the same quarter turn, but another path: push off Kusner's surface downhill, follow gradient descent to the round sphere, and repeat with a quarter turn. Ours is not a descent but one fixed formula, and its energy does not fall all the way (Figure \ref{fig:flip}). He reports that he and others (see Credits) \emph{computed} this on surfaces made of a few thousand triangles, without error bounds, and notes that ``there's not enough theory'' to know in advance that the surface stays smooth.
What the present argument would add, if it holds, is guaranteed bounds: every surface on an explicit path is smooth and below $16\pi$, all the way to a round sphere. An AI-run literature search found no proof, disproof or rigorous computation for the range up to $16\pi$. That does not show that none exists.

\section{Definitions}
Immersions are $C^\infty$ unless stated. A \emph{regular homotopy} is a path of immersions continuous in the $C^1$ topology.
\begin{defn} An \emph{eversion} is a regular homotopy from $\iota$ to $\iota\circ a$, or back, where $\iota\colon\Sp\to\R^3$ is the inclusion and $a(p)=-p$ the antipodal map.\end{defn}
We use $z\in\C\cup\{\infty\}$ for the stereographic coordinate on $\Sp$ and $p=(x,y,\zeta)$ for the point of the sphere itself, with $x+iy=2z/(1+|z|^2)$ and $\zeta=(1-|z|^2)/(1+|z|^2)$.

\section{The halfway surface}\label{half}
The surface in this section is not ours. It is a version of Morin's halfway model \cite{MP,Sul}; Ap\'ery \cite{Apery} gave algebraic versions by other formulas. Bryant \cite{Bryant} classified the critical spheres of $\W$ as inverted minimal surfaces with flat ends, found a $4$-parameter family at $16\pi$, and showed that no critical sphere has energy strictly between $4\pi$ and $16\pi$.
Kusner \cite{Kusner} found among them ones with the symmetry of the halfway models of Francis and Morin, by explicit formulas \cite{Sul}, for use in eversions. The formula below is his with $p=2$: his $\Phi_p$ \cite[p.~324]{Kusner89} has the coefficient $2\sqrt{2p-1}/(p-1)=2\sqrt3$ and third component $\frac i2(z^{2p}+1)$ there. We compared the formula with that page.
Put $D=z^4+2\sqrt3z^2-1$, $D^*=z^4-2\sqrt3z^2-1$ and $N=\big(i(z^3-z),\,z^3+z,\,\tfrac i2(z^4+1)\big)$,
\[ X=\re\frac ND+(0,0,\tfrac3{16}),\qquad \Ps=\frac{X}{|X|^2}. \]
$X$ is a minimal surface with four flat ends going to infinity. The inversion $X\mapsto X/|X|^2$ brings the four ends to the single point $0$, and that is how four sheets come to meet there. The height $\frac3{16}$ is our choice; see \S\ref{numbers}.
\begin{lemma}\label{alg} The following identities hold exactly.
\begin{enumerate}
\item $\Phi=N/D$ satisfies $\Phi'\cdot\Phi'=0$, and $D$ has four simple zeros $z^2=-\sqrt3\pm2$, at none of which $N$ vanishes.
\item $\Ps=A/C$ with $A=\re(N\bar D)+\tfrac3{16}|D|^2e_3$ and $C=\tfrac12|N|^2-\tfrac18\re(D^*\bar D)+\tfrac38\re(N_3\bar D)+\tfrac9{256}|D|^2$.
\item $\Ps(-z)=\mathrm{diag}(-1,-1,1)\Ps(z)$, and $\Ps(\sigma z)=R\,\Ps(z)$ for $\sigma(z)=i/\bar z$ and the quarter turn $R(x_1,x_2,x_3)=(-x_2,x_1,x_3)$.
\end{enumerate}\end{lemma}
\begin{proof} (1) Put $p=\sqrt3z^2+1$ and $q=z(z^2-\sqrt3)$. Expanding gives
\begin{equation}\label{pq} D^2\,\Phi'=\big(i(p^2-q^2),\;-(p^2+q^2),\;2i\,pq\big), \end{equation}
so $D^4\,\Phi'\cdot\Phi'=-(p^2-q^2)^2+(p^2+q^2)^2-4p^2q^2=0$. If $N(z)=0$ then $z^3=z=-z$, so $z=0$, but $N_3(0)\ne0$. (2) $N\cdot N=4z^4-\frac14(z^4+1)^2=-\frac14(z^8-14z^4+1)=-\frac14DD^*$. So $|\re\Phi|^2=\frac12|\Phi|^2+\frac12\re(\Phi\cdot\Phi)=\frac12|\Phi|^2-\frac18\re(D^*/D)$ and $|X|^2=|\re\Phi|^2+\frac38\re\Phi_3+\frac9{256}$; multiply by $|D|^2$. (3) Under $z\mapsto-z$ the polynomials $D,D^*,N_3$ stay and $N_1,N_2$ change sign. With $w=i/\bar z$ one finds $\bar z^4D(w)=-\overline{D(z)}$, the same for $D^*$, and $\bar z^4N(w)=(\overline{N_2},-\overline{N_1},-\overline{N_3})(z)$; insert this in (2). Lean has checked (3) as well.
\end{proof}
\begin{lemma}\label{regular} $C>0$ on all of $\Sp$, and $\Ps$ is a real-analytic immersion.\end{lemma}
\begin{proof} \emph{$C>0$.} Where $D=0$, $C=\frac12|N|^2>0$. Elsewhere $C=|D|^2|X|^2$, so suppose $X(z)=0$. Then $\Phi_1=ia$, $\Phi_2=ib$ with $a,b$ real, that is $z^3-z=aD$ and $z^3+z=ibD$. So $2z^3=(a+ib)D$ and $2z=-(a-ib)D$, hence $|z|^3=|z|$. If $z=0$ then $\Phi_3=-\frac i2$ and $X_3=\frac3{16}$.
If $|z|=1$, write $z^2=\cos\theta+i\sin\theta$. Then $\Phi_3=\frac{i\cos\theta}{2(\sqrt3+i\sin\theta)}$, so
\[ X_3=\frac3{16}+\frac{\cos\theta\sin\theta}{2(3+\sin^2\theta)}=\frac3{16}+\frac{\sin2\theta}{14-2\cos2\theta}\ \ge\ \frac3{16}-\frac1{\sqrt{192}}>0, \]
because $|\sqrt{192}\,\sin t+2\cos t|\le14$ for all $t$.
By Lemma \ref{alg}(3) the point $z=\infty$ is like $z=0$. After division by $(1+|z|^2)^4$, $A$ and $C$ are polynomials on $\Sp$, so $\Ps$ is real-analytic.

\emph{Immersion.} Let $S=|p|^2+|q|^2$ with $p,q$ from \eqref{pq}. They have no common zero, so $S>0$. As $X$ is $\re\Phi$ plus a constant, $\Phi'=X_x-iX_y$. So $\Phi'\cdot\Phi'=0$ says that $X_x$ and $X_y$ are orthogonal of equal length, and $|X_x|^2=\frac12|\Phi'|^2=S^2/|D|^4$ by \eqref{pq}. An inversion keeps angles and multiplies lengths by $|X|^{-2}=|D|^2/C$. Hence $\Ps_x$ and $\Ps_y$ are orthogonal, both of length
\[ |\Ps_x|=|\Ps_y|=S/C>0, \]
where $D\ne0$, and by continuity on all of $\C$. The point $\infty$ follows from $0$ by symmetry.\end{proof}
The computation of \S\ref{comp} finds both facts again, separately.
\begin{lemma}\label{sixteen} $\W(\Ps)=16\pi$.\end{lemma}
\begin{proof} The idea: the bending density of $\Ps$ is the Laplacian of $\log C$, and the integral of a Laplacian over the plane can be read off at infinity. Let $L=|X_x|^2=|X_y|^2$ and let $n$ be the unit normal of $X$.

\emph{Before inversion.} $X$ is harmonic, so $\Delta|X|^2=2|X_x|^2+2|X_y|^2=4L$. The vectors $X_x/\sqrt L$, $X_y/\sqrt L$, $n$ are orthonormal, so $|\nabla|X|^2|^2=4(X\cdot X_x)^2+4(X\cdot X_y)^2=4L\big(|X|^2-(X\cdot n)^2\big)$. Therefore
\[ \Delta\log|X|^2=\frac{\Delta|X|^2}{|X|^2}-\frac{|\nabla|X|^2|^2}{|X|^4}=\frac{4L\,(X\cdot n)^2}{|X|^4}. \]

\emph{After inversion.} Let $\rho(v)=v-2X(X\cdot v)/|X|^2$. Then $d\Ps=|X|^{-2}\rho\,dX$, and $n'=\rho n=n-2(X\cdot n)X/|X|^2$ is a unit normal of $\Ps$. If $dn=-k\,dX$ in a principal direction, then $dn'=-\big(k|X|^2+2X\cdot n\big)\,d\Ps$. The principal curvatures of $X$ are $k$ and $-k$, so those of $\Ps$ have the average $H=2X\cdot n$. The area element of $\Ps$ is $L|X|^{-4}dx\,dy$. Hence
\[ H^2\,dA=\frac{4L\,(X\cdot n)^2}{|X|^4}\,dx\,dy=\Delta\log|X|^2\,dx\,dy=\Delta\log C\,dx\,dy. \]
The last step uses $|X|^2=C/|D|^2$ and that $\log|D|^2$ is harmonic where $D\ne0$. Both sides are continuous, so it also holds at the four zeros of $D$.

\emph{The integral.} $C$ is a polynomial in $x,y$ of degree $8$. Its part of degree $8$ is $\big(\frac12\cdot\frac14-\frac18+0+\frac9{256}\big)|z|^8=\frac9{256}|z|^8$. So the derivative of $\log C$ in the direction away from $0$ is $\frac8r+O(r^{-2})$ on the circle $|z|=r$. By the divergence theorem
\[ \W(\Ps)=\lim_{r\to\infty}\int_{|z|<r}\Delta\log C\,dx\,dy=\lim_{r\to\infty}2\pi r\Big(\frac8r+O(r^{-2})\Big)=16\pi.\qedhere \]\end{proof}
The value is not new: an inverted minimal surface with $d$ flat ends costs $4\pi d$ \cite[(4.2)--(4.4)]{Bryant}, \cite{Kusner}. The ingredients are standard as well; compare \cite{HMB,HKMB}.

\section{One formula for the whole flip}\label{comp}
Write $w=x+iy$ for a point $p=(w,\zeta)$ of the sphere, and write points of $\R^3$ in the same way, as (complex number, height). The flip is
\begin{equation}\label{flip} \boxed{\;F_s=\Ps+s\,U_1+s^2\,U_2+s^3\,U_3,\qquad s\in\R\;} \end{equation}
\begin{equation}\label{U} U_1=\big((7-5|w|^2)\,\bar w+\tfrac14w^3,\;4\zeta-\tfrac12\im w^2\big),\quad U_2=\big(-3i\,\bar w\,\zeta,\;-5|w|^2\big),\quad U_3=\big(i\bar w,\;-\zeta\big). \end{equation}
In real coordinates $U_1=\big((7-5r^2)x+\frac14(x^3-3xy^2),\,-(7-5r^2)y+\frac14(3x^2y-y^3),\,4\zeta-xy\big)$ with $r^2=x^2+y^2$, $U_2=-(3y\zeta,\,3x\zeta,\,5r^2)$ and $U_3=(y,x,-\zeta)$.

$\W$ ignores the size of a surface. So we may multiply $F_s$ by any positive number, and this brings in the ends: put
\[ P(u,v)=u^3\,\Ps+u^2v\,U_1+uv^2\,U_2+v^3\,U_3,\qquad P(u,v)=u^3F_{v/u}\ (u>0),\qquad G_\theta=P(\cos\theta,\sin\theta). \]
Then $G_\theta=\cos^3\theta\;F_{\tan\theta}$ for $|\theta|<\frac\pi2$, and $G_{\pm\pi/2}=\pm U_3$ are round spheres. $U_3=M$ is the half turn $M(x,y,\zeta)=(y,x,-\zeta)$. Put $E_\theta=M\circ G_\theta$, the same surface turned. As $M^2=1$, $E_{\pi/2}(p)=p$ and $E_{-\pi/2}(p)=-p$.
\begin{lemma}\label{sym} $F_{-s}\circ\sigma=R\circ F_s$ for all $s$, and $P(u,-v)\circ\sigma=R\circ P(u,v)$, with $\sigma,R$ from Lemma \ref{alg}. So $F_{-s}$ is the surface $F_s$ after a quarter turn, $\W(F_{-s})=\W(F_s)$, and $\frac d{ds}\W(F_s)=0$ at $s=0$.\end{lemma}
\begin{proof} On the sphere $\sigma(w,\zeta)=(iw,-\zeta)$, and $R(w,\zeta)=(iw,\zeta)$. For $\Ps$ this is Lemma \ref{alg}(3). In \eqref{U}, $\bar w$ becomes $-i\bar w$, $w^3$ becomes $-iw^3$, $w^2$ becomes $-w^2$, and $|w|^2$ stays. So $U_1\circ\sigma=-RU_1$, $U_2\circ\sigma=RU_2$ and $U_3\circ\sigma=-RU_3$. As $\sigma$ is a diffeomorphism and $R$ an isometry, the energies agree, and an even function has slope $0$ at $0$.\end{proof}
Building the second half from the first by a quarter turn is not new: see Morin and Petit \cite[p.~38]{MP} for the central model, \cite[\S3]{Apery} for Morin's eversions, and the plan in \cite{Sul}. Here it becomes the sign of $s$.

\begin{prop}\label{below} $P(1,s)$ and $P(s,1)$ are immersions for $0\le s\le1$, and
\begin{center}\begin{tabular}{ll}
$\frac{d^2}{ds^2}\W(P(1,s))<0$&for $0\le s\le s_1=\frac{126000}{2^{20}}=0.1201\ldots$,\\[2pt]
$\W(P(1,s))\le15.999\,\pi$&for $s_0=\frac{124000}{2^{20}}=0.1182\ldots\le s\le1$,\\[2pt]
$\W(P(s,1))\le15.999\,\pi$&for $0\le s\le1$.
\end{tabular}\end{center}\end{prop}
\begin{proof}[Derivation of Claim \ref{main}] $\W(F_0)=16\pi$ by Lemma \ref{sixteen}, and there the slope is $0$ by Lemma \ref{sym}. So by the first line $\W(F_s)<16\pi$ for $0<s\le s_1$. The second line covers $s_0\le s\le1$. The third covers $s\ge1$ and the round sphere at the end, since $P(s,1)$ is a multiple of $F_{1/s}$. By Lemma \ref{sym} the same holds for $s<0$. All these surfaces are immersions by Lemma \ref{whole}. $E_\theta$ has the same energy as $F_{\tan\theta}$ and is a polynomial in $\cos\theta$ and $\sin\theta$, so it has no corner in time.\end{proof}
The computation works on four pieces that cover half of the sphere:
\begin{equation}\label{pieces} \begin{aligned} &z=x+iy&&\text{and}\quad z=1/(x+iy)&&\text{for }0\le x\le\tfrac12,\ |y|\le\tfrac12,\\ &z=q/(1-iy)&&\text{and}\quad z=iq/(1-iy)&&\text{for }0\le x\le1,\ |y|\le1,\quad\text{with }q=2x+\tfrac12(1-x)(1+y^2). \end{aligned}\end{equation}
The first two are half squares around $0$ and $\infty$, the others lie between the squares. These are the steps from there to the whole sphere.
\begin{lemma}\label{whole}\begin{enumerate}
\item If the derivative of $P(u,v)$ is injective at the points of the four closed pieces, then $P(u,v)$ is an immersion of the whole sphere, and $\W(P(u,v))$ is twice the integral of $H^2\,dA$ over the four pieces.
\item If (1) applies to $P(1,s)$ and $P(s,1)$ for all $0\le s\le1$, then $G_\theta$ is an immersion for all $\theta$, and $\W(G_\theta)$ is a smooth function of $\theta$, also at $\theta=0$ and $\theta=\pm\frac\pi2$.
\end{enumerate}\end{lemma}
\begin{proof} (1) Each piece is the image of its rectangle under a map with invertible derivative. The four pieces and their images under $z\mapsto-z$ cover $\C\cup\{\infty\}$ and overlap only in their edges. (Lean has checked part (1) by another route, \S\ref{lean}.) Now $P(u,v)(-z)=\mathrm{diag}(-1,-1,1)P(u,v)(z)$, which holds for $\Ps$ by Lemma \ref{alg}(3) and can be read off from \eqref{U} for the $U_k$. The matrix is an isometry. So the derivative is injective at $-z$ if it is at $z$, and a piece and its image contribute the same energy.
(2) Every $G_\theta$ with $\theta\ge0$ is a positive multiple of $P(1,s)$ or $P(s,1)$ for some $0\le s\le1$; for $\theta<0$ use Lemma \ref{sym}. $G_\theta$ depends smoothly on $\theta$, and the only denominators of $H^2\,dA$ are powers of the area element, which is nowhere $0$. So $\W$ can be differentiated under the integral over the compact sphere, as often as we like.\end{proof}

\subsection{Where the numbers come from}\label{numbers} $16\pi$ is forced: four sheets, each costing $4\pi$. $2\sqrt3$ is forced by the choice of Kusner's surface. The other eight numbers in \eqref{flip}, the height $\frac3{16}$ and $7,5,\frac14,4,\frac12,3,5$, were found by a numerical search and then rounded. Proposition \ref{below} consists of strict inequalities, so nearby numbers work too. Table \ref{tab:range} shows how far each may move while the others stay (ordinary numerics on a coarse grid, so the last digits are not certain). The search started from a path with $36$ fitted numbers. Dropping any one more term, with the rest fitted again, failed each time; that does not show that fewer is impossible.
\begin{table}[h]\footnotesize\begin{tabular}{lcccccccc}\toprule
Number&$\frac3{16}$&$7$&$5$&$\frac14$&$4$&$\frac12$&$3$&$5$\\
Where&height&$\bar w$&$|w|^2\bar w$&$w^3$&$\zeta$&$\im w^2$&$i\bar w\zeta$&$|w|^2$ in $U_2$\\\midrule
from&$0.10$&$6.3$&$4.6$&$0.16$&$3.3$&$0.16$&$1.8$&$3.7$\\ to&$0.21$&$7.4$&$5.6$&$0.40$&$4.6$&$0.91$&$5.5$&$6.3$\\\bottomrule\end{tabular}
\caption{Each number moved alone. In this range the energy stayed below $16\pi$ away from $s=0$ (ordinary numerics).}\label{tab:range}\end{table}

\subsection{How the bounds are guaranteed}\label{how}
Sampling the energy at many times, as in Figure \ref{fig:flip}, proves nothing about the times in between. The program cuts the sphere into patches and the time into short stretches, and bounds the energy, or its second derivative, on a whole patch and a whole stretch at once.
\begin{itemize}
\item \emph{One patch.} The patch is a rectangle with coordinates $a,b\in[-1,1]$, and the stretch is $s=m+h\sigma$, $\sigma\in[-1,1]$. Every quantity is a polynomial in $a,b$ (degree at most $6$) and $\sigma$ (degree at most $4$) with whole-number coefficients, in units of $2^{-40}$, plus a whole number that bounds the error (a Taylor model \cite{MakBerz}). Terms of higher degree go into the error.
\item \emph{The integrand.} With $g=|P_a\times P_b|^2$, first and second fundamental forms $E,F,G$ and $L,M,N$, and $m=(EN-2FM+GL)\sqrt g$, the integrand is $H^2\,dA=\frac14m^2g^{-5/2}$. The program guesses a polynomial $q$ close to $g^{-1/2}$ and checks that $q>0$ (its constant term outweighs the others) and $|1-gq^2|\le d<\frac14$. So $g>0$, which means no crease, and $g^{-5/2}$ differs from $q^5$ by at most the factor $(1-d)^{-5/2}$. Near $s=0$ the program bounds the second derivative of the integrand in $s$ in the same way, from its formula in $g,g',g'',m,m',m''$.
\item \emph{Adding up.} The polynomials are integrated exactly over the patches and added. This gives a polynomial in $\sigma$ and an error, and so a bound for the whole stretch.
\end{itemize}
There are $28$ stretches and $24{,}116$ patches in all, of which $7{,}208$ are different. Two devices make this small enough for Lean's kernel. All coefficients of a polynomial are packed into one large whole number, so that one multiplication of whole numbers multiplies two polynomials (Kronecker substitution, a standard method). And the shape of a patch is worked out once and used for every stretch that needs it.

\emph{Results.} For $0\le s\le126000/2^{20}$ (about $0.1202$) the bound on $\W''$ is negative on both stretches; for $124000/2^{20}$ (about $0.1183$) $\le s\le1$, and for the times $1/s$ with $0\le s\le1$, all bounds on the energy are below $15.999\,\pi$. The tightest is $15.9986\,\pi$, on the stretch next to the overlap. The kernel accepted all of this on 31 December 2026. It rejected slightly stronger claims (a limit of $15.998\,\pi$, or either range one step of $2^{-20}$ longer), and the files with one sign changed in the table of coefficients.

\subsection{Other checks}\label{other} Several separately written programs with ordinary numerics give the same energies for \eqref{flip}, among them $15.3574\,\pi$ at $s=\frac12$, $13.8707\,\pi$ at $s=1$ and $10.5145\,\pi$ at $s=2$. At the centres of four stretches the program inside Lean agrees with them to $0.0001\,\pi$ before its error allowance is added.

\emph{An older path.} Claim \ref{main} was checked before with a longer formula with $36$ fitted numbers, on which the energy falls all the way. Lean's kernel accepted it too, and so did two programs outside Lean, by other methods: one with exact fractions, complex discs and Cauchy's estimate, one with the library Arb \cite{Arb}, Gauss quadrature and other coordinates on the sphere. These two have not been run on \eqref{flip}. All programs were written by the same AI system. See \texttt{before-simple-path/}, \texttt{one-formula/}, \texttt{one-formula-arb/} and \texttt{exact/lean-kernel-long-path/}.

\section{The lower bound}\label{lower}
Every eversion is a limit of eversions whose sheets cross cleanly. By a published theorem four sheets of those meet in a point at some moment. This stays true in the limit, and four sheets through a point cost at least $16\pi$.

The \emph{track} of a family $F_t$, $0\le t\le1$, is the map $(x,t)\mapsto(F_t(x),t)$ into $\R^3\times[0,1]$. An immersion has \emph{normal crossings} if at every multiple point the normals of the sheets are linearly independent.
\begin{fact}[Max--Banchoff; Hughes {\cite[Theorem 1]{Hughes}}; Nowik {\cite[Theorem 2.3]{Nowik}}]\label{MBpub} Let $F$ be an eversion that is smooth in $(x,t)$ and constant near $t=0$ and $t=1$, and whose track has normal crossings. Then some $F_t$ sends four distinct points to one point.\end{fact}
Hughes states this for every eversion and adds that the number of such moments is odd. His proof counts the quadruple points of tracks with normal crossings, so we quote only that case. Nowik states it for every ``generic'' eversion, without defining the word, and credits Max and Banchoff, whose paper we have not seen. If generic is read to include more conditions, for instance on how double curves touch, one more small change reaches it: Morin calls it well known that generic regular homotopies are open and dense \cite[Appendix]{Apery}.

\emph{Why clean crossings are enough.} Hughes closes the track of an eversion with a cap at each end, which gives an immersion of $\mathbb S^3$ in $\R^4$. He uses that the parity of the number of ``generic'' quadruple points is the same for regularly homotopic immersions and adds up under connected sums, without defining the word. For both facts it is enough that the immersions have normal crossings. Join two such immersions of $\mathbb S^3$ by a regular homotopy that is smooth and constant near its ends. The proof of Lemma \ref{generic} works in the same way one dimension higher, so the homotopy may be chosen such that the condition that four sheets meet is transversal. The tuples $(x_1,\dots,x_4,t)$ of distinct points with one image at time $t$ then form a manifold of dimension $13-12=1$. It is compact, since such points stay apart (proof of Lemma \ref{quadlem}), and exchanging the $x_j$ moves every tuple to another one. After dividing by these exchanges we have a compact $1$-manifold whose ends are the quadruple points of the two immersions, and the number of ends is even. For the connected sum, a thin tube around an arc that avoids the double points adds no quadruple point. The rest of his proof uses Smale's classification and the degree of the normal map and does not look at crossings. This is our own reading; a topologist should confirm it.

\emph{What the theorem rests on.} Both proofs show that the parity of the number is the same for all eversions, and then need one eversion for which it is odd. Hughes takes that of Morin and Petit \cite{MP}, Nowik that of Froissart and Morin; both say it has exactly one quadruple point. Morin and Petit describe such an eversion in $14$ elementary steps, but write that they ``proved nothing'' there and only illustrate an existing proof (p.~49). So the theorem, and with it our lower bound, depends second-hand on that known example. The path of Section \ref{comp} can take its place, see \S\ref{count}.
\begin{fact}[Li--Yau {\cite[Theorem 6]{LY}}]\label{LYf} If an immersion of a compact surface sends $k$ distinct points to one point, then $\W\ge4\pi k$.\end{fact}
Checked against the original (p.~286). Their $H$ is the average of the principal curvatures, as here: their (5.3) reads $m^2\int|H|^2=\sum\int(\Delta X_i)^2$ with $m$ the dimension. Bryant quotes the theorem with the same $H$ \cite[(4.5)]{Bryant}.

\emph{A short proof}, by L. Simon's monotonicity identity \cite{Simon} (known to us through \cite{MRS}); this is the version that Lean has checked for spheres. Let $f$ send the $k$ points to $c$. Put $x=f-c$ and $\rho=1/(|x|^2+\varepsilon)$ with $\varepsilon>0$. Since $\Delta f=2Hn$, the tangential part of $\rho x$ has the divergence $2\varepsilon\rho^2+2\rho^2(x\cdot n)^2+2H\rho\,x\cdot n$. Its integral over the closed surface is $0$, so
\[ \int H^2\,dA=\int(H+2\rho\,x\cdot n)^2\,dA+\int\frac{4\varepsilon\,dA}{(|x|^2+\varepsilon)^2}. \]
For $\varepsilon\to0$ each of the $k$ sheets through $c$ adds at least $\int_{\R^2}\frac{4\varepsilon\,dy}{(|y|^2+\varepsilon)^2}=4\pi$ to the limit of the last integral.
\begin{lemma}\label{smooth} Let $F_t$ be an eversion and let $\varepsilon>0$. There is a family $G_t$, smooth in $(x,t)$, equal to $F_0$ near $t=0$ and to $F_1$ near $t=1$, with $\|G_t-F_t\|_{C^1}<\varepsilon$ for all $t$. For small $\varepsilon$ it is an eversion.\end{lemma}
\begin{proof} The path is uniformly continuous. So there are times $0=t_0<\dots<t_N=1$ such that $\|F_t-F_{t'}\|_{C^1}<\varepsilon/2$ whenever $t,t'$ lie in $[t_{i-1},t_{i+1}]$. Smooth maps are dense in $C^1$. Choose smooth $g_i$ with $\|g_i-F_{t_i}\|_{C^1}<\varepsilon/2$, and $g_0=F_0$, $g_N=F_1$, which are smooth already. Choose smooth functions $\chi_i\ge0$ on $[0,1]$ with sum $1$, with $\chi_i=0$ outside $(t_{i-1},t_{i+1})$, $\chi_0=1$ near $0$ and $\chi_N=1$ near $1$. Put $G_t=\sum_i\chi_i(t)\,g_i$. Then $G_t-F_t$ is an average of differences $g_i-F_t$ with $|t-t_i|$ so small that each is less than $\varepsilon$.
The surfaces $F_t$ form a compact family of immersions, and immersions are open in $C^1$. So one $\varepsilon$ serves for all $t$.\end{proof}
\begin{lemma}\label{generic} Let $G$ be an eversion that is smooth in $(x,t)$ and constant near the ends. Arbitrarily close to it, in $C^1$ and uniformly in $t$, there is one with the same ends, also smooth and constant near the ends, whose track has normal crossings.\end{lemma}
\begin{proof} Let $G$ be constant for $t\le2\eta$ and for $t\ge1-2\eta$. Let $\chi$ be a smooth function that is $0$ for $t\le\eta$ and for $t\ge1-\eta$, positive in between, and $1$ on $[2\eta,1-2\eta]$. Let $V$ be the finite-dimensional space of polynomial maps $q\colon\R^3\to\R^3$ of degree at most $4$, and put $G^q_t=G_t+\chi(t)\,q|_{\Sp}$. For small $q$ these are immersions close to $G_t$, and the change $\chi(t)\,q$ is small together with its derivatives in $x$ and $t$. Where $\chi=0$ the surface is a round sphere, without multiple points.

Let $2\le m\le5$ and let $T_m$ be the manifold of tuples $(x_1,\dots,x_m,t)$ with distinct $x_j\in\Sp$ and $\eta<t<1-\eta$, of dimension $2m+1$. The set $\Delta\subset(\R^3)^m$ of tuples of equal points has codimension $3(m-1)$. The map $(x_1,\dots,x_m,t,q)\mapsto(G^q_t(x_1),\dots,G^q_t(x_m))$ is a submersion already in the direction of $V$: a product of $m-1$ affine functions, each $0$ at one $x_j$ and $1$ at $x_i$, is $1$ at $x_i$ and $0$ at the other points, and $\chi(t)>0$.
By Sard's theorem, for almost every $q$ the map $T_m\to(\R^3)^m$ is transversal to $\Delta$. Choose one small $q$ that is good for $m=2,3,4,5$.

For $m=5$ the dimension $11$ is less than the codimension $12$, so five sheets never meet. For $m\le4$ let $x_1,\dots,x_m$ have one image at time $t$, with unit normals $n_j$ and normal speeds $v_j=n_j\cdot\partial_tG^q_t(x_j)$. A linear form on $(\R^3)^m$ that vanishes on $\Delta$ and on the image of the derivative is $(a_1n_1,\dots,a_mn_m)$ with $\sum a_jn_j=0$ and, from the direction of $t$, $\sum a_jv_j=0$. By transversality it is $0$. So the normals $(n_j,-v_j)$ of the sheets of the track are linearly independent.\end{proof}
\begin{lemma}\label{quadlem} Every eversion passes through an immersion that sends four distinct points to one point.\end{lemma}
\begin{proof} \emph{Points do not merge.} Let $f$ run through a family of $C^1$ immersions of a compact manifold that is compact in the $C^1$ topology. Then $|df(v)|\ge2m|v|$ for some $m>0$, and the $df$ have a common modulus of continuity. So there is $r>0$ with $|f(x)-f(y)|\ge m\,|x-y|$ whenever $|x-y|\le r$, and the same with $m/2$ for all maps close enough to the family in $C^1$.
Hence distinct points with a common image under such a map are more than $r$ apart.

\emph{The limit.} By Lemmas \ref{smooth} and \ref{generic} there are eversions $F^n$ as in Theorem \ref{MBpub} with $F^n_t\to F_t$ in $C^1$, uniformly in $t$. Each has a time $t_n$ and four distinct points with one image under $F^n_{t_n}$. These points are more than $r$ apart. So a convergent subsequence gives a time $t$ and four distinct points with one image under $F_t$.\end{proof}
With Theorem \ref{LYf} every eversion has $\sup_t\W(F_t)\ge16\pi$. That is the ``at least'' in Claim \ref{sharp}, and it does not depend on the computation of Section \ref{comp}. Claim \ref{main} gives the ``at most''.

The Lean files assume Lemma \ref{quadlem} for the same paths, with ends $L\iota$ and $L\iota\circ a$ for one linear map $L$ that scales, turns or mirrors; $L^{-1}$ brings these back to the case here.


\subsection{Our own example for the count}\label{count} This uses the computed bounds of Section \ref{comp}, so we keep the published theorem as the main route.
\begin{lemma}\label{own} The path \eqref{flip} has exactly one quadruple point, at $s=0$, and there its track has normal crossings. A small change gives an eversion whose whole track has normal crossings and exactly one quadruple point.\end{lemma}
\begin{proof} \emph{Other times.} For $s\ne0$ the energy is below $16\pi$ (Claim \ref{main}), so no four points have a common image (Theorem \ref{LYf}).

\emph{At $s=0$ there is one such point.} $\Ps$ sends exactly the four zeros of $D$ to $0$. Suppose it sent four points to $b\ne0$. The inversion of $\Ps$ about $b$ would then have energy $16\pi-4\cdot4\pi=0$ \cite[\S4]{Bryant}, so it would be a minimal surface. Up to a similarity it is the inversion of $X$ about $c=b/|b|^2$, whose mean curvature is $\pm2(X-c)\cdot n$ (as in Lemma \ref{sixteen}). So $(X-c)\cdot n=0$ everywhere: every line through $c$ and a point of $X$ is tangent to $X$, so $X$ is locally a cone and has curvature $0$. But a minimal surface with curvature $0$ is flat, and then $\Ps$ would be a round sphere, with energy $4\pi$.

\emph{The crossing is clean.} At a zero of $D$ the tangent plane of $\Ps$ is spanned by the real and imaginary parts of $N$. At $z^2=2-\sqrt3$ and $z^2=-2-\sqrt3$ this gives the unit normals
\[ n_{1,2}=\big(\pm\sqrt{2/3},\,0,\,1/\sqrt3\big),\qquad n_{3,4}=\big(0,\,\pm\sqrt{2/3},\,1/\sqrt3\big), \]
whose only linear relation is $n_1+n_2-n_3-n_4=0$. The sheets move with the normal speeds $v_j=U_1\cdot n_j$. The first zero lies at $w=\sqrt{2/3}$, $\zeta=1/\sqrt3$, so $v_1=\frac23\big(7-\frac{10}3+\frac16\big)+\frac43=\frac{35}9$. In the same way $v_2=\frac{35}9$ and $v_3=v_4=-\frac{35}9$. As $v_1+v_2-v_3-v_4=\frac{140}9\ne0$, the normals $(n_j,-v_j)$ of the four sheets of the track are linearly independent: two sheets move one way and two the other.

\emph{The small change.} Let $\theta(t)$, $0\le t\le1$, be smooth, constant near the ends, and strictly increasing with $\theta'>0$ in between, from $-\frac\pi2$ to $\frac\pi2$, and let $G_t=E_{\theta(t)}$. This is an eversion as in Lemma \ref{generic}. The quadruple point lies at $0$, so rescaling and turning the surfaces does not change that its crossing is clean. For distinct $x_1,\dots,x_4$ put $Q(x_1,\dots,x_4,t)=(G_t(x_j)-G_t(x_4))_{j\le3}\in\R^9$. Its zeros are the quadruple points with their preimages in some order. So there are $24$ zeros, and clean means that the $9\times9$ matrix $dQ$ is invertible there. By the inverse function theorem there are disjoint small balls around the $24$ zeros such that every map close enough to $Q$ in $C^1$ has exactly one zero in each. Let $r$ be as in the proof of Lemma \ref{quadlem}. The tuples outside these balls whose points are at least $r$ apart form a compact set, so $|Q|$ has a positive minimum there. Take $G^q$ from the proof of Lemma \ref{generic} with $q$ so small that its $Q$ is close enough for the balls and has no zero on that compact set. Points with a common image under $G^q_t$ are more than $r$ apart. So $G^q$ has exactly $24$ zeros, that is, one quadruple point, and its track has normal crossings.\end{proof}
Hughes's proof needs one eversion whose track has normal crossings and an odd number of quadruple points. This one can replace that of Morin and Petit there, and gives Theorem \ref{MBpub} as stated.

\section{What the proof assistant has checked}\label{lean}
Lean 4 \cite{Lean} (version 4.37.1, without the library Mathlib) accepts a proof only if every step follows from its axioms. It does not say whether the statement is the one we want. The kernel is the small part of Lean that accepts or rejects a proof. In \texttt{exact/lean-kernel/} the kernel does all the arithmetic itself, so no compiled program is trusted. One short file, \texttt{Spec.lean}, defines $\Ps$, \eqref{U}, $P(u,v)$, and for any map of the sphere to space what an immersion, the energy and a regular homotopy are. There are two final theorems in \texttt{Result.lean}. \texttt{flip\_costs\_16pi} has no hypotheses: the path is a regular homotopy with round ends, an eversion; its energy is at most $16\pi$, and equal to it only at the halfway surface; and there four different points of the sphere go to one point. \texttt{price\_is\_16pi} has one hypothesis, see below: every eversion has a moment with energy at least $16\pi$. The path runs along $(0,-1),(1,-1),(1,1),(0,1)$ in the $(u,v)$-plane, which gives the same surfaces as $G_\theta$ up to size. On the way Lean proves:
\begin{itemize}
\item the immersion statement on the four pieces \eqref{pieces}, and the three bounds of Proposition \ref{below} (\texttt{chainA}, \texttt{chainB}, \texttt{chainC});
\item \texttt{path\_ends}, \texttt{path\_mirror}: $P(1,0)=\Ps$, $P(0,\pm1)=\pm U_3$, and the identity in Lemma \ref{sym}, from which it gets $\W'=0$ at $s=0$;
\item that the energy is what the program computes. Like a cube, the sphere is cut into six faces, each a smooth image of the square $[-1,1]^2$: $|x|,|y|\le\frac12$ for $z=x+iy$ and for $z=1/(x+iy)$, and four strips between these squares. Lean proves that the faces cover the sphere and that interior points are met once (\texttt{face\_cover}, \texttt{face\_unique}). The energy is \emph{defined} as the sum of the integrals of $H^2\,dA$ over the faces. That $H^2\,dA$ is multiplied by the Jacobian under a change of coordinates is proved for these surfaces (\texttt{density\_sub}), and with it Lemma \ref{whole}(1) and $\W(P(u,-v))=\W(P(u,v))$ (\texttt{all\_faces});
\item \texttt{half16}, \texttt{energy\_half}: $C>0$, $H^2\,dA=\Delta\log C\,dx\,dy$, and $\W(\Ps)=16\pi$. Here the divergence theorem is used on the faces: the integrals over the inner edges cancel, and those over the outer edges leave $\int_{-1}^1\frac{8\,dy}{1+y^2}=4\pi$ for each of the four strips;
\item that all first and second derivatives used are the derivatives of the surfaces; that the integrand has the two time derivatives that the program bounds; and that the energy may be differentiated twice under the integral wherever the surface has no crease (\texttt{energy\_D});
\item the rules for integrals: the integral of $f$ from $a$ to $b$ is defined as $F(b)-F(a)$ for a function $F$ with derivative $f$, and Lean proves that such an $F$ exists for the functions used here; also $\pi=\int_{-1}^1\frac{2\,dx}{1+x^2}\ge3.14159265$;
\item facts about how to read the statement (\texttt{Geometry.lean}): with $k_1,k_2$ the solutions of $\det(\mathrm{II}-k\,\mathrm I)=0$ and $\omega$ the area element, the integrand is $(\frac{k_1+k_2}2)^2\omega$; and the surfaces depend only on the point $z$;
\item \texttt{li\_yau}: Theorem \ref{LYf} for smooth immersions of the sphere, by the short proof given there. The divergence theorem is proved for the six faces together (\texttt{stokes}): along each edge the fluxes from the two sides cancel;
\item the real numbers: they are constructed from Cauchy sequences of fractions (\texttt{Real.lean}), and bounded sets are proved to have least upper bounds.
\end{itemize}
\emph{Axioms.} Only Lean's three standard axioms are used (\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}). The kernel passes multiplications of large whole numbers to the library GMP, which is therefore trusted. The finished proof was also given to nanoda, a checker written separately from Lean's kernel. It accepted it, with the same three axioms (18 minutes on four cores).

\emph{What is assumed.} \texttt{flip\_costs\_16pi} assumes nothing beyond the axioms. \texttt{price\_is\_16pi} has one written-out hypothesis: every eversion has a moment with four sheets through one point (Lemma \ref{quadlem}, which rests on Theorem \ref{MBpub}). So this part of the lower bound is assumed there, not proved. That the path is a regular homotopy and what its energy is, is proved from the definitions: a regular homotopy is a path of $C^\infty$ immersions that is continuous in the $C^1$ topology, where smoothness and continuity are asked on the six faces.

\emph{What a reader has to judge.} Whether these definitions say what they should. Two facts behind them are not written out in Lean: the maps of the faces are local coordinates of the sphere near the closed squares (for the strips $\partial q/\partial u=\frac{3-v^2}4>0$ and $q>0$ there), so that smoothness on the faces is smoothness on the sphere; and for a smooth immersion the integrals exist, since $H^2\,dA$ is continuous.


\section{Limitations}
\begin{itemize}
\item \textbf{No human has reviewed any part.} All argument, code and checks come from one AI system and its helpers, so they may share a blind spot. The computation relies on Lean's kernel, GMP and the definitions described in Section \ref{lean}. Other AI readers have gone through the text and the Lean statements, last on 31 December. They found nothing that breaks the argument; the small gaps and inexact sentences they found are corrected here.
\item \textbf{Homotopy class.} Rivière's minmax number \cite{Riv} is defined for paths homotopic to the Froissart--Morin eversion. Whether \eqref{flip} is in that class was not checked, so nothing is claimed about that number.
\item \textbf{Weaker paths.} The lower bound is argued for paths continuous in $C^1$ and says nothing about $W^{2,2}$ paths.
\item \textbf{Novelty.} We rely on a limited literature search. Bibliographic details should be checked before any use.
\end{itemize}

\section{Which sources were read, and what rests on them}\label{sources}
``Read'' here means read by an AI system. A person should check the exact hypotheses of the quoted results, first of all Theorem \ref{MBpub}.
\begin{itemize}
\item \textbf{The argument rests on these.} \cite{LY} (pp.~269--291) and \cite{Hughes} (all) were read in the original. The lower bound uses the theorem of Max and Banchoff (Theorem \ref{MBpub}) as Hughes states and proves it. Nowik \cite{Nowik}, also read in the original (arXiv version, all 18 pages), states the same theorem for generic eversions (Theorem 2.3, p.~3). That is a second source, but not an independent proof: it uses a lemma of Max and Banchoff. Hughes also uses his own thesis, Steenrod's book on fibre bundles (neither read by us) and Smale's classification of immersed spheres \cite{SmaleSph}, which was read through an automated reader only. Both use a known eversion with exactly one quadruple point (\S\ref{lower}).
\item \textbf{Read in the original; for the formula, history or comparison.} \cite{Bryant} (all), \cite{Kusner89}, \cite{Sul}, \cite{MP}, \cite{Sauv} (its text without the figures), and \cite{Apery} (the text; its algebra was not checked).
\item \textbf{Cited for credit and background; read through an automated reader only.} \cite{HMB}, \cite{HKMB}, \cite{Kusner}, \cite{Lean}, \cite{MBS}, \cite{Riv}, \cite{SmaleImm}, and in part \cite{Rump,MakBerz}.
\end{itemize}
\emph{Credited but not seen.} The following works are part of the history. We could not open them and take their content from the source named. The argument uses them only through Theorem \ref{MBpub}.
\begin{itemize}
\item N. Max and T. Banchoff, \emph{Every sphere eversion has a quadruple point} (1981): the first proof, as reported by \cite{Hughes}.
\item G. Francis, J. M. Sullivan, R. B. Kusner, K. A. Brakke, C. Hartman and G. Chappell, \emph{The minimax sphere eversion} (1997): the numerical eversion, as reported by \cite{Sul}. 
\item B. Morin, \emph{\'Equations du retournement de la sph\`ere} (1978): the first equations, as reported by \cite{Apery}.
\item F. Ap\'ery, \emph{Le retournement du cubocta\`edre} (preprint IRMA 1994/003, Strasbourg): uniqueness of the quadruple point of the Froissart--Morin eversion, as reported by \cite{Sauv}.
\item T. J. Willmore, \emph{Note on embedded surfaces} (1965): the energy, as reported by \cite{LY}. R. E. Moore, \emph{Interval analysis} (1966), as reported by \cite{Rump}. The theorem of R. Osserman on total curvature, as reported by \cite{Bryant}. \cite{Simon}: the monotonicity identity, as reported by \cite{MRS} (read in part).
\end{itemize}

\section*{Credits}
\emph{Ideas and theorems.} The question and the plan (start from a critical halfway surface and go downhill on both sides, using symmetry) are Kusner's; the plan was carried out numerically by Francis, Sullivan, Kusner, Brakke, Hartman and Chappell with Brakke's Surface Evolver \cite{Sul}. Eversions through a halfway model go back to Shapiro, Phillips and Morin \cite{Sul,MP}; Froissart simplified the one by Phillips, and a symmetric version of his led to the halfway models of the type used here (\cite[pp.~38--42]{MP}, \cite[p.~136]{Apery}). The classification of critical spheres is Bryant's, the explicit formulas Kusner's.
The lower bound is due to Max and Banchoff together with Li and Yau, with a later proof of the first part by Hughes, a shorter route through part of the original proof by Nowik, and a formal version of the original by Morin in \cite{Apery}. In \S\ref{count} our path only takes the place of the eversion of Morin and Petit in Hughes's argument. That there is exactly one downhill direction is due to Hirsch, Kusner and M\"ader-Baumdicker \cite{HMB,HKMB}. The energy is named after Willmore.
\emph{Methods.} Interval arithmetic \cite{Rump}, Taylor models \cite{MakBerz} and Kronecker substitution are standard; the program is a new implementation of them. The check of the older path uses Arb by F.~Johansson \cite{Arb} through python-flint.
\emph{Software.} Python and NumPy, Rust, Lean 4, nanoda and \LaTeX. Google's Gemini and other Claude sessions reviewed earlier versions and found several mistakes in the text, now corrected.
\emph{Who did the work.} The argument beyond the cited results, the programs, the checks and this text were produced by Claude, an AI system made by Anthropic, at the request of a person who set the direction, asked for the simplifications and for the origin of every number, and supplied nine of the papers. None of the people named here has seen or endorsed it.

\begin{thebibliography}{99}\small
\bibitem{Apery} F. Ap\'ery, \emph{An algebraic halfway model for the eversion of the sphere}, with an appendix by B. Morin, Tohoku Math. J. 44 (1992), 103--150.
\bibitem{Bryant} R. L. Bryant, \emph{A duality theorem for Willmore surfaces}, J. Differential Geom. 20 (1984), 23--53.
\bibitem{HMB} J. Hirsch, E. Mäder-Baumdicker, \emph{On the index of Willmore spheres}, arXiv:1905.04185.
\bibitem{HKMB} J. Hirsch, R. Kusner, E. Mäder-Baumdicker, \emph{Geometry of complete minimal surfaces at infinity and the Willmore index of their inversions}, arXiv:2110.14367.
\bibitem{Arb} F. Johansson, \emph{Arb: efficient arbitrary-precision midpoint-radius interval arithmetic}, IEEE Trans. Comput. 66 (2017), 1281--1292; arXiv:1611.02831.
\bibitem{Hughes} J. F. Hughes, \emph{Another proof that every eversion of the sphere has a quadruple point}, Amer. J. Math. 107 (1985), 501--505.
\bibitem{Kusner} R. Kusner, \emph{Conformal geometry and complete minimal surfaces}, Bull. Amer. Math. Soc. 17 (1987), 291--295.
\bibitem{Kusner89} R. Kusner, \emph{Comparison surfaces for the Willmore problem}, Pacific J. Math. 138 (1989), 317--345.
\bibitem{Lean} L. de Moura, S. Ullrich, \emph{The Lean 4 theorem prover and programming language}, in: CADE 28, Springer, 2021, 625--635.
\bibitem{LY} P. Li, S.-T. Yau, \emph{A new conformal invariant and its applications to the Willmore conjecture and the first eigenvalue of compact surfaces}, Invent. Math. 69 (1982), 269--291.
\bibitem{MakBerz} K. Makino, M. Berz, \emph{Taylor models and other validated functional inclusion methods}, Int. J. Pure Appl. Math. 4 (2003), 379--456.
\bibitem{MBS} E. Mäder-Baumdicker, J. Seidel, \emph{The Willmore energy landscape of spheres and avoidable singularities of the Willmore flow}, Forum of Mathematics, Sigma 14 (2026), e134, doi:10.1017/fms.2026.10282; arXiv:2506.23359.
\bibitem{MP} B. Morin, J.-P. Petit, \emph{Le retournement de la sph\`ere}, Pour la Science 15 (1979), 34--49; reprinted in: Les progr\`es des math\'ematiques, Belin, Paris, 1980, 32--45.
\bibitem{MRS} M. Müller, F. Rupp, C. Scharrer, \emph{Short closed geodesics and the Willmore energy}, arXiv:2304.01809.
\bibitem{Nowik} T. Nowik, \emph{Quadruple points of regular homotopies of surfaces in 3-manifolds}, arXiv:math/9808046.
\bibitem{Riv} T. Rivière, \emph{Willmore minmax surfaces and the cost of the sphere eversion}, J. Eur. Math. Soc. 23 (2021), 349--423; arXiv:1512.08918.
\bibitem{Rump} S. M. Rump, \emph{Verification methods: rigorous results using floating-point arithmetic}, Acta Numer. 19 (2010), 287--449.
\bibitem{Sauv} D. Sauvaget, \emph{A simple eversion of the $2$-sphere with a unique quadruple point}, arXiv:2209.01865 (2022).
\bibitem{Simon} L. Simon, \emph{Existence of surfaces minimizing the Willmore functional}, Comm. Anal. Geom. 1 (1993), 281--326.
\bibitem{SmaleImm} S. Smale, \emph{A classification of immersions of the two-sphere}, Trans. Amer. Math. Soc. 90 (1959), 281--290.
\bibitem{SmaleSph} S. Smale, \emph{The classification of immersions of spheres in Euclidean spaces}, Ann. of Math. (2) 69 (1959), 327--344.
\bibitem{Sul} J. M. Sullivan, \emph{``The Optiverse'' and other sphere eversions}, in: Bridges 1999, 265--274; arXiv:math/9905020.
\end{thebibliography}

\appendix
\section{Code}
The files are in the folder \texttt{certify/exact/lean-kernel/} of the project repository. \texttt{src/Spec.lean} holds the definitions and \texttt{src/Result.lean} the final theorem. \texttt{check.sh} repeats the whole check (about 22 minutes on $4$ cores, about $9$ GB of memory); \texttt{SECOND=1 ./check.sh} also runs the second checker. SHA-256:
\begin{verbatim}
Spec.lean    f58181f6ccaa47685647152b6217fc7c1a71c7d024aa3a7c35e4cdfe17310ffc
Result.lean  1f0a0415452a282d008d0402807f532bd330abb794b5eca8eae42d71a2362327
LiYau.lean   35abb3c8708c44c8651c9e48a271fe8a4ac8ac58cc8f077dc3ce84d2ef0db93e
Real.lean    7e806505f6bf7c0ffd879622d6ef07c09710dab0ce0363e896a35f1eabe3ce79
Half16.lean  cc808621a4e2269bf6b0f86040be88fe91ff2c1f59ea141b4abf9d55ddf6d382
Program.lean 71b3fecf68c3b04696bdf2103200ad89651e67d3267d15622bf6342927862bd2
Data.lean    32e2667a9815a59afef06506faea985cf3171ff64abcacc613bc7197af091dc4
\end{verbatim}
\end{document}
~~~~

# PART 3. The energy with ordinary numerics

## FILE path.py

~~~~text
# Energy W/pi of the simpler path, ordinary floating point. python3 path.py t1 t2 ...
import sys, numpy as np
H = 3/16
def surf(z, t, h=H):
    a = np.abs(z)**2; X, Y, Z = 2*z.real/(1+a), 2*z.imag/(1+a), (1-a)/(1+a); w = X + 1j*Y; r = X*X + Y*Y
    D = z**4 + 2*3**.5*z**2 - 1
    # numerators times conj(D), so that zeros of D do no harm
    N = [1j*(z**3-z), z**3+z, .5j*(z**4+1)]; d2 = abs(D)**2
    A = [(n*D.conj()).real for n in N]; A[2] = A[2] + h*d2
    # |X0 + h e3|^2 |D|^2 = |Re(N conj D)/|D| + h|D| e3|^2, written without dividing by D
    Ds = z**4 - 2*3**.5*z**2 - 1
    C = .5*sum(abs(n)**2 for n in N) - (Ds*D.conj()).real/8 + 2*h*(N[2]*D.conj()).real + h*h*d2
    c = (7-5*r)*w.conj() + w**3/4 + 0j
    q = -3j*w.conj()*Z; s = 1j*w.conj(); k = (1+t*t)**-1.5
    return np.array([A[0]/C + t*c.real + t*t*q.real + t**3*s.real, A[1]/C + t*c.imag + t*t*q.imag + t**3*s.imag,
                     A[2]/C + t*(4*Z - X*Y) - 5*t*t*r - t**3*Z])*k
def energy(t, n=60, m=120, e=2e-3):
    x, wx = np.polynomial.legendre.leggauss(n); T = 0.
    ph = (np.arange(m)+.5)*2*np.pi/m
    th, P = np.meshgrid(np.arccos(x), ph, indexing='ij')
    f = lambda i, j: surf(np.tan((th+i*e)/2)*np.exp(1j*(P+j*e/np.sin(th))), t)
    F = {(i, j): f(i, j) for i in (-2,-1,0,1,2) for j in (-2,-1,0,1,2)}
    c1 = {-2:1/12,-1:-2/3,1:2/3,2:-1/12}; c2 = {-2:-1/12,-1:4/3,0:-5/2,1:4/3,2:-1/12}
    a = sum(v*F[i,0] for i, v in c1.items())/e; b = sum(v*F[0,i] for i, v in c1.items())/e
    aa = sum(v*F[i,0] for i, v in c2.items())/e**2; bb = sum(v*F[0,i] for i, v in c2.items())/e**2
    ab = sum(u*v*F[i,j] for i, u in c1.items() for j, v in c1.items())/e**2
    N = np.cross(a, b, axis=0); g = (N*N).sum(0); d = lambda p, q: (p*q).sum(0)
    M = d(a,a)*d(bb,N) - 2*d(a,b)*d(ab,N) + d(b,b)*d(aa,N)
    return float((M*M/(4*g**2.5)*wx[:,None]).sum()*2*np.pi/m/np.pi)
if __name__ == '__main__':
    for t in map(float, sys.argv[1:] or ['0','.5','1','2','5']): print(t, round(energy(t), 4))
~~~~

# PART 4. What Lean was asked, and what it takes as given

The other Lean files hold the computation and the proof that it is right. They are in the zip.

## FILE TRUST.md

~~~~text
# What Lean proves here, and what is trusted

31 December 2026, by Claude (AI). Not reviewed by any mathematician. Names refer to the files in `src/`.

| Step | Lean's kernel | Taken from outside Lean |
|---|---|---|
| The path is a regular homotopy: smooth immersions, changing continuously | yes (`Smooth.regular`) | - |
| Its ends are the round sphere and the same sphere with opposite places | yes (`flip_opposite_ends`) | - |
| The energy is the integral of H² dA over the sphere | this is the definition (`energy`), on six faces. Proved: the faces cover the sphere and interior points are met once (`face_cover`, `face_unique`); the integrand is H² times the area element (`integrand_is_H2dA`) | - |
| The energy is twice the integral over the four rectangles that the program uses, and the same at s and -s | yes (`Energy.all_faces`), from the change of variables for H² dA (`density_sub`) and for integrals (`Change.lean`) | - |
| After the halfway moment the energy is at most 15.999π, or its second derivative is negative | yes, the whole computation included (`chainA`, `chainB`, `chainC`) | - |
| The derivatives used are the derivatives of the surfaces, of the density and of the energy in time, and W' = 0 at s = 0 | yes | - |
| Rules for integrals, π ≥ 3.14159265 | yes (`Integral.lean`, `Bounds.lean`, `Pi.lean`). The integral of f from a to b is defined as F(b) - F(a) with F' = f, over the square as an integral of integrals | - |
| The halfway surface costs 16π, and four sheets meet there | yes (`Half.half16`, `Energy.energy_half`, `flip_four_sheets`) | - |
| Every eversion has a moment with four sheets through a point | no | Max and Banchoff, Hughes, Nowik, and a limit argument (`hughes`) |
| That costs 16π | yes, for smooth spheres and any number of sheets (`Plane.li_yau`; Li and Yau 1982, by L. Simon's identity) | - |
| The numbers are the real numbers | yes: constructed from Cauchy sequences of fractions, with least upper bounds (`Real.lean`) | - |

**Axioms.** `propext`, `Classical.choice`, `Quot.sound`, Lean's three standard ones. `check.sh` prints them. No `sorry`, no compiled code.
**Software trusted.** Lean's kernel, and the GMP library to which it hands multiplications of large whole numbers. nanoda, a checker written separately from Lean's kernel, accepted the finished proof with the same three axioms (18 minutes on four cores).

## What is assumed
- `flip_costs_16pi` (this flip never costs more than 16π): nothing.
- `price_is_16pi` (no flip does better): `hughes`, every regular homotopy from a round sphere (of any size, turned or mirrored) to the same with every point at the opposite place has four sheets through a point at some time. Paper, Section 5: Lemma 5.5, from the published theorem 5.1.

## What a reader has to judge
Whether the definitions in `Spec.lean` (161 lines) and before the theorems in `Result.lean` say what they should. Two facts behind them are not written out in Lean:
- *The faces are local coordinates.* Each is a smooth map of the plane to the sphere, and near its closed square it is invertible (faces 2 to 5: ∂q/∂u = (3 - v²)/4 > 0 and q > 0). So smooth on the faces means smooth on the sphere, and `Regular` is the usual notion: C^∞ immersions, continuous in the C¹ topology.
- *The integral is the usual one.* `integral` is 0 for a function without an antiderivative. For a smooth immersion H² dA is continuous, so that case does not occur.
- *Which eversions.* Those from a round sphere to the same sphere with every point at the opposite place, by C^∞ surfaces. Other parametrisations of the end sphere, and rougher surfaces, are not covered.

`Calculus.lean` defines a small tactic, `krfl`: it proposes that two sides compute to the same thing, and the kernel decides. It adds nothing to trust.
~~~~

## FILE Spec.lean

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
/-- first order in time: with w = X + iY and ζ = Z this is ( (7 - 5|w|²) conj w + w³/4 , 4ζ - Im(w²)/2 ) -/
def U1 (p : Vec α) : Vec α
  | 0 => (7 - 5 * (p 0 ^ 2 + p 1 ^ 2)) * p 0 + (p 0 ^ 3 - 3 * p 0 * p 1 ^ 2) / 4
  | 1 => -(7 - 5 * (p 0 ^ 2 + p 1 ^ 2)) * p 1 + (3 * p 0 ^ 2 * p 1 - p 1 ^ 3) / 4
  | 2 => 4 * p 2 - p 0 * p 1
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
end Spec
~~~~

## FILE Result.lean

~~~~text
/- THE FINAL THEOREM. Every bit of arithmetic is checked by Lean's kernel (no compiled code). -/
import Join
import Faces
import Smooth
import LiYau
import Real
import Part1
import Part2
import Part3
import Part4
section
set_option maxRecDepth 100000
join_patches
namespace Cert
/-- second derivative of the energy < 0 at (1,s), 0 ≤ s ≤ 126000/2^20 -/
theorem chainA : Chain 2 Out.neg 0 126000 := chain_ok piece_0 piece_1 piece_2 piece_3 (by decide +kernel)
/-- energy ≤ 15.999 π at (1,s), 124000/2^20 ≤ s ≤ 1 -/
theorem chainB : Chain 0 Out.low 124000 1048576 := chain_ok piece_0 piece_1 piece_2 piece_3 (by decide +kernel)
/-- energy ≤ 15.999 π at (s,1), 0 ≤ s ≤ 1 -/
theorem chainC : Chain 1 Out.low 0 1048576 := chain_ok piece_0 piece_1 piece_2 piece_3 (by decide +kernel)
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
/-- the linear map with columns e0, e1, e2 -/
def lin (e0 e1 e2 : Vec α) (p : Vec α) : Vec α := fun c => p 0 * e0 c + p 1 * e1 c + p 2 * e2 c
/-- at time 1 the path is a round sphere (the standard one, enlarged by r and rotated or reflected), at time -1 the same with every point at the opposite place -/
def OppositeEnds (p : α → Surf α) : Prop :=
  ∃ (r : α) (e0 e1 e2 : Vec α), 0 < r ∧ dot e0 e0 = r^2 ∧ dot e1 e1 = r^2 ∧ dot e2 e2 = r^2 ∧ dot e0 e1 = 0 ∧ dot e0 e2 = 0 ∧ dot e1 e2 = 0 ∧
    (∀ a b, p 1 a b = lin e0 e1 e2 (sph a b)) ∧ (∀ a b c, p (-1) a b c = - lin e0 e1 e2 (sph a b) c)
/-- the flip ends in the round sphere and in the same sphere with opposite places -/
theorem flip_opposite_ends (r3 : α) : OppositeEnds (flipAt r3) := by
  have o := OrderedRing.zero_lt_one (R := α)
  refine ⟨1, (fun | 0 => 0 | 1 => 1 | 2 => 0), (fun | 0 => 1 | 1 => 0 | 2 => 0), (fun | 0 => 0 | 1 => 0 | 2 => -1), o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp only [dot]; grind)
  · intro a b; funext c; unfold flipAt; rw [corner_1]; refine (path_ends r3 a b c).2.1.trans ?_
    match c with | 0 | 1 | 2 => simp only [lin, U3]; grind
  · intro a b c; unfold flipAt; rw [corner_neg (by grind), corner_1]; refine (path_ends r3 a b c).2.2.trans ?_
    match c with | 0 | 1 | 2 => simp only [lin, U3]; grind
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
theorem flip_over (H : Complete α) {r3 : α} (hr3 : r3 = sqrt 3) : Regular (flipAt r3) ∧ OppositeEnds (flipAt r3) ∧
    (∀ s, -1 ≤ s → s ≤ 1 → energy (flipAt r3 s) ≤ 16 * pi ∧ (energy (flipAt r3 s) = 16 * pi ↔ s = 0)) ∧ FourSheets (flipAt r3 0) := by
  have o := OrderedRing.zero_lt_one (R := α)
  obtain ⟨r0, r1⟩ : 0 < r3 ∧ r3 ^ 2 = 3 := hr3 ▸ Cert.sqrt_ok H (by grind)
  have r2 : 0 < 2 - r3 := Classical.byContradiction fun c => by
    have := Cert.mul_nn (show 0 ≤ r3 - 2 by grind) (show 0 ≤ r3 + 2 by grind); grind
  have F := fun j s h => Energy.all_faces (j := j) (s := s) H r1 h
  obtain ⟨imm, low, last⟩ := Cert.path_core Cert.chainA Cert.chainB Cert.chainC (by decide) (by decide) (by decide)
    H r3 pi ⟨Cert.lle r0, r1⟩ (Cert.pi_low H) pow52 (Cert.pow52_ok H) (fun s => energy (Path r3 1 s)) (fun s => energy (Path r3 s 1))
    (fun s h => (F 0 s h).2.2) (fun s h => (F 0 s h).2.1) (fun s h => (F 1 s h).2.1)
  have h0 : energy (Path r3 1 0) = 16 * pi := Energy.energy_half H r1 (Energy.F_sq H 0 0 (Energy.all_pos H r1 (imm 0 (by grind) (by grind)).1) 0 r1)
  have hpi := Cert.pi_low H
  generalize (pi : α) = pi at *
  -- the times s ≥ 0, and -s
  have key : ∀ s, 0 ≤ s → s ≤ 1 → (Immersed (flipAt r3 s) ∧ Immersed (flipAt r3 (-s))) ∧ energy (flipAt r3 (-s)) = energy (flipAt r3 s) ∧
      energy (flipAt r3 s) ≤ 16 * pi ∧ (energy (flipAt r3 s) = 16 * pi ↔ s = 0) := fun s s0 s1 => by
    have n := corner_neg s0
    by_cases c : 2 * s ≤ 1
    · have e : corner s = (1, 2 * s) := by unfold corner; rw [ite_eq_right (by grind), ite_eq_left c]
      obtain ⟨a, _, b⟩ := F 0 _ (imm (2 * s) (by grind) c).1
      unfold flipAt; rw [n, e]; refine ⟨a, b, ?_⟩
      by_cases z : s = 0
      · subst z; dsimp only; rw [show 2 * (0:α) = 0 by grind]; exact ⟨by grind, by grind⟩
      · have := low (2 * s) (by grind) c; dsimp only at *; constructor <;> grind
    · have e : corner s = (2 - 2 * s, 1) := by unfold corner; rw [ite_eq_right (by grind), ite_eq_right c]
      obtain ⟨a, _, b⟩ := F 1 _ (imm (2 - 2 * s) (by grind) (by grind)).2
      unfold flipAt; rw [n, e]; refine ⟨a, b, ?_⟩
      have := last (2 - 2 * s) (by grind) (by grind); dsimp only at *; constructor <;> grind
  have all : ∀ s, -1 ≤ s → s ≤ 1 → Immersed (flipAt r3 s) ∧ energy (flipAt r3 s) ≤ 16 * pi ∧ (energy (flipAt r3 s) = 16 * pi ↔ s = 0) := fun s a b => by
    by_cases c : 0 ≤ s
    · have := key s c b; exact ⟨this.1.1, this.2.2⟩
    · obtain ⟨⟨_, i⟩, e, k1, k2⟩ := key (-s) (by grind) (by grind)
      rw [show - -s = s by grind] at i e; rw [e]; exact ⟨i, k1, k2.trans ⟨by grind, by grind⟩⟩
  exact ⟨Smooth.regular H r1 (fun s => (corner_near s).1) (fun s => (corner_near s).2) fun s a b => (all s a b).1, flip_opposite_ends r3, fun s a b => (all s a b).2,
    flip_four_sheets r3 (sqrt (2 - r3)) (sqrt (2 + r3)) r1 (Cert.sqrt_ok H r2).2 (Cert.sqrt_ok H (by grind)).2⟩
/-- CLAIM 1, without any assumption. `Real` is the field of real numbers (Real.lean), `energy` the integral of H² dA over the sphere, and `Regular p` says that p is
    a regular homotopy (a C¹-continuous path of smooth immersions of the sphere); all definitions are in Spec.lean and above.
    The flip is an eversion; it costs at most 16π, and 16π only at s = 0, where four sheets meet. -/
theorem flip_costs_16pi : let F : Real → Surf Real := flipAt (sqrt 3)
    Regular F ∧ OppositeEnds F ∧ (∀ s, -1 ≤ s → s ≤ 1 → energy (F s) ≤ 16 * pi ∧ (energy (F s) = 16 * pi ↔ s = 0)) ∧ FourSheets (F 0) := flip_over Real.complete rfl
/-- CLAIM 2. One published theorem is assumed, `hughes`: every eversion has four sheets meeting at some time (paper, Section 5). Then no eversion has a lower peak.
    That four sheets through a point cost 16π (Li and Yau 1982) is proved, in LiYau.lean. -/
theorem price_is_16pi (hughes : ∀ p : Real → Surf Real, Regular p → OppositeEnds p → ∃ s, -1 ≤ s ∧ s ≤ 1 ∧ FourSheets (p s))
    (p : Real → Surf Real) (rp : Regular p) (ep : OppositeEnds p) : ∃ s, -1 ≤ s ∧ s ≤ 1 ∧ 16 * pi ≤ energy (p s) := by
  obtain ⟨s, a, c, q⟩ := hughes p rp ep
  exact ⟨s, a, c, Plane.four_sheets Real.complete p s rp a c q⟩
#print axioms flip_costs_16pi
#print axioms price_is_16pi
~~~~
