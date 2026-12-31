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

U₃ is a round sphere and wins for large s. For s going to minus infinity the same sphere appears inside out. Size does not matter for this energy. The same route was already computed numerically by Francis, Sullivan, Kusner and others in the 1990s; what this would add is guaranteed error bounds.

## What rests on what
| Step | Rests on |
|---|---|
| The halfway shape costs 16π | Short argument, Part 2 Lemma 3.3. Lean has checked its algebra; the last integral (a flux through a large circle) is a textbook fact taken as given |
| For s > 0 the surface never creases and costs less than 16π | **A computation whose every step was accepted by the core of the proof assistant Lean**, with standard calculus facts as stated assumptions |
| Negative s is the mirrored half, and the whole is a real inside-out turn | Short algebra, Part 2 Lemma 4.1; also in Lean |
| No route can do better than 16π | Published theorems (Max and Banchoff; Hughes; Nowik; Li and Yau) plus a short argument by hand that any route could be nudged until those theorems apply. It does not use the computed route |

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
Lean is a free program that checks proofs. Its core, the kernel, accepts a proof only if every step follows. The separate zip `Lean check.zip` holds the whole proof. Download Lean 4.37.1 from github.com/leanprover/lean4, unpack the zip and run `./check.sh` (about 24 minutes on four cores, about 9 GB of memory). `SECOND=1 ./check.sh` also runs nanoda, a checker written separately, which comes with Lean.

- **You only need to read** `Spec.lean` (what the surface, a crease and the energy are) and the statements in `Result.lean` and at the end of `Halfway.lean`. All are in Part 4.
- **It takes some things as given,** as visible assumptions: standard calculus, one textbook fact about integrals over the plane, and the published theorems. `TRUST.md` in Part 4 lists all of them.

A Lean user could help most by checking that `Spec.lean` really describes this surface and this energy.

## Where a mistake is most likely to hide
1. Between `Spec.lean` and the real surface: does the file say what the draft says?
2. Part 2, Lemma 4.3 and the assumption `energy` in `Result.lean`: may the energy be differentiated twice under the integral, and does the check on four pieces really cover the sphere?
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
orientation along which the Willmore energy $\int H^2\,dA$ never exceeds $16\pi$. The whole eversion is $F_s=\Ps+sU_1+s^2U_2+s^3U_3$, where $\Ps$ is a known halfway surface with energy exactly $16\pi$ and $U_1,U_2,U_3$ are short polynomials with small whole numbers and simple fractions as coefficients. That every surface is smooth, and that the energy is below $16\pi$ for $s\ne0$, is a computation with guaranteed error bounds. Its arithmetic is checked line by line by the kernel of the proof assistant Lean, relative to stated hypotheses. Together with the known lower bound this would make $16\pi$ the exact cost among smooth eversions.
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
The least possible value of $\max_\theta\W(E_\theta)$ over all eversions by paths continuous in the $C^2$ topology is exactly $16\pi$.
\end{claim}

\begin{figure}[h]\includegraphics[width=\textwidth]{flip.png}\\[-2pt]
{\footnotesize\begin{tabular*}{\textwidth}{@{\extracolsep{\fill}}ccccccc}$s=-\infty$&$-2$&$-\frac23$&$0$&$\frac23$&$2$&$\infty$\end{tabular*}}
\begin{tikzpicture}\begin{axis}[width=\textwidth,height=5cm,xmin=-1,xmax=1,ymin=3,ymax=17.5,xlabel={time $s$ (drawn at $s/(1+|s|)$)},xtick={-1,-.6667,-.5,-.3333,0,.3333,.5,.6667,1},xticklabels={$-\infty$,$-2$,$-1$,$-\frac12$,$0$,$\frac12$,$1$,$2$,$\infty$},ytick={4,8,12,16},yticklabel={$\pgfmathprintnumber{\tick}\pi$},ylabel={bending energy $\W$}]
\addplot[thick,blue!70!black] table{flip.dat};\addplot[dashed,black!70,domain=-1:1]{16};\addplot[dashed,black!40,domain=-1:1]{4};\end{axis}\end{tikzpicture}
\caption{The whole flip. \emph{Top:} the surfaces at seven times, computed from the formula. One side is blue, the other orange. \emph{Middle:} the same surfaces with the front half cut away, so the inside shows. Each picture is scaled to fill its frame. \emph{Bottom:} the energy, from ordinary numerics at $201$ times. The curve has a small dip and rise near $s=\pm\frac12$, from $15.357\pi$ to $15.383\pi$. What is checked with error bounds is that it stays below $16\pi$ on the whole right half. The left half is its mirror image, exactly.}\label{fig:flip}\end{figure}

\subsection*{What is computed, what is argued by hand, what is quoted}
\begin{center}\footnotesize\begin{tabular}{p{.36\textwidth}p{.18\textwidth}p{.40\textwidth}}\toprule Step&Where&Kind\\\midrule
Halfway surface: smooth, energy $16\pi$&\S\ref{half}&hand; Lean has checked all of it on the $z$-plane except the last integral (\S\ref{lean})\\
For $s>0$ the energy is below $16\pi$ and no surface has a crease&Prop.\ \ref{below}&\textbf{computed} with error bounds, checked by Lean's kernel\\
The second half, and why it is an eversion&Lemma \ref{sym}&hand, exact algebra (the identity also checked by Lean)\\
Every eversion has four sheets through a point&\S\ref{lower}&quoted: Max and Banchoff, Hughes, Nowik, for eversions with clean crossings; that every eversion below $16\pi$ could be moved to such a one is by hand. The computed path is not used\\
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
The last step uses $|X|^2=C/|D|^2$ and that $\log|D|^2$ is harmonic where $D\ne0$. Both ends of the formula are continuous, so it also holds at the four zeros of $D$.

\emph{The integral.} $C$ is a polynomial in $x,y$ of degree $8$. Its part of degree $8$ is $\big(\frac12\cdot\frac14-\frac18+0+\frac9{256}\big)|z|^8=\frac9{256}|z|^8$. So the derivative of $\log C$ in the direction away from $0$ is $\frac8r+O(r^{-2})$ on the circle $|z|=r$. By the divergence theorem
\[ \W(\Ps)=\lim_{r\to\infty}\int_{|z|<r}\Delta\log C\,dx\,dy=\lim_{r\to\infty}2\pi r\Big(\frac8r+O(r^{-2})\Big)=16\pi.\qedhere \]\end{proof}
So $16\pi$ is $2\pi$ times the degree of $C$. The value is not new: an inverted minimal surface with $d$ flat ends costs $4\pi d$ \cite[(4.2)--(4.4)]{Bryant}, \cite{Kusner}. The ingredients are standard as well; compare \cite{HMB,HKMB}. An earlier version of this text took the way through the total curvature of $X$, the Gauss--Bonnet theorem and the invariance of $(H^2-K)\,dA$; it is kept in \texttt{before-halfway-shortcut/}.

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
Building the second half from the first by a quarter turn is not new: Morin and Petit \cite[p.~38]{MP} explain it for the central model, where a quarter turn exchanges the two colours, it is the symmetry $f_{-t}=\rho_{\pi/2}\circ f_t\circ\rho'$ of Morin's eversions \cite[\S3]{Apery}, and it is the plan described in \cite{Sul}. Here it becomes the sign of $s$.

\begin{prop}\label{below} $P(1,s)$ and $P(s,1)$ are immersions for $0\le s\le1$, and
\begin{center}\begin{tabular}{ll}
$\frac{d^2}{ds^2}\W(P(1,s))<0$&for $0\le s\le s_1=\frac{126000}{2^{20}}=0.1201\ldots$,\\[2pt]
$\W(P(1,s))\le15.999\,\pi$&for $s_0=\frac{124000}{2^{20}}=0.1182\ldots\le s\le1$,\\[2pt]
$\W(P(s,1))\le15.999\,\pi$&for $0\le s\le1$.
\end{tabular}\end{center}\end{prop}
\begin{proof}[Derivation of Claim \ref{main}] $\W(F_0)=16\pi$ by Lemma \ref{sixteen}, and there the slope is $0$ by Lemma \ref{sym}. So by the first line $\W(F_s)<16\pi$ for $0<s\le s_1$. The second line covers $s_0\le s\le1$. The third covers $s\ge1$ and the round sphere at the end, since $P(s,1)$ is a multiple of $F_{1/s}$. By Lemma \ref{sym} the same holds for $s<0$. All these surfaces are immersions by Lemma \ref{whole}. $E_\theta$ has the same energy as $F_{\tan\theta}$ and is a polynomial in $\cos\theta$ and $\sin\theta$, so it has no corner in time.\end{proof}
The computation works on pieces that cover half of the sphere. These are the steps from there to the whole sphere.
\begin{lemma}\label{whole}\begin{enumerate}
\item If the derivative of $P(u,v)$ is injective at the points of the four closed pieces used by the program, then $P(u,v)$ is an immersion of the whole sphere.
\item $G_\theta$ is then an immersion for all $\theta$, and $\W(G_\theta)$ is a smooth function of $\theta$, also at $\theta=0$ and $\theta=\pm\frac\pi2$.
\end{enumerate}\end{lemma}
\begin{proof} (1) The four pieces are $\{\re z\ge0\}$ in the square $|\re z|,|\im z|\le\frac12$, the same half square for $1/z$, and two pieces between the squares, each the image of a rectangle under a map with invertible derivative. Together with their images under $z\mapsto-z$ they cover $\C\cup\{\infty\}$. Whether the derivative is injective at a point does not depend on the coordinate used there. For the images use $P(u,v)(-z)=\mathrm{diag}(-1,-1,1)P(u,v)(z)$, which holds for $\Ps$ by Lemma \ref{alg}(3) and can be read off from \eqref{U} for the $U_k$.
(2) Every $G_\theta$ with $\theta\ge0$ is a positive multiple of $P(1,s)$ or $P(s,1)$ for some $0\le s\le1$; for $\theta<0$ use Lemma \ref{sym}. $G_\theta$ depends smoothly on $\theta$, and the only denominators of $H^2\,dA$ are powers of the area element, which is nowhere $0$. So $\W$ can be differentiated under the integral over the compact sphere, as often as we like.\end{proof}

\subsection{Where the numbers come from}\label{numbers} $16\pi$ is forced: four sheets, each costing $4\pi$. $2\sqrt3$ is forced by the choice of Kusner's surface. The other eight numbers in \eqref{flip}, the height $\frac3{16}$ and $7,5,\frac14,4,\frac12,3,5$, were found by a numerical search and then rounded. They have no deeper meaning. Proposition \ref{below} consists of strict inequalities, so nearby numbers work too. Table \ref{tab:range} shows how far each may move while the others stay (ordinary numerics on a coarse grid, so the last digits are not certain). The search started from a path with $36$ fitted numbers. Dropping any one more term, with the rest fitted again, failed each time; that does not show that fewer is impossible.
\begin{table}[h]\footnotesize\begin{tabular}{lcccccccc}\toprule
Number&$\frac3{16}$&$7$&$5$&$\frac14$&$4$&$\frac12$&$3$&$5$\\
Where&height&$\bar w$&$|w|^2\bar w$&$w^3$&$\zeta$&$\im w^2$&$i\bar w\zeta$&$|w|^2$ in $U_2$\\\midrule
from&$0.10$&$6.3$&$4.6$&$0.16$&$3.3$&$0.16$&$1.8$&$3.7$\\ to&$0.21$&$7.4$&$5.6$&$0.40$&$4.6$&$0.91$&$5.5$&$6.3$\\\bottomrule\end{tabular}
\caption{Each number moved alone. In this range the energy stayed below $16\pi$ away from $s=0$ (ordinary numerics).}\label{tab:range}\end{table}

\subsection{How the bounds are guaranteed}\label{how}
Sampling the energy at many times, as in Figure \ref{fig:flip}, proves nothing about the times in between. The program cuts the sphere into patches and the time into short stretches, and bounds the energy, or its second derivative, on a whole patch and a whole stretch at once.
\begin{itemize}
\item \emph{One patch.} The patch is a rectangle with coordinates $a,b\in[-1,1]$, and the stretch is $s=m+h\sigma$, $\sigma\in[-1,1]$. Every quantity is a polynomial in $a,b$ (degree at most $6$) and $\sigma$ (degree at most $4$) with whole-number coefficients, in units of $2^{-40}$, plus a whole number that bounds the error (a Taylor model \cite{MakBerz}). Terms of higher degree go into the error.
\item \emph{The integrand.} With $g=|P_a\times P_b|^2$, first and second fundamental forms $E,F,G$ and $L,M,N$, and $m=(EN-2FM+GL)\sqrt g$, the integrand is $H^2\,dA=\frac14m^2g^{-5/2}$. The program guesses a polynomial $q$ close to $g^{-1/2}$ and checks $|1-gq^2|\le d<\frac14$. So $g>0$, which means no crease, and $g^{-5/2}$ differs from $q^5$ by at most the factor $(1-d)^{-5/2}$.
\item \emph{Adding up.} The polynomials are integrated exactly over the patches and added. This gives a polynomial in $\sigma$ and an error, and so a bound for the whole stretch.
\end{itemize}
There are $28$ stretches and $24{,}116$ patches in all, of which $7{,}208$ are different. Two devices make this small enough for Lean's kernel. All coefficients of a polynomial are packed into one large whole number, so that one multiplication of whole numbers multiplies two polynomials (Kronecker substitution, a standard method). And the shape of a patch is worked out once and used for every stretch that needs it.

\emph{Results.} For $0\le s\le126000/2^{20}$ (about $0.1202$) the bound on $\W''$ is negative on both stretches; for $124000/2^{20}$ (about $0.1183$) $\le s\le1$, and for the times $1/s$ with $0\le s\le1$, all bounds on the energy are below $15.999\,\pi$. The tightest is $15.9986\,\pi$, on the stretch next to the overlap. The kernel accepted all of this on 31 December 2026. As a test we also asked for a little more than was proved: a limit of $15.998\,\pi$, or either range one step of $2^{-20}$ longer. Lean rejected each. It also rejected the files when one sign in the table of coefficients was changed.

\subsection{Other checks}\label{other} Two separately written programs with ordinary numerics give the same energies for \eqref{flip}, among them $15.3574\,\pi$ at $s=\frac12$, $13.8707\,\pi$ at $s=1$ and $10.5145\,\pi$ at $s=2$. At the centres of four stretches we compared them with the values of the program inside Lean before its error allowance is added; they agree to $0.0001\,\pi$.

\emph{An older path.} Before \eqref{flip} was found, Claim \ref{main} was checked with a longer formula, $(1-s^2)(\Ps+uC_1+u^2C_2+u^3C_3)+6s^5U_3$ with $u=\frac32s$, height $\frac12$, and polynomials $C_k$ with $36$ fitted numbers. On that path the energy falls all the way. Lean's kernel accepted it too. So did two programs outside Lean, by other methods: one with exact fractions, complex discs and Cauchy's estimate, one with the library Arb \cite{Arb}, Gauss quadrature and other coordinates on the sphere. So the claim has been reached along two different paths. The programs were all written by the same AI system. They are in the folders \texttt{one-formula/}, \texttt{one-formula-arb/} and \texttt{exact/lean-kernel-long-path/}; the earlier version of this text, with their descriptions and the attempts to break them, is in \texttt{before-simple-path/}. \texttt{one-formula/} and \texttt{one-formula-arb/} have not been run on \eqref{flip}.

\section{The lower bound}\label{lower}
The argument is short: an eversion that stays below $16\pi$ could be moved slightly so that its sheets cross cleanly, still below $16\pi$. By a published theorem four of its sheets then meet in a point at some moment, and that costs at least $16\pi$. Nothing here uses the path of Section \ref{comp}.

The \emph{track} of a family $F_t$, $0\le t\le1$, is the map $(x,t)\mapsto(F_t(x),t)$ into $\R^3\times[0,1]$. An immersion has \emph{normal crossings} if at every multiple point the normals of the sheets are linearly independent.
\begin{fact}[Max--Banchoff; Hughes {\cite[Theorem 1]{Hughes}}; Nowik {\cite[Theorem 2.3]{Nowik}}]\label{MBpub} Let $F$ be an eversion that is smooth in $(x,t)$ and constant near $t=0$ and $t=1$, and whose track has normal crossings. Then some $F_t$ sends four distinct points to one point.\end{fact}
Hughes states this for every eversion and adds that the number of such moments is odd. His proof counts the quadruple points of tracks with normal crossings, so we quote only that case. Nowik states the odd number for every ``generic'' eversion, without defining the word, and credits Max and Banchoff, whose paper we have not seen. If generic is read to include more conditions, for instance on how double curves touch, one more small change reaches it: Morin calls it well known that generic regular homotopies are open and dense \cite[Appendix]{Apery}.
\begin{fact}[Li--Yau {\cite[Theorem 6]{LY}}]\label{LYf} If an immersion of a compact surface sends $k$ distinct points to one point, then $\W\ge4\pi k$.\end{fact}
Checked against the original (p.~286). Their $H$ is the average of the principal curvatures, as here: their (5.3) reads $m^2\int|H|^2=\sum\int(\Delta X_i)^2$ with $m$ the dimension. (On p.~270 they also report Willmore's computation that $\int H^2\ge2\pi^2$ for circular tori, with equality only for the Clifford torus.)

Bryant quotes this theorem \cite[(4.5)]{Bryant} with the same $H$ as ours: his $\int(H^2-K)\,dA$ vanishes exactly for round spheres.


\begin{lemma}\label{smooth} Let $k\ge1$, let $F_t$ be a path of immersions between the ends of an eversion, continuous in the $C^k$ topology, and let $\varepsilon>0$. There is a family $G_t$, smooth in $(x,t)$, equal to $F_0$ near $t=0$ and to $F_1$ near $t=1$, with $\|G_t-F_t\|_{C^k}<\varepsilon$ for all $t$. For small $\varepsilon$ it is an eversion.\end{lemma}
\begin{proof} The path is uniformly continuous. So there are times $0=t_0<\dots<t_N=1$ such that $\|F_t-F_{t'}\|_{C^k}<\varepsilon/2$ whenever $t,t'$ lie in $[t_{i-1},t_{i+1}]$. Smooth maps are dense in $C^k$. Choose smooth $g_i$ with $\|g_i-F_{t_i}\|_{C^k}<\varepsilon/2$, and $g_0=F_0$, $g_N=F_1$, which are smooth already. Choose smooth functions $\chi_i\ge0$ on $[0,1]$ with sum $1$, with $\chi_i=0$ outside $(t_{i-1},t_{i+1})$, $\chi_0=1$ near $0$ and $\chi_N=1$ near $1$. Put $G_t=\sum_i\chi_i(t)\,g_i$. Then $G_t-F_t$ is an average of differences $g_i-F_t$ with $|t-t_i|$ so small that each is less than $\varepsilon$.
The surfaces $F_t$ form a compact family of immersions, and immersions are open in $C^1$. So one $\varepsilon$ serves for all $t$.\end{proof}
\begin{lemma}\label{generic} Let $G$ be an eversion that is smooth in $(x,t)$ and constant near the ends. Arbitrarily close to it, in every $C^k$ and uniformly in $t$, there is one with the same ends, also smooth and constant near the ends, whose track has normal crossings.\end{lemma}
\begin{proof} Let $G$ be constant for $t\le2\eta$ and for $t\ge1-2\eta$. Let $\chi$ be a smooth function that is $0$ for $t\le\eta$ and for $t\ge1-\eta$, positive in between, and $1$ on $[2\eta,1-2\eta]$. Let $V$ be the finite-dimensional space of polynomial maps $q\colon\R^3\to\R^3$ of degree at most $4$, and put $G^q_t=G_t+\chi(t)\,q|_{\Sp}$. For small $q$ these are immersions close to $G_t$. Where $\chi=0$ the surface is a round sphere, without multiple points.

Let $2\le m\le5$ and let $T_m$ be the manifold of tuples $(x_1,\dots,x_m,t)$ with distinct $x_j\in\Sp$ and $\eta<t<1-\eta$, of dimension $2m+1$. The set $\Delta\subset(\R^3)^m$ of tuples of equal points has codimension $3(m-1)$. The map $(x_1,\dots,x_m,t,q)\mapsto(G^q_t(x_1),\dots,G^q_t(x_m))$ is a submersion already in the direction of $V$: a product of $m-1$ affine functions, each $0$ at one $x_j$ and $1$ at $x_i$, is $1$ at $x_i$ and $0$ at the other points, and $\chi(t)>0$.
By Sard's theorem, for almost every $q$ the map $T_m\to(\R^3)^m$ is transversal to $\Delta$. Choose one small $q$ that is good for $m=2,3,4,5$.

For $m=5$ the dimension $11$ is less than the codimension $12$, so five sheets never meet. For $m\le4$ let $x_1,\dots,x_m$ have one image at time $t$, with unit normals $n_j$ and normal speeds $v_j=n_j\cdot\partial_tG^q_t(x_j)$. A linear form on $(\R^3)^m$ that vanishes on $\Delta$ and on the image of the derivative is $(a_1n_1,\dots,a_mn_m)$ with $\sum a_jn_j=0$ and, from the direction of $t$, $\sum a_jv_j=0$. By transversality it is $0$. So the normals $(n_j,-v_j)$ of the sheets of the track are linearly independent.\end{proof}
\begin{lemma}\label{floor} Every eversion $F$ satisfies $\max_t\W(F_t)\ge16\pi$.\end{lemma}
\begin{proof} Suppose $\max_t\W(F_t)<16\pi$. By definition $F$ is continuous in the $C^2$ topology. $H^2\,dA$ is a continuous expression in the first and second derivatives, as long as the map is an immersion, and the $F_t$ form a compact family. So for some $\varepsilon>0$ every map closer than $\varepsilon$ in $C^2$ to some $F_t$ is an immersion with $\W<16\pi$.
Lemma \ref{smooth} with $\varepsilon/2$ and then Lemma \ref{generic} give an eversion that stays within $\varepsilon$ of $F$, so below $16\pi$, and that satisfies the conditions of Theorem \ref{MBpub}. At some time it sends four distinct points to one point, and there $\W\ge16\pi$ by Theorem \ref{LYf}, a contradiction.\end{proof}
Claim \ref{sharp} follows from Lemma \ref{floor} and Claim \ref{main}. The first gives ``at least'' and does not depend on the computation. The second gives ``at most''.
\begin{lemma}\label{quadlem} Every eversion, also every path between the same ends that is only continuous in the $C^1$ topology, passes through an immersion that sends four distinct points to one point.\end{lemma}
\begin{proof} This is more than Claim \ref{sharp} needs. The Lean files assume it for paths of smooth immersions, with ends that may also be scaled, turned or mirrored; a linear map of space brings these back to the case here.

\emph{Points do not merge.} Let $f$ run through a family of $C^1$ immersions of a compact manifold that is compact in the $C^1$ topology. Then $|df(v)|\ge2m|v|$ for some $m>0$, and the $df$ have a common modulus of continuity. So there is $r>0$ with $|f(x)-f(y)|\ge m\,|x-y|$ whenever $|x-y|\le r$, and the same with $m/2$ for all maps close enough to the family in $C^1$.
Hence distinct points with a common image under such a map are more than $r$ apart.

\emph{The limit.} By Lemmas \ref{smooth} and \ref{generic} with $k=1$ there are eversions $F^n$ as in Theorem \ref{MBpub} with $F^n_t\to F_t$ in $C^1$, uniformly in $t$. Each has a time $t_n$ and four distinct points with one image under $F^n_{t_n}$. These points are more than $r$ apart. So a convergent subsequence gives a time $t$ and four distinct points with one image under $F_t$.\end{proof}

\section{What the proof assistant has checked}\label{lean}
Lean 4 \cite{Lean} (version 4.37.1, without the library Mathlib) accepts a proof only if every step follows from its axioms. It says nothing about whether the statement is the one we want, nor about hypotheses. The kernel is the small part of Lean that accepts or rejects a proof. In \texttt{exact/lean-kernel/} the kernel does all the arithmetic itself, so no compiled program is trusted. One short file, \texttt{Spec.lean}, defines $\Ps$, \eqref{U}, $P(u,v)$, immersion and the integrand. For the surfaces so defined Lean accepts:
\begin{itemize}
\item \texttt{path\_energy}: $P(1,s)$ and $P(s,1)$ are immersions on the four pieces for $0\le s\le1$; $\W(P(1,s))<\W(\Ps)$ or $\W(P(1,s))\le15.999\,\pi$ for $0<s\le1$; and $\W(P(s,1))\le15.999\,\pi$ for $0\le s\le1$;
\item \texttt{path\_ends}, \texttt{path\_mirror}: $P(1,0)=\Ps$, $P(0,\pm1)=\pm U_3$, and the identity in Lemma \ref{sym};
\item \texttt{price\_is\_16pi}: the whole claim as one theorem. The path is an eversion with round ends, its energy is at most $16\pi$ and equal to it only at the halfway surface, there four different points of the sphere go to one point, and no eversion has a lower peak. There the path runs along $(0,-1),(1,-1),(1,1),(0,1)$ in the $(u,v)$-plane, which gives the same surfaces as $G_\theta$ up to size;
\item (\texttt{Halfway.lean}) $C>0$, $\Ps$ is an immersion on the whole $z$-plane, $H^2\,dA=\Delta\log C\,dx\,dy$ there, and $C$ has the top part $\frac9{256}|z|^8$ (Lemmas \ref{regular} and \ref{sixteen}). From this and the flux statement below it gets $\W(\Ps)=16\pi$ and \texttt{price\_is\_16pi\_from\_flux}, the whole claim without the value $16\pi$ as an assumption;
\item (\texttt{Geometry.lean}) the integrand is $H^2\,dA$: with $k_1,k_2$ the solutions of $\det(\mathrm{II}-k\,\mathrm I)=0$ and $\omega$ the area element, it equals $(\frac{k_1+k_2}2)^2\omega$; the four pieces cover the sphere up to $z\mapsto-z$ and meet interior points only once; $P(u,v)(-z)=\mathrm{diag}(-1,-1,1)P(u,v)(z)$; and the surfaces depend only on the point $z$.
\end{itemize}
\emph{Axioms.} All use only Lean's three standard axioms (\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}), and the script prints them. The kernel passes multiplications of large whole numbers to the library GMP, which is therefore trusted. The finished proof was also given to nanoda, a checker written separately from Lean's kernel. It accepted it, with the same three axioms (18 minutes on four cores).

\emph{What this assumes}, written out as hypotheses: that $\sqrt3$, $\sqrt{2\pm\sqrt3}$, $t^{-5/2}$, the partial derivatives of the surfaces and an integral with the usual properties exist, $\pi\ge3.14159265$, the mean value theorem, that $\W$ is the integral of the integrand, that $\W'$ and $\W''$ are its $s$-derivatives and are obtained by differentiating under the integral (Lemma \ref{whole}(2)), and $\W'=0$ at $s=0$ (Lemma \ref{sym}). \texttt{price\_is\_16pi} assumes further that $\W$ ignores a relabelling of the sphere and a rotation of space, that the immersion statement makes the path a regular homotopy (Lemma \ref{whole}), and the two theorems of Section \ref{lower}. ``Regular homotopy'' and the energy of a general surface are not defined in the Lean files; they enter only through these hypotheses. So the lower bound is assumed there, not proved. In place of the value $16\pi$, \texttt{price\_is\_16pi\_from\_flux} assumes two general statements: $\W(\Ps)$ is the integral of $H^2\,dA$ over the $z$-plane, the sphere without one point; and if a positive polynomial in $x,y$ has the top part $k(x^2+y^2)^m$ with $k>0$, then the integral of the Laplacian of its logarithm over the plane is $4\pi m$ (the divergence theorem, as at the end of the proof of Lemma \ref{sixteen}). \texttt{price\_is\_16pi} is the same theorem with the value $16\pi$ itself as an assumption.

\emph{Not checked by Lean:} that the immersion on the four pieces gives one of the whole sphere (Lemma \ref{whole}(1)); the flux statement and that the plane carries the whole energy of $\Ps$; Section \ref{lower}; and every quoted theorem.

\section{Limitations}
\begin{itemize}
\item \textbf{No human has reviewed any part.} All argument, code and checks come from one AI system and its helpers, so they may share a blind spot. The path \eqref{flip}, its Lean files and Section \ref{comp} were written on 30 and 31 December, and one AI helper has read them since. It found no error in the argument but several inexact sentences, now corrected.
\item \textbf{Trust in software.} The computation relies on Lean's kernel and the GMP library, and on the hypotheses listed in Section \ref{lean}.
\item \textbf{Homotopy class.} Rivière's minmax number \cite{Riv} is defined for paths homotopic to the Froissart--Morin eversion. Whether \eqref{flip} is in that class was not checked, so nothing is claimed about that number.
\item \textbf{Weaker paths.} The lower bound is argued for paths continuous in $C^1$ and says nothing about $W^{2,2}$ paths.
\item \textbf{Novelty.} We rely on a limited literature search. Bibliographic details should be checked before any use.
\end{itemize}

\section{Which sources were read, and what rests on them}\label{sources}
``Read'' here means read by an AI system. A person should check the exact hypotheses of the quoted results, first of all Theorem \ref{MBpub}.
\begin{itemize}
\item \textbf{The argument rests on these.} \cite{LY} (pp.~269--291) and \cite{Hughes} (all) were read in the original. The lower bound uses the theorem of Max and Banchoff (Theorem \ref{MBpub}) as Hughes states and proves it. Nowik \cite{Nowik}, also read in the original (arXiv version, all 18 pages), states the same theorem for generic eversions (Theorem 2.3, p.~3). That is a second source, but not an independent proof: it uses a lemma of Max and Banchoff. The lower bound does not need it in addition to Hughes.
\item \textbf{Read in the original; for the formula, history or comparison.} \cite{Bryant} (all), \cite{Kusner89}, \cite{Sul}, \cite{MP}, \cite{Sauv} (its text without the figures), and \cite{Apery} (the text; its algebra was not checked).
\item \textbf{Cited for credit and background; read through an automated reader only.} \cite{HMB}, \cite{HKMB}, \cite{Kusner}, \cite{Lean}, \cite{MBS}, \cite{Riv}, \cite{SmaleImm}, and in part \cite{Rump,MakBerz}.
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
The lower bound is due to Max and Banchoff together with Li and Yau, with a later proof of the first part by Hughes, a shorter route through part of the original proof by Nowik, and a formal version of the original by Morin in \cite{Apery}; we quote the theorem in the form in which Hughes proves it. That there is exactly one downhill direction is due to Hirsch, Kusner and M\"ader-Baumdicker \cite{HMB,HKMB}. The energy is named after Willmore.
\emph{Methods.} Interval arithmetic \cite{Rump} and Taylor models \cite{MakBerz} are standard tools; the program here is a new implementation of them. Kronecker substitution is a standard method too. The check of the older path uses Arb by F.~Johansson \cite{Arb} through python-flint.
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
\bibitem{Nowik} T. Nowik, \emph{Quadruple points of regular homotopies of surfaces in 3-manifolds}, arXiv:math/9808046.
\bibitem{Riv} T. Rivière, \emph{Willmore minmax surfaces and the cost of the sphere eversion}, J. Eur. Math. Soc. 23 (2021), 349--423; arXiv:1512.08918.
\bibitem{Rump} S. M. Rump, \emph{Verification methods: rigorous results using floating-point arithmetic}, Acta Numer. 19 (2010), 287--449.
\bibitem{Sauv} D. Sauvaget, \emph{A simple eversion of the $2$-sphere with a unique quadruple point}, arXiv:2209.01865 (2022).
\bibitem{SmaleImm} S. Smale, \emph{A classification of immersions of the two-sphere}, Trans. Amer. Math. Soc. 90 (1959), 281--290.
\bibitem{Sul} J. M. Sullivan, \emph{``The Optiverse'' and other sphere eversions}, in: Bridges 1999, 265--274; arXiv:math/9905020.
\end{thebibliography}

\appendix
\section{Code}
The files are in the folder \texttt{certify/exact/lean-kernel/} of the project repository. \texttt{src/Spec.lean} says what is claimed and \texttt{src/Result.lean} holds the theorems. \texttt{check.sh} repeats the whole check (about 24 minutes on $4$ cores, about $9$ GB of memory); \texttt{SECOND=1 ./check.sh} also runs the second checker. SHA-256:
\begin{verbatim}
Spec.lean    9cfd20565089fada1c8da3a7841e3d8121565c948964ef09d1251a017c9caac2
Result.lean  526dd52ec60d974d642e8572e72c6923847faa2afb64d836d21486c53ebab940
Halfway.lean 0ba751cb19841e4d6d584b320b6795551a2fd9d605083ab1ff483c10c746f0e1
Program.lean 54d6fba6e5678a382992583af1f121f517ad02415becfc8d0daaf19f0aa68ebc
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
| No crease along the formula | yes, on the four rectangles of `Spec.lean` (`path_energy`) | that the partial derivatives exist (`PartialsOf`) |
| The four rectangles are half of the sphere, and the other half is its half turn | yes (`chart_cover`, `chart_unique`, `path_half`) | that this makes the whole surface an immersion |
| The energy is below 16π after the halfway moment | yes, the whole computation included (`path_energy`) | calculus (`IsInt`, `Energy`, `Analysis`, `NegDeriv`, `rt`, π ≥ 3.14159265) |
| What is added up is H² dA | yes (`integrand_is_H2dA`) | - |
| Mirror half, both ends, four sheets meeting halfway | yes (`path_mirror`, `path_ends`, `flip_four_sheets`) | that the energy ignores a turn and a relabelling (`turn`, `relabel`) |
| The halfway surface costs 16π | the algebra: C > 0, no crease on the z-plane, H² dA = Δ log C dx dy, C has degree 8 with top part (3/16)²\|z\|⁸ (`Halfway.lean`) | the integral of Δ log C over the plane (`flux`), and that the plane carries the whole energy (`plane`) |
| Four sheets through a point cost 16π | no | Li and Yau 1982 (`liYau`) |
| Every eversion has such a moment | no | Max and Banchoff, Hughes, Nowik, and a limit argument (`hughes`) |

**Axioms.** `propext`, `Classical.choice`, `Quot.sound`, Lean's three standard ones. `check.sh` prints them. No `sorry`, no compiled code.
**Software trusted.** Lean's kernel, and the GMP library to which it hands multiplications of large whole numbers. The finished proof was also given to nanoda, a checker written separately from Lean's kernel. It accepted it, with the same three axioms (18 minutes on four cores).

## The hypotheses of `price_is_16pi_from_flux`
This is the final theorem (`Halfway.lean`). `price_is_16pi` (`Result.lean`) is the same with one hypothesis `half`, the value 16π itself, in place of `q`, `plane` and `flux`.
| Name | Content | Where it is justified |
|---|---|---|
| `r3`, `t`, `u`, `rt`, `hpi` | √3, √(2-√3), √(2+√3) and t^(-5/2) exist; π ≥ 3.14159265 | textbook |
| `hJ : IsInt K J` | an integral over the square: linear, monotone, right on u^i v^j, additive under halving | textbook (Riemann integral of continuous functions) |
| `d`, `e : PartialsOf` | the partial derivatives exist on the closed rectangles | quotients of polynomials with nonzero denominator |
| `mvt : NegDeriv` | negative derivative on [a,b] gives f(b) < f(a) | mean value theorem; true for the reals, false in some other ordered fields |
| `energy` | the energy is the integral of the integrand; at (1, s), 0 ≤ s ≤ 1, its first two derivatives in time exist, the second is the integral of the second derivative, and the first is 0 at s = 0 | differentiation under the integral; the energy is the same at -s and s |
| `turn`, `relabel` | the energy ignores a quarter turn of space and a relabelling of the sphere | the energy is defined by the shape alone |
| `q : PlanePartials` | the partial derivatives of the halfway surface exist in the z-plane | quotients of polynomials with positive denominator |
| `plane` | if the halfway surface has no crease over the z-plane, its energy is the integral of H² dA over that plane | the plane is the sphere without one point |
| `flux : LogFlux` | a positive polynomial f in x, y with top part k(x²+y²)^m, k > 0: the integral of Δ log f over the plane is 4πm | divergence theorem on a large disc (paper, end of Lemma 3.3) |
| `reg` | the immersion statement makes the path a regular homotopy (`Regular`, and the energy `E` of a general surface, are not defined in Lean) | paper, Lemma 4.3 |
| `hughes` | every eversion has four sheets through a point at some time | paper, Section 5: the published theorem and Lemma 5.6 |
| `liYau` | that costs at least 16π | Li and Yau 1982, Theorem 6 |
~~~~

## FILE Spec.lean

~~~~text
/- What is claimed, in ordinary notation over an arbitrary ordered field α (the reals are an instance).
   Nothing in this file mentions the checker. -/
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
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
/-! ## Four parameter rectangles
 0: z = x+iy;  1: 1/z = x+iy;  on [0,1/2]×[-1/2,1/2]
 2: z = q/(1-iy); 3: z = iq/(1-iy);  q = 2x + (1-x)(1+y²)/2, on [0,1]×[-1,1]
 Together they contain exactly one point of each pair {z,-z}, except on edges (`chart_cover`, `chart_unique` in Geometry.lean). -/
def za (k : Fin 4) (x y : α) : Co α :=
  match k with
  | 0 => ⟨x, y⟩ | 1 => ⟨1, 0⟩
  | 2 => ⟨2*x + (1 - x) * (1 + y^2) / 2, 0⟩ | 3 => ⟨0, 2*x + (1 - x) * (1 + y^2) / 2⟩
def zb (k : Fin 4) (x y : α) : Co α :=
  match k with
  | 0 => ⟨1, 0⟩ | 1 => ⟨x, y⟩ | 2 => ⟨1, -y⟩ | 3 => ⟨1, -y⟩
/-- centre and half widths of rectangle k -/
def cx (k : Fin 4) : α := match k with | 0 => 1/4 | 1 => 1/4 | 2 => 1/2 | 3 => 1/2
def hx (k : Fin 4) : α := match k with | 0 => 1/4 | 1 => 1/4 | 2 => 1/2 | 3 => 1/2
def hy (k : Fin 4) : α := match k with | 0 => 1/2 | 1 => 1/2 | 2 => 1 | 3 => 1
def InRect (k : Fin 4) (x y : α) : Prop := cx k - hx k ≤ x ∧ x ≤ cx k + hx k ∧ -hy k ≤ y ∧ y ≤ hy k
/-- the two pieces of the second half of the path in rectangle k: j = 0: (u,v) = (1,s), and j = 1: (u,v) = (s,1), both for 0 ≤ s ≤ 1 -/
def O (r3 : α) (j : Nat) (k : Fin 4) (s x y : α) : Vec α :=
  if j = 1 then Path r3 s 1 (za k x y) (zb k x y) else Path r3 1 s (za k x y) (zb k x y)

/-! ## Derivatives and integrals, by their properties -/
/-- f has derivative f' at x: |f(x+t) - f(x) - t f'| ≤ ε|t| for |t| < δ -/
def HasD (f : α → α) (f' x : α) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ t r, -δ < t → t < δ → -r ≤ t → t ≤ r → 
    -(ε * r) ≤ f (x + t) - f x - t * f' ∧ f (x + t) - f x - t * f' ≤ ε * r
/-- ∫ u^n over [-1,1] -/
def mom (n : Nat) : α := (if n % 2 = 0 then 2 else 0) / ((n + 1 : Nat) : α)
/-- J is an integral over [-1,1]² on a class K of functions: linear, monotone, right on monomials, and additive under
    halving the square in either direction. (Riemann integral, K = continuous functions.) -/
structure IsInt (K : (α → α → α) → Prop) (J : (α → α → α) → α) : Prop where
  add : ∀ f g, K f → K g → K (fun u v => f u v + g u v) ∧ J (fun u v => f u v + g u v) = J f + J g
  smul : ∀ c f, K f → K (fun u v => c * f u v) ∧ J (fun u v => c * f u v) = c * J f
  mono : ∀ f g, K f → K g → (∀ u v, -1 ≤ u → u ≤ 1 → -1 ≤ v → v ≤ 1 → f u v ≤ g u v) → J f ≤ J g
  mon : ∀ i j, K (fun u v => u ^ i * v ^ j) ∧ J (fun u v => u ^ i * v ^ j) = mom i * mom j
  halfu : ∀ f, K f → K (fun u v => f ((u - 1) / 2) v) ∧ K (fun u v => f ((u + 1) / 2) v) ∧
    J f = (J (fun u v => f ((u - 1) / 2) v) + J (fun u v => f ((u + 1) / 2) v)) / 2
  halfv : ∀ f, K f → K (fun u v => f u ((v - 1) / 2)) ∧ K (fun u v => f u ((v + 1) / 2)) ∧
    J f = (J (fun u v => f u ((v - 1) / 2)) + J (fun u v => f u ((v + 1) / 2))) / 2
/-- f on rectangle k, pulled back to [-1,1]² -/
def pull (k : Fin 4) (f : α → α → α) : α → α → α := fun u v => f (cx k + hx k * u) (hy k * v)
/-- 2 · Σ over the four rectangles of ∫ f_k dx dy  (2 because of the symmetry z → -z) -/
def total (J : (α → α → α) → α) (f : Fin 4 → α → α → α) : α :=
  2 * (hx 0 * hy 0 * J (pull 0 (f 0)) + hx 1 * hy 1 * J (pull 1 (f 1)) + hx 2 * hy 2 * J (pull 2 (f 2)) + hx 3 * hy 3 * J (pull 3 (f 3)))

/-! ## Geometry of the surfaces -/
/-- first and second parameter derivatives of a family F of surfaces at the points of the closed rectangles where the
    denominator C is not 0; elsewhere the fields x, y, xx, xy, yy are not constrained. Arguments k s x y -/
structure PartialsOf (r3 : α) (F : Fin 4 → α → α → α → Vec α) where
  x : Fin 4 → α → α → α → Vec α
  y : Fin 4 → α → α → α → Vec α
  xx : Fin 4 → α → α → α → Vec α
  xy : Fin 4 → α → α → α → Vec α
  yy : Fin 4 → α → α → α → Vec α
  hx : ∀ k s u v c, InRect k u v → C r3 (za k u v) (zb k u v) ≠ 0 → HasD (fun t => F k s t v c) (x k s u v c) u
  hy : ∀ k s u v c, InRect k u v → C r3 (za k u v) (zb k u v) ≠ 0 → HasD (fun t => F k s u t c) (y k s u v c) v
  hxx : ∀ k s u v c, InRect k u v → C r3 (za k u v) (zb k u v) ≠ 0 → HasD (fun t => x k s t v c) (xx k s u v c) u
  hxy : ∀ k s u v c, InRect k u v → C r3 (za k u v) (zb k u v) ≠ 0 → HasD (fun t => x k s u t c) (xy k s u v c) v
  hyy : ∀ k s u v c, InRect k u v → C r3 (za k u v) (zb k u v) ≠ 0 → HasD (fun t => y k s u t c) (yy k s u v c) v
section
variable {r3 : α} {F : Fin 4 → α → α → α → Vec α} (d : PartialsOf r3 F) (k : Fin 4) (s x y : α)
def normal : Vec α := cross (d.x k s x y) (d.y k s x y)
def E1 : α := dot (d.x k s x y) (d.x k s x y)
def F1 : α := dot (d.x k s x y) (d.y k s x y)
def G1 : α := dot (d.y k s x y) (d.y k s x y)
/-- squared area element EG - F² -/
def g : α := E1 d k s x y * G1 d k s x y - F1 d k s x y ^ 2
/-- E (P_yy·n) - 2F (P_xy·n) + G (P_xx·n), n = P_x × P_y; the average of the principal curvatures is H = M/(2 g^(3/2)) -/
def M : α := E1 d k s x y * dot (d.yy k s x y) (normal d k s x y) - 2 * F1 d k s x y * dot (d.xy k s x y) (normal d k s x y)
  + G1 d k s x y * dot (d.xx k s x y) (normal d k s x y)
/-- H² dA = M²/(4 g^(5/2)) dx dy; `rt t` stands for t^(-5/2) -/
def h (rt : α → α) : α := M d k s x y ^ 2 * rt (g d k s x y) / 4
end
/-- the surface at s is an immersion (and Psi has a nonzero denominator) on all four rectangles -/
def Immersed {r3 : α} {F : Fin 4 → α → α → α → Vec α} (d : PartialsOf r3 F) (s : α) : Prop :=
  ∀ k x y, InRect k x y → C r3 (za k x y) (zb k x y) ≠ 0 ∧ 0 < g d k s x y

/-- W is the energy: the integral of the density h = H² dA -/
structure Energy {r3 : α} {F : Fin 4 → α → α → α → Vec α} (d : PartialsOf r3 F) (rt : α → α) (J : (α → α → α) → α) (K : (α → α → α) → Prop) (W : α → α) : Prop where
  k0 : ∀ k s, 0 ≤ s → s ≤ 1 → K (pull k fun x y => h d k s x y rt)
  W_eq : ∀ s, 0 ≤ s → s ≤ 1 → W s = total J fun k x y => h d k s x y rt
/-- The calculus taken from paper, for a family of immersions: the energy W has a first and a second derivative W1, W2 in s, W2 is the integral of the
    second s-derivative h2 of h (continuity, differentiation under the integral sign), and W1(0) = 0 (because the energy at -s is the energy at s,
    see `path_mirror`). At s = 0 and s = 1 the derivatives are two-sided: the surfaces are defined for all s and stay immersed for s slightly outside [0,1]. -/
structure Analysis {r3 : α} {F : Fin 4 → α → α → α → Vec α} (d : PartialsOf r3 F) (rt : α → α) (J : (α → α → α) → α) (K : (α → α → α) → Prop) (W W1 W2 : α → α) where
  h1 : Fin 4 → α → α → α → α
  h2 : Fin 4 → α → α → α → α
  d1 : ∀ k s x y, 0 ≤ s → s ≤ 1 → InRect k x y → HasD (fun t => h d k t x y rt) (h1 k s x y) s
  d2 : ∀ k s x y, 0 ≤ s → s ≤ 1 → InRect k x y → HasD (fun t => h1 k t x y) (h2 k s x y) s
  k2 : ∀ k s, 0 ≤ s → s ≤ 1 → K (pull k (h2 k s))
  W2_eq : ∀ s, 0 ≤ s → s ≤ 1 → W2 s = total J fun k => h2 k s
  dW : ∀ s, 0 ≤ s → s ≤ 1 → HasD W (W1 s) s
  dW1 : ∀ s, 0 ≤ s → s ≤ 1 → HasD W1 (W2 s) s
  crit : W1 0 = 0
/-- Textbook consequence of the mean value theorem: a function with negative derivative on [a,b] is smaller at b than at a.
    True for the reals; together with roots, the integral and `Analysis` it is what is used about the reals beyond the axioms of an ordered field. -/
def NegDeriv (α : Type w) [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] : Prop :=
  ∀ (f f' : α → α) (a b : α), a < b → (∀ s, a ≤ s → s ≤ b → HasD f (f' s) s ∧ f' s < 0) → f b < f a
end Spec
~~~~

## FILE Result.lean

~~~~text
/- THE FINAL THEOREMS. Every bit of arithmetic is checked by Lean's kernel (no compiled code). -/
import Join
import Part1
import Part2
import Part3
import Part4
section
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
namespace Cert
def neg (a : Co α) : Co α := ⟨-a.re, -a.im⟩
/-- the diagonal of the half turn about the third axis -/
def turn : Fin 3 → α
  | 0 => -1 | 1 => -1 | 2 => 1
theorem mul_re (a b : Co α) : (a*b).re = a.re*b.re - a.im*b.im := rfl
theorem mul_im (a b : Co α) : (a*b).im = a.re*b.im + a.im*b.re := rfl
theorem add_re (a b : Co α) : (a+b).re = a.re+b.re := rfl
theorem add_im (a b : Co α) : (a+b).im = a.im+b.im := rfl
theorem sub_re (a b : Co α) : (a-b).re = a.re-b.re := rfl
theorem sub_im (a b : Co α) : (a-b).im = a.im-b.im := rfl
theorem co_ext {a b : Co α} (h : a.re = b.re) (k : a.im = b.im) : a = b := by cases a; cases b; simp only at h k; rw [h, k]
/-! ## the ends and the middle, and the symmetry that gives the other half -/
def conj (a : Co α) : Co α := ⟨a.re, -a.im⟩
def imul (a : Co α) : Co α := ⟨-a.im, a.re⟩
/-- the quarter turn R(x1,x2,x3) = (-x2, x1, x3) -/
def quart (p : Vec α) : Vec α
  | 0 => - p 1
  | 1 => p 0
  | 2 => p 2
/-- σ(z) = i/z̄ : (a,b) ↦ (i b̄, ā); on the sphere (X,Y,Z) ↦ (-Y, X, -Z) -/
theorem sph_sig (a b : Co α) : sph (imul (conj b)) (conj a) 0 = - sph a b 1 ∧ sph (imul (conj b)) (conj a) 1 = sph a b 0 ∧ sph (imul (conj b)) (conj a) 2 = - sph a b 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [sph, imul, conj, Co.reConj, Field.div_eq_mul_inv]
    rw [show - -b.im * - -b.im + b.re * b.re + (a.re * a.re + -a.im * -a.im) = a.re * a.re + a.im * a.im + (b.re * b.re + b.im * b.im) by grind]; grind
theorem D_sig (r3 : α) (a b : Co α) : D r3 (imul (conj b)) (conj a) = neg (conj (D r3 a b)) := by
  apply co_ext <;> simp only [D, neg, imul, conj, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real] <;> grind
theorem Dst_sig (r3 : α) (a b : Co α) : Dst r3 (imul (conj b)) (conj a) = neg (conj (Dst r3 a b)) := by
  apply co_ext <;> simp only [Dst, neg, imul, conj, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real] <;> grind
theorem N_sig (a b : Co α) : N (imul (conj b)) (conj a) 0 = conj (N a b 1) ∧ N (imul (conj b)) (conj a) 1 = neg (conj (N a b 0)) ∧
    N (imul (conj b)) (conj a) 2 = neg (conj (N a b 2)) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply co_ext <;> simp only [N, neg, imul, conj, mul_re, mul_im, add_re, add_im, sub_re, sub_im, Co.real, Co.i] <;> grind
theorem C_sig (r3 : α) (a b : Co α) : C r3 (imul (conj b)) (conj a) = C r3 a b := by
  obtain ⟨n0, n1, n2⟩ := N_sig a b
  unfold C; rw [n0, n1, n2, D_sig, Dst_sig]; simp only [neg, conj, Co.reConj]; grind
theorem Psi_sig (r3 : α) (a b : Co α) (c : Fin 3) : Psi r3 (imul (conj b)) (conj a) c = quart (Psi r3 a b) c := by
  obtain ⟨n0, n1, n2⟩ := N_sig a b
  match c with
  | 0 => simp only [quart]; unfold Psi; rw [C_sig]; simp only [Field.div_eq_mul_inv, A]; rw [n0, D_sig]; simp only [neg, conj, Co.reConj]; grind
  | 1 => simp only [quart]; unfold Psi; rw [C_sig]; simp only [Field.div_eq_mul_inv, A]; rw [n1, D_sig]; simp only [neg, conj, Co.reConj]; grind
  | 2 => simp only [quart]; unfold Psi; rw [C_sig]; simp only [Field.div_eq_mul_inv, A]; rw [n2, D_sig]; simp only [neg, conj, Co.reConj]; grind
theorem corr_sig {p p' : Vec α} (h0 : p' 0 = - p 1) (h1 : p' 1 = p 0) (h2 : p' 2 = - p 2) (c : Fin 3) :
    U1 p' c = - quart (U1 p) c ∧ U2 p' c = quart (U2 p) c ∧ U3 p' c = - quart (U3 p) c := by
  match c with
  | 0 | 1 | 2 => refine ⟨?_, ?_, ?_⟩ <;> simp only [quart, U1, U2, U3, h0, h1, h2] <;> grind
end Cert
/-- the vectors Re N(z) and Im N(z), which span the tangent plane of Psi at a zero of D (paper, proof that Psi is an immersion) -/
def reN (z : Co α) : Vec α := fun c => (N z (Co.real 1) c).re
def imN (z : Co α) : Vec α := fun c => (N z (Co.real 1) c).im

/-- real zeros: z = t with t² = 2 - √3. The point of the sphere is p = (X, 0, √3/3) with X² = 2/3, and p itself is normal to the sheet. -/
theorem zero_real (r3 t : α) (h3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (ht : t ^ 2 = 2 - r3) :
    D r3 ⟨t, 0⟩ (Co.real 1) = ⟨0, 0⟩ ∧ (sph ⟨t, 0⟩ (Co.real 1) 0) ^ 2 = 2/3 ∧ sph ⟨t, 0⟩ (Co.real 1) 1 = 0 ∧ sph ⟨t, 0⟩ (Co.real 1) 2 = r3 / 3 ∧
    dot (sph ⟨t, 0⟩ (Co.real 1)) (reN ⟨t, 0⟩) = 0 ∧ dot (sph ⟨t, 0⟩ (Co.real 1)) (imN ⟨t, 0⟩) = 0 := by
  obtain ⟨_, h3⟩ := h3
  have k : (3 - r3) * ((3 + r3) / 6) = 1 := by grind
  have d : t * t + 0 * 0 + (1 * 1 + 0 * 0) = 3 - r3 := by grind
  have i : (3 - r3)⁻¹ = (3 + r3) / 6 := by
    have : (3 - r3) ≠ 0 := by intro e; rw [e] at k; grind
    have := Field.mul_inv_cancel this; grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Cert.co_ext <;> simp only [D, Cert.mul_re, Cert.mul_im, Cert.add_re, Cert.add_im, Cert.sub_re, Cert.sub_im, Co.real] <;> grind
  all_goals simp only [dot, sph, reN, imN, N, Co.reConj, Co.real, Co.i, Cert.mul_re, Cert.mul_im, Cert.add_re, Cert.add_im, Cert.sub_re, Cert.sub_im, d, Field.div_eq_mul_inv, i]
  all_goals grind

/-- imaginary zeros: z = i t with t² = 2 + √3. The point is p = (0, Y, -√3/3) with Y² = 2/3, and (0, Y, √3/3) is normal to the sheet. -/
theorem zero_imag (r3 t : α) (h3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (ht : t ^ 2 = 2 + r3) :
    D r3 ⟨0, t⟩ (Co.real 1) = ⟨0, 0⟩ ∧ sph ⟨0, t⟩ (Co.real 1) 0 = 0 ∧ (sph ⟨0, t⟩ (Co.real 1) 1) ^ 2 = 2/3 ∧ sph ⟨0, t⟩ (Co.real 1) 2 = -(r3 / 3) ∧
    (sph ⟨0, t⟩ (Co.real 1) 1) * reN ⟨0, t⟩ 1 + r3 / 3 * reN ⟨0, t⟩ 2 = 0 ∧ (sph ⟨0, t⟩ (Co.real 1) 1) * imN ⟨0, t⟩ 1 + r3 / 3 * imN ⟨0, t⟩ 2 = 0 := by
  obtain ⟨_, h3⟩ := h3
  have k : (3 + r3) * ((3 - r3) / 6) = 1 := by grind
  have d : 0 * 0 + t * t + (1 * 1 + 0 * 0) = 3 + r3 := by grind
  have i : (3 + r3)⁻¹ = (3 - r3) / 6 := by
    have : (3 + r3) ≠ 0 := by intro e; rw [e] at k; grind
    have := Field.mul_inv_cancel this; grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Cert.co_ext <;> simp only [D, Cert.mul_re, Cert.mul_im, Cert.add_re, Cert.add_im, Cert.sub_re, Cert.sub_im, Co.real] <;> grind
  all_goals simp only [dot, sph, reN, imN, N, Co.reConj, Co.real, Co.i, Cert.mul_re, Cert.mul_im, Cert.add_re, Cert.add_im, Cert.sub_re, Cert.sub_im, d, Field.div_eq_mul_inv, i]
  all_goals grind
end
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
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

/-- From the halfway surface (1,0) to (1,1), and from there to the round sphere (0,1): all surfaces are immersions, and the energy is below that of
    the halfway surface or at most 15.999 π. W s and V s are the energies of the surfaces at (1,s) and (s,1). -/
theorem path_energy
    (r3 pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : PartialsOf r3 (O r3 0)) (e : PartialsOf r3 (O r3 1)) (W V W1 W2 : α → α)
    (mvt : NegDeriv α)
    (energy : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s ∧ Immersed e s) → Energy d rt J K W ∧ Energy e rt J K V ∧ Nonempty (Analysis d rt J K W W1 W2)) :
    (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s ∧ Immersed e s) ∧
    (∀ s, 0 < s → s ≤ 1 → W s < W 0 ∨ W s ≤ 15999 / 1000 * pi) ∧
    (∀ s, 0 ≤ s → s ≤ 1 → V s ≤ 15999 / 1000 * pi) :=
  Cert.path_core Cert.chainA Cert.chainB Cert.chainC (by decide) (by decide) (by decide) r3 pi hr3 hpi rt hrt K J hJ d e W V W1 W2 mvt energy

/-- (1,0) is the halfway surface, (0,1) the round sphere (Y, X, -Z), and (0,-1) the same sphere with every point sent to its opposite -/
theorem path_ends (r3 : α) (a b : Co α) (c : Fin 3) :
    Path r3 1 0 a b c = Psi r3 a b c ∧ Path r3 0 1 a b c = U3 (sph a b) c ∧ Path r3 0 (-1) a b c = - U3 (sph a b) c := by
  unfold Path; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- negative times: the surface at (u,-v) at the point i/conj(z) is the surface at (u,v) at z, turned by 90 degrees about the axis:
    quart (x,y,z) = (-y,x,z); conj and imul are conjugation and multiplication by i -/
theorem path_mirror (r3 u v : α) (a b : Co α) (c : Fin 3) :
    Path r3 u (-v) (Cert.imul (Cert.conj b)) (Cert.conj a) c = Cert.quart (Path r3 u v a b) c := by
  obtain ⟨s0, s1, s2⟩ := Cert.sph_sig a b
  obtain ⟨k1, k2, k3⟩ := Cert.corr_sig s0 s1 s2 c
  unfold Path; rw [Cert.Psi_sig, k1, k2, k3]
  match c with
  | 0 | 1 | 2 => simp only [Cert.quart]; grind

/-- a map of the sphere to space, written in homogeneous coordinates z = a/b -/
abbrev Surf (α : Type w) := Co α → Co α → Vec α
open Classical in
/-- (u,v) for -1 ≤ s ≤ 1: from (0,-1) to (1,-1), then to (1,1), then to (0,1); s = 0 is (1,0) -/
noncomputable def corner (s : α) : α × α := if 2 * s < -1 then (2 + 2 * s, -1) else if 2 * s ≤ 1 then (1, 2 * s) else (2 - 2 * s, 1)
/-- the whole flip, -1 ≤ s ≤ 1 -/
noncomputable def flipAt (r3 s : α) : Surf α := Path r3 (corner s).1 (corner s).2
theorem corner_neg {s : α} (h : 0 ≤ s) : corner (-s) = ((corner s).1, -(corner s).2) := by
  have := OrderedRing.zero_lt_one (R := α)
  unfold corner
  by_cases c : 2 * s ≤ 1
  · rw [ite_eq_right (by grind), ite_eq_left (by grind), ite_eq_right (by grind), ite_eq_left c]; simp only [Prod.mk.injEq]; exact ⟨trivial, by grind⟩
  · rw [ite_eq_left (by grind), ite_eq_right (by grind), ite_eq_right c]; simp only [Prod.mk.injEq]; exact ⟨by grind, trivial⟩
theorem corner_0 : corner (0 : α) = (1, 0) := by
  have := OrderedRing.zero_lt_one (R := α)
  unfold corner; rw [ite_eq_right (by grind), ite_eq_left (by grind)]; simp only [Prod.mk.injEq]; exact ⟨trivial, by grind⟩
theorem corner_1 : corner (1 : α) = (0, 1) := by
  have := OrderedRing.zero_lt_one (R := α)
  unfold corner; rw [ite_eq_right (by grind), ite_eq_right (by grind)]; simp only [Prod.mk.injEq]; exact ⟨by grind, trivial⟩
/-- a/b and c/d are different points of the sphere (this also excludes the meaningless pair a = b = 0) -/
def Differ (z w : Co α × Co α) : Prop := z.1 * w.2 ≠ w.1 * z.2
/-- four different points of the sphere are sent to the same point of space -/
def FourSheets (f : Surf α) : Prop :=
  ∃ z1 z2 z3 z4 : Co α × Co α, Differ z1 z2 ∧ Differ z1 z3 ∧ Differ z1 z4 ∧ Differ z2 z3 ∧ Differ z2 z4 ∧ Differ z3 z4 ∧
    f z1.1 z1.2 = f z2.1 z2.2 ∧ f z1.1 z1.2 = f z3.1 z3.2 ∧ f z1.1 z1.2 = f z4.1 z4.2
/-- the linear map with columns e0, e1, e2 -/
def lin (e0 e1 e2 : Vec α) (p : Vec α) : Vec α := fun c => p 0 * e0 c + p 1 * e1 c + p 2 * e2 c
/-- at time 1 the path is a round sphere (the standard one, enlarged by r and rotated or reflected), at time -1 the same with every point at the opposite place -/
def OppositeEnds (p : α → Surf α) : Prop :=
  ∃ (r : α) (e0 e1 e2 : Vec α), 0 < r ∧ dot e0 e0 = r^2 ∧ dot e1 e1 = r^2 ∧ dot e2 e2 = r^2 ∧ dot e0 e1 = 0 ∧ dot e0 e2 = 0 ∧ dot e1 e2 = 0 ∧
    (∀ a b, p 1 a b = lin e0 e1 e2 (sph a b)) ∧ (∀ a b c, p (-1) a b c = - lin e0 e1 e2 (sph a b) c)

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

/-- At s = 0 four sheets of the flip pass through the origin. t and u are the square roots of 2 - √3 and 2 + √3. -/
theorem flip_four_sheets (r3 t u : α) (h3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (ht : t ^ 2 = 2 - r3) (hu : u ^ 2 = 2 + r3) :
    FourSheets (flipAt r3 0) := by
  have pr : t ^ 2 * u ^ 2 = 1 := by have := h3.2; grind
  have t0 : t ≠ 0 := by intro e; rw [e] at pr; grind
  have u0 : u ≠ 0 := by intro e; rw [e] at pr; grind
  have a := psi_origin r3 _ _ (zero_real r3 t h3 ht).1
  have b := psi_origin r3 _ _ (zero_real r3 (-t) h3 (by grind)).1
  have c := psi_origin r3 _ _ (zero_imag r3 u h3 hu).1
  have d := psi_origin r3 _ _ (zero_imag r3 (-u) h3 (by grind)).1
  refine ⟨(⟨t, 0⟩, Co.real 1), (⟨-t, 0⟩, Co.real 1), (⟨0, u⟩, Co.real 1), (⟨0, -u⟩, Co.real 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_7 => exact a.trans b.symm
  case refine_8 => exact a.trans c.symm
  case refine_9 => exact a.trans d.symm
  all_goals
    intro e
    have e1 := congrArg Co.re e
    have e2 := congrArg Co.im e
    simp only [Cert.mul_re, Cert.mul_im, Co.real] at e1 e2
    grind

/-- THE CLAIM. E f is the energy of the surface f; `Regular p`: p is a regular homotopy (a C¹-continuous path of smooth immersions of the sphere).
    Hypotheses about the energy: `turn`, `relabel` (it ignores a quarter turn of space and the relabelling z ↦ i/conj z of the sphere),
    `half` (the halfway surface costs 16π; paper, Section 3), `energy` (calculus, as in `path_energy`).
    Hypotheses from topology and geometry: `reg` (Lean's immersion statement gives a regular homotopy), `hughes` (every eversion has four sheets
    meeting at some time; paper, Section 5), `liYau` (that costs 16π; Li and Yau 1982).
    Conclusions: the flip is an eversion; it costs at most 16π, and 16π only at s = 0, where four sheets meet; no eversion has a lower peak. -/
theorem price_is_16pi
    (r3 t u pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (ht : t ^ 2 = 2 - r3) (hu : u ^ 2 = 2 + r3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : PartialsOf r3 (O r3 0)) (e : PartialsOf r3 (O r3 1)) (E : Surf α → α) (W1 W2 : α → α)
    (mvt : NegDeriv α)
    (energy : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s ∧ Immersed e s) →
      Energy d rt J K (fun s => E (Path r3 1 s)) ∧ Energy e rt J K (fun s => E (Path r3 s 1)) ∧ Nonempty (Analysis d rt J K (fun s => E (Path r3 1 s)) W1 W2))
    (turn : ∀ f, E (fun a b => Cert.quart (f a b)) = E f)
    (relabel : ∀ f, E (fun a b => f (Cert.imul (Cert.conj b)) (Cert.conj a)) = E f)
    (half : E (fun a b => Psi r3 a b) = 16 * pi)
    (Regular : (α → Surf α) → Prop)
    (reg : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s ∧ Immersed e s) → Regular (flipAt r3))
    (hughes : ∀ p, Regular p → OppositeEnds p → ∃ s, -1 ≤ s ∧ s ≤ 1 ∧ FourSheets (p s))
    (liYau : ∀ p s, Regular p → -1 ≤ s → s ≤ 1 → FourSheets (p s) → 16 * pi ≤ E (p s)) :
    (Regular (flipAt r3) ∧ OppositeEnds (flipAt r3)) ∧
    (∀ s, -1 ≤ s → s ≤ 1 → E (flipAt r3 s) ≤ 16 * pi ∧ (E (flipAt r3 s) = 16 * pi ↔ s = 0)) ∧
    FourSheets (flipAt r3 0) ∧
    (∀ p, Regular p → OppositeEnds p → ∀ b, (∀ s, -1 ≤ s → s ≤ 1 → E (p s) ≤ b) → 16 * pi ≤ b) := by
  have o := OrderedRing.zero_lt_one (R := α)
  have mirror : ∀ u v, E (Path r3 u (-v)) = E (Path r3 u v) := fun u v => by
    rw [← relabel (Path r3 u (-v)), ← turn (Path r3 u v)]
    congr 1; funext a b c; exact path_mirror r3 u v a b c
  have h0 : E (Path r3 1 0) = 16 * pi := by
    rw [← half]; congr 1; funext a b c; exact (path_ends r3 a b c).1
  obtain ⟨imm, low, last⟩ := path_energy r3 pi hr3 hpi rt hrt K J hJ d e _ _ W1 W2 mvt energy
  have key : ∀ s, 0 ≤ s → s ≤ 1 → E (flipAt r3 s) ≤ 16 * pi ∧ (E (flipAt r3 s) = 16 * pi ↔ s = 0) := fun s s0 s1 => by
    by_cases z : s = 0
    · subst z; unfold flipAt; rw [corner_0]; exact ⟨by grind, by grind⟩
    · unfold flipAt corner; rw [ite_eq_right (by grind)]
      by_cases c : 2 * s ≤ 1
      · rw [ite_eq_left c]; have := low (2 * s) (by grind) c; constructor <;> grind
      · rw [ite_eq_right c]; have := last (2 - 2 * s) (by grind) (by grind); constructor <;> grind
  refine ⟨⟨reg imm, flip_opposite_ends r3⟩, fun s a b => ?_, flip_four_sheets r3 t u hr3 ht hu, fun p rp ep b hb => ?_⟩
  · by_cases c : 0 ≤ s
    · exact key s c b
    · obtain ⟨k1, k2⟩ := key (-s) (by grind) (by grind)
      have q : E (flipAt r3 s) = E (flipAt r3 (-s)) := by
        have := corner_neg (s := -s) (by grind)
        rw [show - -s = s by grind] at this
        unfold flipAt; rw [this]; exact mirror _ _
      rw [q]; exact ⟨k1, k2.trans ⟨by grind, by grind⟩⟩
  · obtain ⟨s, a, c, q⟩ := hughes p rp ep
    exact Std.le_trans (liYau p s rp a c q) (hb s a c)
#print axioms path_energy
#print axioms price_is_16pi
~~~~

## FILE Halfway.lean, only the definitions and the last theorems (the whole file is in the zip)

~~~~text
/- The halfway surface costs 16π. The theorems of Result.lean take this as the hypothesis `half`; here it is replaced by two more general statements,
   the hypotheses `plane` and `flux` of `price_is_16pi_from_flux` below.
   Over the z-plane, z = x + iy, the surface is Ψ = A/C with polynomials A, C. Lean checks: C > 0, Ψ is an immersion, H² dA = Δ log C dx dy, and C is a
   polynomial with top part (3/16)² |z|⁸. The rest is the divergence theorem: the integral of Δ log C over the plane is 2π · 8 = 16π. -/
/-- partial derivatives of a surface given over the z-plane, z = x + iy -/
structure PlanePartials (P : α → α → Vec α) where
  x : α → α → Vec α
  y : α → α → Vec α
  xx : α → α → Vec α
  xy : α → α → Vec α
  yy : α → α → Vec α
  hx : ∀ u v c, HasD (fun t => P t v c) (x u v c) u
  hy : ∀ u v c, HasD (fun t => P u t c) (y u v c) v
  hxx : ∀ u v c, HasD (fun t => x t v c) (xx u v c) u
  hxy : ∀ u v c, HasD (fun t => x u t c) (xy u v c) v
  hyy : ∀ u v c, HasD (fun t => y u t c) (yy u v c) v
/-- squared area element, and H² times the area element, from the partial derivatives; the same formulas as `g` and `h` in Spec.lean, see `same_h` -/
def area2 (Px Py : Vec α) : α := dot Px Px * dot Py Py - dot Px Py ^ 2
def bend (rt : α → α) (Px Py Pxx Pxy Pyy : Vec α) : α :=
  (dot Px Px * dot Pyy (cross Px Py) - 2 * dot Px Py * dot Pxy (cross Px Py) + dot Py Py * dot Pxx (cross Px Py)) ^ 2 * rt (area2 Px Py) / 4
/-! ## The integral -/
/-- polynomials in x, y of degree less than n -/
inductive Low (n : Nat) : (α → α → α) → Prop
  | zero : Low n fun _ _ => 0
  | term (c : α) (i j : Nat) (g : α → α → α) : i + j < n → Low n g → Low n fun x y => g x y + c * x ^ i * y ^ j
/-- Textbook fact about the integral `Pl` over the whole plane: if f > 0 is a polynomial whose part of highest degree is k (x² + y²)^m, k > 0, then the
    integral of Δ log f = (f Δf - |∇f|²)/f² is 4πm. (By the divergence theorem the integral over a disc of radius R is the flux of ∇ log f through
    its edge, about 2πR · 2m/R.) -/
def LogFlux (Pl : (α → α → α) → α) (pi : α) : Prop :=
  ∀ (m : Nat) (k : α) (f fx fy fxx fyy : α → α → α), 0 < k → Low (2 * m) (fun x y => f x y - k * (x ^ 2 + y ^ 2) ^ m) → (∀ x y, 0 < f x y) → J2 f fx fy fxx fyy →
    Pl (fun x y => (f x y * (fxx x y + fyy x y) - fx x y ^ 2 - fy x y ^ 2) / f x y ^ 2) = 4 * pi * (m : α)
/-- The halfway surface costs 16π. E is the energy; `plane`: E(Ψ) is the integral of H² dA over the z-plane (the sphere without z = ∞), if Ψ is an immersion there. -/
theorem halfway_16pi (r3 pi : α) (hr3 : r3 ^ 2 = 3) (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (Pl : (α → α → α) → α) (flux : LogFlux Pl pi) (E : (Co α → Co α → Vec α) → α) (d : PlanePartials (fun x y => Psi r3 ⟨x, y⟩ ⟨1, 0⟩))
    (plane : (∀ x y, 0 < area2 (d.x x y) (d.y x y)) → E (fun a b => Psi r3 a b) = Pl fun x y => bend rt (d.x x y) (d.y x y) (d.xx x y) (d.xy x y) (d.yy x y)) :
    E (fun a b => Psi r3 a b) = 16 * pi := by
  ...
/-- `price_is_16pi` with the hypothesis `half` (the halfway surface costs 16π) replaced by two others: `flux`, a textbook fact about polynomials in the plane
    (see `LogFlux`), and `plane`: the energy of the halfway surface is the integral of H² dA over the z-plane, which is the sphere without one point. -/
theorem price_is_16pi_from_flux
    (r3 t u pi : α) (hr3 : 0 ≤ r3 ∧ r3 ^ 2 = 3) (ht : t ^ 2 = 2 - r3) (hu : u ^ 2 = 2 + r3) (hpi : 314159265 / 100000000 ≤ pi)
    (rt : α → α) (hrt : ∀ t, 0 < t → 0 < rt t ∧ rt t ^ 2 * t ^ 5 = 1)
    (K : (α → α → α) → Prop) (J : (α → α → α) → α) (hJ : IsInt K J)
    (d : PartialsOf r3 (O r3 0)) (e : PartialsOf r3 (O r3 1)) (E : Surf α → α) (W1 W2 : α → α)
    (mvt : NegDeriv α)
    (energy : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s ∧ Immersed e s) →
      Energy d rt J K (fun s => E (Path r3 1 s)) ∧ Energy e rt J K (fun s => E (Path r3 s 1)) ∧ Nonempty (Analysis d rt J K (fun s => E (Path r3 1 s)) W1 W2))
    (turn : ∀ f, E (fun a b => Cert.quart (f a b)) = E f)
    (relabel : ∀ f, E (fun a b => f (Cert.imul (Cert.conj b)) (Cert.conj a)) = E f)
    (Pl : (α → α → α) → α) (flux : Half.LogFlux Pl pi) (q : Half.PlanePartials (fun x y => Psi r3 ⟨x, y⟩ ⟨1, 0⟩))
    (plane : (∀ x y, 0 < Half.area2 (q.x x y) (q.y x y)) →
      E (fun a b => Psi r3 a b) = Pl fun x y => Half.bend rt (q.x x y) (q.y x y) (q.xx x y) (q.xy x y) (q.yy x y))
    (Regular : (α → Surf α) → Prop)
    (reg : (∀ s, 0 ≤ s → s ≤ 1 → Immersed d s ∧ Immersed e s) → Regular (flipAt r3))
    (hughes : ∀ p, Regular p → OppositeEnds p → ∃ s, -1 ≤ s ∧ s ≤ 1 ∧ FourSheets (p s))
    (liYau : ∀ p s, Regular p → -1 ≤ s → s ≤ 1 → FourSheets (p s) → 16 * pi ≤ E (p s)) :
    (Regular (flipAt r3) ∧ OppositeEnds (flipAt r3)) ∧
    (∀ s, -1 ≤ s → s ≤ 1 → E (flipAt r3 s) ≤ 16 * pi ∧ (E (flipAt r3 s) = 16 * pi ↔ s = 0)) ∧
    FourSheets (flipAt r3 0) ∧
    (∀ p, Regular p → OppositeEnds p → ∀ b, (∀ s, -1 ≤ s → s ≤ 1 → E (p s) ≤ b) → 16 * pi ≤ b) :=
  price_is_16pi r3 t u pi hr3 ht hu hpi rt hrt K J hJ d e E W1 W2 mvt energy turn relabel (Half.halfway_16pi r3 pi hr3.2 rt hrt Pl flux E q plane) Regular reg hughes liYau
#print axioms Half.halfway_16pi
#print axioms price_is_16pi_from_flux
~~~~
