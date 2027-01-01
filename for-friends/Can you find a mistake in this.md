# Can you find a mistake in this?

1 January 2027. One self-contained text file: the claim, two separate arguments for it, a short numerical check, and the Lean files that say what was proved.
**Status: a draft made entirely by an AI (Claude). No mathematician has checked it, so please do not treat or cite it as proved.** Finding a mistake would be a useful result.

# PART 1. Start here

## The claim in plain words
A sphere can be turned inside out if it may pass through itself but never crease. Bending costs energy, W = the integral of H² over the surface, where H is the average of the two principal curvatures. A round sphere costs 4π.

- **Known, from published work:** every way of turning the sphere inside out must at some moment cost at least 16π.
- **Conjectured by Rob Kusner in the 1980s:** 16π is enough.
- **What this draft argues:** there is a route that never costs more than 16π. It gives two arguments for this. Neither uses the other.

## The two arguments
**First, by hand (Part 2, sections 3 to 10). Lean has checked some of its steps only.** No computer is used. The route starts at a known halfway shape that costs exactly 16π: a minimal surface with four flat ends, closed up by an inversion (Bryant, Kusner). The minimal surface is then bent so that its ends widen like the ends of a catenoid, the shape of a soap film between two rings. Each widening end is cut off and closed with a piece of a round sphere that touches it, which brings the cost below 16π. After that the surface turns into a chain of three thin necks between round spheres, and the necks are closed by explicit formulas, down to one round sphere at 4π. The other half of the route is the mirror image. This argument shows that a route exists. It gives no formula for the whole route, and its constants are only "large enough" and "small enough". Part 2, section 10 lists which of its steps Lean has checked and which not.

**Second, by one formula (Part 2, Appendix A). Lean has checked this one, including all the arithmetic.** The whole route is one short formula with time s, and its cost falls all the way from 16π at the halfway shape to 4π at the round sphere:

> F_s = Ψ + s U₁ + s² U₂ + s³ U₃

Ψ is a known halfway shape that costs exactly 16π (due to Morin, Bryant and Kusner). For a point of the sphere with w = x + iy and height ζ, written as (complex number, height),

> U₁ = ( (7 - 5|w|²) w̄ + w³/3 , 4ζ - 2 Im(w²)/3 ),  U₂ = ( -3i w̄ ζ , -5|w|² ),  U₃ = ( i w̄ , -ζ ).

U₃ is a round sphere and wins for large s. For s going to minus infinity the same sphere appears inside out. Size does not matter for this energy. In the 1990s Francis, Sullivan, Kusner and others computed a flip from the same minimal surface numerically, by letting the energy run downhill. This route is a different one, a fixed formula, and not the downhill flow. Whether that flow always ends at a round sphere is a separate open question, which this draft does not touch. Picture two valleys at 4π, one for each side facing out, and a mountain pass between them at 16π: the route goes up to the pass and straight down the other side. What the formula would add is guaranteed error bounds.

A side note on the numbers of the formula: the first route that passed a computer check with error bounds had 216 fitted numbers, a later one had 36, and this one has seven, plus the height 3/16 of the halfway shape. The seven are dials, not special values. The argument needs one setting that works, and nearby settings work too. Five of them aim the first move away from the halfway shape. By a published theorem there is, in a precise sense, only one direction in which that shape can be pushed so that its bending energy drops, and the five have to point into it. The other two steer the approach to the round sphere, where mainly their difference counts.

## What rests on what
| Step | Rests on |
|---|---|
| First argument: a route at or below 16π exists | Argument by hand, Part 2 sections 3 to 10. **Lean has checked some steps only** (list in section 10), not the argument as a whole. Read only by other sessions of the same AI, which tried to break it |
| Second argument: the halfway shape costs 16π | Short argument, Part 2 Lemma A.4. Lean has checked it |
| Second argument: for s > 0 the surface never creases, and its cost falls as s grows, from 16π down to 4π | Part 2 Proposition A.6. **A computation whose every step was accepted by the core of the proof assistant Lean**, starting from the definition of the energy, with nothing assumed |
| Second argument: negative s is the mirrored half, and the whole is a real inside-out turn | Short algebra, Part 2 Lemma A.5; also in Lean |
| No route can do better than 16π | Known theorems: every route has a moment when four sheets meet (Max and Banchoff; Hughes; Nowik), and that costs 16π (Li and Yau). **Lean has checked a proof of both, with nothing else assumed.** Part 2 section 11; Appendix D has an argument for the first, and says how Lean's differs |

The formula was also checked by a separate program outside Lean (Arb ball arithmetic). ChatGPT, another AI, wrote a check of its own. It passed for the previous version of the formula (1/4 and 1/2 in place of 1/3 and 2/3), and its energy part passes for the current one, with the two numbers put in by us.

An older, longer formula reached the same claim. It was checked by Lean in the same way, and by two programs outside Lean.

## Ways to check it. Pick any one
You do not need Lean, and you do not need to read the whole file.

### A. With only Claude (or another AI chat)
Attach this file to a new chat and paste this:

> Attached is an unreviewed, AI-made draft argument. Try to break it. Do not trust its own statements about how well it was checked. First restate the claim precisely. Then go through Part 2 step by step: the argument by hand (sections 3 to 10), the argument by formula (Appendix A) and the lower bound (section 11). Re-derive each step yourself instead of agreeing with it, and judge the two arguments separately. Check that each published theorem is quoted with its real hypotheses. Compare Spec.lean in Part 4 with the formulas in Part 2: do they describe the same surface and the same energy? If you can run code, compute the energy W at a few values of s with code you write yourself, and check that it is 16 pi at s = 0, below 16 pi for other s, and close to 4 pi for large s. Finish with: (1) errors that break the claim, (2) gaps that need filling, (3) what you could not check.

An AI finding nothing wrong is weak evidence, since an AI also wrote it. A specific mistake is worth a lot, and so is a person following one of the steps.

### B. With Python (about a minute)
This is an ordinary numerical check, without guaranteed bounds. It needs Python 3 and numpy. Save the block in Part 3 as `path.py` and run

```
python3 path.py -2 -1 0 1 2 10
```

Each line shows s and then W divided by π. It should be 16 at s = 0, the same at -1 and 1, and close to 4 for large s. A stronger version: write your own code from Part 2 alone and compare.

### C. With Lean (optional): the strongest check of the computed part
This covers the second argument and the lower bound. The steps of the argument by hand that Lean has checked have their own files, which are not in the zip (Part 2, Appendix E says where they are). Lean is a free program that checks proofs. Its core, the kernel, accepts a proof only if every step follows. The separate zip `Lean check.zip` holds the whole proof. Download Lean 4.37.1 from github.com/leanprover/lean4, unpack the zip and run `./check.sh` (about 19 minutes on four cores, about 10 GB of memory). `SECOND=1 ./check.sh` also runs nanoda, a checker written separately, which comes with Lean (about 35 minutes in all). For the previous version of the formula, ChatGPT reports that `./check.sh` ran to the end on its own machine (all 47 files, 44 minutes, same closing lines). It ran nanoda on part of the proof only. A second outside AI reader reports the same for `./check.sh`, and that nanoda accepted the whole proof there.

- **You only need to read** `Spec.lean` (what the surface, a crease, the energy and a regular homotopy are) and the statements of the final theorems in `Result.lean`. Both are in Part 4.
- **The theorem `flip_falls`** says that along this route the cost falls from 16π to 4π, **`flip_costs_16pi`** that it never costs more than 16π, and **`price_is_16pi`** that no route does better. The last is about every route that fits the definition of an eversion in `Spec.lean`. Nothing else is assumed beyond Lean's three standard axioms. `TRUST.md` in Part 4 explains this.

A Lean user could help most by checking that `Spec.lean` really describes this surface and this energy.

## Where a mistake is most likely to hide
1. In the argument by hand (Part 2, sections 3 to 10), of which Lean has checked only some steps (listed in section 10). Where to look first: Lemma 4.3, which says that closing a widening end with a touching sphere lowers the cost, because the route leaves 16π there with no room to spare; the order in which the constants are chosen in section 8; and the heights at the start of section 9, which decide whether the last neck can be closed.
2. Between `Spec.lean` and the real surface: does the file say what the draft says?
3. The definitions `energy` and `Regular` in `Spec.lean`: are they the usual Willmore energy and the usual regular homotopies? They are written on six faces that cover the sphere. In that file a derivative or an integral that does not exist counts as 0; for the routes the two theorems speak about this never happens, and `TRUST.md` says why.
4. Part 2, lower bound (section 11 and Appendix D): do `OppositeEnds` and `FourSheets` in `Spec.lean` mean what the text says? The argument given in Appendix D for four sheets is an outline; the complete finite version is in Lean and in `FOUR-SHEETS.md` in the zip.
5. Part 2, Lemma A.5: does changing the sign of s really give a true inside-out turn and not a loop back to the start?
6. Whether the claim is already in print somewhere. Three AI searches, the second by ChatGPT with 36 sources and the third for the argument by hand, found no proof and no disproof. That is weak evidence.

## Useful things to send back
The place (part and step), what you think is wrong, and why. "I checked step X by hand and it holds" helps too.

# PART 2. The full text with both arguments (LaTeX source of the draft)

Pictures and data files named in it are not included; nothing depends on them.

~~~~latex
\documentclass[11pt]{amsart}
\usepackage[T1]{fontenc}\usepackage{lmodern}\usepackage[hmargin=1.2in,vmargin=1.15in]{geometry}\usepackage{microtype,amssymb,booktabs,caption,float,graphicx,pgfplots,xcolor,enumitem}
\usepackage[colorlinks,linkcolor=blue!50!black,citecolor=blue!50!black,urlcolor=blue!50!black]{hyperref}\pgfplotsset{compat=1.17}\usetikzlibrary{positioning,arrows.meta}
\definecolor{fa}{HTML}{CCE3FD}\definecolor{fb}{HTML}{84B9F3}\definecolor{fc}{HTML}{338CED}\definecolor{fd}{HTML}{1757AC}\definecolor{fe}{HTML}{0A2A58}
\pgfplotsset{colormap={energy}{color=(fe) color=(fd) color=(fc) color=(fb) color=(fa)},colormap={bend}{color=(white) color=(fa) color=(fb) color=(fc) color=(fd) color=(fe)},
 every axis/.append style={font=\footnotesize,axis line style={black!45},tick style={black!45}}}
\newcommand{\piticks}{yticklabel={$\pgfmathprintnumber{\tick}\pi$}}
\pgfplotsset{colormap={bands}{rgb255(0cm)=(10,42,88) rgb255(0.999cm)=(10,42,88) rgb255(1cm)=(14,61,126) rgb255(1.999cm)=(14,61,126) rgb255(2cm)=(23,87,172) rgb255(2.999cm)=(23,87,172) rgb255(3cm)=(37,125,224) rgb255(3.999cm)=(37,125,224) rgb255(4cm)=(81,156,237) rgb255(4.999cm)=(81,156,237) rgb255(5cm)=(132,185,243) rgb255(5.999cm)=(132,185,243) rgb255(6cm)=(243,217,184) rgb255(6.999cm)=(243,217,184) rgb255(7cm)=(232,168,104) rgb255(7.999cm)=(232,168,104) rgb255(8cm)=(204,111,44) rgb255(8.999cm)=(204,111,44)}}
\newtheorem{claim}{Claim}[section]\newtheorem{lemma}[claim]{Lemma}\newtheorem{prop}[claim]{Computed proposition}\newtheorem{fact}[claim]{Published theorem}
\theoremstyle{definition}\newtheorem{defn}[claim]{Definition}\theoremstyle{remark}\newtheorem{rem}[claim]{Remark}
\newcommand{\W}{\mathcal W}\newcommand{\R}{\mathbb R}\newcommand{\C}{\mathbb C}\newcommand{\Sp}{\mathbb S^2}\newcommand{\Ps}{\Psi}\newcommand{\E}{\mathcal E}\DeclareMathOperator{\re}{Re}\DeclareMathOperator{\im}{Im}
% numbered asides ("What we did here"); the argument does not use them
\newcounter{did}\newcommand{\did}[2]{\par\addvspace{10pt plus 2pt}\refstepcounter{did}\noindent{\setlength{\fboxsep}{8pt}\fcolorbox{black!55}{black!4}{\parbox{\dimexpr\linewidth-2\fboxsep-2\fboxrule\relax}{\small\setlength{\parskip}{3pt}\textbf{What we did here \thedid: #1.}\enspace#2}}}\par\addvspace{10pt plus 2pt}}
\title[Turning a sphere inside out at $16\pi$]{Two arguments that a sphere can be turned inside out with Willmore energy at most $16\pi$}
\dedicatory{The argument, code and draft were produced by Claude, an AI.}
\date{1 January 2027. \textbf{Unreviewed draft.}}
\emergencystretch=3em\captionsetup[table]{skip=8pt}
% layout: more room around formulas, between lines, paragraphs and list items
\linespread{1.08}\setlength{\parskip}{4pt plus 1.5pt minus 1pt}\setlength{\jot}{7pt}\renewcommand{\arraystretch}{1.2}
\setlist{itemsep=4pt plus 1pt,topsep=6pt plus 2pt,parsep=2pt}
\makeatletter\def\@secnumfont{\bfseries}\def\section{\@startsection{section}{1}\z@{1.3\linespacing\@plus\linespacing}{.7\linespacing}{\normalfont\bfseries\centering}}
\g@addto@macro\normalsize{\setlength\abovedisplayskip{13pt plus 3pt minus 5pt}\setlength\belowdisplayskip{13pt plus 3pt minus 5pt}\setlength\abovedisplayshortskip{8pt plus 3pt minus 3pt}\setlength\belowdisplayshortskip{10pt plus 3pt minus 4pt}}\makeatother
\raggedbottom
\newcommand{\step}[1]{\par\addvspace{6pt}\noindent\textbf{#1}\enspace}
\newcommand{\need}[1]{\par\begingroup\dimen0=\pagegoal\advance\dimen0-\pagetotal\ifdim\dimen0<#1\relax\newpage\fi\endgroup}
\begin{document}
\begin{abstract}
We give two arguments for Kusner's $16\pi$ conjecture: there is a regular homotopy from the round sphere in $\R^3$ to the same sphere with reversed orientation (a sphere eversion) along which the Willmore energy $\int H^2\,dA$ never exceeds $16\pi$. The first argument is by hand and uses no computer. Its path starts at the inverted minimal surface of Bryant and Kusner with four planar ends and moves through minimal spheres with four ends. Ends that grow like catenoids are cut off and closed by touching round spheres, which lowers the energy below $16\pi$. The surface then degenerates to a chain of three catenoids between round spheres, and these are closed by explicit formulas. This argument shows that such an eversion exists. The second argument (Appendix \ref{formula}) is computer-assisted and gives one formula for a whole eversion, $F_s=\Ps+sU_1+s^2U_2+s^3U_3$, where $\Ps$ is a halfway surface with energy exactly $16\pi$ and $U_1,U_2,U_3$ are polynomial maps whose coefficients are small integers and simple fractions. That every $F_s$ is an immersion, and that the energy decreases strictly as $|s|$ grows, from $16\pi$ at $s=0$ to $4\pi$ at the round sphere, rests on a computation with rigorous error bounds. That no eversion stays below $16\pi$ was known, by theorems of Max and Banchoff and of Li and Yau. The proof assistant Lean has checked the second argument and the lower bound, including all the arithmetic, without further hypotheses; the reader has to judge its definitions (\S\ref{lean}). Of the first argument Lean has checked some steps only (\S\ref{h:remarks}). With the lower bound, either argument would show that the min-max value $\inf\sup\W$ over all eversions is exactly $16\pi$.
\textbf{Status:} both arguments, the programs and the checks were produced by AI systems. No mathematician has reviewed them, and the result should not be cited as proved.
\end{abstract}
\maketitle

\section{Introduction}
Smale \cite{SmaleImm} showed that the sphere can be turned inside out through immersions: there is a regular homotopy from the round sphere in $\R^3$ to the same sphere with reversed orientation, a \emph{sphere eversion}. For an immersion $f\colon\Sp\to\R^3$ with principal curvatures $\kappa_1,\kappa_2$, the Willmore energy, called bending energy in elasticity and biophysics, is
\[ \W(f)=\int_{\Sp}H^2\,dA,\qquad H=\tfrac12(\kappa_1+\kappa_2), \]
so round spheres have $\W=4\pi$, the least possible value. How large must $\W$ become during an eversion? In the terms of geometric analysis, the field to which this paper belongs, this is a min-max problem for the Willmore functional: to find
\[ \inf_{(f_t)}\ \sup_t\ \W(f_t), \]
where the infimum is over all eversions $(f_t)$.

Every eversion passes through a surface with a quadruple point, that is, a point of $\R^3$ with at least four distinct preimages (Max and Banchoff; see \cite{Hughes,Nowik}, and Appendix~\ref{kos} for what is needed beyond general position), and a closed immersed surface with a quadruple point has $\W\ge16\pi$ \cite{LY}. So the min-max value is at least $16\pi$, as Kusner noted \cite{Kusner95}. His idea, from the early 1980s, was an eversion through a critical sphere of energy $16\pi$ that descends to a round sphere on either side, so that $16\pi$ would also be enough \cite{Kusner95,FSKBHC,HKMB}. In print three statements go with this idea. The name ``$16\pi$ conjecture'' is used for the first, for the third, and for the second and third together.
\begin{itemize}
\item \emph{Existence.} There is an eversion with $\W\le16\pi$ throughout. This is the ``$16\pi$-Conjecture (Kusner, 1984)'' of \cite[\S1.6]{MBS}, and the subject of this paper.
\item \emph{Min-max value.} The infimum above equals $16\pi$. Rivi\`ere defines it for a class of paths of his own, calls it the cost of the sphere eversion and asks whether it is $16\pi$ \cite[Open Problem 3]{Riv}; see also \cite[Theorem H]{MR22}. The classes of paths differ from paper to paper (\S\ref{limits}).
\item \emph{Flow.} The Willmore flow that starts at a small perturbation of the halfway surface exists for all time and converges to a round sphere, so that two flow lines make up an eversion. This is Kusner's plan \cite{Kusner95}. Marques and Neves write that one would expect it \cite[\S4]{MNsurvey}, and in \cite{HKMB} it is this statement that ``is sometimes called the $16\pi$ conjecture''. The conjectures stated in \cite{Mic21} and in \cite[Conjecture II.3]{LMR} combine the second and the third statement: the min-max value is attained by a path whose two halves are flow lines of the Willmore flow from the inverted minimal surface, so that it equals $16\pi$. The numerical eversion of \cite{FSKBHC,Sul} follows Kusner's plan.
\end{itemize}
The first statement implies the second, for the eversions defined in \S\ref{defs}. Neither says anything about the third: the paths of this paper are not flow lines, and whether the flow converges remains open.

\begin{claim}[two arguments, both unreviewed]\label{main}
There is a sphere eversion along which the Willmore energy never exceeds $16\pi$.
\end{claim}
\begin{claim}[conditional on Claim \ref{main}]\label{sharp}
The least possible value of $\sup_t\W(f_t)$ over all eversions $(f_t)$ is exactly $16\pi$.
\end{claim}
In Claim \ref{sharp} the supremum is taken in $[0,\infty]$, because the energy can be unbounded along an eversion (\S\ref{defs}). The least value is attained, by the paths of both arguments, along which the supremum is a maximum.

\subsection*{Two arguments} We give two arguments for Claim \ref{main}. Neither uses the other, and they show different things.
\begin{itemize}
\item \emph{By hand} (\S\S\ref{h:plan}--\ref{h:remarks}). The path starts at an inverted minimal surface with four planar ends, moves through minimal spheres with four ends, closes the ends that grow by touching round spheres, and closes a chain of three catenoids by explicit formulas. No computer calculation is used. The argument shows that an eversion with $\W\le16\pi$ exists. It gives no formula for the whole path, its constants are ``large enough'' and ``small enough'', and the energy stays equal to $16\pi$ along a first stretch of the path. Lean has checked some of its steps (\S\ref{h:remarks}), not the argument as a whole.
\item \emph{By one formula} (Appendix \ref{formula}). The whole eversion is $F_s=\Ps+sU_1+s^2U_2+s^3U_3$ with explicit polynomial maps $U_1,U_2,U_3$. A computation with rigorous error bounds shows that every $F_s$ is an immersion and that the energy decreases strictly from $16\pi$ at $s=0$ to $4\pi$ at the round sphere, so that it equals $16\pi$ at the halfway surface only (Claim \ref{explicit}). The proof assistant Lean has checked this argument, including all the arithmetic.
\end{itemize}
Neither argument has been read by a mathematician. The lower bound (\S\ref{lower}), which gives Claim \ref{sharp} from Claim \ref{main}, rests on two published theorems, and Lean has checked proofs of them as well. Figure \ref{fig:map} shows how the parts of the paper fit together.

\begin{figure}[H]\centering
\begin{tikzpicture}[font=\footnotesize,b/.style={draw=black!50,rounded corners=2pt,fill=fa!35,align=center,inner sep=5pt},r/.style={b,fill=fa},>={Stealth[length=5pt]},node distance=7mm and 6mm]
\node[b,text width=3.5cm](h){\textbf{By hand} (\S\S\ref{h:plan}--\ref{h:remarks})\\minimal spheres with four ends, caps, a chain of catenoids; no computer; Lean has checked parts only};
\node[r,text width=3.5cm,right=of h](c){\textbf{Claim \ref{main}}\\An eversion that never needs more than $16\pi$};
\node[b,text width=3.5cm,right=of c](f){\textbf{By one formula} (Appendix \ref{formula})\\the energy falls from $16\pi$ to $4\pi$; computed with error bounds; checked by Lean};
\node[b,text width=3.5cm,below=of h](q){Every eversion has four sheets through one point at some time};
\node[b,text width=3.5cm,right=of q](l){Four sheets through one point cost at least $4\cdot4\pi$};
\node[r,text width=3.5cm,right=of l](d){\textbf{Claim \ref{sharp}}\\The least possible peak is exactly $16\pi$};
\draw[->](h)--(c);\draw[->](f)--(c);\draw[->](c)--(d);\draw[->](l)--(d);\draw[->](q)--(l);
\end{tikzpicture}
\caption{How the parts fit together. Each of the two boxes at the top is an argument for Claim \ref{main} (both unreviewed). The two at the bottom left are published theorems, and give the lower bound (\S\ref{lower}).\label{fig:map}}\end{figure}

For the second statement alone, less than Claim \ref{main} would do. Michelat and Rivi\`ere take the min-max value over the continuous paths of smooth immersions that join the two orientations of the round sphere \cite[Theorem H]{MR22}. According to \cite{Martino} and \cite{LMR}, that value is a multiple of $4\pi$; this rests on Rivi\`ere's min-max theory \cite{Riv} and on the classification of branched Willmore spheres \cite{MR22,Martino}. Since the value is at least $16\pi$, any such path with $\sup\W<20\pi$ would show that it equals $16\pi$. The first statement asks for more, a path whose maximum is $16\pi$ itself. Only for this does the argument by hand have to leave the value $16\pi$ without room to spare (Lemma \ref{h:caps}), and only for this are the sharp bounds of Proposition \ref{below} needed. We owe the remark to a literature search by ChatGPT (\S\ref{sources}); we compared the cited statements with the sources and did not check their proofs.

Figure \ref{fig:flip} shows the eversion \eqref{flip} of the second argument, and Figure \ref{fig:pass} shows it as a path over a mountain pass: two valleys at $4\pi$, one for each side of the sphere facing out, and between them a pass at $16\pi$.

\begin{figure}[H]\includegraphics[width=\textwidth]{flip.png}\\[-2pt]
{\footnotesize\noindent\foreach\t in {s=-\infty,-2,-\frac23,0,\frac23,2,\infty}{\makebox[.1428\textwidth]{$\t$}}}\\[10pt]
\begin{tikzpicture}\begin{axis}[width=.98\textwidth,height=5cm,xmin=-1,xmax=1,ymin=3,ymax=17.5,xlabel={parameter $s$ (drawn at $s/(1+|s|)$)},xtick={-1,-.6667,-.5,-.3333,0,.3333,.5,.6667,1},xticklabels={$-\infty$,$-2$,$-1$,$-\frac12$,$0$,$\frac12$,$1$,$2$,$\infty$},ytick={4,8,12,16},yticklabel={$\pgfmathprintnumber{\tick}\pi$},ylabel={Willmore energy $\W$}]
\addplot[thick,blue!70!black] table{flip.dat};\addplot[dashed,black!70,domain=-1:1]{16};\addplot[dashed,black!40,domain=-1:1]{4};\end{axis}\end{tikzpicture}
\caption{The eversion \eqref{flip} of the second argument (Appendix \ref{formula}). \emph{Top:} the surfaces $F_s$ at seven values of $s$, computed from the formula. One side is blue, the other orange. \emph{Middle:} the same surfaces with the front half cut away, so the inside shows. Each picture is scaled to fill its frame. \emph{Bottom:} the Willmore energy, from non-rigorous numerics (floating point, without error bounds) at $201$ values $s\ge0$. The computation with error bounds shows that $\W$ decreases for $s>0$. The curve for $s<0$ is the exact mirror image.}\label{fig:flip}\end{figure}





\subsection*{What is not new} The halfway surface, its energy, the lower bound, that it has Morse index one (the largest space of directions on which the second variation of $\W$ is negative has dimension one) \cite{HMB}, \cite[Corollary 3.7]{HKMB}, and a numerical eversion \cite{FSKBHC,Sul} were known. What the argument by hand takes from the literature is listed in \S\ref{h:remarks}.

\emph{The numerical eversion.} Francis, Sullivan, Kusner, Brakke, Hartman and Chappell \cite{FSKBHC,Sul} start from the same minimal surface, also compactified by an inversion, and use the same quarter turn, but another path: push off Kusner's surface in a direction of decreasing energy, follow the gradient descent of $\W$ to the round sphere, and repeat with a quarter turn. They \emph{computed} this with Brakke's Surface Evolver, on triangulated surfaces of between one and two thousand triangles \cite[\S3]{FSKBHC}; the same computation indicated Morse index one. We found no error bounds in it. The authors write: ``While we cannot yet construct this eversion theoretically, we can compute it numerically'' \cite[\S2]{FSKBHC}, and Sullivan notes that ``there's not enough theory'' to know in advance that the surface stays smooth \cite{Sul}.

\begin{figure}[H]\centering
\def\LS{5.2}% centimetres for one unit of the upper picture; its numbers are printed by figure-scripts/graphs/relief.py
\begin{tikzpicture}[x=\LS cm,y=\LS cm,font=\footnotesize,line cap=round,line join=round,sc/.style={black!60,line width=.4pt},lb/.style={black,inner sep=1.5pt}]
\node[anchor=south west,inner sep=0] at (-1.1122,-0.6946) {\includegraphics[width=\LS\dimexpr 2.2250cm\relax]{land3d.png}};
\draw[black!60,line width=.3pt] plot file{block.dat};
\draw[black,densely dashed,line width=.7pt] plot file{ridge.dat};
\draw[orange!85!red,line width=1.5pt] plot file{landpath.dat};
\fill (0.0000,0.2524) circle[radius=1.7pt];
\draw[black!70,line width=.3pt] (0.012,0.264)--(0.36,0.56) node[right,lb]{the pass, $16\pi$};
% height scale at the front left corner
\draw[sc] (-1.0818,-0.6746)--(-1.2163,0.0287);
\draw[sc] (-1.0818,-0.6746)--++(-2.5pt,0) node[left,lb]{$4\pi$};
\draw[sc] (-1.1126,-0.5138)--++(-2.5pt,0) node[left,lb]{$8\pi$};
\draw[sc] (-1.1451,-0.3435)--++(-2.5pt,0) node[left,lb]{$12\pi$};
\draw[sc] (-1.1797,-0.1630)--++(-2.5pt,0) node[left,lb]{$16\pi$};
\draw[sc] (-1.2163,0.0287)--++(-2.5pt,0) node[left,lb]{$20\pi$};
\node[above,lb] at (-1.235,0.07) {energy};
% s along the front edge
\draw[sc] (-1.0818,-0.6746)--++(0,-2.5pt) node[lb,anchor=north west,xshift=-2pt,align=left]{\strut$s=-\infty$\\round sphere};
\draw[sc] (-0.3494,-0.6746)--++(0,-2.5pt) node[below,lb]{\strut$-1$};
\draw[sc] (0.0000,-0.6746)--++(0,-2.5pt) node[below,lb,align=center]{\strut$s=0$\\halfway surface};
\draw[sc] (0.3494,-0.6746)--++(0,-2.5pt) node[below,lb]{\strut$1$};
\draw[sc] (1.0818,-0.6746)--++(0,-2.5pt) node[lb,anchor=north east,xshift=2pt,align=right]{\strut$s=\infty$\\round sphere, inside out};
% sideways along the right edge
\draw[sc] (1.0663,-0.5596)--++(2.5pt,0) node[right,lb]{$-\frac12$};
\draw[sc] (0.9631,-0.2337)--++(2.5pt,0) node[right,lb]{$0$};
\draw[sc] (0.8866,0.0968)--++(2.5pt,0) node[right,lb]{$\frac12$};
\node[right,lb] at (1.02,-0.02) {sideways};
% the same ground from above, below the front edge
\begin{scope}[x=1cm,y=1cm]
\begin{axis}[at={(-1.0818*\LS cm,-0.6746*\LS cm-1.3cm)},anchor=north west,scale only axis,width=2.1636*\LS cm,height=3.3cm,axis on top,xmin=-1,xmax=1,ymin=-.6,ymax=.6,
 xlabel={$s$},xtick={-1,-.323,0,.323,1},xticklabels={$-\infty$,$-1$,$0$,$1$,$\infty$},ytick={-.5,0,.5},yticklabels={$-\frac12$,$0$,$\frac12$},ylabel={sideways},
 colormap name=bands,point meta min=4,point meta max=22,colorbar,colorbar style={width=.2cm,ytick={4,10,16,22},yticklabel={$\pgfmathprintnumber{\tick}\pi$}}]
\addplot graphics[xmin=-1,xmax=1,ymin=-.6,ymax=.6]{top.png};
\addplot[densely dashed,black,line width=.7pt] coordinates{(0,-.6)(0,.6)};
\addplot[line width=1.5pt,orange!85!red] coordinates{(-1,0)(1,0)};\addplot[only marks,mark=*,mark size=1.7pt] coordinates{(0,0)};
\end{axis}
\end{scope}
\end{tikzpicture}
\caption{The eversion as a mountain pass. Height is the energy, $s$ runs along the eversion, and the sideways direction adds $u\,(0,|w|^2)$ to the surface, one direction out of infinitely many. The orange line is our path. It leaves one valley, the round sphere, climbs to the pass at $s=0$, and comes down into the other valley, the round sphere turned inside out. Along the dashed line, sideways at the pass, the energy does not go below $16\pi$ in this picture. \emph{Top:} seen from the front and a little from above, cut off at the front edge; the lines on the cut are $2\pi$ apart. \emph{Bottom:} the same ground seen from straight above. In both the colour changes every $2\pi$, and blue is below $16\pi$. Non-rigorous numerics.\label{fig:pass}}\end{figure}

\emph{The flow.} Whether the Willmore flow of a perturbed halfway surface exists for all time and converges to a round sphere is open \cite[\S1.6]{MBS}, \cite{HKMB}. By a theorem of Kuwert and Sch\"atzle, the flow of a sphere does converge to a round sphere once its energy is at most $8\pi$ \cite[Theorem 5.2]{KS04}. Lamm and Nguyen describe how it can fail above that: if the flow of a sphere with $\W\le16\pi$ that is not a critical point does not converge to a round sphere, then suitable rescalings of it converge to a catenoid, to Enneper's minimal surface or to a trinoid \cite[Theorem 1.6]{LN}. M\"ader-Baumdicker and Seidel show that every sphere with $4\pi<\W\le12\pi$ can be deformed, by a regular homotopy of strictly smaller energy, into a round sphere or into a surface of one exceptional class \cite[Theorem 1.2]{MBS}, and they have a partial result below $16\pi$ \cite[Proposition 2.10]{MBS}. They also show that if a sphere with $\W\le12\pi$ can be joined to a round sphere by a regular homotopy without triple points, then it can be joined to one by a regular homotopy whose energy does not exceed its own \cite[Proposition 1.11]{MBS}. They ask whether this remains true with $16\pi$ and quadruple points in place of $12\pi$ and triple points, and note that a positive answer would prove the conjecture \cite[Question 1.12]{MBS}.

\emph{This paper.} Neither of our two paths follows the gradient. The first is put together by hand from minimal surfaces, catenoids and round spheres. The second is one fixed formula. Its energy also falls from $s=0$ all the way to the round sphere (Figure \ref{fig:flip}); this is part of Claim \ref{explicit}.
What the two arguments would add, if they hold, is a proof that an eversion with maximal energy $16\pi$ exists, and for the second path rigorous bounds: every surface on an explicit path to the round sphere is an immersion, with energy at most $16\pi$, and below $16\pi$ except at the halfway surface. Three AI-run literature searches, the second by ChatGPT with $36$ sources and the third for the argument by hand, found no proof, disproof or rigorous computation of such a path. A negative search does not establish that none exists.

\emph{Two neighbouring results.} For the total absolute curvature the answer is different: for every $\varepsilon>0$ Ekholm constructs an eversion with $\int|K|\,dA<8\pi+\varepsilon$ throughout \cite[Theorem 1.1]{Ekholm}, and he contrasts this with the bound $16\pi$ for $\W$. A bound on $\int|K|\,dA$ gives none on $\W$, since $K$ can vanish where $H$ does not. Smale's theorem itself has been formalised in Lean by van Doorn, Massot and Nash \cite{vDMN}, through the $h$-principle. The theorem formalised there is the existence of an eversion, without a curvature or energy estimate, and the Lean files of this paper do not use it.\enlargethispage{2\baselineskip}

\subsection*{Field and borrowed methods} The question, the halfway surface and the answer belong to geometric analysis: the Willmore functional, its critical points, and a min-max problem over regular homotopies. The two arguments borrow from four other parts of mathematics.
\begin{itemize}
\item \emph{Topology of immersions.} That eversions exist \cite{SmaleImm}, and that each of them has a quadruple point \cite{Hughes,Nowik}. Our account of the second (Appendix~\ref{kos}) uses Stiefel--Whitney classes and a theorem of Koschorke on multiple points of immersions \cite{Kos}.
\item \emph{Minimal surfaces and complex analysis.} The halfway surface is the inversion of a minimal surface, which is the real part of a meromorphic null curve \cite{Bryant,Kusner89}. Its energy is a flux at infinity (\S\ref{half}). The argument by hand moves through such surfaces by their Weierstrass data, and uses how their ends grow (\S\ref{h:tools}).
\item \emph{Validated numerics.} The second argument is a computation in interval arithmetic with Taylor models \cite{Rump,MakBerz}, in which every rounding and truncation error is bounded (\S\ref{how}).
\item \emph{Formal verification.} The proof assistant Lean \cite{Lean} checks that computation, and proofs of the two theorems behind the lower bound (\S\ref{lean}).
\end{itemize}

\emph{Related appearances in other sciences.} The following are not steps of the argument. They are places where the same objects occur.
\begin{itemize}
\item \emph{Elasticity and cell membranes.} The integral of $H^2$ was proposed as the bending energy of elastic shells by Poisson and by Germain in the early nineteenth century \cite{MN}. Canham proposed an energy of this kind in 1970 to explain the biconcave shape of red blood cells, and $\W$ is one of the terms of Helfrich's energy of lipid bilayers (1973): for zero spontaneous curvature that energy is a multiple of $\W$ plus a topological constant \cite{MS}.
\item \emph{Nuclear physics.} In the Skyrme model, Houghton, Manton and Sutcliffe describe the tetrahedral Skyrmion of baryon number $3$ by the rational map
\[ R(z)=\frac{\sqrt3\,a\,z^2-1}{z\,(z^2-\sqrt3\,a)},\qquad a=\pm i \]
\cite[(3.6)]{HMS}. Up to a rotation of each of the two spheres, this is the Gauss map $q/p$ of the minimal surface $X$ of \S\ref{half}: for $a=-i$ and $\omega=e^{i\pi/4}$,
\[ R(z)=\omega^{-1}\,\frac{p(\omega z)}{q(\omega z)} \]
with $p,q$ as in \eqref{pq}, and the Wronskian of its numerator and denominator is a multiple of $D(\omega z)$, whose zeros are the vertices of a regular tetrahedron. We checked this identity by direct computation. The map is shared; the two energies are different ones.
\item \emph{Computer graphics.} The numerical eversion of \cite{Sul} was computed with Brakke's Surface Evolver and made into the computer-animated film \emph{The Optiverse}.
\end{itemize}

\par\vskip0pt plus 14\baselineskip\penalty-200\vskip0pt plus -14\baselineskip
\subsection*{What is argued by hand, what is computed, what is quoted}
\begin{center}\small\begin{tabular}{p{.35\textwidth}p{.18\textwidth}p{.40\textwidth}}\toprule Step&Where&Kind\\\midrule
\emph{First argument:} an eversion with $\W\le16\pi$ exists&\S\S\ref{h:plan}--\ref{h:remarks}&by hand, no computer; parts checked by Lean (\S\ref{h:remarks})\\
\emph{Second argument:} the halfway surface is an immersion with energy $16\pi$&\S\ref{half}&hand; also checked by Lean (\S\ref{lean})\\
\quad for $s>0$ the energy decreases and every surface is immersed&Prop.\ \ref{below}&\textbf{computed} with error bounds, checked by Lean's kernel\\
\quad the second half, and why it is an eversion&\S\ref{comp}, Lemma \ref{sym}&hand, exact algebra (the identity also checked by Lean)\\
Every eversion has a quadruple point&\S\ref{lower}&published (Max and Banchoff, Hughes, Nowik) for general position; the step to every path is written out in Appendix~\ref{kos}; also checked by Lean, by another argument\\
A quadruple point forces $\W\ge16\pi$&Thm.\ \ref{LYf}&published: Li and Yau; for spheres also checked by Lean (\S\ref{lean})\\\bottomrule\end{tabular}\end{center}
Four framed asides headed ``What we did here'', in Appendices \ref{formula} and \ref{numbers}, point out how the formula and the check were made smaller. Neither argument uses them. Nor do they use Appendices \ref{numbers} to \ref{kos}: where the numbers of the formula come from (Appendix~\ref{numbers}), checks of the second argument by other programs and readers (Appendix~\ref{other}), and a second proof that every eversion has a quadruple point (Appendix~\ref{kos}).

\section{Definitions}\label{defs}
Immersions are $C^\infty$ unless stated otherwise. A \emph{regular homotopy} is a path of immersions continuous in the $C^1$ topology. A point of $\R^3$ with at least $k$ distinct preimages under an immersion $f$ is a \emph{$k$-fold point} of $f$ (a double point for $k=2$, a quadruple point for $k=4$); we also say that $k$ sheets of $f$ pass through it. Along a regular homotopy $\W$ need not be bounded: it involves second derivatives, and the path is continuous only in $C^1$. Suprema of $\W$ along paths are therefore taken in the extended reals, in $[0,\infty]$.
\begin{defn}\label{defev} An \emph{eversion} is a regular homotopy from $\iota$ to $\iota\circ a$, or back, where $\iota\colon\Sp\to\R^3$ is the inclusion and $a(p)=-p$ is the antipodal map.\end{defn}

\section{The argument by hand: plan}\label{h:plan}
This section and the next seven give the first argument for Claim \ref{main}. No computer calculation is used in it. For another argument, by one explicit formula and a computation that the proof assistant Lean has checked, see Appendix \ref{formula}. Of the argument given here Lean has checked some steps only; \S\ref{h:remarks} lists them. Several AI readers have tried to break it; no mathematician has read it.

The regular homotopy built here is also continuous in $W^{2,2}$, so that $\W$ is continuous along it. We write $F$ for an immersion of $\Sp$ and $z$ for a complex coordinate on $\Sp=\C\cup\{\infty\}$.

Used without proof: calculus, residues, the Gauss--Bonnet theorem, and Smale's theorem that the orientation preserving diffeomorphisms of $\Sp$ are connected \cite{SmaleDiff}, which only serves to change parametrisations.

Minimal spheres with four ends cost exactly $16\pi$ when they are closed up at infinity, however they are bent. So we move through them until their ends grow.

\begin{center}\small
\begin{tabular}{@{}clll@{}}\toprule
Stage & Surface & $\W$ & Section\\\midrule
1 & inverted minimal surfaces with four planar ends & $16\pi$ & \ref{h:s1}\\
2 & two ends grow, and are capped & $<16\pi$ & \ref{h:s2}\\
3 & all four ends grow, and are capped & $<16\pi$ & \ref{h:s3}\\
4 & passage to a chain of three exact catenoids & $<16\pi$ & \ref{h:s4}\\
5 & the two outer catenoids close up & $\approx8\pi(1+\cos\varphi)$, from $16\pi$ to $8\pi$ & \ref{h:s4}\\
6 & the last neck closes up & $\approx4\pi+2\pi(1-\cos\vartheta)$, to $4\pi$ & \ref{h:s6}\\\bottomrule
\end{tabular}
\end{center}

\begin{figure}[H]
\begin{tikzpicture}\begin{axis}[width=.97\textwidth,height=4.9cm,xmin=0,xmax=6,ymin=3,ymax=17.5,xtick={.5,1.5,2.5,3.5,4.5,5.5},xticklabels={Stage 1,Stage 2,Stage 3,Stage 4,Stage 5,Stage 6},ytick={4,8,12,16},yticklabel={$\pgfmathprintnumber{\tick}\pi$},ylabel={$\W$},extra x ticks={1,2,3,4,5},extra x tick labels={},extra x tick style={grid=major,grid style={black!15}},xtick style={draw=none}]
\addplot[black!40,dashed] coordinates {(0,16)(6,16)};
\addplot[blue!60!black,very thick] table[x=x,y=W] {stages.dat};
\end{axis}\end{tikzpicture}\\[4pt]
\begin{tikzpicture}\begin{axis}[width=.97\textwidth,height=4.1cm,xmin=0,xmax=4,ymin=15.87,ymax=16.02,xtick={.5,1.5,2.5,3.5},xticklabels={Stage 1,Stage 2,Stage 3,Stage 4},ytick={15.9,15.95,16},yticklabels={$16\pi-\frac{\pi}{10}$,$16\pi-\frac{\pi}{20}$,$16\pi$},ylabel={$\W$, enlarged},extra x ticks={1,2,3},extra x tick labels={},extra x tick style={grid=major,grid style={black!15}},xtick style={draw=none},restrict x to domain=0:4]
\addplot[black!40,dashed] coordinates {(0,16)(4,16)};
\addplot[blue!60!black,very thick] table[x=x,y=W] {stages.dat};
\end{axis}\end{tikzpicture}
\caption{Half of the eversion, measured on computed surfaces ($M=8$, $\eta_0=\frac1{10}$, final $1-\beta^2=\frac1{2000}$). Below: Stages 1 to 4 enlarged. On the flat part in Stage 3 the inversion centre is moved away. The other half is the mirror image. This is a test and not part of the argument.}\label{h:fig:w}
\end{figure}

\section{Tools}\label{h:tools}
\step{Energy.} Put $\E(F)=\int(H^2-K)\,dA=\frac14\int(\kappa_1-\kappa_2)^2dA\ge0$.
\begin{itemize}
\item[(E1)] $\W=4\pi+\E$ for an immersed sphere.
\item[(E2)] The form $(H^2-K)\,dA$ is unchanged, point by point, by similarities, reflections and inversions. It vanishes on planes and round spheres. On a minimal surface $\E=-\int K\,dA$.
\item[(E3)] On the graph of a function $u$ with $|Du|\le1$, both $\E$ and $\int H^2$ are at most $C\int|D^2u|^2$.
\end{itemize}

\step{Weierstrass data.} Let $p,q$ be meromorphic on $\Sp$ (times $\sqrt{dz}$), and
\[\Phi=\bigl(p^2-q^2,\ i(p^2+q^2),\ 2pq\bigr)dz,\qquad X=\re\!\int\Phi .\]
With $P=\int p^2dz$ and $Q=\int q^2dz$ we have $\omega:=X_1+iX_2=\overline P-Q$. The map $X$ is an immersion where $(p,q)\ne(0,0)$, with unit normal
\[N=\frac{\bigl(2\re(q\bar p),\,2\im(q\bar p),\,|q|^2-|p|^2\bigr)}{|p|^2+|q|^2}.\]
The group $SU(2)$ acts on $(p,q)$ and rotates $X$. All our poles are simple: $(p,q)=u/\zeta+v+O(\zeta)$ with $u\ne0$.

\begin{lemma}[ends]\label{h:ends}
The residues of $\Phi$ at the pole are real if and only if $v=k\,(-\bar u_2,\bar u_1)$ with $k\in\R$. Then the end is a graph over the plane orthogonal to $N(\text{pole})$. Its height in the direction $N$ is
\[C_0\log|\omega-c|+d+\re\frac{\kappa}{\omega-c}+O\bigl(|\omega|^{-2}\bigr),\qquad C_0=2k|u|^2,\]
with derivatives, where $\omega$ is the complex coordinate in that plane.
\end{lemma}
\begin{proof}
Rotate so that $u=(0,B)$. The residues of $p^2-q^2$, $i(p^2+q^2)$, $2pq$ are $-2Bv_2$, $2iBv_2$, $2Bv_1$. They are real iff $v_2=0$ and $Bv_1\in\R$, that is, $v=k(-\bar B,0)$. Then $\omega=B^2/\zeta+c+O(\zeta)$, $N=e_3$ at the pole, and $X_3=2Bv_1\log|\zeta|+\dots=-2k|B|^2\log|\zeta|+\dots$.
\end{proof}
The end \emph{grows towards} $N$ if $C_0>0$ and \emph{towards} $-N$ if $C_0<0$. Its \emph{weight} is $w=|C_0|$. If $C_0=0$ the end is \emph{planar}.

\begin{lemma}[four ends cost $16\pi$ {\cite{Bryant,Kusner}}]\label{h:four}
If $X$ has $n$ simple ends with real residues, and $p,q$ have no common zero, then $\E(X)=4\pi(n-1)$. If all ends are planar and $c\notin X$, then $(X-c)/|X-c|^2$ extends to a smooth immersed sphere with $\W=4\pi n$.
\end{lemma}
\begin{proof}
After a rotation $p$ has a pole at every end. Since $p\sqrt{dz}$ has degree $-1$ on $\Sp$, $p$ has $n-1$ zeros, and $q\ne0$ there. So the Gauss map $p/q$ has degree $n-1$, and $-\int K$ is the area it covers. At a planar end $X=\re(A/\zeta)+$ real-analytic, with $A\cdot A=0$. So $|\zeta|^2(X-c)$ and $|\zeta|^2|X-c|^2$ are real-analytic, and the second is $\frac12|A|^2$ at $\zeta=0$. The inverted map is $2\re(A\bar\zeta)/|A|^2+O(|\zeta|^2)$, an immersion at $\zeta=0$. Now use (E2) and (E1).
\end{proof}

\step{The capped catenoid $K_\varphi$, $0<\varphi\le\frac\pi2$.} Take a catenoid with waist radius $a$. Cut it on both sides at the radius $a/\sin\varphi$, and close it there by the two spherical caps which touch it. At the distance $r$ from the axis the catenary has the slope $a/\sqrt{r^2-a^2}$, and a circle of radius $s$ has the slope $r/\sqrt{s^2-r^2}$. These agree iff $s=r^2/a$, so the caps have the radius $a/\sin^2\varphi$. The surface $K_\varphi$ is embedded, and $K_{\pi/2}$ is the round sphere of radius $a$. The Gauss map of the catenoid part omits two discs of angular radius $\varphi$. So, as in \cite[Definition 2.3]{MBS} (the touching caps are also in \cite[\S5]{MR14}),
\begin{equation}\label{h:K}\W(K_\varphi)=4\pi(1+\cos\varphi).\end{equation}

\begin{figure}[H]\begin{tikzpicture}
% generated profiles
\input{profiles.tex}
\end{tikzpicture}
\caption{Left: cross-sections of the capped catenoid $K_\varphi$ with a fixed waist. Right: the last neck. The cap (blue) slides along the catenoid (black) through the waist; $\vartheta$ is its polar angle. The grey line is the large sphere $S'$ to which the neck leads.}\label{h:fig:p}\end{figure}

\begin{lemma}[caps]\label{h:caps}
Let $X$ run through a family with simple ends and real residues, scaled so that $|u|=1$ and $(p,q)-u/\zeta$ is bounded by $C$ on a fixed disc around the pole. Let the end have the weight $0<w\le C$, and measure heights in the direction in which it grows. Choose a centre $c'$ with $|c'-c|\le C$ and a radius $\rho_1\ge M/w$, and write $\rho=|\omega-c'|$. On $\frac12\rho_1\le\rho\le\rho_1$ replace the height by that of the exact catenoid end with the same $w$ and $d$ and the axis $\rho=0$, with a cut-off on this ring. Replace the part $\rho>\rho_1$ by the spherical cap which touches this catenoid along $\rho=\rho_1$, on the side to which the end grows. If $M\ge M_0(C)$, then each capped end contributes the loss
\[\E(\mathrm{new})=\E(X)-\frac{\pi w^2}{\rho_1^2}\bigl(1+O(M^{-2})\bigr)<\E(X).\]
For several ends the losses add.
\end{lemma}
\begin{proof}
The constants below depend only on $C$, on the radius of the disc and on the cut-off, by Cauchy's estimates. For $M\ge M_0$ the part $\rho\ge\frac12\rho_1$ comes from this disc, and it lies outside the waist of the catenoid. For $\rho\ge\frac12\rho_1$ the height of $X$ is
\[w\log\rho+d+g,\qquad g=\re\frac{\kappa'}{\omega-c'}+r,\qquad|D^jr|\le C\rho^{-2-j},\]
with $\kappa'$ bounded. The catenoid has the same form with $\kappa'=0$ and a radial $r$ of size $w^3/\rho^2$. For a graph, the density of $\E$ is $\frac14\bigl((u_{xx}-u_{yy})^2+4u_{xy}^2\bigr)$ up to terms $O(|Du|^2|D^2u|^2)$. For $u=w\log\rho$ this is $w^2/\rho^4$, with the integral $\pi w^2/\rho_1^2$ over $\rho>\rho_1$. This part is removed, and the cap has $\E=0$. So the gain is $\pi w^2/\rho_1^2$. Divided by $w^2/\rho_1^2$, the errors are at most
\begin{itemize}
\item $0$ for the cross term of $w\log\rho$ with the term in $\kappa'$, also after a radial cut-off: the second function has angular frequency one, so the integral over every circle vanishes;
\item $C/(w\rho_1^2)=Cw/(w\rho_1)^2$ for the cross term of $w\log\rho$ with $r$;
\item $C/(w\rho_1)^2$ for the squares of $g$ and its derivatives;
\item $C\bigl(w^2/\rho_1^2+w^{-2}\rho_1^{-6}\bigr)$ for the terms of fourth order.
\end{itemize}
Since $w\rho_1\ge M$ and $w\le C$, each of them is at most $C'/M^2$. So the gain wins for every $w>0$, although it tends to $0$ with $w$.
\end{proof}
\begin{rem}[parametrisation]
On the cap put $\omega-c'=w\cosh(t)\,e^{i\theta}$ for $t\ge t_0$, where $\rho_1=w\cosh t_0$, and $s=\rho_1^2/w$. Send the point to distance $s/\cosh(2t_0-t)$ from the axis and height $s\tanh(t-2t_0)$ over the centre of the sphere. This is conformal in $(t,\theta)$, fits the catenoid in $C^{1,1}$, and is an immersion at the pole. The formula makes sense for every real $t_0$, also for $t_0\le0$, and depends continuously on it. We use it for all caps below: in Stage 5, $\cos\varphi=\tanh t_0$ with $t_0$ going down to $0$; in Stage 6, $\cos\vartheta=-\tanh t_0$ with $t_0$ going from large positive to large negative values.
\end{rem}
\begin{rem}[small weights]
Let $w\to0$ with $\rho_1=M/w$, and invert at a point which keeps a positive distance from the surfaces. We may take it on the axis $\rho=0$: the inversions at two points which differ by a horizontal vector $c'$ differ by the map $Y\mapsto(Y+|Y|^2c')/(1+2c'\cdot Y+|Y|^2|c'|^2)$, which is smooth near $0$ with the derivative $1$ at $0$. Let $\xi$ be the inverted coordinate in the plane of the end. Before capping, the inverted end is a graph which differs from that of the limit by $w|\xi|^2\log|\xi|$ and terms with small second derivatives. The cap changes it only for $|\xi|=O(w/M)$. So on the whole graph second derivatives differ from those of the limit by $O(w|\log(w/M)|+w/M)+o(1)\to0$. So the capped and inverted surfaces converge in $C^{1,1}$ to the inverted surface with a planar end. The maps converge as well. With the parametrisation above, the horizontal part of the inverted cap differs from $1/\overline{(\omega-c')}$, which is a smooth chart at the pole, by terms that are small in $C^1$ and have bounded second derivatives. As the cap lies over a disc that shrinks to a point, the maps converge in $C^1\cap W^{2,2}$.
\end{rem}

\step{Flat rings.} A map of a ring $\{r\le|\zeta|\le2r\}$ into $\R^3$ is \emph{$\delta$-flat} if, after a similarity of $\R^3$ and a change of variable $\zeta\mapsto\zeta/r$, $r/\zeta$ or a conjugate of these, it has the form $(g,h)\in\C\times\R$ with $\|g-\zeta\|_{C^{1,1}}\le c_0$ and $\|h-\mathrm{const}\|_{C^{1,1}}\le\delta$. Here $c_0$ is a small absolute constant. For a given similarity and change of variable these maps form a convex set of graphs, and $\E,\int H^2\le C\delta^2$ on them. By Cauchy's estimates, a ring of $X$ is $C\delta$-flat if on a slightly larger ring
\[q=q_0\zeta^{-1}(1+\text{small}),\ \ |p/q|\le\delta\qquad\text{or}\qquad p=p_0(1+\text{small}),\ \ |q/p|\le\delta .\]

\begin{lemma}[switching]\label{h:switch}
Let $F_0,F_1\colon\Sp\to\R^3$ be immersions, and let $\Sp$ be covered by finitely many \emph{cores} and by chains of dyadic \emph{rings}. Suppose that on each core, after one scaling and after translations which may differ, both maps are close to the same immersion in $C^1\cap W^{2,2}$. Suppose that on the $k$-th ring both are $\delta_k$-flat with the same similarity, up to a translation, and the same change of variable. Then all $F_t=(1-t)F_0+tF_1$ are immersions, and
\[\W(F_t)\le\W(F_0)+o(1)+C\textstyle\sum_k\delta_k^2 .\]
\end{lemma}
\begin{proof}
$\E$ is continuous on the cores, at most $C\delta_k^2$ on the rings, and $\ge0$. Use (E1).
\end{proof}
In each use below $\delta_k$ is the sum of two geometric series. So $\sum\delta_k^2$ is small as soon as the largest $\delta_k$ is.

\step{Parametrisations.} If $\chi_t$ is a path of diffeomorphisms of $\Sp$, then $\W(F\circ\chi_t)$ is constant. By Smale's theorem any two parametrisations of one surface with the same orientation are joined in this way. (If they differ by a diffeomorphism of class $C^{1,1}$, smooth it first, as at the end of \S\ref{h:s6}. This costs a little energy, and we do it only where $\W<16\pi$.) So we may change the parametrisation at any time, and below we only say which surface we mean.

\section{Stage 1: four planar ends, exactly \texorpdfstring{$16\pi$}{16 pi}}\label{h:s1}
Let
\[p_0=\frac{\sqrt3z^2+1}D,\qquad q_0=\frac{z(z^2-\sqrt3)}D,\qquad D=z^4+2\sqrt3z^2-1 .\]
By differentiation
\[\int p_0^2=-\frac zD,\qquad\int q_0^2=-\frac{z^3}D,\qquad\int2p_0q_0=\frac{z^4+1}{2D}.\]
So for $s>0$ and $\psi\in\R$ the data $e^{i\psi/2}(\sqrt s\,p_0,q_0)$ define a surface $X^{s,\psi}$ with four planar ends. It is an immersion, as $p_0$ and $q_0$ have no common zero.

\step{The halfway surface.} Let $s=1$, $\psi=\frac\pi2$ and $\sigma(z)=i/\bar z$. Then $D\circ\sigma=-\overline D/\bar z^4$, and the formulas give $X_3\circ\sigma=X_3$ and $\omega\circ\sigma=i\omega$. So $X\circ\sigma=RX$, where $R$ is a quarter turn about the $x_3$-axis. The inversion at a point $c$ of this axis commutes with $R$. Hence the inverted surface $\Psi$ satisfies $\Psi\circ\sigma=R\Psi$. As $\sigma$ reverses the orientation of $\Sp$ and $R$ keeps that of $\R^3$, the map
\[F\mapsto R^{-1}\circ F\circ\sigma\]
fixes $\Psi$, keeps $\W$, and turns a path from $\Psi$ to a round sphere into a path from $\Psi$ to that round sphere with the opposite orientation. \emph{It remains to connect $\Psi$ with a round sphere at $\W\le16\pi$.}

\step{Where the surfaces meet the axis.} On the axis $\omega=0$, that is, $e^{i\psi}z^3/D$ is the conjugate of $e^{i\psi}sz/D$. Comparing moduli gives $z=0$, $z=\infty$ or $|z|^2=s$, and comparing arguments gives the condition on $\mu$ below. So $X^{s,\psi}$ meets the $x_3$-axis at $z=0$ and $z=\infty$, at the heights $\mp\frac12\sqrt s\cos\psi$, and at those points $z=\sqrt s\,e^{i\varphi}$ for which $\mu:=De^{-2i\varphi}e^{-i\psi}$ is real. There the height is
\[\frac{\sqrt s\,(s^2+1)\cos2\varphi}{2\mu},\qquad\text{and}\qquad\mu e^{i\psi}=(s^2-1)\cos2\varphi+2\sqrt3\,s+i(s^2+1)\sin2\varphi .\]
Let $y_0=2-\sqrt3\le s\le1$. Then $1-s^2\le2\sqrt3\,s$, so the real part is $\ge0$. For $0\le\psi<\frac\pi2$ this gives $\mu>0$. A negative height needs $\cos2\varphi<0$, hence $\mu\ge2\sqrt3\,s$, and the height is at least $-(1+s^2)/(4\sqrt3\sqrt s)>-\frac12$. For $s=1$, $\psi=\frac\pi2$ the real part is $2\sqrt3\ne0$, so there is no such point. \emph{The axis below $-\frac12$ is free.}

\step{Path.} First $s=1$, and $\psi$ goes from $\frac\pi2$ to a value $\psi_1\in(0,\frac\pi2)$, chosen in \S\ref{h:s2}. Then $\psi=\psi_1$, and $s$ goes from $1$ to $y_0$. Invert at a fixed point $c$ of the axis, at height $\le-1$. By Lemma \ref{h:four}, $\W=16\pi$.

\section{Stage 2: two ends grow}\label{h:s2}
For complex $y$ with $0<|y|<\frac12$ let $T=1+y^2$ and
\[p=\frac y{z^2-y^2}+\frac{4y}T\,\frac1{z^2+1},\qquad q=-\frac z{z^2-y^2}+\frac4T\,\frac z{z^2+1}.\]

\step{Immersed.} A common zero $z\ne0,\infty$ of $a/(z^2-y^2)+b/(z^2+1)$ and $z\bigl(c/(z^2-y^2)+d/(z^2+1)\bigr)$ forces $ad=bc$. Here $ad-bc=8y/T\neq0$. At $z=0$ we have $p=(3y^2-1)/(yT)\ne0$, and at infinity $q\sim\frac{3-y^2}T\,z^{-1}$.

\step{Ends.} At $\pm i$ the regular part $v$ vanishes: planar ends. At $z=y$ we have $u=(\frac12,-\frac12)$ and $v=-\frac12w_y(1,1)$, where
\[w_y=\frac{T^2-16y^2}{2yT^2},\]
and the residue of $\Phi$ is $(-w_y,0,0)$. For $w_y\neq0$ let $m$ be the unit number with $m\,w_y>0$, and $X_y=\re\int m\Phi$, with $X_3(\infty)=0$. Now all residues are real. The ends $\pm y$ have the weight $|w_y|$ and normals along the $x_1$-axis, and they grow towards $\pm e_1$, which is $-N$:
\begin{equation}\label{h:X1}X_1=\re\Bigl(\frac{8m}T\,\frac z{z^2+1}\Bigr)+|w_y|\log\Bigl|\frac{z+y}{z-y}\Bigr|.\end{equation}
At $y=y_0=2-\sqrt3$ we have $w_y=0$, and after $z\mapsto z/\sqrt{y_0}$ the data are $(\sqrt{y_0}\,p_0,q_0)$ up to a factor. To first order $w_y$ is a negative multiple of $y-y_0$. So as $y\to y_0$ from a fixed direction, $m$ tends to a limit $e^{i\psi}$, and $X_y$ tends to $X^{y_0,\psi}$, up to a scale and a shift along the axis. We carry $c$ along with them.

\step{Path.} Fix $0<\eta_0<\frac12$, and let $y$ run along the segment from $y_0$ to $i\eta_0$. It leaves $y_0$ in the direction $i\eta_0-y_0$, so
\[\psi_1=\arctan(\eta_0/y_0)\in(0,\tfrac\pi2).\]
On the rest of the segment $w_y\ne0$. At its end $m=i$.

\step{Caps.} Cap the ends $\pm y$ by Lemma \ref{h:caps}, with $c'=c_{\pm y}$ (the constant $c$ of Lemma \ref{h:ends}). Lengths at these ends are measured in the unit $|u|^2/|y|$, and $\rho_1=M/w$ in this unit. In the coordinate $z/y$ the other three poles keep a distance $\ge1$ from the pole, and $T$ stays away from $0$. So one constant $C$ serves for the whole segment. We have to see that the surfaces miss the inversion centre. In a small disc around the pole $y$ we have $X_1>0$: near $y=y_0$ the first term of \eqref{h:X1} is close to $\cos\psi_1/(2y_0)>0$ and the second is $\ge0$; away from $y_0$ the number $|w_y|$ is bounded below, and the second term wins. By the half turn $z\mapsto-z$ about the $x_3$-axis, $X_1<0$ near $-y$. For large $M$ the same holds on the ring where the surface is changed. A cap lies beyond the plane of its touching circle, in the direction in which the end grows. So these parts and their caps do not meet the axis. At the planar ends $\pm i$ we have $N_3=(1-|y|^2)/(1+|y|^2)\ge\frac35$, so near these ends the surfaces meet the axis only at bounded heights, and the planes of these ends cross it at bounded heights. Hence we can choose $c$ on the axis, once and for all, below all planes of the ends $\pm i$ and below all points where the surfaces of Stage 2 meet the axis, at height $\le-1$ in the scale of Stage 1. By Lemma \ref{h:caps},
\[\W<16\pi\qquad\text{for }y\ne y_0 .\]

\section{Stage 3: all four ends grow}\label{h:s3}
At $y=i\eta$ put $z=i\zeta$. Then all four poles are real. Since $dz=i\,d\zeta$ and $m=i$, the data of Stage 2 become $-i$ times the following ones at $\beta=0$, with $m\,\Phi_zdz=\Phi_\zeta d\zeta$: the surface is the same. For $0<\eta<1$ and $0\le\beta<1$ let $S=1-\eta^2$ and
\[p=\frac\eta{\zeta^2-\eta^2}+\frac b{\zeta^2-1},\qquad q=-\frac{\sigma\zeta}{\zeta^2-\eta^2}+\frac{e\,\zeta}{\zeta^2-1},\]
\[b=\frac{4(\eta+\beta\sigma)}{S(1-\beta^2)},\qquad e=\frac{4(\sigma+\beta\eta)}{S(1-\beta^2)},\]
where $\sigma\ge1$ is the solution of
\begin{equation}\label{h:sig}\sigma-\frac1\sigma=\frac{\beta SY}{\eta(1+Y)},\qquad Y=\frac{16\eta^2}{S^2(1-\beta^2)}.\end{equation}
For $\beta=0$ this is $\sigma=1$, $b=4\eta/S$, $e=4/S$, the surface of Stage 2 at $y=i\eta$.

\step{Ends at $\pm1$.} At $\zeta=1$,
\[u=\tfrac12(b,e),\qquad v=\Bigl(-\frac b4+\frac\eta S,\ \frac e4-\frac\sigma S\Bigr)=\frac\beta2\Bigl(-\frac e2,\frac b2\Bigr),\]
because $b-\beta e=4\eta/S$ and $e-\beta b=4\sigma/S$. So $k=\beta/2\ge0$.

\step{Ends at $\pm\eta$.} At $\zeta=\eta$,
\[u=\tfrac12(1,-\sigma),\qquad v=\Bigl(-\frac1{4\eta}-\frac bS,\ -\frac\sigma{4\eta}-\frac{\eta e}S\Bigr).\]
Here $u\cdot v=0$, because this says
\[\sigma^2-1=\frac{4\eta}S(b-\eta\sigma e)=\frac Y\eta\bigl(\eta(1-\sigma^2)+\beta\sigma S\bigr),\]
which is \eqref{h:sig}. So $v=k(\frac\sigma2,\frac12)$ with $k=-\frac2\sigma\bigl(\frac1{4\eta}+\frac bS\bigr)<0$.

The poles $-1,-\eta$ follow from $p(-\zeta)=p(\zeta)$, $q(-\zeta)=-q(\zeta)$. By Lemma \ref{h:ends} all residues are real, and
\begin{equation}\label{h:signs}\text{the ends }\pm\eta\text{ grow towards }-N;\quad\text{for }\beta>0\text{ the ends }\pm1\text{ grow towards }+N.\end{equation}

\step{Immersed.} $\sigma,b,e>0$. A common zero $\zeta\ne0,\infty$ would give $\eta e+b\sigma=0$. At $0$ we have $p=-1/\eta-b<0$. At infinity $q\sim(e-\sigma)\zeta^{-1}$, and $e\ge4\sigma$.

\step{Path.} Let $\beta$ grow from $0$ towards $1$, with
\[\delta:=1-\beta^2,\qquad\eta=\eta_0\delta^2 .\]
Then $Y=16\eta_0^2\delta^3/S^2$, and $\sigma,\delta b,\delta e$ and $1/\sigma$ stay bounded. As $\beta\to1$,
\begin{equation}\label{h:lim}\eta\to0,\quad\eta/\delta\to0,\quad\sigma\to1,\quad\delta b\to4,\quad\delta e\to4 .\end{equation}

\step{Caps.} Measure lengths at $\pm\eta$ in the unit $|u|^2/\eta$, with the coordinate $\zeta/\eta$, and at $\pm1$ in the unit $|u|^2$. In these units the weights are
\[\alpha=2\eta|k|=\frac{1+4\eta b/S}\sigma\quad\text{at }\pm\eta,\qquad\beta\quad\text{at }\pm1 .\]
Lemma \ref{h:caps} applies with one constant $C$, and so with one $M$, to the whole path up to its end. At $\pm\eta$ this is seen in the coordinate $x=\zeta/\eta$, where
\[\eta\,p=\frac1{x^2-1}+\frac{\eta b}{\eta^2x^2-1},\qquad\eta\,q=-\frac{\sigma x}{x^2-1}+\frac{\eta^2e\,x}{\eta^2x^2-1},\]
and $\sigma,1/\sigma,\eta b,\eta e$ are bounded. At $\pm1$ we divide $p,q$ by $|u|$. Here $|u|\ge2$, and $b/|u|,e/|u|\le2$, while the other three poles keep a fixed distance. Also $\alpha\ge1/\sigma$ is bounded below. As $\beta\to1$ the scaled data converge to those of catenoids (\S\ref{h:s4}), and $\alpha\to1$. Cap all growing ends at $\rho_1=M/\alpha$ and $\rho_1=M/\beta$, around the centres
\[c'=c-\beta\kappa/C_0 .\]
This is a bounded change. Indeed $|C_0|\ge1/\sigma$ at $\pm\eta$, and at $\pm1$ we have $C_0=\beta$, so that $c'=c-\kappa$. At $\beta=0$ the surfaces are those at the end of Stage 2. Moving the centre from $c$ to $c'$ changes $\kappa$ to $\kappa-C_0(c-c')=(1-\beta)\kappa$. So for $\beta\to1$ the term in $1/\omega$ disappears; for a catenoid this means that the centre becomes its axis. We get $\W\le16\pi-g_0$ on Stage 3, with $g_0>0$ depending only on $M$ and $\eta_0$.

\step{Leaving the inversion centre.} For small $\beta$ the surfaces still miss the axis from $c$ downwards. Indeed, at the ends $\pm1$ we have $N_3>0$, because $e>b$, and the end and its cap lie above, in the direction $N$, a plane which is above $c$. The capped ends $\pm\eta$ are compact and change continuously, so they stay away from the axis. The rest is compact and converges as $\beta\to0$. For such a small $\beta>0$ stop, and move $c$ to $-\infty$ along the axis. The inverted surfaces, scaled, tend to the mirror image of the capped surface itself, which is compact. From here on we work with this compact surface, without inversion, and drop the reflection: it changes neither $\W$ nor anything that follows.

\need{9\baselineskip}
\section{Stages 4 and 5: the chain of catenoids}\label{h:s4}
As $\beta\to1$ the data have three limits.
\begin{itemize}
\item $\zeta=\eta x$: $\ \eta\,(p,q)\to\dfrac{(1,-x)}{x^2-1}$, a catenoid $K$ with the ends $x=\pm1$. The point $x=\infty$ lies on its waist.
\item $\zeta=\frac14\delta s$: $\ \frac14\delta\,(p,q)\to(-1,-1/s)$, a catenoid $L$ with the ends $s=0$ and $s=\infty$.
\item $\zeta$ fixed: $\ \frac14\delta\,(p,q)\to\dfrac{(1,\zeta)}{\zeta^2-1}$, a catenoid $K'$ with the ends $\zeta=\pm1$. The point $\zeta=0$ lies on its waist.
\end{itemize}
Their waists have sizes comparable to $1/\eta$, $1/\delta$ and $1/\delta^2$. So $L$ is much smaller than $K$ and $K'$.

\step{Rings.} For $R\eta\le|\zeta|\le\delta/R$ we have $q=-\zeta^{-1}(1+\text{small})$ and $|p/q|\le C(\eta/|\zeta|+|\zeta|/\delta)$. For $R\delta\le|\zeta|\le1/R$ we have $p=-b(1+\text{small})$ and $|q/p|\le C(\delta/|\zeta|+|\zeta|)$. So the rings between the three cores are flat, with $\sum\delta_k^2\le C/R^2$.

\step{Stage 4: the switch.} By the choice of the centres $c'$, the capped ends of the limits $K$ and $K'$ are exactly those of the capped catenoids $K_{\varphi_0}$ and $K'_{\varphi_0}$ with $\sin\varphi_0=1/M$. Let $J$ be the surface made of the exact pieces $K_{\varphi_0}$, $L$, $K'_{\varphi_0}$ in the coordinates above, joined by cut-offs on one ring at $|\zeta|\approx\sqrt{\eta\delta}$ and one at $|\zeta|\approx\sqrt\delta$. We check the conditions of Lemma \ref{h:switch}. The cores are $|\zeta|\le R\eta$, $\ \delta/R\le|\zeta|\le R\delta$ and $|\zeta|\ge1/R$. For fixed $M$ and $R$ the scaled data converge smoothly on them away from the poles. At the poles $w,d,c'$ and $\rho_1$ converge, so by the formula for the caps the capped maps converge in $C^1\cap W^{2,2}$. The rings were treated above. So the capped four-ended surface can be switched to $J$ with
\[\W\le16\pi-g_0+C/R^2+o(1)<16\pi .\]
The constants are chosen in this order: $\eta_0$, then $c$ and $M$, then the small $\beta$ at which $c$ is moved away, then $R$, and last the final $\beta$ close to $1$.

\step{Stage 5: the outer catenoids close.} Let $\varphi$ go from $\varphi_0$ to $\frac\pi2$ in $K_\varphi$ and $K'_\varphi$ at the same time, with fixed waist circles. We use the coordinates $t+i\theta=\log\frac{x+1}{x-1}$ on $K$, the same with $\zeta$ on $K'$, and the formula for the caps. At the waist point where $L$ is attached the differential of $K_\varphi$ is then $a$ times a fixed isometry for every $\varphi$, with $a$ the waist radius, and the second derivatives near this point are at most $Ca$. So the joining rings stay flat, uniformly in $\varphi$. Now $\E$ is at most $4\pi\cos\varphi$ on $K_\varphi$ and on $K'_\varphi$, and $4\pi$ on $L$. So
\[\W\le8\pi(1+\cos\varphi)+\text{small}.\]
At the start this is below $16\pi$, since $\varphi_0$ was fixed before the small terms. (A check: as $\beta\to1$ the four caps save $4\pi/M^2$ by Lemma \ref{h:caps}, up to $O(M^{-4})$, and $16\pi-8\pi(1+\cos\varphi_0)$ is the same, as $\sin\varphi_0=1/M$.) At $\varphi=\frac\pi2$ the surfaces $K$ and $K'$ have become round spheres $S$ and $S'$, joined by the tiny neck $L$, and $\W$ is about $8\pi$.

\section{Stage 6: the last neck}\label{h:s6}
\step{On which side are the spheres?} This is the decisive point, and a few heights settle it. In the scaled limits of \S\ref{h:s4},
\[X_3=\re\frac1{x^2-1}\ \text{ on }K,\qquad X_3=-\re\frac1{\zeta^2-1}\ \text{ on }K',\qquad X_3=2\log|s|\ \text{ on }L .\]
\begin{itemize}
\item On $K$ the height is $0$ at the neck point $x=\infty$ and $-1$ at the opposite point $x=0$ of the waist.
\item On $K'$ it is $1$ at the neck point $\zeta=0$ and $0$ at the opposite point $\zeta=\infty$.
\item On $L$ the end $s=0$, which leads to $S$, goes down. The end $s=\infty$, which leads to $S'$, goes up.
\end{itemize}
So both spheres hang below the neck. \emph{$S$ lies on the side to which its end of $L$ grows, and $S'$ does not.} This does not depend on the choice of $N$. One good side is all we need.

The reason behind this is \eqref{h:signs}. The ends of $K$ and $K'$ grow towards opposite sides of the surface, so the caps, and with them the spheres, lie on opposite sides of the surface. Along $L$ the normal turns over. So the two spheres lie on the same side in space, and exactly one of them is good. The signs \eqref{h:signs} can be checked in a second way. The flux formula says $\sum C_0N=0$ over the four ends, and $N_3>0$ at all of them for $\beta>0$. So the two pairs must have opposite signs.

With one good side \cite{MBS} shrinks the sphere $S$ until $\W<8\pi$, and then uses a theorem of Kuwert and Sch\"atzle \cite{KS04}. Here a formula takes the place of that theorem. If both were on the wrong side, this stage would fail: such spheres belong to the family $\mathcal J$ of \cite{MBS}, which cannot be joined to a round sphere at or below $12\pi$ \cite[Corollary 1.3]{MBS}.

\step{Closing the neck.} Scale so that $S'$ has radius $1$. Let $a$ be the waist radius of $L$. It is as small as we like, also compared with the radius $r$ of $S$, because the final $\beta$ was chosen last. Switch, by Lemma \ref{h:switch}, the sphere $S$ with its end of $L$ to the exact touching form: a spherical cap with the polar angle $\vartheta$, measured from the pole away from the neck, which touches the catenoid at the radius $a/\sin\vartheta$ and has the radius $a/\sin^2\vartheta$. At first this radius is $r$, and $\vartheta$ is close to $\pi$. The surface need not be embedded. In fact $r\approx1/(16\eta_0)$, so for $\eta_0<\frac1{16}$ the sphere $S$ is larger than $S'$, and the two cross in a circle around the neck. This does no harm.

Let $\vartheta$ decrease (Figure \ref{h:fig:p}, right). At $\vartheta=\frac\pi2$ the cap is a half sphere on the waist circle. For $\vartheta<\frac\pi2$ it touches the \emph{other} half of the catenoid, the one that leads to $S'$: it is a shallow bowl with the slope $\tan\vartheta$ at its edge, which is the slope of the catenoid at the radius $a/\sin\vartheta$. Stop at $\vartheta=a^{1/3}$. Then the edge is at a radius of about $a^{2/3}$. This is much smaller than $\sqrt a$, where $L$ is joined to $S'$, so that joining was never touched. We have $H=0$ on the catenoid and $\int H^2=2\pi(1-\cos\vartheta)$ on the cap. So
\begin{equation}\label{h:last}\W\le4\pi+2\pi(1-\cos\vartheta)+\text{small}.\end{equation}
At the end the surface is $S'$ with a small disc replaced by the graph of a function $u$ over its tangent plane, with $|Du|\le Ca^{1/3}$ and $\int|D^2u|^2\le Ca^{2/3}$. Linear interpolation leads to the round sphere $S'$, with $\W\le4\pi+\text{small}$ by (E1) and (E3).

\step{Smoothing, and the end.} The surfaces with caps are $C^{1,1}$: their curvature jumps along circles. The path $F_t\colon\Sp\to\R^3$ is continuous in $C^1\cap W^{2,2}$. Replace $F_t$ by $e^{\varepsilon(t)\Delta}F_t$, the heat flow on $\Sp$ for a short time. Here $\varepsilon$ is continuous, zero on Stage 1, and positive afterwards. It is so small that the maps stay immersions and $\W$ changes by less than half of $16\pi-\W(F_t)$. At the last surface write $F_1=S'\circ\chi$ with a diffeomorphism $\chi$ of $\Sp$ of class $C^{1,1}$. Put $\chi_\tau=e^{\tau\Delta}\chi/|e^{\tau\Delta}\chi|$ for a small $\tau>0$. The smooth maps $e^{\varepsilon\Delta}F_1$ and $S'\circ\chi_\tau$ are both $C^1\cap W^{2,2}$-close to $S'\circ\chi$. So linear interpolation joins them with $\W\le4\pi+$ small, and the second one is a round sphere. By Smale's theorem the smooth diffeomorphism $\chi_\tau$ can be joined to the identity or to a reflection, at $\W=4\pi$.

Together with the image of this path under $F\mapsto R^{-1}\circ F\circ\sigma$ (\S\ref{h:s1}) this is the eversion of Claim \ref{main}. Its two ends are round spheres, parametrised with opposite orientations. Each end can be moved to the unit sphere by a path of similarities that keep the orientation, at $\W=4\pi$. By changes of parametrisation (\S\ref{h:tools}) the ends then become the inclusion $\iota$ and $\iota\circ a$, as in Definition \ref{defev}. \qed

\section{Remarks on the argument by hand}\label{h:remarks}
\step{What is new and what is not.} Capping a growing end by a touching sphere to lower the energy, shrinking that sphere, formula \eqref{h:K}, and the distinction between good and wrong sides are due to M\"ader-Baumdicker and Seidel \cite{MBS}; the touching cap is also in M\"uller and R\"oger \cite{MR14}. Hirsch and M\"ader-Baumdicker \cite{HMB} lower $\W$ to second order at the halfway surface by a variation built from Jacobi fields which grow logarithmically at the ends. The surfaces of Stage 1 belong to the family of Bryant \cite{Bryant} and of Kusner and Schmitt \cite[\S18]{KSch}. Minimal spheres with four growing ends were studied by Kato, Umehara and Yamada \cite{KUY}, and their degenerations by Kato and Nomura \cite{KN}. We did not find the following elsewhere: the path of Stages 2 and 3, Lemma \ref{h:caps} uniformly for small weights, closing a neck by moving the cap through the waist, and the use for an eversion. That $\W\le16\pi$ is possible is Kusner's conjecture of 1984; \cite{MBS} states it, and as open. So a mistake should be expected until an expert has read this.

\step{Why it works.} Every eversion has a moment at which four sheets meet in a point, and then $\W\ge16\pi$ (Theorems \ref{MBpub} and \ref{LYf}). So no eversion can stay below $16\pi$. Here the path leaves the value $16\pi$ when two ends begin to grow. The two pairs of ends grow towards \emph{opposite} sides of the surface, and this alone gives a good side in Stage 6. With equal signs one can end in the family $\mathcal J$.

\step{Tests.} The whole path was computed for $M=8$, $\eta_0=\frac1{10}$, $\delta\ge\frac1{2000}$, as 334 closed surfaces (ordinary floating point, nothing between the surfaces). All have $\int K\,dA=4\pi$ to six digits. $\W$ is $16\pi$ on Stage 1 and below $16\pi$ afterwards (Figure \ref{h:fig:w}). The constant $M$ must really be large: for $M=5$ the energy first rises above $16\pi$.

\step{What Lean has checked.} Not the argument as a whole, but some of its steps. At the time of writing Lean's kernel and a second checker accept proofs of the following, with the three standard axioms and no further hypothesis.
\begin{itemize}
\item Lemma \ref{h:ends}, in this form: if $v=k\,(-\bar u_2,\bar u_1)$, then near the pole $a$ the height in the direction $N$ is $-2k|u|^2\log|z-a|$ plus a bounded function, and the sign of $k$ decides the side to which the end grows.
\item Stage 3 (\S\ref{h:s3}): the number $\sigma$ of \eqref{h:sig} exists, the data $p,q$ have no common zero and have real residues, a surface with these data exists away from the poles, and the signs \eqref{h:signs} hold.
\item \S\ref{h:s4}: the three limits of the scaled data as $\beta\to1$, at each point.
\item \S\ref{h:s6}: the three heights, so that $S$ lies on the side to which its end of $L$ grows and $S'$ does not.
\item Lemma \ref{h:caps} for a single end, under the hypothesis from which its proof starts: the end is the graph of $w\log\rho+d$ plus an odd term and a smaller remainder, with bounds on the derivatives up to second order. Then the capped end has less energy, with an explicit constant $M_0(C)$. Also that the touching cap meets the catenoid to first order and lies on a round sphere, and that $\E$ vanishes on a piece of a round sphere.
\end{itemize}
Not checked: that the ends of Stages 2 and 3 have the form assumed in the last item (in the text this is Cauchy's estimates), Lemmas \ref{h:four} and \ref{h:switch}, the formulas of Stages 1 and 2, the uniform passage to the chain in Stage 4, the energies of the capped catenoids and of the last neck, and the assembly into one path. No mistake was found in the steps that were formalised. The files are described in Appendix \ref{code}.

\step{Where to look first.} The place where Stage 2 leaves $16\pi$. Only there the argument has no room to spare, and all rests on Lemma \ref{h:caps} with its uniform constant. Then the heights at the start of \S\ref{h:s6}: if they are right, the last neck can be closed. Then the single capped surface at the final $\beta$, which must have $\W<16\pi$ and be close to the chain $J$.

\step{Limits.} The argument shows that a path exists. Its constants are ``large enough'' and ``small enough'', and $\W$ stays equal to $16\pi$ during Stage 1. The eversion $F_s=\Ps+sU_1+s^2U_2+s^3U_3$ of Appendix \ref{formula} is one formula, and its energy is equal to $16\pi$ only at $s=0$. Its halfway surface is the inversion of the same minimal surface $X^{1,\pi/2}$ at another point of the axis: at height $-\frac3{16}$, where the centre $c$ used here lies at height at most $-1$.

\section{The lower bound}\label{lower}
No eversion stays below $16\pi$, because of two published theorems.
\begin{fact}[Max--Banchoff; Hughes {\cite[Theorem 1]{Hughes}}; for generic eversions Nowik {\cite[Theorem 2.3]{Nowik}}]\label{MBpub} For every eversion $F_t$ there is a time $t$ at which $F_t$ sends four distinct points to one point, that is, has a quadruple point.\end{fact}
\begin{fact}[Li--Yau {\cite[Theorem 6]{LY}}]\label{LYf} If an immersion of a compact surface without boundary, such as the sphere, sends $k$ distinct points to one point, then $\W\ge4\pi k$.\end{fact}
The published proofs of Theorem \ref{MBpub} that we have read count quadruple points, so they are about eversions in general position, although Hughes states the theorem for every eversion. The step from there to every path continuous in $C^1$ is standard; we write it out in Appendix~\ref{kos} (\emph{Reduction to general position}), and it is our own wording. The Lean proof does not need it.

Together the two theorems give
\[ \sup_t\W(F_t)\ge16\pi \]
for every eversion, which is the ``at least'' in Claim \ref{sharp}. Claim \ref{main} gives the ``at most''. In \cite{LY}, as here, surfaces have no boundary (p.~284) and $H$ is the average of the principal curvatures ((5.3), p.~287).

Lean has checked proofs of both theorems, the second for spheres, so the lower bound does not rest on the exact hypotheses of the published versions. For Theorem \ref{LYf} the proof is the short one that uses L. Simon's monotonicity identity \cite{Simon,MRS}. For Theorem \ref{MBpub} it is not one of the published proofs, which use the classification of immersions or a known example of an eversion.

\emph{Why $k$ sheets force $4\pi k$.} The short proof runs as follows. Let $f$ be an immersion of a closed surface, $c$ a point of $\R^3$, $X=f-c$, $\varepsilon>0$ and $V=X/(|X|^2+\varepsilon)$. With a unit normal $n$ and the tangential part $V^\top$ of $V$, a direct computation gives
\[ H^2+2\,\mathrm{div}\,V^\top=\frac{4\varepsilon}{(|X|^2+\varepsilon)^2}+\big(H+2\,V\cdot n\big)^2, \]
where $\mathrm{div}$ is the divergence on the surface. The divergence integrates to zero over the closed surface, so
\[ \W(f)\ \ge\ \int\frac{4\varepsilon}{(|X|^2+\varepsilon)^2}\,dA. \]
As $\varepsilon\to0$ the right-hand side concentrates at the preimages of $c$, and each of them contributes
\[ \int_{\R^2}\frac{4\,dy}{(1+|y|^2)^2}=4\pi \]
in the limit. The Lean proof is built on this identity.

\emph{A second proof, and what Lean checks.} Appendix~\ref{kos} gives a proof of Theorem \ref{MBpub} that needs neither the classification nor an example, but quotes a theorem of Koschorke. The lower bound does not depend on it. The theorem in Lean (\texttt{four\_sheets}) is about every regular homotopy between opposite round spheres, as described in \S\ref{lean}. Its proof uses neither Koschorke's theorem nor general position; it is outlined at the end of Appendix~\ref{kos}, and the details are in \texttt{FOUR-SHEETS.md}, next to the Lean files.

\section{Limitations}\label{limits}
\begin{itemize}
\item \textbf{The two arguments are not equally checked.} Lean has checked the argument of Appendix \ref{formula} and the lower bound. Of the argument by hand it has checked some steps only, listed in \S\ref{h:remarks}, and not the argument as a whole. That argument is ordinary mathematical prose and rests above all on the estimate of Lemma \ref{h:caps} and on the order in which the constants are chosen in \S\ref{h:s4}; Lean has checked the first of these for a single end under a hypothesis on its form, and not the second. The argument was written on 1 January 2027. It has been read only by other sessions of the same AI system, which tried to break it and found no wrong step; their additions and corrections are in the text, and the wording of the last additions was not reread.
\item \textbf{No human has reviewed any part.} Apart from ChatGPT's program (Appendix~\ref{other}), its addition to the Lean files (\S\ref{lean}), the second reader's numerics and the line bundle in Appendix~\ref{kos}, all arguments, code and checks come from one AI system and its helpers, so they may share a blind spot. The computation relies on Lean's kernel, GMP and the definitions described in \S\ref{lean}. Other AI readers, ChatGPT (OpenAI) among them, have gone through the text of the second argument and the Lean statements, most recently on 31 December. They found nothing that breaks the argument; the small gaps and inexact sentences that they found are corrected here.
\item \textbf{Classes of paths.} The min-max values in the literature are taken over classes of paths that differ from one another and from ours. Rivi\`ere's cost of the sphere eversion \cite[Corollary I.1]{Riv} is an infimum over the continuous paths of $C^2$ immersions that join the two orientations of the standard sphere and are homotopic to the Froissart--Morin eversion. Whether \eqref{flip} or the path of the argument by hand is homotopic to that eversion was not checked, so nothing is claimed about that number or about \cite[Open Problem 3]{Riv}. In \cite[Theorem H]{MR22} the infimum is over all continuous paths of smooth immersions between the two orientations, with no condition on the homotopy class; \cite[Conjecture II.3]{LMR} speaks of paths of immersions between the two orientations without further detail. The path of Claim \ref{explicit} is smooth in $(\theta,p)$ jointly, so, as we read those definitions, it is such a path; if Claim \ref{explicit} holds, that infimum is $16\pi$ and is attained. The path of the argument by hand consists of smooth immersions and is continuous in $C^1\cap W^{2,2}$. The statements we read do not spell out the topology in which the paths are continuous.
\item \textbf{Weaker paths.} The lower bound is argued for paths continuous in $C^1$ and says nothing about $W^{2,2}$ paths.
\item \textbf{Novelty.} We rely on three AI-run literature searches (\S\ref{sources}). A negative search does not establish that a result is new. Bibliographic details should be checked before any use.
\end{itemize}

\need{10\baselineskip}
\section{Which sources were read, and what rests on them}\label{sources}
``Read'' here means read by an AI system.
\begin{itemize}
\item \textbf{Read in the original; for the lower bound.} \cite{LY}, \cite{Hughes}, \cite{Nowik} (arXiv version), and \cite{Kos} (its introduction and Theorem F). Theorems \ref{MBpub} and \ref{LYf} are also proved in Lean; Koschorke's theorem is not.
\item \textbf{Read in the original; for the formula, history or comparison.} \cite{Bryant} (all), \cite{Kusner89}, \cite{Sul}, \cite{MP}, \cite{Sauv} (its text without the figures), \cite{Apery} (the text; its algebra was not checked), and \cite{KS04} (the theorem quoted in the aside on fewer numbers; an earlier version used it, this one does not).
\item \textbf{For the argument by hand.} Opened by an AI reader: \cite{HMB}, \cite{MBS}, \cite{KN}, \cite{KUY}, \cite{KSch} and \cite{MR14}; what is taken from each is said in \S\ref{h:remarks}. Smale's theorem on the diffeomorphisms of the sphere \cite{SmaleDiff} is used as it is quoted in other papers; the paper itself was not opened. Lemma \ref{h:four} is credited to \cite{Bryant,Kusner} and proved in the text. A literature search of 1 January 2027 for this construction, about thirteen searches of the web and of preprint listings, found no proof or announcement of an eversion with $\W\le16\pi$ and not this combination of steps; MathSciNet and zbMATH were not available.
\item \textbf{Cited for credit and background; read through an automated reader only.} \cite{HMB}, \cite{HKMB}, \cite{Kusner}, \cite{Lean}, \cite{MBS}, \cite{Riv}, \cite{SmaleImm}, and in part \cite{Rump,MakBerz}. \cite{Arb} is cited for the software only. The remark on the five numbers of $U_1$ in Appendix~\ref{numbers} uses the index theorem of \cite{HMB,HKMB}; the argument for the two claims does not.
\item \textbf{Cited only for the related appearances in the introduction; read through an automated reader.} \cite{MN} and \cite{MS} (their introductions) and \cite{HMS} (its Sections 2 and 3). Nothing in the argument rests on them. The identity with the map of \cite{HMS} was verified here by direct computation.
\item \textbf{Cited for the history, the three statements of the conjecture and neighbouring results; compared with the sources on 1 January 2027.} A literature search by ChatGPT (OpenAI) of 31 December 2026 listed $36$ sources. For each one cited here, the statement quoted was compared with the source itself: \cite{Kusner95} (all), \cite{FSKBHC} (the authors' manuscript of February 1996, most of its pages), \cite{MNsurvey}, \cite{Mic21}, \cite{MR22}, \cite{Martino}, \cite{LMR}, \cite{LN} and \cite{Ekholm} (the arXiv versions, whose theorem numbers we use; of the journal versions at most the publisher's page was seen), and \cite{vDMN} (the authors' copy and the project's repository). The statements quoted from \cite{MBS}, \cite{Riv}, \cite{HKMB} and \cite{KS04} were compared again at the same time; the open problem of \cite{Riv} has the number $3$ in the journal and $4$ in the first arXiv version. Proofs were not checked, and nothing in the argument for the two claims rests on these works.
\end{itemize}
\emph{Credited but not seen.} The following works are part of the history. We could not open them and take their content from the source named.
\begin{itemize}
\item N. Max and T. Banchoff, \emph{Every sphere eversion has a quadruple point}, in: Contributions to Analysis and Geometry (Baltimore, 1980), Johns Hopkins Univ. Press, 1981, 191--209: the first proof, as reported by \cite{Hughes}. Only an author's summary of it was read.
\item B. Morin, \emph{\'Equations du retournement de la sph\`ere} (1978): the first equations, as reported by \cite{Apery}.
\item F. Ap\'ery, \emph{Le retournement du cubocta\`edre} (preprint IRMA 1994/003, Strasbourg): uniqueness of the quadruple point of the Froissart--Morin eversion, as reported by \cite{Sauv}.
\item T. J. Willmore, \emph{Note on embedded surfaces} (1965): the energy, as reported by \cite{LY}. R. E. Moore, \emph{Interval analysis} (1966), as reported by \cite{Rump}. The theorem of R. Osserman on total curvature, as reported by \cite{Bryant}. \cite{Simon}: the monotonicity identity, as reported by \cite{MRS} (read in part).
\item S. D. Poisson, memoir on elastic surfaces (\cite{MN} gives the year 1812, \cite{MS} gives 1814), and S. Germain, \emph{Recherches sur la th\'eorie des surfaces \'elastiques} (1821): the bending energy of elastic shells, as reported by \cite{MN,MS}. P. B. Canham, J. Theoret. Biol. 26 (1970), 61--81, and W. Helfrich, Z. Naturforsch. C 28 (1973), 693--703: the bending energy of membranes, as reported by \cite{MS}.
\end{itemize}

\section*{Credits}
\emph{Ideas and theorems.} The question and the plan (start from a critical halfway surface and descend on both sides) are Kusner's \cite{Kusner95}; the plan was carried out numerically by Francis, Sullivan, Kusner, Brakke, Hartman and Chappell with Brakke's Surface Evolver \cite{FSKBHC,Sul}. Eversions through a halfway model go back to Shapiro, Phillips and Morin \cite{Sul,MP}; Froissart simplified the one by Phillips, and a symmetric version of his led to the halfway models of the type used here (\cite[pp.~38--42]{MP}, \cite[p.~136]{Apery}). The classification of critical spheres is Bryant's, the explicit formulas Kusner's. In the argument by hand, closing a growing end by a touching sphere, formula \eqref{h:K} and the distinction between good and wrong sides are due to M\"ader-Baumdicker and Seidel \cite{MBS}; these and the other sources of that argument are named in \S\ref{h:remarks}.
The lower bound is due to Max and Banchoff together with Li and Yau. Later Hughes gave another proof of the first part, Nowik a shorter route through part of the original proof, and Morin a formal version of the original (in \cite{Apery}). That its Morse index is one is due to Hirsch and M\"ader-Baumdicker \cite{HMB}; see also \cite{HKMB}. The energy is named after Willmore.

\emph{Methods.} Interval arithmetic \cite{Rump}, Taylor models \cite{MakBerz} and Kronecker substitution are standard; the program is our own implementation of them. The checks outside Lean, of the older path and of \eqref{flip}, use Arb by F.~Johansson \cite{Arb} through python-flint. One more check of \eqref{flip} was written by ChatGPT (OpenAI), in integer arithmetic.

\emph{Software.} Python and NumPy, Rust, Lean 4, nanoda and \LaTeX. Google's Gemini, ChatGPT and other Claude sessions reviewed earlier versions and found several mistakes in the text, now corrected. The line bundle in Appendix~\ref{kos} is from ChatGPT's review. Several steps are written out more fully here than before because its report spelled them out: the covering in Lemma \ref{whole}, the second derivative in \S\ref{how}, in \S\ref{lower} the identity behind Theorem \ref{LYf}, and in Appendix~\ref{kos} the uniform injectivity and the parity of the zeros. The remarks on the supremum in Claim \ref{sharp} and on the default values in \S\ref{lean} were also suggested by ChatGPT. Its literature search supplied ten of the references, the distinction between the three statements in the introduction, and the remark on $20\pi$ there.

\emph{Who did the work.} Apart from what is credited to ChatGPT above, the argument beyond the cited results, the programs, the checks and this text were produced by Claude, an AI system made by Anthropic, at the request of a person who set the direction, asked for the simplifications, for the origin of every number, for the numbers to be shown as parameters and for an argument that does not depend on code, and supplied ten of the papers. None of the people named here has seen or endorsed this work.

\clearpage
\appendix
\makeatletter\def\subsection{\@startsection{subsection}{2}\z@{1.1\linespacing\@plus.8\linespacing}{.55\linespacing}{\normalfont\bfseries}}\makeatother\renewcommand{\thesubsection}{\thesection.\Roman{subsection}}
\section{A second argument: one formula, checked in Lean}\label{formula}
This appendix gives the second argument for Claim \ref{main}. It does not use \S\S\ref{h:plan}--\ref{h:remarks}, and they do not use it. It proves more than Claim \ref{main}, for one explicit path:
\begin{claim}[computer-assisted, unreviewed]\label{explicit}
There is a path $(E_\theta)$, $-\frac\pi2\le\theta\le\frac\pi2$, of $C^\infty$ immersions $\Sp\to\R^3$, smooth in $(\theta,p)$ jointly, from the antipodal map $p\mapsto-p$ to the inclusion $p\mapsto p$ such that $\W(E_\theta)$ depends only on $|\theta|$ and decreases strictly as $|\theta|$ grows, from $16\pi$ at $\theta=0$ to $4\pi$ at $\theta=\pm\frac\pi2$. In particular $\W(E_\theta)\le16\pi$, with equality only at $\theta=0$.
\end{claim}

The appendix has its own notation. Here $N$ is the numerator of a null curve and $n$ a unit normal, $p$ and $q$ are polynomials, and $F_s$ is the path \eqref{flip}. The halfway surface $\Ps$ is the inversion of the minimal surface of \S\ref{h:s1} at another point of its axis (see the end of \S\ref{h:remarks}). Figure \ref{fig:steps} shows how the steps fit together.

\begin{figure}[H]\centering
\begin{tikzpicture}[font=\footnotesize,b/.style={draw=black!50,rounded corners=2pt,fill=fa!35,align=center,inner sep=5pt},r/.style={b,fill=fa},>={Stealth[length=5pt]},node distance=5mm and 6mm]
\node[b,text width=3.4cm](h){The halfway surface has energy exactly $16\pi$};
\node[b,text width=3.4cm,right=of h](n){Near $s=0$ the energy curve bends down: $\W''<0$};
\node[b,text width=3.4cm,right=of n](f){On the rest of the path the energy keeps falling, down to $4\pi$};
\node[b,text width=3.4cm,below=of h](g){No surface on the path has a crease};
\node[b,text width=3.4cm,below=of f](e){At the two ends: the round sphere, with opposite sides out};
\node[r,text width=3.6cm,below=of n](c){\textbf{Claim \ref{explicit}}\\An eversion whose energy is $16\pi$ at halfway and less everywhere else};
\draw[->](h)--(c);\draw[->](n)--(c);\draw[->](f)--(c);\draw[->](g)--(c);\draw[->](e)--(c);
\end{tikzpicture}
\caption{How the steps of the second argument fit together. The five boxes around Claim \ref{explicit} together give an eversion with maximal energy $16\pi$ (computer-assisted, unreviewed).\label{fig:steps}}\end{figure}

We use $z\in\C\cup\{\infty\}$ for the stereographic coordinate on $\Sp$ and $p=(x,y,\zeta)$ for the point of the sphere itself, with
\[ x+iy=\frac{2z}{1+|z|^2}\qquad\text{and}\qquad\zeta=\frac{1-|z|^2}{1+|z|^2}. \]

\subsection{The halfway surface}\label{half}
The surface in this section is not ours. It is a version of Morin's halfway model \cite{MP,Sul}; Ap\'ery \cite{Apery} gave algebraic versions by other formulas. Bryant \cite{Bryant} classified the critical points of $\W$ among immersed spheres (Willmore spheres) as inversions of minimal surfaces with planar ends (also called flat ends), found a $4$-parameter family at $16\pi$ (he writes $12\pi$, because his functional is $\int(H^2-K)\,dA$, which is $\W-4\pi$ for a sphere), and showed that no Willmore sphere has energy strictly between $4\pi$ and $16\pi$.
Among them Kusner \cite{Kusner} found, by explicit formulas \cite{Sul}, some with the symmetry of the halfway models of Francis and Morin, for use in eversions. The formula below is his with $p=2$ (his theorem is about odd $p$, and a remark extends it to even $p$): his $\Phi_p$ \cite[pp.~324--325]{Kusner89} has the coefficient $2\sqrt{2p-1}/(p-1)$ in the denominator and the third component $i\,\frac{p-1}p(z^{2p}+1)$ over it, which are $2\sqrt3$ and $\frac i2(z^4+1)$ here. We compared the formula with those pages. Put
\begin{align*}
D&=z^4+2\sqrt3z^2-1,\\
D^*&=z^4-2\sqrt3z^2-1,\\
N&=\big(i(z^3-z),\,z^3+z,\,\tfrac i2(z^4+1)\big)
\end{align*}
and
\[ X=\re\frac ND+(0,0,\tfrac3{16}),\qquad \Ps=\frac{X}{|X|^2}. \]
Here and below, $a\cdot b=a_1b_1+a_2b_2+a_3b_3$ for $a,b\in\C^3$ is the bilinear product, without conjugation, and $|a|^2=a\cdot\bar a$. The surface $X$ is minimal, with four planar ends, one at each zero of $D$. The inversion $X\mapsto X/|X|^2$ compactifies it and sends the four ends to the single point $0$. So $0$ is a quadruple point of $\Ps$, with the four zeros of $D$ as its preimages: there $A=0$ and $C>0$, in the notation of Lemmas \ref{alg} and \ref{regular}. The height $\frac3{16}$, a translation of $X$ before the inversion, is our choice; see Appendix~\ref{numbers}.

In the coordinates $(x,y,\zeta)$ of the sphere itself the same surface is a quotient of polynomials of degree four. With
\begin{align*}
\rho&=x^2+y^2,\\
\mu&=xy\,(x^2-y^2+2\sqrt3\,\zeta),\\
\delta&=\zeta^2+x^2y^2+\tfrac34\rho^2-\sqrt3\,\zeta\,(x^2-y^2)
\end{align*}
it is
\begin{equation}\label{short} \Ps=\frac{\big(-2y\zeta(1-x^2)-\sqrt3\,\rho y,\;\;\sqrt3\,\rho x-2x\zeta(1-y^2),\;\;\mu+\tfrac34\delta\big)}{\rho-x^2y^2+\tfrac38\mu+\tfrac9{64}\delta}. \end{equation}
This form is the one that the computation uses, and Lean has checked that the two agree. Numerator and denominator are those of Lemma \ref{alg}(2), multiplied by $4/(1+|z|^2)^4$.
\begin{lemma}\label{alg} The following identities hold exactly.
\begin{enumerate}
\item $\Phi=N/D$ satisfies $\Phi'\cdot\Phi'=0$, that is, $\Phi$ is a meromorphic null curve, and $D$ has four simple zeros, given by $z^2=-\sqrt3\pm2$, at none of which $N$ vanishes.
\item $\Ps=A/C$ with
\begin{align*}
A&=\re(N\bar D)+\tfrac3{16}|D|^2e_3,\qquad e_3=(0,0,1),\\
\text{and}\quad C&=\tfrac12|N|^2-\tfrac18\re(D^*\bar D)+\tfrac38\re(N_3\bar D)+\tfrac9{256}|D|^2.
\end{align*}
\item $\Ps(-z)=\mathrm{diag}(-1,-1,1)\Ps(z)$, and $\Ps(\sigma z)=R\,\Ps(z)$ for $\sigma(z)=i/\bar z$ and the quarter turn $R(x_1,x_2,x_3)=(-x_2,x_1,x_3)$.
\end{enumerate}\end{lemma}
\begin{proof} (1) Put $p=\sqrt3z^2+1$ and $q=z(z^2-\sqrt3)$. Expanding gives
\begin{equation}\label{pq} D^2\,\Phi'=\big(i(p^2-q^2),\;-(p^2+q^2),\;2i\,pq\big), \end{equation}
so
\[ D^4\,\Phi'\cdot\Phi'=-(p^2-q^2)^2+(p^2+q^2)^2-4p^2q^2=0. \]
In the Weierstrass representation of the minimal surface $\re\Phi$, formula \eqref{pq} says that the Gauss map is $q/p$ in a stereographic coordinate, a rational map of degree $3$. If $N(z)=0$ then $z^3=z=-z$, so $z=0$, but $N_3(0)\ne0$.

(2) $N\cdot N=4z^4-\frac14(z^4+1)^2=-\frac14(z^8-14z^4+1)=-\frac14DD^*$. So
\begin{align*}
|\re\Phi|^2&=\tfrac12|\Phi|^2+\tfrac12\re(\Phi\cdot\Phi)=\tfrac12|\Phi|^2-\tfrac18\re(D^*/D)\\
\text{and}\quad|X|^2&=|\re\Phi|^2+\tfrac38\re\Phi_3+\tfrac9{256};
\end{align*}
multiply by $|D|^2$.

(3) Under $z\mapsto-z$ the polynomials $D,D^*,N_3$ stay the same and $N_1,N_2$ change sign. With $w=i/\bar z$ one finds
\[ \bar z^4D(w)=-\overline{D(z)},\quad\text{the same for $D^*$, and}\quad\bar z^4N(w)=(\overline{N_2},-\overline{N_1},-\overline{N_3})(z); \]
insert this in (2). Lean has checked (3) as well.
\end{proof}
\begin{lemma}\label{regular} $C>0$ on $\C$, $C/(1+|z|^2)^4$ is positive at $\infty$ too, and $\Ps$ is a real-analytic immersion of $\Sp$.\end{lemma}
\begin{proof} \emph{$C>0$.} Where $D=0$ we have $C=\frac12|N|^2>0$. Elsewhere $C=|D|^2|X|^2$, so suppose $X(z)=0$. Then $\Phi_1=ia$, $\Phi_2=ib$ with $a,b$ real, that is,
\[ z^3-z=aD\qquad\text{and}\qquad z^3+z=ibD. \]
So
\[ 2z^3=(a+ib)D\qquad\text{and}\qquad2z=-(a-ib)D, \]
hence $|z|^3=|z|$. If $z=0$ then $\Phi_3=-\frac i2$ and $X_3=\frac3{16}>0$.
If $|z|=1$, write $z^2=\cos\theta+i\sin\theta$. Then
\[ \Phi_3=\frac{i\cos\theta}{2(\sqrt3+i\sin\theta)}, \]
so
\[ X_3=\frac3{16}+\frac{\cos\theta\sin\theta}{2(3+\sin^2\theta)}=\frac3{16}+\frac{\sin2\theta}{14-2\cos2\theta}\ \ge\ \frac3{16}-\frac{\sqrt3}{24}>0, \]
because $|8\sqrt3\,\sin t+2\cos t|\le14$ for all $t$, by the Cauchy--Schwarz inequality ($(8\sqrt3)^2+2^2=14^2$).
By Lemma \ref{alg}(3) the point $z=\infty$ is like $z=0$. After division by $(1+|z|^2)^4$, $A$ and $C$ are polynomials on $\Sp$, so $\Ps$ is real-analytic.

\emph{Immersion.} Here and in the next proof $z=x+iy$. Let $S=|p|^2+|q|^2$ with $p,q$ from \eqref{pq}. They have no common zero, since the zeros of $q$ are $z=0$ and $z^2=\sqrt3$, where $p=1$ and $p=4$. So $S>0$. As $X$ is $\re\Phi$ plus a constant, $\Phi'=X_x-iX_y$. So $\Phi'\cdot\Phi'=0$ says that $X_x$ and $X_y$ are orthogonal and of equal length, and $|X_x|^2=\frac12|\Phi'|^2=S^2/|D|^4$ by \eqref{pq}. An inversion is conformal and multiplies lengths by $|X|^{-2}=|D|^2/C$. Hence $\Ps_x$ and $\Ps_y$ are orthogonal, both of length
\[ |\Ps_x|=|\Ps_y|=S/C>0, \]
where $D\ne0$, and by continuity on all of $\C$. The point $\infty$ follows from $0$ by symmetry.\end{proof}
\begin{lemma}\label{sixteen} $\W(\Ps)=16\pi$.\end{lemma}
\begin{proof} The idea: the Willmore integrand $H^2\,dA$ of $\Ps$ is $\Delta\log C\,dx\,dy$, and the integral of a Laplacian over the plane is a flux at infinity. Let $L=|X_x|^2=|X_y|^2$ and let $n$ be the unit normal of $X$.

\emph{Before inversion.} $X$ is harmonic, so
\[ \Delta|X|^2=2|X_x|^2+2|X_y|^2=4L. \]
The vectors $X_x/\sqrt L$, $X_y/\sqrt L$, $n$ are orthonormal, so
\[ |\nabla|X|^2|^2=4(X\cdot X_x)^2+4(X\cdot X_y)^2=4L\big(|X|^2-(X\cdot n)^2\big). \]
Therefore
\[ \Delta\log|X|^2=\frac{\Delta|X|^2}{|X|^2}-\frac{|\nabla|X|^2|^2}{|X|^4}=\frac{4L\,(X\cdot n)^2}{|X|^4}. \]

\emph{After inversion.} Let
\[ \rho(v)=v-\frac{2X(X\cdot v)}{|X|^2}. \]
Then $d\Ps=|X|^{-2}\rho\,dX$, and
\[ n'=\rho n=n-\frac{2(X\cdot n)X}{|X|^2} \]
is a unit normal of $\Ps$. If $dn=-k\,dX$ in a principal direction, then
\[ dn'=-\big(k|X|^2+2X\cdot n\big)\,d\Ps. \] The principal curvatures of $X$ are $k$ and $-k$, so those of $\Ps$ have the average $H=2X\cdot n$. The area element of $\Ps$ is $L|X|^{-4}dx\,dy$. Hence
\[ H^2\,dA=\frac{4L\,(X\cdot n)^2}{|X|^4}\,dx\,dy=\Delta\log|X|^2\,dx\,dy=\Delta\log C\,dx\,dy. \]
The last step uses that $|X|^2=C/|D|^2$ and that $\log|D|^2$ is harmonic where $D\ne0$. Both sides are continuous, so it also holds at the four zeros of $D$.

\emph{The integral.} $C$ is a polynomial in $x,y$ of degree $8$. Its part of degree $8$ is
\[ \Big(\frac12\cdot\frac14-\frac18+0+\frac9{256}\Big)|z|^8=\frac9{256}|z|^8. \] As $C(-z)=C(z)$, it has no part of degree $7$. So the radial derivative of $\log C$ is $\frac8r+O(r^{-3})$ on the circle $|z|=r$. By the divergence theorem
\[ \W(\Ps)=\lim_{r\to\infty}\int_{|z|<r}\Delta\log C\,dx\,dy=\lim_{r\to\infty}2\pi r\Big(\frac8r+O(r^{-3})\Big)=16\pi.\qedhere \]\end{proof}
The value is not new: the inversion of a minimal surface with $d$ planar ends has $\W=4\pi d$ \cite[(4.2)--(4.4)]{Bryant}, \cite{Kusner}. The ingredients are standard as well; compare \cite{HMB,HKMB}.

\subsection{One formula for the whole eversion}\label{comp}
Write $w=x+iy$ for a point $p=(w,\zeta)$ of the sphere, and write points of $\R^3$ in the same way, as (complex number, height). The eversion is
\begin{equation}\label{flip} \boxed{\;F_s=\Ps+s\,U_1+s^2\,U_2+s^3\,U_3,\qquad s\in\R\;} \end{equation}
with
\begin{equation}\label{U}\begin{aligned}
U_1&=\big((7-5|w|^2)\,\bar w+\tfrac13w^3,\;4\zeta-\tfrac23\im w^2\big),\\
U_2&=\big(-3i\,\bar w\,\zeta,\;-5|w|^2\big),\\
U_3&=\big(i\bar w,\;-\zeta\big).
\end{aligned}\end{equation}
In real coordinates
\begin{align*}
U_1&=\big((7-5r^2)x+\tfrac13(x^3-3xy^2),\,-(7-5r^2)y+\tfrac13(3x^2y-y^3),\,4\zeta-\tfrac43xy\big)\\
&\qquad\text{with }r^2=x^2+y^2,\\
U_2&=-(3y\zeta,\,3x\zeta,\,5r^2)\\
\text{and}\quad U_3&=(y,x,-\zeta).
\end{align*}
The eight numbers in this formula, the height $\frac3{16}$ in $\Ps$ and $7,5,\frac13,4,\frac23,3,5$, were found by a numerical search and then rounded. The argument needs only that this one choice works. Where the numbers come from, what each of them does and how far they can be changed is described in Appendix~\ref{numbers}.

The energy $\W$ is invariant under scaling: multiplying a surface by $c>0$ multiplies $dA$ by $c^2$ and $H$ by $1/c$. So we may multiply $F_s$ by any positive number, and this compactifies the path by adding its two ends: put
\begin{align*}
P(u,v)&=u^3\,\Ps+u^2v\,U_1+uv^2\,U_2+v^3\,U_3,\\
P(u,v)&=u^3F_{v/u}\quad(u>0),\\
G_\theta&=P(\cos\theta,\sin\theta).
\end{align*}
Then $G_\theta=\cos^3\theta\;F_{\tan\theta}$ for $|\theta|<\frac\pi2$, and $G_{\pm\pi/2}=\pm U_3$ are round spheres. The map $U_3=M$ is the half turn $M(x,y,\zeta)=(y,x,-\zeta)$, the rotation by $\pi$ about the line $x=y$, $\zeta=0$. Put
\[ E_\theta=M\circ G_\theta, \]
the same surface after this rotation. As $M^2=1$, $E_{\pi/2}(p)=p$ and $E_{-\pi/2}(p)=-p$.
\begin{lemma}\label{sym} $F_{-s}\circ\sigma=R\circ F_s$ for all $s$, and $P(u,-v)\circ\sigma=R\circ P(u,v)$, with $\sigma,R$ from Lemma \ref{alg}. So $F_{-s}$ is the surface $F_s$ after a quarter turn. If one of them is an immersion, so is the other, and $\W(F_{-s})=\W(F_s)$. At $s=0$ we have $\frac d{ds}\W(F_s)=0$.\end{lemma}
\begin{proof} On the sphere $\sigma(w,\zeta)=(iw,-\zeta)$, and $R(w,\zeta)=(iw,\zeta)$. For $\Ps$ this is Lemma \ref{alg}(3). In \eqref{U}, $\bar w$ becomes $-i\bar w$, $w^3$ becomes $-iw^3$, $w^2$ becomes $-w^2$, and $|w|^2$ stays the same. So
\[ U_1\circ\sigma=-RU_1,\qquad U_2\circ\sigma=RU_2\qquad\text{and}\qquad U_3\circ\sigma=-RU_3. \] As $\sigma$ is a diffeomorphism and $R$ an isometry, the energies agree. Near $s=0$ all $F_s$ are immersions, since $\Ps$ is one, so the energy is differentiable there (as in the proof of Lemma \ref{whole}(2)), and an even differentiable function has derivative $0$ at $0$.\end{proof}
Building the second half from the first by a quarter turn is not new: see Morin and Petit \cite[p.~38]{MP} for the central model, \cite[\S3]{Apery} for Morin's eversions, and the plan in \cite{Sul}. Here it becomes the sign of $s$.

\did{half the path on half the sphere}{Two symmetries cut the computation to a quarter. Changing the sign of $s$ is a quarter turn (Lemma \ref{sym}), so only $s\ge0$ is computed; that the second half of an eversion is the first half after a symmetry of the halfway model goes back to Morin, as cited above. And $z\mapsto-z$ is a half turn of every surface about the vertical axis (Lemma \ref{whole}), so the energy is integrated over half of the sphere only.}

\need{11\baselineskip}
\begin{prop}\label{below} $P(1,s)$ and $P(s,1)$ are immersions for $0\le s\le1$, and
\begin{center}\begin{tabular}{ll}
$\dfrac{d^2}{ds^2}\W(P(1,s))<0$&for $0\le s\le\dfrac1{16}$,\\[9pt]
$\dfrac{d}{ds}\W(P(1,s))<0$&for $\dfrac1{16}\le s\le1$,\\[9pt]
$\dfrac{d^2}{ds^2}\W(P(s,1))>0$&for $0\le s\le\dfrac1{32}$,\\[9pt]
$\dfrac{d}{ds}\W(P(s,1))>0$&for $\dfrac1{32}\le s\le1$.
\end{tabular}\end{center}\end{prop}
\begin{proof}[Derivation of Claim \ref{explicit}] Recall that $P(1,s)=F_s$. We have $\W(F_0)=16\pi$ by Lemma \ref{sixteen}, and $\frac d{ds}\W(F_s)=0$ at $s=0$ by Lemma \ref{sym}. So by the first line
\[ \frac d{ds}\W(F_s)=\int_0^s\frac{d^2}{dr^2}\W(F_r)\,dr<0\qquad\text{for }0<s\le\tfrac1{16}, \]
and by the second line the derivative is negative for $\frac1{16}\le s\le1$ as well. So $\W(F_s)$ decreases strictly on $0\le s\le1$. For $s\ge1$ put $t=1/s$. Then $P(t,1)=t^3F_{1/t}$ has the energy of $F_s$, and $P(0,1)=U_3$ is a round sphere, with energy $4\pi$. By Lemma \ref{sym}, $P(-t,1)\circ\sigma=-P(t,-1)\circ\sigma=-R\circ P(t,1)$, and $-R$ is an isometry, so $\W(P(t,1))$ is an even function of $t$ near $0$, and its derivative vanishes at $t=0$. By the third line the derivative is positive for $0<t\le\frac1{32}$, and by the fourth for $\frac1{32}\le t\le1$. So $\W(P(t,1))$ increases strictly on $0\le t\le1$, from $4\pi$ at the round sphere. Hence $\W(F_s)$ decreases strictly for all $s\ge0$, from $16\pi$ at $s=0$, and tends to $4\pi$ as $s\to\infty$. By Lemma \ref{sym} the same holds for $s<0$. All these surfaces are immersions by Lemma \ref{whole}. For $|\theta|<\frac\pi2$ the energy of $E_\theta$ is that of $F_{\tan\theta}$, and $E_{\pm\pi/2}$ are round. $E_\theta$ is a polynomial in $\cos\theta$ and $\sin\theta$, so it depends smoothly on $\theta$.\end{proof}

\did{no margin at the top}{At $s=0$ the energy is exactly $16\pi$, so a computation with rounding errors cannot show $\W<16\pi$ near $s=0$ directly, however fine the subdivision. Near $s=0$ the program therefore encloses the second derivative instead, and the first derivative vanishes at $s=0$ by symmetry, without any computation. From $s=\frac1{16}$ on it encloses the first derivative and shows that it is negative. The round end is treated in the same way, with $1/s$ in place of $s$: there the energy is exactly $4\pi$ and the first derivative vanishes by symmetry. So the computation compares no energy with $16\pi$; it only determines signs. An earlier version enclosed the energy itself away from $s=0$, which shows $\W<16\pi$ but not that the energy decreases.}

The computation works on four closed pieces that cover half of the sphere, each the image of a rectangle:
\begin{equation}\label{pieces} \begin{aligned} &z=x+iy&&\text{and}\quad z=1/(x+iy)&&\text{for }0\le x\le\tfrac12,\ |y|\le\tfrac12,\\ &z=q/(1-iy)&&\text{and}\quad z=iq/(1-iy)&&\text{for }0\le x\le1,\ |y|\le1,\\ &&&&&\text{with }q=2x+\tfrac12(1-x)(1+y^2). \end{aligned}\end{equation}
The first two are half squares around $0$ and $\infty$, and the other two are strips between the squares. The next lemma goes from there to the whole sphere.
\begin{lemma}\label{whole}\begin{enumerate}
\item If the derivative of $P(u,v)$ is injective at the points of the four closed pieces, then $P(u,v)$ is an immersion of the whole sphere, and $\W(P(u,v))$ is twice the integral of $H^2\,dA$ over the four pieces.
\item If (1) applies to $P(1,s)$ and $P(s,1)$ for all $0\le s\le1$, then $G_\theta$ is an immersion for all $\theta$, and $\W(G_\theta)$ is a smooth function of $\theta$, also at $\theta=0$ and $\theta=\pm\frac\pi2$.
\end{enumerate}\end{lemma}
\begin{proof} (1) Each piece is the image of its closed rectangle under an injective map with invertible derivative. For the two half squares this is clear; the second is the first in the coordinate $1/z$. For the third piece write $z=T\,(1+iy)$ with $T=q/(1+y^2)$. Since $q>0$ and $\partial q/\partial x=\frac12(3-y^2)>0$, the point $z$ moves outwards along the ray $\im z=y\,\re z$ as $x$ grows, and the Jacobian determinant is
\[ T\,\frac{\partial T}{\partial x}=\frac{q\,(3-y^2)}{2\,(1+y^2)^2}>0. \]
At $x=0$ we have $T=\frac12$, a point on the edge $\re z=\frac12$ of the first square. At $x=1$ we have $z=2/(1-iy)$, so $\re(1/z)=\frac12$, a point on the edge of the second. So the third piece is the part of the sector $|\im z|\le\re z$ between the two squares, and the fourth is its image under $z\mapsto iz$. Hence the four pieces and their images under $z\mapsto-z$ cover $\C\cup\{\infty\}$ and overlap only in their edges: the images are the other halves of the two squares and the two remaining sectors. Now $P(u,v)(-z)=\mathrm{diag}(-1,-1,1)P(u,v)(z)$; this holds for $\Ps$ by Lemma \ref{alg}(3) and can be read off from \eqref{U} for the $U_k$. The matrix is an isometry. So the derivative is injective at $-z$ if it is at $z$, and a piece and its image contribute the same energy.

(2) Every $G_\theta$ with $\theta\ge0$ is a positive multiple of $P(1,s)$ or $P(s,1)$ for some $0\le s\le1$; for $\theta<0$ use Lemma \ref{sym}. $G_\theta$ depends smoothly on $\theta$, and the only denominators of $H^2\,dA$ are powers of the area element, which is nowhere $0$, and of $C>0$ (Lemma \ref{regular}). So $\W$ can be differentiated under the integral sign over the compact sphere, as often as we like.\end{proof}

\subsection{How the bounds are guaranteed}\label{how}
Sampling the energy at many values of $s$, as in Figure \ref{fig:flip}, proves nothing about the values in between. The method here is that of validated numerics \cite{Rump}: every quantity is replaced by an \emph{enclosure}, a set that is proved to contain it. The program subdivides the four pieces into rectangles, called \emph{patches}, and the range of $s$ into short intervals, called \emph{stretches}, and encloses the first or the second derivative of the energy in $s$, on a whole patch and a whole stretch at once.
\begin{itemize}
\item \emph{One patch.} The patch is a rectangle with coordinates $a,b\in[-1,1]$, and the stretch is $s=c+h\tau$, $\tau\in[-1,1]$. Every quantity is a polynomial in $a,b$ (degree at most $10$) and $\tau$ (degree at most $4$) with integer coefficients, in units of $2^{-40}$, plus an integer that bounds the remainder (a Taylor model \cite{MakBerz}). Terms of higher degree are moved into the remainder bound.
\item \emph{The integrand.} With $g=|P_a\times P_b|^2$, first and second fundamental forms $E,F,G$ and $L,M,N$, and $m=(EN-2FM+GL)\sqrt g$, the integrand is
\[ H^2\,dA=\tfrac14m^2g^{-5/2}. \] The program proposes a polynomial $q$ close to $g^{-1/2}$, with no claim about its accuracy, and then verifies that $q>0$ (its constant term outweighs the others) and $|1-gq^2|\le d<\frac14$. So $g>0$, which means that $P$ is an immersion on the patch, and $g^{-5/2}$ differs from $q^5$ by at most a factor of $(1-d)^{-5/2}$. The program encloses the first derivative in $s$ of the integrand in the same way, from \[ \frac{\partial}{\partial s}\Big(\tfrac14m^2g^{-5/2}\Big)=\tfrac14g^{-5/2}\Big[2\,mm'-\frac52\,m^2\,\frac{g'}g\Big], \] and next to the two ends of the path the second derivative, from
\[ \frac{\partial^2}{\partial s^2}\Big(\tfrac14m^2g^{-5/2}\Big)=\tfrac14g^{-5/2}\Big[2\big(m'^2+mm''\big)-10\,mm'\,\frac{g'}g-\frac52\,m^2\,\frac{g''}g+\frac{35}4\,m^2\Big(\frac{g'}g\Big)^2\Big], \]
where a prime is a derivative in $s$.
\item \emph{Adding up.} The polynomials are integrated exactly over the patches and added. This gives a polynomial in $\tau$ and a remainder bound, and so a bound for the whole stretch.
\end{itemize}
There are $37$ stretches, which use $9{,}709$ patches in all, $423$ of them for second derivatives. The program works them out in groups, covering $1{,}195$ different rectangles (some are reached by more than one sequence of subdivisions). The subdivision is supplied as data and serves as a certificate: it is not trusted, because the kernel verifies the bound on every patch, and a poor subdivision could only make the check fail.

Four devices make this small enough for Lean's kernel.
\begin{itemize}
\item All coefficients of a polynomial are packed into one large integer, so that one multiplication of integers multiplies two polynomials (Kronecker substitution, a standard method).
\item The shape of a patch, the part of its computation that does not depend on the stretch, is worked out once for each group and used for every stretch in the group.
\item The halfway surface is computed from the short form \eqref{short}, with one division.
\item The degree $10$ in $a,b$ is high enough for large patches. With degree $6$ the same numbers took $23{,}959$ patches.
\end{itemize}

\did{a smaller check}{In an earlier version Lean ran the arithmetic as compiled code, which adds the compiler to what is trusted; that run took about $45$ minutes on four cores, and by our estimate the kernel would have been about $10^5$ times slower on the same arithmetic. With the first two devices above, the kernel alone checked the older path (Appendix~\ref{other}): $42$ stretches and $56{,}158$ patches, $6{,}756$ of them different, in $65$ minutes on four cores. For the present formula, with the previous numbers, it took $24{,}116$ patches on $5{,}632$ different rectangles and about $25$ minutes. With the other two devices and the present numbers, bounding the energy took $6{,}222$ patches on $1{,}077$ rectangles and about $10$ minutes on four cores. The present check proves more, that the energy decreases, and takes $9{,}709$ patches on $1{,}195$ rectangles, $6$ kB of data for the subdivision, and about 19 minutes on four cores, including the lower bound and the construction of the real numbers. The times are from our own runs, and the checks do not all prove the same statements, so the comparison is only rough.}

The kernel accepted the proposition. Appendix~\ref{other} describes checks of the same statements that do not go through Lean's kernel: several programs with non-rigorous numerics, a program with ball arithmetic, a program written by another AI, and the report of a second outside reader. The argument does not use them.

\subsection{What the proof assistant has checked}\label{lean}
Lean 4 \cite{Lean} (version 4.37.1, without the library Mathlib) accepts a proof only if every step follows from its axioms. It does not say whether the statement is the one we want. The kernel is the small part of Lean that accepts or rejects a proof. In \texttt{certify/exact/lean-kernel/} the kernel does all the arithmetic itself, so no compiled program of ours is trusted. One short file, \texttt{Spec.lean}, defines $\Ps$, \eqref{U} and $P(u,v)$, and says what an immersion, the energy, a regular homotopy and an eversion are for maps of the sphere to space. The final theorems are in \texttt{Result.lean}. The first two are about one path and have no hypothesis. The third is about every path that satisfies two conditions stated in \texttt{Spec.lean}, \texttt{Regular} and \texttt{OppositeEnds}; nothing else is assumed.
\begin{itemize}
\item \texttt{flip\_falls}: the path is an eversion, four different points of the sphere go to one point at the halfway surface, the energy is $16\pi$ there and $4\pi$ at both ends, it is the same at times $s$ and $-s$, and it decreases strictly from the halfway surface to either end.
\item \texttt{flip\_costs\_16pi}, which follows from it: the path is an eversion, its energy is at most $16\pi$, and it is equal to $16\pi$ only at the halfway surface, where four different points of the sphere go to one point. The path runs along $(0,-1),(1,-1),(1,1),(0,1)$ in the $(u,v)$-plane, which gives the same surfaces as $G_\theta$ up to scaling. It has corners at $(1,\pm1)$, that is, at the surfaces $F_{\pm1}$ (time $\pm\frac12$ in the Lean file). There it is continuous but not smooth in time, while $G_\theta$ is smooth in $\theta$.
\item \texttt{price\_is\_16pi}: every eversion has a time at which there is a quadruple point, and at that time the energy is at least $16\pi$. \texttt{Regular} says that the path consists of $C^\infty$ immersions and is continuous in $C^1$, and \texttt{OppositeEnds} that it runs from $L\circ\iota\circ a$ to $L\circ\iota$, where $L$ is any rotation or reflection combined with a scaling.
\end{itemize}
On the way Lean proves:
\begin{itemize}
\item Proposition \ref{below} (\texttt{chainA} to \texttt{chainD}), that the derivatives used there are the right ones, that the energy may be differentiated twice under the integral sign (\texttt{energy\_D}), and that the round sphere at the end has energy $4\pi$ (\texttt{energy\_round});
\item the identity in Lemma \ref{sym} and the ends of the path (\texttt{path\_mirror}, \texttt{path\_ends});
\item Lemma \ref{sixteen} (\texttt{energy\_half}), by the same argument, with the divergence theorem on the faces described below;
\item Lemma \ref{whole}(1) (\texttt{all\_faces}), by another route. Like a cube, the sphere is cut into six faces, each a smooth image of the square $[-1,1]^2$: $|x|,|y|\le\frac12$ for $z=x+iy$ and for $z=1/(x+iy)$, and four strips between these squares. They cover the sphere, and interior points are met once (\texttt{face\_cover}, \texttt{face\_unique}). The energy is \emph{defined} as the sum of the integrals of $H^2\,dA$ over the faces, and the integrand is
\[ \Big(\frac{k_1+k_2}2\Big)^2 \]
times the area element, with $k_1,k_2$ the principal curvatures (\texttt{integrand\_is\_H2dA});
\item Theorem \ref{LYf} for smooth immersions of the sphere (\texttt{li\_yau}) and Theorem \ref{MBpub} (\texttt{four\_sheets});
\item the real numbers, constructed from Cauchy sequences of rational numbers; the rules for integrals, where the integral of $f$ from $a$ to $b$ is defined as $F(b)-F(a)$ for a function $F$ with derivative $f$, and as $0$ if there is no such $F$; and the number
\[ \pi=\int_{-1}^1\frac{2\,dx}{1+x^2}, \]
of which the proofs use only that it is positive (\texttt{pi\_pos}), because the energies $16\pi$ and $4\pi$ are obtained exactly, as multiples of this integral;
\item that the case of no such $F$ never occurs in the energy: at every time of every regular homotopy, all the integrals in its definition exist (\texttt{energy\_exists}, in the separate file \texttt{Exists.lean}).
\end{itemize}
\emph{What is trusted.} Lean's three standard axioms (\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}), its kernel, and the library GMP, to which the kernel passes multiplications of large integers. The checker nanoda, written separately from Lean's kernel, also accepted the finished proof, with the same three axioms (15 minutes on four cores).

\emph{What a reader has to judge.} Whether the definitions say what they should. Three standard facts behind them are not written out in Lean. First, the energy is the sum of six integrals, one for each face. This is the integral over the sphere, because the faces cover it and overlap only in their edges. Second, each of these integrals is taken by antiderivatives, first in one variable and then in the other. For a continuous integrand this is the usual integral over the square, by the fundamental theorem of calculus and Fubini's theorem. Third, smoothness and continuity of a regular homotopy are asked on the six faces, and the maps of the faces are local coordinates of the sphere near the closed squares, shared edges included, so smoothness on the faces is smoothness on the sphere. (For the strips put $x=\frac{1+u}2$, $y=v$ in \eqref{pieces}; then $\partial q/\partial u=\frac{3-v^2}4>0$ and $q>0$.)

Derivatives are treated like integrals: \texttt{Spec.lean} sets the derivative of a function to $0$ at a point where it has none. Neither default value is ever used for the surfaces of a regular homotopy: \texttt{Regular} asks for actual derivatives of every order on each face, and for such surfaces the inner and the outer integral over each face have antiderivatives (\texttt{energy\_exists}). The condition of being immersed (\texttt{Immersed}) does not by itself impose smoothness, and applied to a surface that is not smooth the definition of the energy can return a number without meaning. The two final theorems use the energy only on the smooth immersed surfaces of regular homotopies.

\emph{The same claims without default values.} ChatGPT (OpenAI) wrote an addition to the Lean files that restates both claims without default values: derivatives, $g^{-5/2}$, antiderivatives and $\pi$ enter only through evidence that they have their defining properties. Lean accepts that some eversion has energy at most $16\pi$ at every time and that no number below $16\pi$ bounds the energy of any eversion (\texttt{witnessed\_price}), and that on regular homotopies these definitions agree with ours (\texttt{path\_iff}, \texttt{energy\_iff}). The addition uses our theorems and does not prove them again. It was written for the files of the previous numbers; we read it and ran it unchanged on the present files, and Lean and nanoda accept it. It is not among the published files.


\section{Where the numbers come from}\label{numbers}
This appendix explains the numbers in the formula \eqref{flip}. Nothing in it is used in either argument.

The value $16\pi$ is forced: a quadruple point, with $4\pi$ for each of its four sheets (Theorem \ref{LYf}). The coefficient $2\sqrt3$ is forced by the choice of Kusner's surface. The other eight numbers in the formula, the height $\frac3{16}$ and $7,5,\frac13,4,\frac23,3,5$, were found by a numerical search and then rounded. They are parameters, and the argument needs only one choice of them that works.

\emph{The formula with letters.} For real numbers $\beta_0,\beta_1,\dots,\beta_7$ define $\Ps$ as in \S\ref{half}, with $\beta_0$ in place of the height $\frac3{16}$, and let $F_s=\Ps+sU_1+s^2U_2+s^3U_3$ with
\begin{align*}
U_1&=\big((\beta_1-\beta_2|w|^2)\,\bar w+\beta_3\,w^3,\;\beta_4\,\zeta-\beta_5\im w^2\big),\\
U_2&=\big(-\beta_6\,i\,\bar w\,\zeta,\;-\beta_7|w|^2\big),\\
U_3&=\big(i\bar w,\;-\zeta\big).
\end{align*}
The eversion \eqref{flip} is the member of this family with
\[ \beta_0=\tfrac3{16}\qquad\text{and}\qquad(\beta_1,\dots,\beta_7)=\big(7,\,5,\,\tfrac13,\,4,\,\tfrac23,\,3,\,5\big). \]
Part of what we use holds for every choice, and part was checked for ours only.
\begin{itemize}
\item \emph{For every choice.} The two symmetries, $F_{-s}\circ\sigma=R\circ F_s$ (Lemma \ref{sym}) and $P(u,v)(-z)=\mathrm{diag}(-1,-1,1)P(u,v)(z)$ (used in Lemma \ref{whole}). Their proofs use only which terms occur, not the values of the coefficients, and Lemma \ref{alg}(3) holds for every height. Also the ends: $G_{\pm\pi/2}=\pm U_3$ are round spheres.
\item \emph{For every height $\beta_0>\frac{\sqrt3}{24}$.} The halfway surface is an immersion with a quadruple point at $0$ and energy $16\pi$. The proofs of Lemmas \ref{regular} and \ref{sixteen} apply with $2\beta_0$ and $\beta_0^2$ in place of $\frac38$ and $\frac9{256}$; they use the height only through $\beta_0-\frac{\sqrt3}{24}>0$.
\item \emph{For our choice only.} Proposition \ref{below}: that every $F_s$ is an immersion, and that $\W(F_s)$ decreases strictly as $|s|$ grows. The computation and the theorems in Lean are about the numbers above and no others.
\end{itemize}

\emph{What the parameters do.} Two remarks by hand. The first uses published theorems that we have not verified. Lean has checked neither remark.
\begin{itemize}
\item \emph{Near the halfway surface: $\beta_1,\dots,\beta_5$.} $\Ps$ is a critical point of $\W$ \cite{Bryant}, so the first variation vanishes there, and
\[ \frac{d^2}{ds^2}\W(F_s)\Big|_{s=0}=\delta^2\W_{\Ps}(U_1,U_1), \]
the second variation of $\W$ at $\Ps$ in the direction $U_1$. The terms $U_2$ and $U_3$ do not enter. This is a quadratic form in $(\beta_1,\dots,\beta_5)$. As $\Ps$ has Morse index one \cite{HMB,HKMB}, there is no plane on which this form is negative definite, and it is negative at our choice (Proposition \ref{below}). So the form has index exactly one, and the five numbers of $U_1$ have to lie in the cone where it is negative, or on its boundary. In non-rigorous numerics it has one negative and four positive eigenvalues, in agreement with this.
\item \emph{Near the round ends: $\beta_6,\beta_7$.} For every choice,
\[ \W(F_s)=4\pi+\frac{96}{35}\,\pi\,\frac{(\beta_7-\beta_6)^2}{s^2}+O(s^{-4})\qquad\text{as }|s|\to\infty. \]
Indeed, $s^{-3}F_s=U_3+s^{-1}U_2+O(s^{-2})$, and the round sphere $U_3$ is a critical point of $\W$, so at order $s^{-2}$ only the component of $U_2$ normal to the sphere $U_3$ matters: the tangential part acts to first order only as a change of parametrisation, and $U_1$ enters through the first variation, which is $0$. The normal component is
\[ u=(\beta_7-\beta_6)\,\zeta\,(1-\zeta^2). \]
If the unit sphere is moved by $\varepsilon u$ along its normal, then
\[ \W=4\pi+\frac{\varepsilon^2}4\int_{\Sp}\big((\Delta u)^2+2u\,\Delta u\big)\,dA+O(\varepsilon^3), \]
and only the part of $u$ that is a spherical harmonic of degree $3$ contributes, which is $-\frac25(\beta_7-\beta_6)P_3(\zeta)$ with the Legendre polynomial $P_3$. The terms of odd order in $1/s$ vanish because $\W(F_{-s})=\W(F_s)$. So near the round ends the two numbers of $U_2$ enter only through their difference, to leading order. Non-rigorous numerics agree with the formula.
\end{itemize}

The inequalities in Proposition \ref{below} are strict on compact ranges, so nearby numbers work too (Remark \ref{open}). Table \ref{tab:range} gives, for each parameter moved alone while the others keep our values, a range in which the numerically computed energy stayed below $16\pi$ away from $s=0$ (non-rigorous numerics on a coarse grid, so the last digits are not certain). These ranges are measured, not proved, and they are not claimed to be sharp. They are for one parameter at a time and do not hold jointly: at every one of the $256$ corners of the box that they span, the numerically computed energy exceeds $16\pi$. With all eight parameters moved at once, each up or down by $3\%$, it stayed below $16\pi$ for each of the $256$ choices of directions. The search started from a path with $36$ fitted numbers. Dropping any further term and fitting the rest again failed each time, which does not show that fewer terms are impossible. The two numbers that matter most are $\beta_1=7$ and $\beta_2=5$, and their ratio matters more than their size (Figure \ref{fig:pairs}).

\begin{rem}[nearby parameters]\label{open} If Proposition \ref{below} holds for our choice, then Claim \ref{explicit} holds for every choice of $(\beta_0,\dots,\beta_7)$ close enough to ours. Indeed, the maps $G_\theta$ and their derivatives depend continuously on the parameters, uniformly in $\theta$ and on $\Sp$. So all $G_\theta$ remain immersions, and $\W(G_\theta)$ and its derivatives in $\theta$ are continuous in $\theta$ and the parameters together. The four inequalities of Proposition \ref{below} are strict and hold on compact ranges, so each has a margin and persists. The other facts used in the derivation hold exactly for all nearby choices, by the first two items above: $\W(F_0)=16\pi$, the energy of the round ends, and the vanishing of the first derivative at $s=0$ and at the round ends. This gives no size for the neighbourhood. It is a remark by hand, and Lean has not checked it.\end{rem}

\begin{table}[H]\small\begin{tabular}{lcccccccc}\toprule
Parameter&$\beta_0$&$\beta_1$&$\beta_2$&$\beta_3$&$\beta_4$&$\beta_5$&$\beta_6$&$\beta_7$\\
Our value&$\frac3{16}$&$7$&$5$&$\frac13$&$4$&$\frac23$&$3$&$5$\\
Where&height&$\bar w$&$|w|^2\bar w$&$w^3$&$\zeta$&$\im w^2$&$i\bar w\zeta$&$|w|^2$ in $U_2$\\\midrule
from&$0.10$&$6.3$&$4.5$&$0.17$&$3.3$&$0.23$&$1.8$&$3.9$\\ to&$0.22$&$7.5$&$5.6$&$0.41$&$4.7$&$0.96$&$4.4$&$6.2$\\\bottomrule\end{tabular}
\caption{Each number moved alone, the others keeping our values. In this range the numerically computed energy stayed below $16\pi$ away from $s=0$ (measured, not proved). The ranges do not hold jointly.}\label{tab:range}\end{table}

\begin{figure}[H]\centering
\begin{tikzpicture}\begin{axis}[width=.55\textwidth,height=6cm,xmin=4,xmax=10,ymin=2.5,ymax=7.5,xlabel={$\beta_1$ (in place of $7$)},ylabel={$\beta_2$ (in place of $5$)},colormap={ok}{color(0)=(fc) color(.1)=(fc) color(.11)=(black!4) color(1)=(black!28)},point meta min=0,point meta max=1]
\addplot graphics[xmin=3.97,xmax=10.03,ymin=2.47,ymax=7.53]{ab.png};
\addplot[dashed,black!70,domain=4:10]{5*x/7};\addplot[only marks,mark=*,mark size=2.2pt,orange!85!red] coordinates{(7,5)};\node[anchor=north west,font=\footnotesize] at (axis cs:7,5){ours};\end{axis}\end{tikzpicture}
\caption{Which pairs $(\beta_1,\beta_2)$ work when the other numbers keep our values. Blue: the highest energy along the path is $16\pi$. Grey: it is higher, the darker the higher. The dashed line keeps the ratio $7:5$. The blue region is tilted against that line because the other numbers are held fixed here: multiplying $\beta_1,\dots,\beta_5$ by $t$, $\beta_6$ and $\beta_7$ by $t^2$, and $U_3$ by $t^3$ only replaces $s$ by $ts$ and gives the same surfaces. Non-rigorous numerics.\label{fig:pairs}}\end{figure}

Figure \ref{fig:bend} shows where on the sphere the energy sits at three times, and Figure \ref{fig:room} the margin below $16\pi$ and the distance from a crease.

\did{fewer numbers}{The first path for which a computation with error bounds succeeded was a chain of four line segments through four fitted surfaces. Each of these was the halfway surface used at that time (the same construction with height $\frac12$) plus a polynomial map of degree $5$ with $54$ fitted coefficients, so the path had $216$ fitted numbers. It ended at a surface with energy below $8\pi$; from there the argument quoted the theorem of Kuwert and Sch\"atzle that the Willmore flow of a sphere with energy at most $8\pi$ converges to a round sphere \cite{KS04}. The next version was a single formula with $36$ fitted numbers, the older path of Appendix~\ref{other}. The present formula has seven numbers and the height $\frac3{16}$: terms were dropped one at a time and the rest fitted again, as long as the numerically computed energy stayed below $16\pi$ away from $s=0$, and the result was rounded. Two of the numbers were changed once more: $\frac14$ and $\frac12$ became $\beta_3=\frac13$ and $\beta_5=\frac23$, which leaves more room below $16\pi$ near $s=0$ and gives an energy that falls all the way to the round sphere (Appendix~\ref{other}). We call the version with $\frac14$ and $\frac12$ the \emph{previous numbers}.}

\begin{figure}[H]\centering
\begin{tikzpicture}\begin{axis}[name=p,width=.355\textwidth,height=3.9cm,title={$s=0\vphantom{\frac12}$},view={0}{90},xmin=0,xmax=360,ymin=-1,ymax=1,xtick={0,180,360},xticklabels={$0$,$180^\circ$,},ytick={-1,0,1},ylabel={height $\zeta$},colormap name=bend,point meta min=0,point meta max=20]
\addplot graphics[xmin=0,xmax=360,ymin=-1,ymax=1]{dens0.png};\end{axis}
\begin{axis}[name=q,at={(p.east)},anchor=west,xshift=4mm,width=.355\textwidth,height=3.9cm,title={$s=\frac12$},xmin=0,xmax=360,ymin=-1,ymax=1,xtick={0,180,360},xticklabels={$0$,$180^\circ$,},ytick={-1,0,1},yticklabels={},colormap name=bend,point meta min=0,point meta max=20]
\addplot graphics[xmin=0,xmax=360,ymin=-1,ymax=1]{densh.png};\end{axis}
\begin{axis}[at={(q.east)},anchor=west,xshift=4mm,width=.355\textwidth,height=3.9cm,title={$s=2\vphantom{\frac12}$},xmin=0,xmax=360,ymin=-1,ymax=1,xtick={0,180,360},xticklabels={$0$,$180^\circ$,$360^\circ$},ytick={-1,0,1},yticklabels={},colormap name=bend,point meta min=0,point meta max=20,colorbar,colorbar style={width=.18cm,ytick={0,10,20}}]
\addplot graphics[xmin=0,xmax=360,ymin=-1,ymax=1]{dens2.png};\end{axis}\end{tikzpicture}
\caption{Distribution of the Willmore energy on the sphere. Each picture is the sphere unrolled, longitude across and height $\zeta$ upwards, so that equal areas in the picture are equal areas on the sphere. The colour is the energy per unit of area of the sphere, and values above $20$ are drawn in the darkest colour. At $s=0$ it sits in two bands at each pole. By $s=2$ it has spread out near the lower pole, while a concentration remains at the upper one. On the round sphere it is the same everywhere, with the value $1$. Non-rigorous numerics.\label{fig:bend}}\end{figure}

\begin{figure}[H]\centering
\begin{tikzpicture}\begin{axis}[name=a,width=.5\textwidth,height=4.2cm,xmode=log,ymode=log,xmin=.01,xmax=50,ymin=1e-4,ymax=20,xlabel={$s$},ylabel={room $16-\W/\pi$},grid=major,grid style={black!10}]
\addplot[thick,fd] table{room.dat};\addplot[dashed,black!55,domain=.01:1]{1.9*x^2};\end{axis}
\begin{axis}[at={(a.outer east)},anchor=outer west,xshift=2mm,width=.49\textwidth,height=4.2cm,xmin=0,xmax=1,ymin=0,ymax=1.45,xlabel={$s$ (drawn at $s/(1+s)$)},ylabel={smallest stretch},ytick={0,.5,1},yticklabels={$0$,$\frac12$,$1$},xtick={0,.3333,.5,.6667,.83333,1},xticklabels={$0$,$\frac12$,$1$,$2$,$5$,$\infty$},grid=major,grid style={black!10}]
\addplot[thick,fd] table{crease.dat};\end{axis}\end{tikzpicture}
\caption{The margin below $16\pi$ and the distance from a singular point. \emph{Left:} the distance of the energy from $16\pi$, on logarithmic scales. Near $s=0$ it is close to $\frac{19}{10}\,s^2$ (dashed); the program of Appendix~\ref{other} encloses the factor between $\frac{15}8$ and $\frac{19}{10}$. \emph{Right:} the smallest factor by which $G_\theta$ stretches a tangent direction anywhere on the sphere. The value $0$ would be a crease, a point where the derivative is not injective. Non-rigorous numerics.\label{fig:room}}\end{figure}

\section{Other checks}\label{other}
This appendix lists checks of Claim \ref{explicit} and Proposition \ref{below} by other programs and other readers. Nothing in it is used in either argument.

Several separately written programs with non-rigorous numerics give the same energies for \eqref{flip}, among them $15.3124\,\pi$ at $s=\frac12$, $14.4130\,\pi$ at $s=1$ and $10.9120\,\pi$ at $s=2$. At the centres of four stretches the program inside Lean agrees with them to $10^{-4}\,\pi$ before its remainder bound is added. Non-rigorous numerics also show how far the path stays from a crease: the smallest factor by which $G_\theta$ stretches a direction anywhere on the unit sphere is about $0.193$, near $s=1.14$ (at the round ends it is $1$, and a crease would be $0$; Figure \ref{fig:room}).

\emph{A program outside Lean.} Claim \ref{explicit} was also checked for \eqref{flip} by a separate program with ball arithmetic (Arb \cite{Arb}), written from the formulas in this paper alone. It uses one disc in polar coordinates, Gauss points with error bounds from complex neighbourhoods, and a power series at $s=0$. Given Lemma \ref{sixteen}, it shows that every surface of the eversion is an immersion, that
\begin{align*}
-\tfrac{19}{10}\,\pi s^2\le\W(F_s)-16\pi&\le-\tfrac{15}8\,\pi s^2&&\text{for }|s|\le\tfrac1{64},\\
\W(F_s)&<16\pi-\tfrac{\pi}{2500}&&\text{for }|s|\ge\tfrac1{64},\\
\text{and that}\quad\frac d{ds}\W(F_s)&<0&&\text{for all }s>0.
\end{align*}
So the energy falls all the way from $16\pi$ to $4\pi$ on either side of the halfway surface, in agreement with Proposition \ref{below}. An earlier version of this program covered the previous numbers, without the last line.

\emph{A program by another AI.} ChatGPT (OpenAI) was given this paper and the Lean files and wrote its own check in integer arithmetic with error bounds. It follows the plan of \S\ref{how}, with the same four pieces and the degrees used at that time ($6$ in $a,b$ and $4$ in $\tau$), but with its own code, stretches and subdivision, and it reads no data from the Lean check. On $42$ stretches and $172{,}996$ patches its bounds give
\begin{align*}
\frac{d^2}{ds^2}\W(P(1,s))&<-\tfrac52\,\pi&&\text{for }0\le s\le\tfrac3{25},\\
\W(P(1,s))&<16\pi-\tfrac{\pi}{100}&&\text{for }\tfrac3{25}\le s\le1,\\
\text{and}\quad\W(P(s,1))&<15\pi&&\text{for }0\le s\le1.
\end{align*} By another method, the signs of Bernstein coefficients, it also finds that every surface of the eversion is an immersion. It takes Lemmas \ref{sixteen} and \ref{sym} from this paper. We read the programs and reran them with the same results. All this was for the previous numbers ($\beta_3=\frac14$, $\beta_5=\frac12$). We then put the present numbers into its program for the energy and ran it on the same stretches. Its bounds then give $-\frac72\pi$, $16\pi-\frac{\pi}{50}$ and $\frac{31}2\pi$ in place of the three above, on $173{,}845$ patches. Its separate test for immersions was not repeated. ChatGPT reports that the whole Lean check for the previous numbers ran on its machine with the same result, and that non-rigorous numerics agree with Lean's program at the centres of all $28$ stretches used then to $10^{-4}\,\pi$.

\emph{A second outside reader.} Another AI reader, working from an earlier version of this paper and the Lean files, with the previous numbers, wrote a report. It derived the lemmas of \S\ref{half} and \S\ref{comp} again by hand, ran the whole Lean check and the second checker nanoda on its machine, and compared its own non-rigorous numerics with our energies and with Lean's program at the centres of the stretches, with agreement to $10^{-4}\,\pi$. It found no error that breaks a claim, and listed fourteen smaller points. Those that hold are corrected here. Its main reservation stands: Proposition \ref{below} has no proof that a person can read, and rests on two proof checkers. We read its report and logs and did not rerun its programs.

\emph{An older path.} Claim \ref{explicit} was checked before for a longer formula with $36$ fitted numbers, along which the energy decreases throughout. Lean's kernel accepted it too, and so did two programs outside Lean, one of them with the library Arb \cite{Arb}. Those two programs are not the ones described above, and were not run on \eqref{flip}. Apart from ChatGPT's program and the second reader's numerics, all programs were written by the same AI system.

\section{A second proof that every eversion has a quadruple point}\label{kos}
For Theorem \ref{MBpub}, here is a proof that needs neither the classification nor an example, but quotes a theorem of Koschorke. The lower bound of \S\ref{lower} does not depend on it: it quotes the published theorem, and Lean has checked a different proof, outlined in the last paragraph.

\emph{Reduction to general position.} If no $F_t$ has a quadruple point, then the same holds for every path close enough to $F$ in $C^1$. Indeed, there is a $\delta>0$ such that every map $C^1$-close to some $F_t$ is injective on all balls of radius $\delta$, so that distinct points with the same image are at least $\delta$ apart. (On a small convex chart the projection to a tangent plane of $F_t$ has an almost constant, invertible derivative, which gives a lower Lipschitz bound, uniform for nearby times and $C^1$-close maps; a Lebesgue number of a finite cover by such charts gives $\delta$.) If paths converging to $F$ in $C^1$ all had quadruple points, a subsequence of these would converge, and the limit would be a time and four distinct points that $F$ sends to one point. Paths in general position exist arbitrarily close to $F$. Reparametrise $F$ so that it is constant in $t$ near each end, and replace $F_t$ by
\[ \sum_i\rho_i(t)F_{t_i}, \]
with finitely many times $t_i$ and a smooth partition of unity $\rho_i$ in $t$; this is smooth in $(x,t)$ and keeps the ends. Then add a small polynomial map times a function of $t$ that vanishes near the ends, where the surfaces are embedded. As polynomials take any prescribed values at finitely many distinct points, almost every such perturbation gives general position, also for the pairs $\{x,-x\}$, by the parametric transversality theorem. So it is enough to find a quadruple point when $F$ is in general position.

\emph{The double point surface.} Then the double points form a closed surface $S$: unordered pairs $\{x,y\}$, $x\ne y$, with a time $t$ such that $F_t(x)=F_t(y)$. Going around a loop in $S$ may exchange $x$ and $y$; this defines a class $\alpha\in H^1(S;\mathbb Z/2)$, the class of the double cover of $S$ by the ordered pairs. We evaluate $\alpha^2[S]\in\mathbb Z/2$, the value of $\alpha^2$ on $S$, in two ways.

\emph{First, $\alpha^2[S]=1$.} Let $\lambda$ be the line bundle on $S$ with the line spanned by $x-y$ over $\{x,y\}$. Exchanging $x$ and $y$ reverses $x-y$, so $w_1(\lambda)=\alpha$. As $|x|=|y|$, the vector $x+y$ is orthogonal to $x-y$, so it is a section of $\lambda^\perp\subset S\times\R^3$. The sum $\lambda\oplus\lambda^\perp$ is trivial, so
\[ w(\lambda^\perp)=(1+\alpha)^{-1}=1+\alpha+\alpha^2. \] Hence $\alpha^2[S]=w_2(\lambda^\perp)[S]$ is the parity of the number of zeros of $x+y$, that is, of pairs $\{x,-x\}$ with a time $t$ such that $F_t(x)=F_t(-x)$. Now $F_t(x)-F_t(-x)$ is an odd function of $x$ which goes from $-2x$ to $2x$ or back. For all such families in general position the parity of the number of zeros $(\pm x,t)$ is the same. (An odd map $\Sp\to\R^3$ is a section of the sum of three copies of the tautological line bundle over the projective plane, so such a family is a section of a bundle of rank $3$ over the projective plane times an interval, with prescribed boundary values that are nowhere zero. Two such sections are joined by the straight-line homotopy, which keeps the boundary values, and the parity of the number of zeros of a transverse section does not change under such a homotopy.) The family
\[ 2tx+(1-t^2)\,e_3\times x,\qquad-1\le t\le1, \]
has exactly one, at $t=0$, $x=\pm e_3$, and it is transverse. So the number is odd.

\emph{Second, $\alpha^2[S]$ is the parity of the number of quadruple points.} Close the track $(x,t)\mapsto(F_t(x),t)$ with a ball at each round end; as $F$ is constant in $t$ near the ends, this can be done smoothly. The result is a $3$-sphere immersed in $\R^4$, without new multiple points. At a double point the normals of the two sheets span the normal plane of $S$, and exchanging the sheets reverses its orientation. So $\alpha=w_1(S)$, and $\alpha^2[S]=w_1(S)^2[S]$ is the Euler characteristic of $S$ mod $2$. By Koschorke \cite[Theorem F(b)]{Kos}, for a closed $3$-manifold immersed in $\R^4$ in general position this is the parity of the number of quadruple points. So that number is odd, and there is at least one.

\emph{What Lean checks instead.} The theorem in Lean (\texttt{four\_sheets}) is about every regular homotopy between opposite round spheres, as described in \S\ref{lean}. Its proof uses neither Koschorke's theorem nor general position. It assumes that there is no quadruple point, finds $\alpha^2[S]=1$ in another way, and $\alpha^2[S]=0$ from linking numbers of the double points of sheets pushed to either side, all of it written as sums over a fine grid. The details are in \texttt{FOUR-SHEETS.md}, next to the Lean files. We do not know a reference for the first step or for the combination with Koschorke's theorem; either may well be known.

\need{16\baselineskip}
\section{Code}\label{code}
The program outside Lean for \eqref{flip} (Appendix~\ref{other}) is in the folder \texttt{outside-check/} of the project repository. The programs of ChatGPT and of the second reader are not among the published files.

In the project repository the folder \texttt{certify/exact/lean-kernel/} holds the Lean files for the second argument and the lower bound. \texttt{src/Spec.lean} holds the definitions and \texttt{src/Result.lean} the final theorems. \texttt{check.sh} repeats the whole check (about 19 minutes on four cores, about 10 GB of memory), and \texttt{SECOND=1 ./check.sh} also runs the second checker. SHA-256:
{\small\begin{verbatim}
Spec.lean    faefcea920922ed5dfb8cdfbd154ff6c970ca7acb782f9736c5ee29e789f09a2
Result.lean  f98e44982c59810abf62627c948c35c004dbe535dfbf680e3371fe6cfd08f688
Four.lean    43065d3dcb246d89b5cda77c188b91a08731875c83e9d70ed428a6ca1ba76671
LiYau.lean   a81f2362fb4877a7eaf83bfbdfc700751d1c7561e9478134f139884007ff023b
Real.lean    56434e7568b7b08b8d022ae0619348523fe1e4851d08ceb7f45e69f2af1b4fd9
Half16.lean  11f4df3224c0cabe631f682208f3a466523b44d60e4e94104fc0a328465aa627
Exists.lean  264c2266d9309081ae2e30933f48c2b3def9a2f3541e1587fb203334af8ef25c
\end{verbatim}}

The Lean files for the steps of the argument by hand that have been checked (\S\ref{h:remarks}) are in the folder \texttt{hand-proof/lean/}. Its \texttt{README.md} lists the theorems, and \texttt{check.sh} there repeats the check in about two minutes, with the second checker if \texttt{SECOND=1} is set. It uses some of the files above.

\begin{thebibliography}{99}\small\setlength{\itemsep}{3pt}
\bibitem{Apery} F. Ap\'ery, \emph{An algebraic halfway model for the eversion of the sphere}, with an appendix by B. Morin, Tohoku Math. J. 44 (1992), 103--150.
\bibitem{Bryant} R. L. Bryant, \emph{A duality theorem for Willmore surfaces}, J. Differential Geom. 20 (1984), 23--53.
\bibitem{vDMN} F. van Doorn, P. Massot, O. Nash, \emph{Formalising the $h$-principle and sphere eversion}, in: Proc. 12th ACM SIGPLAN Int. Conf. on Certified Programs and Proofs (CPP 2023), ACM, 2023, 121--134.
\bibitem{Ekholm} T. Ekholm, \emph{Regular homotopy and total curvature II: sphere immersions into $3$-space}, Algebr. Geom. Topol. 6 (2006), 493--512; arXiv:math/0310266.
\bibitem{FSKBHC} G. Francis, J. M. Sullivan, R. B. Kusner, K. A. Brakke, C. Hartman, G. Chappell, \emph{The minimax sphere eversion}, in: Visualization and Mathematics (H.-C. Hege, K. Polthier, eds.), Springer, 1997, 3--20.
\bibitem{HMB} J. Hirsch, E. Mäder-Baumdicker, \emph{On the index of Willmore spheres}, J. Differential Geom. 124 (2023), 37--79; arXiv:1905.04185.
\bibitem{HKMB} J. Hirsch, R. Kusner, E. Mäder-Baumdicker, \emph{Geometry of complete minimal surfaces at infinity and the Willmore index of their inversions}, Calc. Var. Partial Differential Equations 63 (2024), Paper No. 190; arXiv:2110.14367.
\bibitem{HMS} C. J. Houghton, N. S. Manton, P. M. Sutcliffe, \emph{Rational maps, monopoles and Skyrmions}, Nuclear Phys. B 510 (1998), 507--537; arXiv:hep-th/9705151.
\bibitem{Hughes} J. F. Hughes, \emph{Another proof that every eversion of the sphere has a quadruple point}, Amer. J. Math. 107 (1985), 501--505.
\bibitem{Arb} F. Johansson, \emph{Arb: efficient arbitrary-precision midpoint-radius interval arithmetic}, IEEE Trans. Comput. 66 (2017), 1281--1292; arXiv:1611.02831.
\bibitem{KN} S. Kato, K. Nomura, \emph{On the weights of end-pairs in $n$-end catenoids of genus zero}, Osaka J. Math. 41 (2004), 507--532.
\bibitem{KUY} S. Kato, M. Umehara, K. Yamada, \emph{An inverse problem of the flux for minimal surfaces}, Indiana Univ. Math. J. 46 (1997), 529--559; arXiv:dg-ga/9709006.
\bibitem{Kos} U. Koschorke, \emph{Multiple points of immersions, and the Kahn--Priddy theorem}, Math. Z. 169 (1979), 223--236.
\bibitem{Kusner} R. Kusner, \emph{Conformal geometry and complete minimal surfaces}, Bull. Amer. Math. Soc. 17 (1987), 291--295.
\bibitem{Kusner89} R. Kusner, \emph{Comparison surfaces for the Willmore problem}, Pacific J. Math. 138 (1989), 317--345.
\bibitem{Kusner95} R. Kusner, \emph{On the minimax sphere eversion}, unpublished note, July 1995, \url{https://new.math.uiuc.edu/oldnew/laterna/minimax/}.
\bibitem{KSch} R. Kusner, N. Schmitt, \emph{The spinor representation of surfaces in space}, arXiv:dg-ga/9610005 (1996).
\bibitem{KS04} E. Kuwert, R. Sch\"atzle, \emph{Removability of point singularities of Willmore surfaces}, Ann. of Math. 160 (2004), 315--357.
\bibitem{LN} T. Lamm, H. T. Nguyen, \emph{Branched Willmore spheres}, J. reine angew. Math. 701 (2015), 169--194; arXiv:1112.2877.
\bibitem{LMR} T. Lan, D. Martino, T. Rivi\`ere, \emph{The analysis of Willmore surfaces and its generalizations in higher dimensions}, J. Math. Study 59 (2026), 80--188; arXiv:2511.01777.
\bibitem{Lean} L. de Moura, S. Ullrich, \emph{The Lean 4 theorem prover and programming language}, in: CADE 28, Springer, 2021, 625--635.
\bibitem{LY} P. Li, S.-T. Yau, \emph{A new conformal invariant and its applications to the Willmore conjecture and the first eigenvalue of compact surfaces}, Invent. Math. 69 (1982), 269--291.
\bibitem{MakBerz} K. Makino, M. Berz, \emph{Taylor models and other validated functional inclusion methods}, Int. J. Pure Appl. Math. 4 (2003), 379--452.
\bibitem{MBS} E. Mäder-Baumdicker, J. Seidel, \emph{The Willmore energy landscape of spheres and avoidable singularities of the Willmore flow}, Forum of Mathematics, Sigma 14 (2026), e134, doi:10.1017/fms.2026.10282; arXiv:2506.23359.
\bibitem{MN} F. C. Marques, A. Neves, \emph{Min-max theory and the Willmore conjecture}, Ann. of Math. 179 (2014), 683--782; arXiv:1202.6036.
\bibitem{MNsurvey} F. C. Marques, A. Neves, \emph{The Willmore conjecture}, Jahresber. Dtsch. Math.-Ver. 116 (2014), 201--222; arXiv:1409.7664.
\bibitem{Martino} D. Martino, \emph{Classification of branched Willmore spheres}, arXiv:2306.07965; journal version in Proc. Amer. Math. Soc. 154 (2026), 1541--1556.
\bibitem{Mic21} A. Michelat, \emph{On the Morse index of branched Willmore spheres in $3$-space}, Calc. Var. Partial Differential Equations 60 (2021), Paper No. 126; arXiv:1905.05742.
\bibitem{MR22} A. Michelat, T. Rivi\`ere, \emph{The classification of branched Willmore spheres in the $3$-sphere and the $4$-sphere}, Ann. Sci. \'Ec. Norm. Sup\'er. 55 (2022), 1199--1288; arXiv:1706.01405.
\bibitem{MS} A. Mondino, C. Scharrer, \emph{Existence and regularity of spheres minimising the Canham--Helfrich energy}, arXiv:1904.12074 (2019).
\bibitem{MP} B. Morin, J.-P. Petit, \emph{Le retournement de la sph\`ere}, Pour la Science 15 (1979), 34--49; reprinted in: Les progr\`es des math\'ematiques, Belin, Paris, 1980, 32--45.
\bibitem{MR14} S. M\"uller, M. R\"oger, \emph{Confined structures of least bending energy}, J. Differential Geom. 97 (2014), 109--139; arXiv:1308.2530.
\bibitem{MRS} M. Müller, F. Rupp, C. Scharrer, \emph{Short closed geodesics and the Willmore energy}, J. Differential Geom. 132 (2026), 429--459; arXiv:2304.01809.
\bibitem{Nowik} T. Nowik, \emph{Quadruple points of regular homotopies of surfaces in 3-manifolds}, Topology 39 (2000), 1069--1088; arXiv:math/9808046.
\bibitem{Riv} T. Rivière, \emph{Willmore minmax surfaces and the cost of the sphere eversion}, J. Eur. Math. Soc. 23 (2021), 349--423; arXiv:1512.08918.
\bibitem{Rump} S. M. Rump, \emph{Verification methods: rigorous results using floating-point arithmetic}, Acta Numer. 19 (2010), 287--449.
\bibitem{Sauv} D. Sauvaget, \emph{A simple eversion of the $2$-sphere with a unique quadruple point}, arXiv:2209.01865 (2022).
\bibitem{Simon} L. Simon, \emph{Existence of surfaces minimizing the Willmore functional}, Comm. Anal. Geom. 1 (1993), 281--326.
\bibitem{SmaleImm} S. Smale, \emph{A classification of immersions of the two-sphere}, Trans. Amer. Math. Soc. 90 (1959), 281--290.
\bibitem{SmaleDiff} S. Smale, \emph{Diffeomorphisms of the $2$-sphere}, Proc. Amer. Math. Soc. 10 (1959), 621--626.
\bibitem{Sul} J. M. Sullivan, \emph{``The Optiverse'' and other sphere eversions}, in: Bridges 1999, 265--274; arXiv:math/9905020.
\end{thebibliography}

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
    c = (7-5*r)*w.conj() + w**3/3 + 0j
    q = -3j*w.conj()*Z; s = 1j*w.conj(); k = (1+t*t)**-1.5
    return np.array([A[0]/C + t*c.real + t*t*q.real + t**3*s.real, A[1]/C + t*c.imag + t*t*q.imag + t**3*s.imag,
                     A[2]/C + t*(4*Z - 4*X*Y/3) - 5*t*t*r - t**3*Z])*k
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

# PART 4. What Lean was asked, and what is trusted

The other Lean files hold the computation and the proof that it is right. They are in the zip.

## FILE TRUST.md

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
| Rules for integrals, π > 0 | yes (`Integral.lean`, `Bounds.lean`, `Pi.lean`). The integral of f from a to b is defined as F(b) - F(a) with F' = f, over the square as an integral of integrals. Those in the energy exist (`energy_exists`) | - |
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

## FILE Result.lean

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
theorem corner_neg {s : α} : corner (-s) = ((corner s).1, -(corner s).2) := by
  unfold corner; grind
theorem corner_0 : corner (0 : α) = (1, 0) := by
  unfold corner; grind
theorem corner_1 : corner (1 : α) = (0, 1) := by
  unfold corner; grind
/-- the flip ends in the round sphere and in the same sphere with opposite places -/
theorem flip_opposite_ends (r3 : α) : OppositeEnds (flipAt r3) := by
  have o := OrderedRing.zero_lt_one (R := α)
  refine ⟨1, (fun | 0 => 0 | 1 => 1 | 2 => 0), (fun | 0 => 1 | 1 => 0 | 2 => 0), (fun | 0 => 0 | 1 => 0 | 2 => -1), o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp only [dot]; grind)
  · intro a b; funext c; unfold flipAt; rw [corner_1]; refine (path_ends r3 a b c).2.1.trans ?_
    match c with | 0 | 1 | 2 => simp only [frame, U3]; grind
  · intro a b c; unfold flipAt; rw [corner_neg, corner_1]; refine (path_ends r3 a b c).2.2.trans ?_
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
    unfold flipAt; rw [corner_neg]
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
