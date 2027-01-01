s=open('../paper/paper.tex').read()
def cut(a,b): i=s.index(a); return s[i:s.index(b,i)]
tech=cut(r"\section{Definitions}",r"\section{Limitations}")   # definitions, the argument by hand, the lower bound
bib=s[s.index(r"\begin{thebibliography}"):]   # references, to the end of the file
assert r'\bibitem{KS04}' in bib
app=r"\renewcommand{\thesubsection}{\thesection.\Roman{subsection}}"+"\n"+cut(r"\section{A second argument: one formula, checked in Lean}",r"\begin{thebibliography}")   # the five appendices
def figof(l): k=s.index(r"\label{fig:"+l+"}"); i=s.rindex(r"\begin{figure}",0,k); e=r"\end{figure}"; return s[i:s.index(e,k)]+e
fig=figof("flip")   # the whole flip (in the introduction of the paper)
passfig=figof("pass")
defs=cut(r"\usetikzlibrary{positioning",r"\newtheorem")
sources=cut(r"\section{Which sources were read, and what rests on them}",r"\section*{Credits}").replace(r"\section{Which sources were read, and what rests on them}",r"\section{Which sources were read}")
R=[(r"\begin{proof}[Derivation of Claim \ref{explicit}]",r"\begin{proof}[Putting \ref{explicit} together]"),
("Proposition \\ref","Computed step \\ref"),("Propositions \\ref","Computed steps \\ref"),("Lemma \\ref","Step \\ref"),("Lemmas \\ref","Steps \\ref"),
("Claim \\ref","Goal \\ref"),("Theorem \\ref","Published result \\ref"),
(r"\subsection{What the proof assistant has checked}",r"\subsection{What Lean has checked}")]
assert tech.count(R[0][0])+app.count(R[0][0])==1 and app.count(R[-1][0])==1
for a,b in R: tech=tech.replace(a,b); app=app.replace(a,b)
app=app.replace("How the bounds are guaranteed","How the programs bound the energy")
assert "[h]" not in tech+app+fig+passfig
pre=r"""\documentclass[11pt]{article}
\usepackage[T1]{fontenc}\usepackage{lmodern}\usepackage[margin=1in]{geometry}\usepackage{microtype,amsmath,amsthm,amssymb,booktabs,caption,graphicx,pgfplots,xcolor,listings,longtable,float,fancyhdr,enumitem}
\usepackage[colorlinks,linkcolor=blue!50!black,citecolor=blue!50!black,urlcolor=blue!50!black]{hyperref}\pgfplotsset{compat=1.17}"""+defs+r"""
\theoremstyle{definition}\newtheorem{claim}{Goal}[section]\newtheorem{lemma}[claim]{Step}\newtheorem{prop}[claim]{Computed step}\newtheorem{fact}[claim]{Published result}\newtheorem{defn}[claim]{Definition}\newtheorem{rem}[claim]{Remark}
\renewcommand{\proofname}{Our reasoning}\renewcommand{\qedsymbol}{}
\newcommand{\E}{\mathcal E}\newcommand{\step}[1]{\par\addvspace{6pt}\noindent\textbf{#1}\enspace}
\newcommand{\W}{\mathcal W}\newcommand{\R}{\mathbb R}\newcommand{\C}{\mathbb C}\newcommand{\Sp}{\mathbb S^2}\newcommand{\Ps}{\Psi}\DeclareMathOperator{\re}{Re}\DeclareMathOperator{\im}{Im}
\lstset{basicstyle=\ttfamily\scriptsize,breaklines=true,columns=fullflexible,frame=single,rulecolor=\color{black!30}}
\newcommand{\known}{{\small\sffamily\color{green!40!black}[known]}}\newcommand{\ours}{{\small\sffamily\color{red!65!black}[ours, unchecked]}}
\emergencystretch=3em\captionsetup[table]{skip=6pt}\setlength{\headheight}{14pt}\pagestyle{fancy}\fancyhf{}\lhead{\small Study notes. Not checked by a mathematician.}\rhead{\small\thepage}
\setlist{itemsep=3pt,topsep=4pt}
% layout: more room around formulas, as in the paper
\linespread{1.06}\setlength{\jot}{7pt}\renewcommand{\arraystretch}{1.15}
\makeatletter\g@addto@macro\normalsize{\setlength\abovedisplayskip{12pt plus 3pt minus 5pt}\setlength\belowdisplayskip{12pt plus 3pt minus 5pt}\setlength\abovedisplayshortskip{7pt plus 3pt minus 3pt}\setlength\belowdisplayshortskip{9pt plus 3pt minus 4pt}}\makeatother
% numbered asides ("What we did here"); the argument does not use them
\newcounter{did}\newcommand{\did}[2]{\par\addvspace{10pt plus 2pt}\refstepcounter{did}\noindent{\setlength{\fboxsep}{8pt}\fcolorbox{black!55}{black!4}{\parbox{\dimexpr\linewidth-2\fboxsep-2\fboxrule\relax}{\small\setlength{\parskip}{3pt}\textbf{What we did here \thedid: #1.}\enspace#2}}}\par\addvspace{10pt plus 2pt}}
\newcommand{\need}[1]{\par\begingroup\dimen0=\pagegoal\advance\dimen0-\pagetotal\ifdim\dimen0<#1\relax\newpage\fi\endgroup}
\begin{document}
\begin{center}{\LARGE Turning a sphere inside out}\\[6pt]{\large Study notes on how much bending it takes}\\[8pt]
1 January 2027. Written by Claude, an AI system, while exploring the question with a curious non-mathematician.\end{center}

\noindent\fbox{\parbox{.97\textwidth}{\textbf{What this is.} Notes from an exploration, not a research paper. They set out what mathematicians have already found, what we tried, and what we could not verify. Nothing here should be cited as a result. Most of the ideas belong to the people named in the text.}}

\part*{Part A. The notes}
\section{The question}
A sphere made of an imaginary material that may pass through itself, but must never crease or tear, can be turned inside out. Smale showed this in 1959 \cite{SmaleImm}. Along the way the surface has to bend. The \emph{bending energy} (Willmore energy) adds up the square of the average curvature $H$ over the surface:
\[ \W=\int H^2\,dA. \]
It does not depend on size, and every round sphere has $\W=4\pi$, the smallest value there is. The question we followed: \emph{how high must the bending energy go at the worst moment of turning a sphere inside out?}

\section{What is known, and who found it}
\begin{itemize}
\item \textbf{It must reach at least $16\pi$.} \known{} Max and Banchoff showed that at some moment four sheets of the surface pass through one point; in 1981 (as reported by Hughes \cite{Hughes}). He gave another proof, and Nowik \cite{Nowik} a shorter route through part of theirs. Li and Yau \cite{LY} showed that $k$ sheets through one point cost at least $4\pi k$.
\item \textbf{There is a natural halfway shape at exactly $16\pi$.} \known{} Morin found the kind of halfway shape \cite{MP}. Bryant \cite{Bryant} classified the spheres where the bending energy is balanced (its critical points), and Kusner \cite{Kusner} gave explicit formulas \cite{Kusner89} for the one used here.
\item \textbf{From below $8\pi$ the way down is known.} \known{} Kuwert and Sch\"atzle \cite{KS04} showed that a sphere with energy at most $8\pi$ relaxes smoothly to a round one.
\item \textbf{Kusner's conjecture, from the early 1980s: $16\pi$ is enough.} \known{} as a conjecture. His plan was to start at the halfway shape and let the energy carry the surface downhill to a round sphere on either side \cite{Kusner95}. Three statements go with this plan: that a flip exists which never goes above $16\pi$ (called the $16\pi$-Conjecture, with the year 1984, in \cite{MBS}, which also settles a related question up to $12\pi$); that $16\pi$ is the lowest possible peak (asked as an open problem in \cite{Riv}); and that the downhill flow itself carries the halfway shape to a round sphere (called the $16\pi$ conjecture in \cite{HKMB}; in \cite{LMR} the name covers the second and the third together). We found all three still listed as open. These notes are about the first. With the floor above it gives the second when every flip is allowed; \cite{Riv} allows flips of one type only, and we have not checked that ours are of that type. It says nothing about the third, because our paths are not the downhill flow.
\item \textbf{Computer pictures say yes.} \known{} Francis, Sullivan, Kusner, Brakke, Hartman and Chappell pushed Kusner's shape downhill on a computer and watched it relax to a round sphere \cite{FSKBHC}. Repeating this with a quarter turn gives the whole eversion; the film \emph{The Optiverse} shows it \cite{Sul}. These runs used meshes of one to two thousand triangles and carry no error bounds. Sullivan points out that theory does not promise in advance that the surface stays smooth.
\end{itemize}

\section{What we tried}
We tried two ways. Neither uses the other, and they show different things. The paper, and Part B of these notes, call them the first and the second argument.

\subsection*{First way: by hand, with no computer}
This way was written on 1 January 2027, after the second. It builds the flip from pieces whose energy can be worked out on paper.
\begin{enumerate}
\item Start at a halfway shape at exactly $16\pi$: a minimal surface with four flat ends, closed up by an inversion. \known{} (Bryant \cite{Bryant}, Kusner \cite{Kusner})
\item Bend the minimal surface so that its ends are no longer flat but widen like the ends of a catenoid, the shape of a soap film between two rings. Closed up at infinity, a minimal sphere with four ends costs exactly $16\pi$, however it is bent (Step \ref{h:four}). \known{}
\item Cut off each widening end and close it with a piece of a round sphere that touches it. This saves energy, so the cost drops below $16\pi$ (Step \ref{h:caps}). Closing an end with a touching sphere is an idea of M\"ader-Baumdicker and Seidel \cite{MBS}; that it works here, where there is no room to spare, is \ours{}
\item Let the surface turn into a chain of three catenoid necks between round spheres, and close the necks by explicit formulas: first the two outer ones, which brings the cost down to about $8\pi$, then the last one, which brings it down to $4\pi$. \ours{}
\item The other half of the flip is the mirror image. \ours{}
\end{enumerate}
This way shows only that a flip at or below $16\pi$ exists. It gives no formula for the whole flip, and its constants are only ``large enough'' and ``small enough''. Lean has checked some of its steps, not the whole; the list is in Section \ref{h:remarks}. Other sessions of the same AI system read it and tried to break it. The working is in Sections \ref{h:plan} to \ref{h:remarks}.

\subsection*{Second way: one formula, checked by computer}
This way gives one exact flip, along which the energy falls all the way from $16\pi$ to $4\pi$, and Lean has checked it. The working is in Appendix \ref{formula}.

We started from the same minimal surface as Francis, Sullivan, Kusner and their coauthors, closed up in the same way by an inversion, and used the same quarter turn. There are two differences. Their surfaces follow the energy downhill, ours follow one fixed formula. And we asked the computer for limits on the error, not only for a picture.
\begin{enumerate}
\item Start at Kusner's halfway shape, at exactly $16\pi$. \known{}
\item Write the whole flip as one short formula. If $\Psi$ is the halfway shape, the shape at time $s$ is $\Psi+s\,U_1+s^2\,U_2+s^3\,U_3$, where $U_1,U_2,U_3$ are short expressions with plain numbers such as $7$, $5$ and $\frac13$ (Appendix \ref{comp}). The time runs from $-\infty$ to $\infty$, like a clock that slows down near both ends. The last term wins in the end, and it is a round sphere: one way round for $s\to\infty$, inside out for $s\to-\infty$. \ours{}
\item Get the other half for free. Changing the sign of $s$ gives the same surface after a quarter turn. The idea is Morin's \cite{Apery,MP}; that it fits this formula is exact algebra. \ours{}
\item Have a computer show, for whole stretches of time at once, that no crease appears and that the energy keeps falling, from $16\pi$ at the halfway moment down to $4\pi$ at the round sphere. The proof assistant Lean checks each step of that computation. \ours{}
\end{enumerate}
"""+fig+r"""
So the energy climbs from $4\pi$ to $16\pi$ and comes down again. It only rises and then only falls; Lean checks this too. The next picture shows it as a walk over a mountain pass.
"""+passfig+r"""

\subsection*{What became simpler in the second way}
The formula is in its seventh version. Each change replaced something hard to check by something easier.
\begin{center}\small\begin{tabular}{p{.40\textwidth}p{.50\textwidth}}\toprule Before&Now\\\midrule
Four straight stretches with two bumps, then a cubic path, then a separate last stretch&One formula, no corners\\
$216$ fitted numbers on the first path that passed a check with error bounds, then $36$ in one formula, with up to seven digits&Eight simple ones: $\frac3{16},7,5,\frac13,4,\frac23,3,5$. They are dials, not special values: one setting that works is all the argument needs, and nearby settings work too\\
Three programs, each needing trust in a compiler or a library&One computation, every step of which Lean's core accepts\\
Two published theorems on the flow that rounds off a sphere, and one on relabelling a sphere&Not needed; the end is exactly round, with every point where it belongs\\
A lemma on how the two halves join&The sign of $s$\\
The fact that the halfway shape is balanced&Not needed; it follows from the symmetry that the energy is level at $s=0$\\
A quoted theorem that every flip has four sheets meeting, which itself needs a known example of a flip&A more direct argument that needs no example (Appendix \ref{kos}); Lean checks a version of it\\\bottomrule\end{tabular}\end{center}
All of this is new here and checked by AI only.

\subsection*{Where else the same things show up}
None of this is used in the argument. These are places in other sciences where the same objects appear.
\begin{itemize}
\item \emph{Springy plates and shells.} The bending energy was proposed by Poisson and by Germain in the early 1800s to describe elastic shells (as recounted in \cite{MN}).
\item \emph{Cell membranes.} Canham proposed an energy of this kind in 1970 to explain the dented shape of red blood cells, and it is one part of Helfrich's energy for cell membranes (1973) \cite{MS}. Marques and Neves also recount that vesicles in the shape of a ring were observed in the laboratory in 1991 \cite{MN}.
\item \emph{A model of the atomic nucleus.} A map that physicists use in the Skyrme model to describe a nucleus of three particles \cite{HMS} is, after a rotation, the map that records which way Kusner's minimal surface faces at each point. We checked this by direct computation. The map is shared; the energies are different ones.
\item \emph{Computer graphics.} The computed eversion of Sullivan and his coauthors became the film \emph{The Optiverse} \cite{Sul}.
\end{itemize}

\subsection*{What the enclosed volume says}
A sphere has positive volume, and the same sphere inside out has negative volume when inside and outside are counted with a sign. So somewhere on the way the signed volume must pass through zero.
\begin{itemize}
\item At the halfway shape it is exactly zero, because the quarter-turn symmetry swaps inside and outside.
\item On an earlier cubic route it moves steadily away from zero (ordinary numerics at 41 points): relative to a round sphere of the same area it is $0$, $0.24$, $0.51$, $0.69$, $0.78$, $0.83$ at $s=0,\frac15,\frac25,\frac35,\frac45,1$. So volume can serve as a clock for that route, and the halfway shape is the only moment on it, among those tried, where it is zero.
\item It also gives a short argument for a weaker floor. A surface with zero signed volume cannot be free of self-contact, because then it would be embedded and enclose a real positive volume. So two different points of the sphere go to the same place. That is the theorem of Li and Yau \cite{LY} with $k=2$, and the cost is at least $8\pi$. So \emph{every} flip costs at least $8\pi$ for this simple reason. The step from $8\pi$ to $16\pi$ needs the four-sheet theorem; volume alone does not give it. We expect this remark is known.
\end{itemize}

\subsection*{The space sealed off from the outside}
(This was computed for the earlier cubic route.) Now forget signs and measure all the space that is cut off from the outside world, whichever side of the surface faces it (ordinary numerics on a fine grid, with the surface scaled to a fixed area; a round sphere counts as $1$).
\begin{figure}[H]\begin{tikzpicture}\begin{axis}[width=.92\textwidth,height=5cm,xmin=-1,xmax=1,ymin=0,ymax=.9,xlabel={position along the flip ($0$ is the halfway shape)},ylabel={sealed-off space}]
\addplot[thick,blue!70!black] table{sealed.dat};\addplot[dashed,black!60] coordinates{(.17,0)(.17,.9)};\addplot[dashed,black!60] coordinates{(-.17,0)(-.17,.9)};\end{axis}\end{tikzpicture}
\caption{Sealed-off space along the earlier cubic route, before the final rounding. The left half is the mirror image of the right half.}\end{figure}
\begin{itemize}
\item At the halfway shape there are nine sealed chambers, about $0.36$ in all: four equal lobes, two counted $+$ and two counted $-$, which is why the signed volume cancels; four small side pockets; and one pocket in the middle.
\item Just after the halfway shape (by $s=0.005$) three of the pockets have opened to the outside, so the total drops suddenly to about $0.30$. All four sheets meet at one point only at the halfway shape, and moving off it lets the pockets leak.
\item From there two things compete. The two $-$ lobes and the remaining pockets shrink, and the main $+$ chamber grows. At first the shrinking is a little faster. The two balance at about $s=0.165$, where the total is smallest, about $0.27$. After that the growth wins.
\item By symmetry there is an equal low point at $s=-0.165$. The curve is symmetric about the halfway shape, not about either low point.
\item The bending energy does nothing special at the low point: it is about $15.94\pi$ there and falling. The low point also depends on the route, so it is a feature of this route and not of the flip in general.
\item On that earlier route the energy falls most slowly, away from the start, near $s=0.3$. In the same stretch the last overlaps vanish: the $-$ lobes at about $0.27$ and the double overlap at about $0.35$. We have not shown that one causes the other. On the present route the energy falls most slowly near $s=0.59$ (ordinary numerics); the sealed-off space was not computed again for it.
\end{itemize}

\subsection*{Two side ideas}
\begin{itemize}
\item \emph{Closing the energy curve into a loop.} Doing the flip twice does bring every point of the sphere back to where it started, so the energy traces a closed loop with two equal humps, from $4\pi$ to $16\pi$ and back, twice. This is true but says nothing new about how high the humps must be. On a route where the energy only rises and then only falls, as on ours, one can choose the clock so that each hump is exactly $4\pi+12\pi\cos^2$ of an angle. That works for any such route, so the shape of the curve carries no information.
\item \emph{Sine, cosine, tangent and their inverses.} Replacing $s$ everywhere by $\tan s$, $\arctan s$ or any other steadily increasing function gives the same shapes at different times, so only mixtures can matter. We searched for routes built from mixtures (ordinary numerics, $14$ short searches). With three shape lists, one sine and cosine mixture reached $7.6\pi$ while staying at or below $16\pi$ at the times tried, just as the cubic does, and its search was a little quicker. A second one and an arctangent mixture also reached $7.6\pi$ but went slightly over $16\pi$ on the way, and a tangent mixture had only reached $13.5\pi$ when its time ran out. With two lists, none of the mixtures reached $8\pi$, and neither did the plain powers. So trigonometric routes work but are not better than the cubic. The tangent does help in one place. With $s=\tan\theta$ the present formula becomes a cubic in $\cos\theta$ and $\sin\theta$, and the endless time $s$ becomes a quarter turn of an angle on each side.
\end{itemize}

If every step of either way held up, it would show that $16\pi$ is enough. \textbf{We are not claiming that it does.} That is for someone qualified to judge.

\section{How far we trust it}
What speaks for it:
\begin{itemize}
\item The two ways are separate arguments, so a mistake in one does not spoil the other.
\item For the second way, Lean \cite{Lean} accepts a proof of the whole computation, for the energy as it is defined there (Appendix \ref{lean}). Its core does all the arithmetic. A second checker, nanoda, accepts it too. For the previous numbers ($\frac14$ and $\frac12$ in place of $\frac13$ and $\frac23$) ChatGPT reports that the same check ran to the end on its own machine (all 47 files, 44 minutes). That is a repeat with the same files and the same Lean, not a new argument, and it ran the second checker on part of the proof only. A second outside AI reader sent logs of the same kind: there the whole check passed, and the second checker accepted the whole proof.
\item Two programs with ordinary numerics give the same energies.
\item A separate program outside Lean, with other methods (Arb ball arithmetic), confirms that the formula never creases and stays below $16\pi$ except at the halfway shape. ChatGPT, another AI, wrote one more check of its own, which agreed for the previous numbers; its energy part, with the new numbers put in by us, agrees too.
\item An earlier version of the path, a longer formula, was checked in the same way, and by two more programs with other methods. So the claim was reached along two different paths.
\item AI readers asked to find faults, ChatGPT among them, found several, which were fixed, and none that sinks the argument.
\end{itemize}
What speaks for caution:
\begin{itemize}
\item \textbf{No mathematician has looked at it.} One AI system wrote the argument and all the programs and checks but ChatGPT's, so they may share a blind spot.
\item A conjecture that has been open for about forty years is a strong reason to suspect a mistake we have not found.
\item Lean takes no theorem as given any more. But it cannot say whether the definitions are the right ones.
\item What was read, how, and what was not is listed below.
\item Of the first way, the one by hand, Lean has checked some steps only (Section \ref{h:remarks}). It was written in one day and has been read only by other sessions of the same AI system.
\item Three AI-run searches for earlier work, the second by ChatGPT with 36 sources and the third for the way by hand, found no proof or disproof of such a flip. A search cannot show that there is none, so someone may have done this already.
\end{itemize}
"""+sources+r"""
\section{Questions we would ask a mathematician}
\begin{enumerate}
\item Has this already been done, or is there a known reason why it cannot work?
\item Is the one formula right, and does the change of sign really give the second half (Step \ref{sym})?
\item Is the short argument that four sheets must meet (Appendix \ref{kos}) known in this form?
\item Is the way the program bounds the slope of the energy sound in principle (Appendix \ref{how})?
\item In the way by hand: is the estimate for closing a widening end with a touching sphere right (Step \ref{h:caps}), and are the constants in Section \ref{h:s4} chosen in a sound order?
\end{enumerate}

\section{Credits}
\emph{Ideas.} The question and the plan are Kusner's \cite{Kusner95}, first carried out numerically by Francis, Sullivan, Kusner, Brakke, Hartman and Chappell with Brakke's Surface Evolver \cite{FSKBHC,Sul}. Eversions through a halfway model go back to Shapiro, Phillips and Morin \cite{Sul}, with a simplification by Froissart \cite{MP,Apery}. The fact that its Morse index is one (in short: essentially one way down), and the shape of that direction, come from Hirsch and M\"ader-Baumdicker \cite{HMB} and from Hirsch, Kusner and M\"ader-Baumdicker \cite{HKMB}.
In the way by hand, closing a growing end with a touching sphere and the distinction between good and wrong sides are due to M\"ader-Baumdicker and Seidel \cite{MBS}; the other sources of that argument are named in Section \ref{h:remarks}.
We also use Sard's theorem and the divergence theorem. The energy is named after Willmore. Rivi\`ere \cite{Riv} studies the cost of eversions from another side.
\emph{Methods.} Interval arithmetic \cite{Rump} and Taylor models \cite{MakBerz} are standard tools.
\emph{Software.} Python, NumPy, Rust, Lean 4, nanoda and \LaTeX.
\emph{Who did the work.} Claude, an AI system made by Anthropic, wrote both arguments, the notes and all the programs and checks but one: ChatGPT (OpenAI) wrote a check of its own, one step of Appendix \ref{kos} comes from its review, and its literature search supplied ten of the references and the distinction between the three statements of the conjecture. A person set the direction, asked the questions and supplied ten of the papers. None of the mathematicians named here has seen or endorsed these notes.

\clearpage
\part*{Part B. The working, unverified}
This part keeps the technical detail for anyone who wants to check it. It uses the usual shape of definitions and steps because that makes mistakes easier to find, not because the steps are established. Everything marked ``Goal'', ``Step'' or ``Computed step'' is our own working unless a source is named. ``Published result'' means a theorem by the people cited.
\section{What the working tries to show}
\begin{claim}\label{main} There is a sphere eversion along which the Willmore energy never exceeds $16\pi$.\end{claim}
\begin{claim}\label{sharp} Given Goal \ref{main}, the least possible value of $\sup_\theta\W(E_\theta)$ over all eversions is exactly $16\pi$.\end{claim}
The supremum may be infinite for some eversions, because a regular homotopy is continuous only in $C^1$ and the energy involves second derivatives; the goal is about the least value over all eversions, which the paths of both arguments attain. The second goal says nothing about weaker ($W^{2,2}$) paths, nor about Rivi\`ere's number \cite{Riv}, which is defined for paths homotopic to the Froissart--Morin eversion. Whether either of our paths is in that class was not checked.

Sections \ref{h:plan} to \ref{h:remarks} give the first argument for Goal \ref{main}, by hand. Appendix \ref{formula} gives the second, by one formula; its Goal \ref{explicit} says more, namely that the energy falls all the way on that path. Lean has checked the second argument and the lower bound (Section \ref{lower}). Of the first it has checked some steps only (Section \ref{h:remarks}).
"""
open('notes.tex','w').write(pre+tech+"\\clearpage\n\\appendix\n"+app+bib)
