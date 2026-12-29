s=open('../paper/paper.tex').read()
def cut(a,b): i=s.index(a); return s[i:s.index(b,i)]
tech=cut(r"\section{Definitions}",r"\section{Limitations}")
bib=cut(r"\begin{thebibliography}",r"\appendix")
app=s[s.index(r"\section{Code and data}"):]
fig=cut(r"\begin{figure}[t]\includegraphics",r"\end{figure}")+r"\end{figure}"
fplot=cut(r"\begin{figure}[h]\begin{tikzpicture}\begin{axis}[width=.92\textwidth,height=5.2cm,xmin=0,xmax=1,",r"\end{figure}")+r"\end{figure}"
plot=cut(r"\begin{figure}[h]\begin{tikzpicture}",r"\end{figure}")+r"\end{figure}"
tech=tech.replace(fig,"").replace(plot,"").replace(fplot,"")
fplot=fplot.replace("[h]","[H]")
R=[("Immersion is proved cell by cell.","Immersion is checked cell by cell."),
("explicit polynomial $q$ and prove $","explicit polynomial $q$ and check $"),
(r"\emph{Proof of Proposition \ref{start} from the computation.}",r"\emph{How \ref{start} follows from the computation.}"),
(r"\qed",""),(r"\begin{proof}[Derivation of Claim \ref{main}]",r"\begin{proof}[Putting \ref{main} together]"),
("Proposition \\ref","Computed step \\ref"),("Propositions \\ref","Computed steps \\ref"),("Lemma \\ref","Step \\ref"),("Lemmas \\ref","Steps \\ref"),
("Claim \\ref","Goal \\ref"),("Theorem \\ref","Published result \\ref"),
(r"\section{What a proof assistant has checked}",r"\section{What Lean has checked}"),
(r"\section{Attempts to break the computation}",r"\section{How we tried to break the computation}"),
(r"\begin{fact}[by the argument of Hughes {\cite[Theorem 1]{Hughes}}]",r"\begin{lemma}[after Hughes {\cite[Theorem 1]{Hughes}}]"),("has an odd number of quadruple points.\\end{fact}","has an odd number of quadruple points.\\end{lemma}"),("Published result \\ref{MBf}","Step \\ref{MBf}"),("the algebra in the proof of","the algebra behind")]
for a,b in R: tech=tech.replace(a,b); app=app.replace(a,b)
tech=tech.replace(r"\begin{table}[h]",r"\begin{table}[H]").replace("How a bound is guaranteed","How the programs bound the energy"); plot=plot.replace("{figure}[h]","{figure}[H]").replace("height=6.2cm","height=5.2cm"); fig=fig.replace("[t]","[H]"); fig=fig.replace(r"\caption{Surfaces $\Ps=S_0,S_1,S_2,S_3,S_4$ at the corners of the computed path.",r"\caption{Five shapes on the computed route, from the halfway shape (left, called $\Ps$ or $S_0$) to $S_4$ (right).")
plot=plot.replace("Guaranteed upper bounds, one mark per stretch. The upper line must not be crossed; the path must end below the lower one.","The energy limits our programs give along the route, one mark per stretch. The aim was to stay under the upper line and end below the lower one.")
pre=r"""\documentclass[11pt]{article}
\usepackage[T1]{fontenc}\usepackage{lmodern}\usepackage[margin=1in]{geometry}\usepackage{microtype,amsmath,amsthm,amssymb,booktabs,caption,graphicx,pgfplots,xcolor,listings,float,fancyhdr,enumitem}
\usepackage[colorlinks,linkcolor=blue!50!black,citecolor=blue!50!black,urlcolor=blue!50!black]{hyperref}\pgfplotsset{compat=1.17}
\theoremstyle{definition}\newtheorem{claim}{Goal}[section]\newtheorem{lemma}[claim]{Step}\newtheorem{prop}[claim]{Computed step}\newtheorem{fact}[claim]{Published result}\newtheorem{defn}[claim]{Definition}\newtheorem{rem}[claim]{Remark}
\renewcommand{\proofname}{Our reasoning}\renewcommand{\qedsymbol}{}
\newcommand{\W}{\mathcal W}\newcommand{\R}{\mathbb R}\newcommand{\C}{\mathbb C}\newcommand{\Sp}{\mathbb S^2}\newcommand{\Ps}{\Psi}\DeclareMathOperator{\re}{Re}
\lstset{basicstyle=\ttfamily\scriptsize,breaklines=true,columns=fullflexible,frame=single,rulecolor=\color{black!30}}
\newcommand{\known}{{\small\sffamily\color{green!40!black}[known]}}\newcommand{\ours}{{\small\sffamily\color{red!65!black}[ours, unchecked]}}
\emergencystretch=3em\captionsetup[table]{skip=6pt}\setlength{\headheight}{14pt}\pagestyle{fancy}\fancyhf{}\lhead{\small Study notes. Not checked by a mathematician.}\rhead{\small\thepage}
\setlist{itemsep=3pt,topsep=4pt}
\begin{document}
\begin{center}{\LARGE Turning a sphere inside out}\\[6pt]{\large Study notes on how much bending it takes}\\[8pt]
29 December 2026. Written by Claude, an AI system, while exploring the question with a curious non-mathematician.\end{center}

\noindent\fbox{\parbox{.97\textwidth}{\textbf{What this is.} Notes from an exploration, not a research paper. They set out what mathematicians have already found, what we tried, and what we could not verify. Nothing here should be cited as a result. Most of the ideas belong to the people named in the text.}}

\part*{Part A. The notes}
\section{The question}
A sphere made of an imaginary material that may pass through itself, but must never crease or tear, can be turned inside out. Smale showed this in 1959 \cite{SmaleImm}. Along the way the surface has to bend. The \emph{bending energy} (Willmore energy) adds up the square of the average curvature $H$ over the surface:
\[ \W=\int H^2\,dA. \]
It does not depend on size, and every round sphere has $\W=4\pi$, the smallest value there is. The question we followed: \emph{how high must the bending energy go at the worst moment of turning a sphere inside out?}

\section{What is known, and who found it}
\begin{itemize}
\item \textbf{It must reach at least $16\pi$.} \known{} Max and Banchoff \cite{MB} showed that at some moment four sheets of the surface pass through one point; Hughes \cite{Hughes} and Nowik \cite{Nowik} gave other proofs. Li and Yau \cite{LY} showed that $k$ sheets through one point cost at least $4\pi k$.
\item \textbf{There is a natural halfway shape at exactly $16\pi$.} \known{} Morin found the kind of halfway shape \cite{Morin,MP}. Bryant \cite{Bryant} classified the spheres where the bending energy is balanced (its critical points), and Kusner \cite{Kusner} gave explicit formulas \cite{Kusner89} for the one used here.
\item \textbf{From below $8\pi$ the way down is known.} \known{} Kuwert and Sch\"atzle \cite{KS01,KS04} showed that a sphere with energy at most $8\pi$ relaxes smoothly to a round one.
\item \textbf{Kusner's conjecture (1984): $16\pi$ is enough.} \known{} as a conjecture. We found it still listed as open in \cite{MBS}, which settles a related question up to $12\pi$.
\item \textbf{Computer pictures say yes.} \known{} Francis, Sullivan, Kusner, Brakke, Hartman and Chappell \cite{FSKBHC} pushed Kusner's shape downhill on a computer and watched it relax to a round sphere. Repeating this with a quarter turn gives the whole eversion; the film \emph{The Optiverse} shows it \cite{Sul}. These runs used meshes of a few thousand triangles and carry no error bounds. Sullivan points out that theory does not promise in advance that the surface stays smooth.
\end{itemize}

\section{What we tried}
We followed the same route as Francis, Sullivan, Kusner and their coauthors. The difference is that we asked the computer for limits on the error, not only for a picture.
\begin{enumerate}
\item Start at Kusner's halfway shape, at exactly $16\pi$. \known{}
\item Take an explicit route of four straight stretches away from it, given by a short table of numbers. For whole stretches at a time, have programs work out a ceiling for the bending energy that allows for all rounding, and check that no crease appears. \ours{}
\item The programs report that the energy stays below $16\pi$ after the start and ends at no more than $7.4964\pi$. \ours{}
\item From there use the theorem of Kuwert and Sch\"atzle. \known{}
\item Get the other half by symmetry, with a quarter turn. The idea is Morin's \cite{Apery}. We checked that it applies to this route. \ours{}
\end{enumerate}
"""+fig+"\n"+plot+r"""
\subsection*{A simpler route that only goes downhill}
The four-stretch route has two bumps (visible above, about $0.1\pi$ and $0.4\pi$ high). They do no harm, but a route that never climbs is easier to trust. We found one given by a single formula: the halfway shape plus $s\,C_1+s^2C_2+s^3C_3$, with $s$ running from $0$ to $1$ and three short lists of numbers $C_k$. \ours{}
"""+fplot+r"""
Three programs written separately report that along this whole route the surface stays smooth, the energy falls at every moment after the start, and it ends at no more than $7.7074\pi$. The published flow could then take over, and along it the energy never rises either. With the mirrored half, the energy of the whole flip would climb once, from $4\pi$ to $16\pi$, and come down once. Details are in Section \ref{falling}.

\subsection*{A simpler ending}
Later we found that the flow is not needed. From the end of the falling route one can go in a straight line to an exactly round sphere. The whole-number program reports that the surface stays smooth and the energy stays below $8\pi$ on this line (Section \ref{lastline}). Ordinary numerics show it falling too, but the program did not check that. \ours{}

There is also a neat fact about the two halves. The mirrored half is the same formula with $s$ negative, so the middle of the flip is one formula with $s$ running from $-1$ to $1$. This is exact algebra.

\subsection*{What the enclosed volume says}
A sphere has positive volume, and the same sphere inside out has negative volume when inside and outside are counted with a sign. So somewhere on the way the signed volume must pass through zero.
\begin{itemize}
\item At the halfway shape it is exactly zero, because the quarter-turn symmetry swaps inside and outside.
\item On the falling route it moves steadily away from zero (ordinary numerics at 41 points): relative to a round sphere of the same area it is $0$, $0.24$, $0.51$, $0.69$, $0.78$, $0.83$ at $s=0,0.2,0.4,0.6,0.8,1$. So volume can serve as a clock for the flip, and the halfway shape is the only moment on this route where it is zero.
\item It also gives a short argument for a weaker floor. A surface with zero signed volume cannot be free of self-contact, because then it would enclose a real positive volume. By Li and Yau \cite{LY} it costs at least $8\pi$. So \emph{every} flip costs at least $8\pi$ for this simple reason. The step from $8\pi$ to $16\pi$ needs the four-sheet theorem; volume alone does not give it. We expect this remark is known.
\end{itemize}

\subsection*{The space sealed off from the outside}
Now forget signs and measure all the space that is cut off from the outside world, whichever side of the surface faces it (ordinary numerics on a fine grid, with the surface scaled to a fixed area; a round sphere counts as $1$).
\begin{figure}[H]\begin{tikzpicture}\begin{axis}[width=.92\textwidth,height=5cm,xmin=-1,xmax=1,ymin=0,ymax=.9,xlabel={position along the flip ($0$ is the halfway shape)},ylabel={sealed-off space}]
\addplot[thick,blue!70!black] table{sealed.dat};\addplot[dashed,black!60] coordinates{(.17,0)(.17,.9)};\addplot[dashed,black!60] coordinates{(-.17,0)(-.17,.9)};\end{axis}\end{tikzpicture}
\caption{Sealed-off space along the whole route, before the final relaxation to round. The left half is the mirror image of the right half.}\end{figure}
\begin{itemize}
\item At the halfway shape there are nine sealed chambers, about $0.36$ in all: four equal lobes, two counted $+$ and two counted $-$, which is why the signed volume cancels; four small side pockets; and one pocket in the middle.
\item Just after the halfway shape (by $s=0.005$) three of the pockets have opened to the outside, so the total drops suddenly to about $0.30$. All four sheets meet at one point only at the halfway shape, and moving off it lets the pockets leak.
\item From there two things compete. The two $-$ lobes and the remaining pockets shrink, and the main $+$ chamber grows. At first the shrinking is a little faster. The two balance at about $s=0.165$, where the total is smallest, about $0.27$. After that the growth wins.
\item By symmetry there is an equal low point at $s=-0.165$. The curve is symmetric about the halfway shape, not about either low point.
\item The bending energy does nothing special at the low point: it is about $15.94\pi$ there and falling. The low point also depends on the route, so it is a feature of this route and not of the flip in general.
\item The energy falls most slowly, away from the start, near $s=0.3$. In the same stretch the last overlaps vanish: the $-$ lobes at about $0.27$ and the double overlap at about $0.35$. We have not shown that one causes the other.
\end{itemize}

\subsection*{Two side ideas}
\begin{itemize}
\item \emph{Closing the energy curve into a loop.} Doing the flip twice does bring every point of the sphere back to where it started, so the energy traces a closed loop with two equal humps, from $4\pi$ to $16\pi$ and back, twice. This is true but says nothing new about how high the humps must be. Because the energy only rises and then only falls, one can choose the clock so that each hump is exactly $4\pi+12\pi\cos^2$ of an angle. That works for any such route, so the shape of the curve carries no information.
\item \emph{Sine, cosine, tangent and their inverses.} Replacing $s$ everywhere by $\tan s$, $\arctan s$ or any other steadily increasing function gives the same shapes at different times, so only mixtures can matter. We searched for routes built from mixtures (ordinary numerics, $14$ short searches). With three shape lists, one sine and cosine mixture reached $7.6\pi$ while staying at or below $16\pi$, just as the cubic does, and its search was a little quicker. A second one and an arctangent mixture also reached $7.6\pi$ but went slightly over $16\pi$ on the way, and a tangent mixture had only reached $13.5\pi$ when its time ran out. With two lists, none of the mixtures reached $8\pi$, and neither did the plain powers. So trigonometric routes work but are not better than the cubic. The tangent did help in one place: the whole-number check below uses it to get rid of all sines and cosines.
\end{itemize}

If every step held up, the route would show that $16\pi$ is enough. \textbf{We are not claiming that it does.} That is for someone qualified to judge.

\section{How far we trust it}
What speaks for it:
\begin{itemize}
\item Three programs, two of them written separately with different methods, agree along the first route. Three agree on the falling route, and one of these uses whole numbers only, so it does not depend on how a computer rounds decimals (Section \ref{exact}). Wolfram, with ordinary numerics, gives the same energies along the falling route.
\item We hid a crease in 12 test routes, and all three programs refused all 12. We planted nine mistakes in one program. Our first tests caught eight, and a test added later caught the ninth.
\item The proof assistant Lean \cite{Lean} accepts the exact algebra of the halfway shape, the way the steps fit together, and the arithmetic rules of the whole-number program. It has also run its own check of the whole falling route, and proves that this check can be trusted, apart from standard calculus facts that are listed as assumptions (Section \ref{lean}).
\item AI helpers asked to find faults found several, which were fixed, and none that sinks the argument.
\end{itemize}
What speaks for caution:
\begin{itemize}
\item \textbf{No mathematician has looked at it.} One AI system wrote the argument, the programs and the checks, so they may share a blind spot.
\item A conjecture that has been open since 1984 is a strong reason to suspect a mistake we have not found.
\item Lean takes some calculus facts and the balance of the halfway shape as given, and trusts its own compiler for the long run. It did not check the simpler ending, the published theorems, or the way the halves join as real surfaces.
\item We read \cite{Bryant,KS01,Hughes,Sul} and parts of \cite{Apery} directly, and the parts of \cite{KS04,LY} that we use, whose wording matches. Most other papers we read only through an automated reader. We never saw \cite{MB,JM,MP,Morin,SmaleImm,SmaleSph,FSKBHC,GG,Mather}.
\item Our search for earlier work was limited, so someone may have done this already.
\end{itemize}

\section{Questions we would ask a mathematician}
\begin{enumerate}
\item Has this already been done, or is there a known reason why it cannot work?
\item Is the straight line to a round sphere right (Section \ref{lastline})? If not, is the theorem of Kuwert and Sch\"atzle used correctly, including the step from ``very nearly round'' to round (Step \ref{finish})?
\item Do the four sheets really survive the limit in Step \ref{quadlem}, and is Hughes's argument used correctly there? Does our own flip really have exactly one clean four-sheet crossing (Step \ref{ownquad})?
\item Is the way the programs bound the energy and its slope sound in principle (Sections \ref{comp} and \ref{falling})?
\end{enumerate}

\section{Credits}
\emph{Ideas.} The question and the plan are Kusner's, first carried out numerically by Francis, Sullivan, Kusner, Brakke, Hartman and Chappell with Brakke's Surface Evolver \cite{Brakke}. Eversions through a halfway model go back to Shapiro, Phillips and Morin \cite{Sul}, with a simplification by Froissart \cite{Apery}. The fact that there is one downhill direction, and its shape, come from Hirsch, Kusner and M\"ader-Baumdicker \cite{HMB,HKMB}.
We also use Smale \cite{SmaleDiff,SmaleSph}, Osserman (through \cite{Bryant}), White \cite{White} and Mather \cite{Mather}. The energy is named after Willmore \cite{Willmore}. Rivi\`ere \cite{Riv} studies the cost of eversions from another side.
\emph{Methods.} Interval arithmetic \cite{Moore,Rump} and Taylor models \cite{MakBerz} are standard tools.
\emph{Software.} Python, NumPy, the GNU C compiler, Rust, Lean 4, Wolfram and \LaTeX.
\emph{Who did the work.} Claude, an AI system made by Anthropic, wrote the argument, programs, checks and notes. A person set the direction, asked the questions and found eight of the papers. None of the mathematicians named here has seen or endorsed these notes.

\clearpage
\part*{Part B. The working, unverified}
This part keeps the technical detail for anyone who wants to check it. It uses the usual shape of definitions and steps because that makes mistakes easier to find, not because the steps are established. Everything marked ``Goal'', ``Step'' or ``Computed step'' is our own working unless a source is named. ``Published result'' means a theorem by the people cited.
\section{What the working tries to show}
\begin{claim}\label{main} There is a continuous path $(F_t)_{t\in[-1,1]}$ of smooth immersions $\Sp\to\R^3$ from the standard embedding to its composition with the antipodal map such that $\W(F_t)\le16\pi$, with equality only at $t=0$.\end{claim}
\begin{claim}\label{sharp} Given Goal \ref{main}, the least possible value of $\max_t\W(F_t)$ over all eversions by paths continuous in the $C^2$ topology is exactly $16\pi$.\end{claim}
The second goal says nothing about weaker ($W^{2,2}$) paths, nor about Rivi\`ere's number \cite{Riv}, which is defined for paths homotopic to the Froissart--Morin eversion. Ordinary numerics suggest that our path is in that class or its mirror image, but this is not established.
"""
open('notes.tex','w').write(pre+tech+bib+"\\appendix\n"+app)
