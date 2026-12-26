# Optimal Holevo encodings under a total angle constraint

Research draft. Natural logarithms, angles in radians. The mathematical claims below depend on the written arguments. The formal proofs check selected steps.

## 1. Statement

Let $C(L)$ be the largest Holevo information over a freely chosen continuous path of density operators on any separable Hilbert space, any Borel prior on it, and length at most $L$ in the angle $\arccos\|\sqrt\rho\sqrt\sigma\|_1$. Length means the supremum of the sums along ordered partitions. Use the relative entropy definition of Holevo information to allow infinite background entropy. Set $W=\exp C(L)$.

At zero length all signals agree and the answer is zero. For every $0<L<\infty$ the following gives an **implicit exact characterization**, with the same length convention throughout.

1. In arclength coordinates every maximizing distribution has finite support. For $L\ge 6/5$ its size satisfies
   $$
   1+2L/\pi < W \le n \le 1+40\,000\,000\,000 L .
   $$
   For $0<L\le 6/5$ the two equal endpoints suffice by the [previous spectral result](../../processed/curve-information/local/README.md). The finite support proof below also applies there. Section 8 explains uniqueness in that interval. The numerical coefficient in the upper bound is very loose.
2. The support consists of the vertices of a shortest-arc polygonal path. After discarding a common auxiliary state and an isometry the signals are linearly independent pure states with a real, strictly positive Gram matrix. Both endpoints have the same mass $a$. An interior mass is $a(1-\cos\phi)$ where $\phi$ is the turn between the incoming and outgoing unit tangents. The two adjacent angles need not be supplied in advance.
3. For each allowable integer $n$ solve the following equations. Use $p_i>0$, $\sum p_i=1$, $P=\operatorname{diag}p$, $0<\theta_i<\pi/2$, $\sum_{i=1}^{n-1}\theta_i=L$, and $b>0$. Add one block to rows and columns $i,i+1$ of an initially zero matrix $Q$ per edge:
   $$
   Q^{(i)}=\begin{pmatrix}\cot\theta_i&-\csc\theta_i\\-\csc\theta_i&\cot\theta_i\end{pmatrix}.
   $$
   Define
   $$
   B=bP^{-1/2}QP^{-1/2},\qquad Z=\operatorname{Tr}e^{-B},\qquad G=e^{-B}/Z .
   $$
   The equations are
   $$
   G_{ii}=p_i,\qquad G_{i,i+1}=\sqrt{p_i p_{i+1}}\cos\theta_i . \tag{1}
   $$
   One diagonal equation is redundant. These are $2n-2$ scalar conditions in $2n-2$ free variables.
4. **Take the largest $Z$ among the solutions.** Its logarithm is exactly $C(L)$. Every winning solution gives optimal signals as the columns of $G^{1/2}P^{-1/2}$ and all optimal vertex ensembles arise this way up to the equivalences above. The set of *values* to compare at each length is finite even if the solution sets have continua. On each bounded length interval only finitely many changes of the set of winning alphabet sizes occur. No claim of a practical root isolation algorithm, reflection symmetry or a known list of all winning intervals is intended.

The proof first treats a continuum of labels. Restricting the variational calculation to a fixed finite alphabet would leave open an optimizer with infinitely many signals.

## 2. Reduction and compactness

Work on $[0,L]$ with speed at most one. For any finite ordered sample of mixed states choose purifications successively attaining each adjacent root fidelity. This is the purification theorem on a chain, with an enlarged reference in infinite dimension. Trace out the reference to see that Holevo information can only go down. Taking the real part of the weighted complex Gram matrix preserves the adjacent overlaps and increases or preserves entropy by concavity and conjugation symmetry. Join the real unit vectors by the shorter great circle arcs on the sphere. This gives a real spherical path with speed at most one.

For general priors discretize the parameter by cells of mesh tending to zero, keeping their probabilities. Relative entropy lower semicontinuity and Fatou's lemma bound the original information by the liminf of the finite sample information. The real spherical kernels are bounded and equicontinuous. A uniform subsequential limit is a positive kernel of real unit vectors with spherical distance at most the parameter difference. Its continuous realization has separable span. The same argument permits varying priors by weak compactness. For a path $x$ and prior $\mu$ write $\rho=\int xx^*\,d\mu$. The traces of $\rho^k$ for integer $k\ge 2$ are integrals of cyclic kernel products and converge. Thus the eigenvalue-weighted probability measures $\sum\lambda_j\delta_{\lambda_j}$ converge weakly. Projection on one vector per equal cell gives
$$
\sum_{j>m}\lambda_j\le (L/m)^2
$$
by the optimality of spectral projection and the squared chord bound. Hence $\lambda_j=O_L(j^{-3})$ uniformly, which controls all log moments and ensures entropy convergence. This proves attainment and, importantly, **a maximizing mixed prior transfers unchanged to a maximizing real spherical path**.

For positive $L$ the entropy can be made positive. A maximizer uses its whole length. Otherwise add one state a short arc from the first endpoint with a component orthogonal to the old span. Adding a small mass $\epsilon$ gains at least a positive multiple of $\epsilon\log(1/\epsilon)$ in the binary Holevo term distinguishing new from old, by measuring the new direction. This outweighs the loss $\epsilon C$. This argument also rules out any unused start or end portion and any shortening of the path between support points. Thus $\|x'\|=1$ almost everywhere and both endpoints lie in the closed support. Every gap between support points is a shortest projective arc of angle at most $\pi/2$.

## 3. A strict gap from flat spectra

Two elementary bounds will also be useful for counting. First $W(s)\le 1+s$ for length $s$. For an ordered finite ensemble the positive majorant $\rho_1+\sum_i(\rho_{i+1}-\rho_i)_+$ dominates every signal and has trace at most $1+s$. Relative entropy to its normalization gives the claim by operator monotonicity of log and the relative entropy chain rule. Pass to limits as above. This bound has a [literature precedent](https://doi.org/10.1103/PhysRevResearch.7.L022013). Second, mutually orthogonal codes concatenate at a cost $\pi/2$ per join, with their exponentiated capacities adding by choosing group weights proportional to those capacities.

For $s\ge 6/5$,
$$
W(s)>1.01(1+2s/\pi). \tag{2}
$$
Here is a finite certificate. For the 158 cells $[i/100,(i+1)/100]$, $120\le i<278$, [certificate.py](certificate.py) exhibits an endpoint pair or a three-vertex code at the left edge beating $1+2s/\pi+0.04$ in exponentiated units even at the right edge. For the triple the weights are $(a,p,a)$ with $a=(1-p)/2$, the two neighboring overlaps are $\cos(i/200)$ and the extreme overlap is $r$. The weighted Gram eigenvalues are $u=a(1-r)$ and the roots with sum $1-u$ and product $ap(r-\cos(i/100))$. The script checks positive eigenvalues and bounds logs, roots and cosines by rational intervals. For longer paths remove tiles of length $1.5+\pi/2$ until the remainder lies in $[1.2,2.7+\pi/2)$. Each tile uses the code at 1.5 plus one join. If the remainder is at least $1.2+\pi/2$, use one orthogonal singleton and the remaining base code. The slack 0.04 covers the required one percent on each tile and on the remainder.

For any spherical path, the measure
$$
d\nu=ds+(\pi/4)(\delta_0+\delta_L)
$$
satisfies
$$
\int_{|s-r|\le\pi/2}\langle x(s),x(r)\rangle^2\,d\nu(s)\ge\pi/2 \tag{3}
$$
for each $r$. Integrate the lower bound $\cos^2(s-r)$. The missing tail from $d$ to $\pi/2$ is at most $(\pi/4)\cos^2 d$ for $0\le d\le\pi/2$, by differentiating the difference, whose only interior critical point is a maximum. Thus $\lambda_{\max}(\rho)\ge 1/(1+2L/\pi)$ by averaging (3). A flat spectrum at the optimum contradicts (2). For $0<L<6/5$ the midpoint projection gives $\lambda_{\max}\ge\cos^2(L/2)>1/2$, also incompatible with a positive-entropy flat spectrum.

## 4. First variation with arbitrary prior

Write $H=-\log\rho-CI$ on the support of $\rho$. Optimality over priors gives
$$
q(s)=\langle x(s),H x(s)\rangle\le0,\qquad q=0\quad\mu\text{-almost everywhere}. \tag{4}
$$
Indeed if adding a point with probability $\epsilon$ and scaling the old prior gives average $\sigma$, the new entropy is at least $(1-\epsilon)C+\epsilon D(xx^*\Vert\sigma)$. Send $\epsilon$ to zero using lower semicontinuity. Integrating gives equality almost everywhere. In particular all path vectors lie in the closed support of $\rho$. Log moments from Section 2 imply $\int\|H^j x\|^2\,d\mu<\infty$ for each integer $j$.

Here are details justifying differentiation in infinite dimension. Choose any smooth field $w(s)$ in a finite spectral subspace. Perturb $x$ to the normalization of $y=x+\epsilon w$ and simultaneously reweight $\mu$ by $\|y\|^2/\int\|y\|^2d\mu$. The new average is $\sigma=\int yy^*d\mu/\int\|y\|^2d\mu$. Then
$$
D(\sigma\Vert\rho)\le\|(\sigma-\rho)\rho^{-1/2}\|_{\rm HS}^2=O(\epsilon^2).
$$
For the inequality expand in the two eigenbases and apply $\log z\le z-1$, obtaining $\operatorname{Tr}\sigma^2\rho^{-1}-1$ in quadratic-form notation. For the estimate, the rows of $\int wx^*d\mu$ multiplied on the right by $\rho^{-1/2}$ are square summable by Bessel's inequality for the orthonormal functions $x_j/\sqrt{\lambda_j}$ in $L^2(\mu)$. The other cross term and the quadratic term have finite spectral input support. Normalization adds only a multiple of $\rho$. These estimates hold also for several parameters. Cross entropy therefore gives first derivative $2\int\langle Hx,w\rangle\,d\mu$.

The length derivative is $\int(\langle x',w'\rangle-\langle x,w\rangle)\,ds$ by unit speed and normalization. Length is continuously differentiable in each finite family of these perturbations since the perturbed speeds stay uniformly away from zero almost everywhere. This derivative cannot vanish on every test field. That would give $x''+x=0$ in every coordinate with zero endpoint velocities, contradicting unit speed. Use a field with nonzero derivative to correct length by the implicit function theorem. The one-sided inequality for decreasing length gives a multiplier $b\ge0$ with
$$
\int\langle Hx,w\rangle\,d\mu
=b\int(\langle x',w'\rangle-\langle x,w\rangle)\,ds . \tag{5}
$$
If $b=0$, $Hx=0$ almost everywhere for the prior, giving a flat spectrum. Thus $b>0$.

In particular $x'$ has a representative of bounded variation, satisfying
$$
dv=-x\,ds-b^{-1}Hx\,d\mu,\qquad v(0-)=v(L+)=0 . \tag{6}
$$
The derivative includes jumps at both endpoints, extending velocity by zero outside. To see this, integrate the vector measure on the right from $0-$ and test each coordinate against smooth fields in (5), including constants. This primitive agrees with $x'$ almost everywhere. The interior one-sided velocities, including $v(0+),v(L-)$, have norm one by unit speed and one-sided limits. Therefore the initial endpoint has mass $a>0$ and $a Hx(0)=-b v(0+)$. This also gives the missing regularity for (4). The initial vector belongs to every power domain of $H$ by its positive mass. The formula
$$
x(s)=\cos s\,x(0)-b^{-1}\int_{[0,s]}\sin(s-u)Hx(u)\,d\mu(u)
$$
holds coordinatewise by (6). The log moment bounds make it valid in each fixed power domain with graph norm. Hence $q$ is continuous, is zero on the entire support and has one-sided derivatives $2\langle v_\pm,Hx\rangle$.

## 5. Why a continuous or infinite alphabet cannot win

Put $k=b/a$. The right derivative of $q$ at zero is $-2k$. Thus there is a gap to the next support point. On that gap, in distance $u$ from its start,
$$
x(u)=x_0\cos u+v_0\sin u,\qquad
q(u)=-2k\sin u\cos u+d\sin^2u
$$
for $d=\langle v_0,Hv_0\rangle$. At the next support point, $q=0$ and $\sin u>0$, so $q'_- = 2k$ exactly. A nonterminal contact must have an atom $p>0$ to turn this positive derivative into a nonpositive one by (4) and (6). The jump $pHx=b(v_--v_+)$ and equal norms give
$$
\langle v_-,Hx\rangle=-\langle v_+,Hx\rangle
=\frac{p}{2b}\|Hx\|^2=k.
$$
Consequently the outgoing derivative is again $-2k$ and the argument repeats. At a terminal contact $pHx=bv_-$, whence $p=a$. For an interior turn, squaring the jump gives $\|v_--v_+\|^2=2p/a$.

Each interior contact uses exactly $2b^2/a$ of the finite integral $\int\|Hx\|^2d\mu$. There cannot be infinitely many steps, even accumulating at an endpoint. The closed support always has a next point after an isolated right gap unless the current point is terminal. Thus the recursion reaches $L$ and exhausts the support. Including the two half contributions at the ends,
$$
\boxed{V=\operatorname{Tr}\rho H^2=\frac{2(n-1)b^2}{a}.} \tag{7}
$$
This is the counting identity. It holds without any hypothesis that an optimal prior is discrete. [Flux.lean](Flux.lean) checks the jump algebra, sign obstruction, derivative reflection and summation.

## 6. Uniform bounds and an explicit finite ceiling

Throughout this section $L\ge1.2$. Several estimates are deliberately rounded outward.

**Large eigenvalues and the multiplier.** Let $P_-$ project onto $\lambda>1/W$. Testing (5) by $P_-x$ gives
$$
M=\sum_{\lambda>1/W}\lambda\log(W\lambda)
=b\int(\|P_-x\|^2-\|P_-v\|^2)\,ds\le bL.
$$
Piecewise smooth Lipschitz fields are allowed by smooth approximation, or by direct variation after Section 5. In the eigenbasis clip by $T=\min(I,(W\rho)^{-1/2})$. Then $T\rho T\le I/W$ and $D=\int\|(I-T)x\|^2d\mu\le M/4$ since $2(1-y)^2\le-\log y$ on $(0,1]$ with $y=(W\lambda)^{-1/2}$.

On the window $|s-r|\le\pi/2$ take the scalar functions $f=\langle x(s),x(r)\rangle$ and $g=\langle x(s),Tx(r)\rangle$ in $L^2(d\nu(s)d\mu(r))$. With $A=\pi/2$ and $R=(1+L/A)/W<1/1.01$ we have
$$
\|f\|^2\ge A,\quad \|g\|^2\le AR,\quad \|f-g\|^2\le 3AD.
$$
These follow from (3), clipping, and the window measure bound $\pi+\pi/2$. The reverse triangle inequality gives $(1-R)^2\le12D\le3bL$. Therefore $bL\ge1/31000$.

**Uniform spectral variance.** Let a random eigenvalue be sampled with probability equal to its value, counting multiplicity. For $u\ge0$ the lower tail satisfies
$$
\Pr\{\log(W\lambda)<-u\}\le 4e^{-2u/3}
$$
by taking $m=\lceil L e^{u/3}\rceil$ in Section 2, bounding the first $m$ terms by $m e^{-u}/W$ and using $W>1+2L/\pi$.

For the upper tail write $z=e^u\ge8$, assume $z<W$ (otherwise the strict tail is empty), and set $\ell=z/8\ge1$. Partition into $m=\lceil L/\ell\rceil$ cells of lengths $s_j\le\ell$ summing to $L$. Let $G$ be the weighted Gram matrix of the optimal signals and $G_0$ its block diagonal part by cell. A cell of mass $p$ and conditional average $\tau$ satisfies
$$
C=S(\tau)+D(\tau\Vert\rho)\le C(\ell)-\log p
$$
by (4) and $\rho\ge p\tau$. Hence $\|G_0\|\le (1+\ell)/W\le z/(4W)$. Also
$$
D(G\Vert G_0)=S(G_0)-S(G)
\le\log\frac{\sum_j W(s_j)}{W}
\le\frac{1+(m-1)\pi/2}{W}\le\frac{8}{\ell}.
$$
The first inequality maximizes the entropy of the cell label plus the conditional entropies. For the second concatenate orthogonally, then split the longer interval at $L$, using $W(s+t)\le W(s)+W(t)$ from the same cell entropy bound and $W(t)\le1+t$. The last inequality uses $\ell<L$, since $z<W\le1+L$.

Measure the spectral projector of $G$ above $z/W$. If its mass is $q$, the corresponding mass for $G_0$ is at most $q/4$ by the rank bound. Binary relative entropy is at least $q(\log 4-1)>q/4$ by $\log x\ge1-1/x$. Data processing gives $q\le256/z$. For $z<8$ the same upper bound is trivial. Thus
$$
V\le 36+\int_6^\infty 2u(256e^{-u}+4e^{-2u/3})\,du
=36+3584e^{-6}+90e^{-4}<50.
$$
Finally $a\le1/W$ by the singleton cell bound. From (7),
$$
n-1\le 25(31000)^2 L^2/W\le 40\,000\,000\,000 L.
$$
[Bound.lean](Bound.lean) verifies the scalar clipping inequality and the implications for $b$ and $n$ given these estimates. This proof gives a linear bound, even though the elementary log moment argument in Section 2 alone only proves finiteness.

## 7. From contacts to an exact set of equations

For fixed positive $p$ and adjacent positive angles (possibly $\pi/2$), the weighted Gram matrix at an optimum has full rank. Otherwise mix it with a positive definite Gram matrix with identical diagonal and adjacent entries. Such a matrix exists by choosing each next vector as its prescribed multiple of the previous one plus a nonzero multiple of a fresh orthogonal direction. Zero eigenvalues gain order $\epsilon\log(1/\epsilon)$ in entropy, while changes at positive eigenvalues cost only $O(\epsilon)$. This comparison is feasible in a freely chosen dimension. The proof works also over complex scalars after choosing successive phases with real nonnegative neighboring overlaps.

Let $X$ have columns $\sqrt{p_i}x_i$, so $G=X^*X$. The incoming tangent at $i$ from the left is $(\cos\theta_{i-1}\,x_i-x_{i-1})/\sin\theta_{i-1}$, and the negative outgoing tangent has the analogous right formula. Substitution into (6) gives $HX=XB$. Polar decomposition and full rank imply $-\log G-CI=B$. Thus (1) holds and $Z=W$. Since $-B$ has strictly positive neighboring entries, a scalar diagonal shift and the exponential series show $G$ is entrywise positive. In particular no orthogonal join occurs in an optimum. For any complex optimum the real-part argument from Section 2 must give equality. Strict concavity forces the phase-aligned Gram matrix to be real, so the real argument applies.

Conversely every solution is feasible, and $\operatorname{Tr}(BG)=0$ because each block contributes $b(2\cot\theta_i-2\cos\theta_i/\sin\theta_i)=0$. Thus its entropy equals $\log Z$. It is also stationary: $HX=XB$ gives the jump relations, and the diagonal of $GB$ vanishes by (1), giving equal prior derivatives. Along every differentiable family of solutions,
$$
d\log Z=2b\,dL. \tag{8}
$$
Indeed the derivative of entropy on normalized vectors is $2\sum p_i\langle Hx_i,dx_i\rangle$ plus the zero prior term. Sum the jumps to get $2b\sum d\theta_i$. This proves (8) even along nonwinning branches.

For fixed $n$, the equations, inequalities and values are definable in the o-minimal real field with restricted analytic functions and exponential. The trigonometric arguments stay in $[0,\pi/2]$, and symmetric matrix exponentiation can be expressed by existential orthogonal diagonalization and scalar exponentials. Cell decomposition partitions each fixed-length solution set into finitely many pieces joined internally by piecewise differentiable paths. Equation (8) makes the value constant on each piece. The count bound gives finitely many $n$ on any bounded range, so the global comparison is definable there as well. Each winning-size set is a finite union of points and intervals. The value is piecewise analytic by analytic cell decomposition, and (8) gives its derivative along analytic selections. This uses [van den Dries, Macintyre and Marker, Corollary 5.13](https://www.math.ens.psl.eu/~zchatzid/papiers/o-min-21/DMM.pdf) and analytic cell decomposition for the restricted analytic exponential field. Finiteness of values does not supply an effective test for equality of arbitrary exponential expressions.

**Mixed implementations.** Take the actual optimal finite ensemble and purify successively. Its weighted pure Gram entropy is squeezed between the optimum and the original Holevo information. Thus tracing the reference out preserves the information. Each relative entropy to the average has equality in data processing, and one common [recovery channel](https://arxiv.org/abs/1509.07127) restores the pure states. A Stinespring isometry for recovery applied to the output part of each purification therefore gives $x_i\otimes\eta_i$ with $x_i$ the original purification on the recovered system and $\eta_i$ a unit vector on the two remaining systems. Preservation of inner products and nonzero adjacent overlaps force every $\eta_i$ to agree. Tracing the original reference out gives $x_ix_i^*\otimes\tau$ up to the same isometry for all signals. Conversely this construction preserves fidelity and information. This statement classifies the transmitted states. Between them any shortest Bures arcs may be used. Reparametrizations and splitting a label into copies at the same arclength have no effect.

## 8. The first transition is unique, with coexistence and a kink

The following results concern the free optimum, not numerical extrapolations. Let
$$
F(L)=h(\sin^2(L/2))\qquad (0<L<\pi/2)
$$
be the two-signal optimum in nats. It is attained by the endpoints with equal weights, by the two-by-two eigenvalue formula. For larger lengths two labels reach at most $\log 2$.

**Initial interval.** The [spectral comparison](../../processed/curve-information/local/README.md), equations (A)–(E), shows $C=F$ through $L_*=1.22426894856\ldots$. For clarity, in its notation $r=\sum_{j\ge2}\sqrt{\lambda_j/\lambda_1}\le\tan(L/2)$, $a_{\rm spec}=r^2$, $b_i=\sqrt{\lambda_{i+1}/\lambda_1}/r$, $t=\sum b_i^2$. The upper comparison is strictly increasing up to $t=1/2$ and on $[1/2,1]$ a strictly convex numerator over a positive affine denominator can meet the largest endpoint value only at an endpoint. The $t=1$ case has rank two. At the scalar crossing the $t=1/2$ case requires equality in the Jensen bound $-\sum b_i^2\log b_i\le-t\log t$, hence two equal positive tail eigenvalues. But $B$ is an irreducible real symmetric tridiagonal matrix and has simple spectrum by its row recurrence. Thus $G$ also has simple spectrum and only the binary optimum survives, including at $L_*$. This uses the previously established spectral inequality for the initial interval only.

**No disappearance by coalescence.** $C$ is continuous at positive lengths. For right continuity use compactness from Section 2, rescaling arc coordinates to a fixed interval. For left continuity truncate the final arc slightly, moving its endpoint signal and keeping all weights. On a compact subinterval of $[1.2,\infty)$ the winning sizes are bounded, and each size's winning set is closed there. To prove the latter take a convergent subsequence of winning $n$-signal Gram matrices, masses and angles. By Section 6, $b$ is bounded below away from zero and (7) bounds it above. The diagonal of $G(-\log G-CI)^2$ is continuous even at zero eigenvalues, with the product assigned zero there. Each diagonal entry is at least $b^2/a$ by Section 5. Thus no mass can vanish, since a zero diagonal in $G$ would force a zero diagonal in that product. No two neighbors can merge either. With the canonical vectors the images $Hx_i$ are continuous along the sequence by continuity of $\sqrt{z}\log z$ at zero. If an edge shrinks, its incoming and outgoing travel tangents at the two ends differ by a vector of norm $2\sin(\theta/2)$, tending to zero. Yet their pairings with $Hx$ are $-b/a$ at departure and $+b/a$ on arrival. This contradicts convergence of the two $Hx$ vectors to the same limit. The limiting code wins by continuity. Hence the binary-only interval extends strictly past $L_*$.

**Slope inequality.** At any nonbinary winner below $\pi/2$ put $m=L/2$, $y=\cos^2 m$, $x_*=\lambda_{\max}(\rho)$, $\eta=C+\log x_*$. For a top unit eigenvector $e$, choose the sign so $f(s)=\langle e,x(s)\rangle>0$. Indeed the weighted Gram matrix is strictly positive, and between contacts the shorter arcs are positive linear combinations.
Projecting (6) on $e$ gives the Neumann equation $f''+f=(\eta/b)f\mu$, with zero exterior velocities including the endpoint jumps. Its Green kernel gives, at the support points,
$$
f(s)=\frac{\eta}{b\sin L}\int K(s,t) f(t)\,d\mu(t),\quad
K(s,t)=\cos(\min(s,t))\cos(L-\max(s,t)).
$$
Indeed the derivative jump of $K$ is $\sin L$ and the homogeneous Neumann problem is invertible in this range. For a boundary source use the derivative relative to zero exterior velocity. The kernel is positive and $f$ positive. Thus $b\sin L/\eta$ is the largest eigenvalue of this symmetric integral operator on $L^2(\mu)$, at least the Rayleigh quotient of the constant function.

For $z=s-m$, $w=t-m$ and $d=|s-t|$,
$$
K(s,t)=y\cos d-\sin z\sin w+\sin m\cos m\sin d
\ \ge\ y-\sin z\sin w ,
$$
since $\tan(d/2)\le\tan m$. Set $U=(\mathbb E_\mu\sin z)^2$. We obtain
$$
b\sin L\ge\eta(y-U),\qquad
x_*\ge\|\mathbb E_\mu x(s)\|^2\ge
(\mathbb E_\mu\cos z)^2+U > y+U .
$$
The second inequality uses $\langle x(s),x(t)\rangle\ge\cos(s-t)$ and the strict inequality uses positive interior mass. Consequently, for $r=x_*/y>1$ and $\eta_0=F+\log y=(1-y)\log(y/(1-y))$,
$$
\frac{b\sin L}{y}\ \ge\ \eta(2-r)\ \ge\ (\eta_0+\log r)(2-r)>\eta_0 .
$$
Indeed $r\le1/y<2$, $\log r\ge(r-1)/r$, and $(2-r)/r\ge 2y-1>\eta_0$ by $\log z<z-1$ at $z=y/(1-y)>1$. Since $F'=\eta_0/\tan m$, **every nonbinary winner has marginal slope $2b>F'$**. [Crossing.lean](Crossing.lean) checks the kernel comparison in half-angle coordinates and the scalar slope argument.

**Consequences.** At a tie a smooth perturbation of the last vertex along the last arc increases information at slope $2b$. On every open interval of strict advantage, (8) and analytic selection therefore give strictly increasing $C-F$ away from finitely many breakpoints, with continuity across them. A tie with a nonbinary optimizer immediately yields strict advantage to the right. Beyond $\pi/2$ strict advantage persists by monotonicity and the two-label ceiling. There is exactly one departure from binary optimality. Its location $L_c$ satisfies
$$
1.22426894856\ldots=L_*< L_c <1.44036603428.
$$
The right inequality follows from the explicit triple with $p=0.139297634$, $r_{\rm overlap}=0.270853333$ at that length in [certificate.py](certificate.py). It beats $F$ by more than $10^{-13}$ nats. At $L_c$ the binary code and at least one larger code coexist by closedness and the finite bound. The left derivative is $F'$ and the right lower derivative is strictly larger. The right derivative exists by definability and is finite: (7) bounds all winning branch slopes locally. Hence the optimum has a genuine kink. The first larger winner has positive interior mass. This argument does not identify its size.

## 9. Further restrictions on the solutions

**Symmetry through four signals.** Let $\omega_1,\omega_n$ be the spectral measures of $B$ at the first and last coordinate vectors. They have equal integrals of $1,e^{-z},ze^{-z},z^2e^{-z}$ by equal endpoint mass, zero diagonal of $GB$ and equal endpoint contributions to (7). For at most four distinct eigenvalues these measures agree. For four points multiply the evaluation rows by $e^z$ and use the fact that a quadratic plus a multiple of $e^z$ cannot have four distinct zeros unless identically zero, by Rolle's theorem. For fewer points use the polynomial columns alone. The first coordinate is cyclic by the irreducible tridiagonal recurrence. Its spectral measure determines the matrix by orthogonalizing $1,z,z^2,\ldots$ with the signs fixed by negative off-diagonals. Therefore $B$ equals its reversal, and so do $G$, the weights and the edge lengths. In particular a ternary winner has equal steps and equal endpoint masses. No symmetry was imposed in the numerical search.

**Counting eigenvalues.** Exactly $\lceil L/\pi\rceil$ eigenvalues of $G$ exceed $1/Z$ and exactly one equals it when $L$ is a positive multiple of $\pi$ (otherwise none). The form $u^T Q u$ is the integral of $g'^2-g^2$ on the piecewise solution $g''+g=0$ with knot values $u$, by integration by parts. The remaining functions vanishing at the knots are orthogonal for this form and strictly positive by the interval Dirichlet inequality, as all gaps are less than $\pi$. Thus the negative index and nullity are those of the Neumann interval, with eigenvalues $(j\pi/L)^2-1$, $j=0,1,\ldots$. Congruence preserves inertia, and exponentiation reverses the ordering.

**Unboundedly many transitions.** The lower bound $n\ge W>1+2L/\pi$ forces infinitely many changes as $L$ goes to infinity. Closedness on compact intervals implies coexistence at changes, without ruling out skipped sizes or reentry above two. No limit coefficient for $W(L)/L$ is claimed here.
