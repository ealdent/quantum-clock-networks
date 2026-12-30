# When a wider energy range makes no difference

**Candidate theorem.** Start in a stationary ground state. The observer uses a clock reading and its first derivative, and may use additional directions. How wide an internal energy range is required for the conditional states at two readings to be perfectly distinguishable? The best achievable ratio has infinitely many flat intervals. Immediately after each of the nontrivial ones there is a region where a **fourth** internal energy is indispensable to approach the optimum. Three suffice throughout the flat interval itself.

[Clock and measurement](COMPARISON.md) · [Compression and the one-direction effect](KRYLOV.md) · [More derivatives](DERIVATIVES.md) · [Formal scope](#8-checks-and-prior-work)

This is also a question about ordinary unitary evolution. Among pure states becoming orthogonal in a specified time, with a specified upper bound on spectral width, it maximizes the ratio of energy standard deviation to mean energy above the bottom. The answer depends only on the product of width and time. The clock problem explains why that particular objective matters.

![Threshold for perfect distinguishability versus energy width times duration. The first flat interval beyond two pi extends from 10.158 to 13.104, followed by a short four-level region.](bandwidth.svg)

## 1. Quantities and predictions

Use (1)–(2) of [the inverse theorem](KRYLOV.md), now with $f,Hf\in S$ and no further derivative constraint. Take the dimensionless budget
$$
 W=(\max h-\min h)|t|/\hbar,\qquad \beta=\alpha/p.
$$
Here $\max h,\min h$ denote extremal eigenvalues of the **compressed** Hamiltonian. We permit any actual width at most the budget. Define $X$ to be the internal energy above the minimum in units of $\hbar/|t|$, distributed according to the projected ground state. Write $M=\mathbb E X$, $S_2=\mathbb E X^2$. Define
$$
 \Lambda(W)=\max_{\substack{0\le X\le W\\\mathbb E e^{iX}=0}}
                 \left(1-\frac{M^2}{S_2}\right).
 \tag{1}
$$
For $W<\pi$ a zero expectation is impossible by an open semicircle. Otherwise, for given $0<\alpha<p<1$, **perfect distinction is possible exactly for**
$$
                         \beta<\Lambda(W).
 \tag{2}
$$
The strict inequality is essential. The maximum in (1) exists, while the threshold in (2) cannot be attained. Extremizing laws are supported on at most four points.

Indeed the squared norm of the projection of the population amplitude vector onto the orthogonal complement of its energy multiple is $\operatorname{Var}X/(\operatorname{Var}X+(M+s)^2)$, where $s>0$ is the minimum compressed energy in the same units. The mixed zeroth and first moments require this to be at least $\beta$. Here and below the positivity of $s$ uses $p<1$ and simple global ground. Conversely, for any finite feasible law with $V=\operatorname{Var}X$ and $\beta<V/S_2$, use
$$
 s=\sqrt{V(1-\beta)/\beta}-M,\quad
 d_i=\sqrt{q_i},\quad c_i=\sqrt\beta\,d_i
 \left(1-\frac{M+s}{V}(X_i-M)\right).
 \tag{3}
$$
These are normalized and meet the two moment conditions. Equation (5) of [the inverse theorem](KRYLOV.md) gives an ambient Hamiltonian with the desired properties. Its second derivative escapes the space. Otherwise both the first and second mixed moments would vanish, forcing the expectation of $(X+s)$ times the square of the linear factor in (3) to be zero. Using distributions with $X$ in an interval rather than fixing both endpoints gives the same threshold. Any positive lower endpoint can be subtracted, lowering $M$ without changing the variance or the zero of the characteristic function.

The following numbers are rounded solutions of the equations below. Each row identifies an interval $[L_n,U_n]$ where (1) is constant and a following interval $(U_n,C_n)$ where every optimizing law has four atoms. Widths are in radians.

| $n$ | $L_n$ | $U_n$ | $C_n$ | $\Lambda$ on the flat interval |
|---|---:|---:|---:|---:|
| 1 | 10.157973 | 13.104216 | 13.556942 | 0.63832137 |
| 2 | 16.595651 | 19.596531 | 19.947863 | 0.73194208 |
| 3 | 22.947068 | 25.980470 | 26.260487 | 0.78796511 |
| 4 | 29.268808 | 32.322800 | 32.554295 | 0.82481602 |

For example $W=11$ and $W=13$ allow precisely the same range of $\beta$. At $W=13.3$ there is a strict gap between the optimum with three levels and with four. At the special widths $W=(2n+1)\pi$, $n\ge1$, the answer simplifies to
$$
      \boxed{\quad \Lambda(W)=\frac{W^2+\pi^2}{(W+\pi)^2}.\quad}
 \tag{4}
$$
At $W=3\pi$ this gives $5/8$. The following derivation also gives an exact one-dimensional rule at all other widths.


## 2. A global certificate and two elementary cases

For real $T>0,A,D$ consider
$$
 g(x)=2T x-x^2-A(1-\cos x)-D\sin x.
$$
If $g\ge0$ throughout the interval, then
$$
 T^2 M^2-A S_2=(T M-S_2)^2+S_2\,\mathbb E g(X)\ \ge0
 \tag{5}
$$
for every law with $\mathbb E e^{iX}=0$. Consequently $\Lambda\le1-A/T^2$. Equality requires and suffices that $S_2=T M$ and the law be supported on contacts, meaning the zeros of $g$. This certificate bounds laws with an arbitrary continuous component too.

* For $\pi\le W\le2\pi$, take $T=\pi,A=\pi^2/2,D=0$. Then $g(x)\ge0$ follows from $|\sin((x-\pi)/2)|\ge |x-\pi|/\pi$ on this interval and down to zero. The equal pair $0,\pi$ is optimal and $\Lambda=1/2$. Although there is one more contact at $2\pi$, the condition $S_2=\pi M$ forbids its use.
* At the odd widths in (4) use $2T=W+\pi,A=W\pi/2,D=\pi-W$. On $[0,2\pi]$ the slack is the previous slack plus $(W-\pi)[x+\sin x-\pi(1-\cos x)/2]$, nonnegative by the Margolus–Levitin inequality. On $[2\pi,W-\pi]$ the quadratic $x(W+\pi-x)$ is at least $2\pi(W-\pi)>W\pi+(W-\pi)$. On $[W-\pi,W]$ it is at least $W\pi$ and $\sin x\ge0$. The weights
$$
       \left(\frac12,\frac{W}{2(W+\pi)},\frac{\pi}{2(W+\pi)}\right)
       \quad\text{at}\quad (0,\pi,W)
$$
give equality. In this calculation the support pattern is familiar from Levitin and Toffoli, as discussed below.

For every $W>2\pi$ the optimum strictly exceeds $1/2$. Indeed choose $w\in(2\pi,\min(3\pi,W))$. Starting with the equal pair, put small mass $\epsilon>0$ at $w$ and adjust the other mass and the phase near $\pi$ to keep the complex moment zero. The two real derivatives for the latter adjustments are linearly independent at the pair. The old slack is strictly negative at $w$ and vanishes to second order at $\pi$. Thus the right side of (5) at the old certificate is strictly negative to first order. This proves improvement. Two points only permit equal weights on opposite phases and yield at most $1/2$.

## 3. Why there are at most four optimal energies

The law can be optimized on the compact convex hull of $(\cos x,\sin x,x,x^2)$ for $0\le x\le W$, restricted to the first two coordinates zero. The denominator in (1) stays positive. For $W>2\pi$, take an optimum and put $T=S_2/M$. First variation of $M^2/S_2$ against any other feasible law shows that our law minimizes $\mathbb E(2T X-X^2)$ with value $A=T M=S_2$. A lower supporting plane of the convex hull of $(\cos x,\sin x,2Tx-x^2)$ at that point gives a nonnegative $g$ of the stated form. Indeed the phase origin is interior to its projection, excluding a vertical plane, and the lowest support point is zero by the translation argument above. Contact at zero fixes the cosine coefficient. This proves that a sharp certificate always exists. Equation (5) makes $T$ common to all optimizers.

One has $T>M$ by strict variance and $T\ge W/2$. If $T<W/2$, reflection $X\mapsto W-X$ lowers the linear objective by $(W-2T)(W-2M)>0$, a contradiction.

Suppose two interior contacts are $t-d,t+d$, $d>0$. In the centered coordinate the slack has the form
$$
 g(t+y)=c+2(T-t)y-y^2+P\cos y+Q\sin y.
$$
The two zeros and their zero derivatives imply
$$
 2(T-t)d+Q\sin d=0,\quad 2(T-t)+Q\cos d=0,\quad P\sin d=-2d.
$$
Nonnegative second derivatives require $2d\cot d-2\ge |Q\sin d|$. If $Q\ne0$ the first two identities imply $\sin d=d\cos d$, a contradiction. Thus $t=T,Q=0$. Moreover $d\cot d>1$ since equality gives a stationary contact with zero second and nonzero third derivative. **Any two interior contacts have midpoint $T$.** There cannot be three, and with endpoints there are at most four.

In the two-interior case the symmetry extends the nonnegative certificate to $[0,2T]$, where the only contacts are $0,T-d,T+d,2T$. Write
$$
 d=n\pi+u,\quad n\ge1,\quad 0<u<\pi/2,\qquad R=2d/\sin u.
$$
The range follows from $d\cot d>1$. In particular the case $0<d<\pi/2$ is excluded by $\tan d>d$. The slack as a function of $y=|x-T|$ is
$$
 G(y)=d^2-y^2+R\,[\cos u-\cos(y-n\pi)] .
 \tag{6}
$$
Here $G(T)=0$. The first zero beyond $d$ lies before $(n+2)\pi$, where $G$ is strictly negative.

## 4. Solving the two-interior case

Let $e,i$ be the total weights on the endpoint and interior pairs respectively. Write $E=q_0-q_{2T}$ and $I=q_{T-d}-q_{T+d}$, counting unused points with weight zero, and let $\rho=d/T$. The real part of the centered phase condition gives $e\cos(T-n\pi)+i\cos u=0$. Both pairs are needed. The second-moment relation gives
$$
 E+\rho I=e+\rho^2 i.
$$
In particular $I\ge\rho i>0$. Also $E g'(0)=2(T-M)>0$ by averaging the derivative on the contacts, so $E>0$ since $g'(0)\ge0$. The imaginary part now forces $\sin(T-n\pi)<0$, and we have
$$
 T=(n+1)\pi+v,\quad 0<v<\pi/2,\qquad
 2d(\cos u+\cos v)=(T^2-d^2)\sin u .
 \tag{7}
$$
For a chosen $v$, (7) gives a **unique** $u$ in $(0,\pi/3)$. Indeed after dividing by $2d\sin u$ the equation requires $T-d<\cot(u/2)$, impossible for $\pi/3\le u<\pi/2$ because $\pi-u\ge\cot(u/2)$ there. For the last inequality the difference is positive at $\pi/3$ and nondecreasing through $\pi/2$. The left side of (7) minus the right side is positive at zero, negative at $\pi/3$, and its $u$ derivative is $2(\cos u+\cos v)-(T^2-d^2)\cos u<0$ on that interval. It is also strictly decreasing in $v$. Hence $u(v)$ is smooth and strictly decreasing, extending to both endpoints.

Conversely every solution of (7) in this range gives the required global certificate. In (6) one has $R\cos u>2$. On $[0,n\pi]$, $G(y)\ge G(n\pi)$. On $y=n\pi+z$ with $0\le z\le\pi$ its derivative is $R\sin z-2(n\pi+z)$, strictly concave in $z$, vanishing with positive slope at $u$ and negative at both endpoints of the interval. Thus $G$ decreases to zero at $d$, increases to a maximum, then decreases. The derivative remains negative through $T$, where $G$ vanishes. This proves nonnegativity and the precise four contacts. Expanding gives $A=R\cos v$, $D=-R\sin v$. The entire remaining condition is positivity of the weights.


## 5. The flat and four-level intervals

For each $n$ in (7) put
$$
 \kappa=\frac{\sin v}{\sin u},\qquad J=\frac{\tan v}{\tan u},\qquad
 e=\frac{\cos u}{\cos u+\cos v},\quad i=1-e,\quad
 E=\frac{e+\rho^2 i}{1+\rho\kappa},\quad I=\kappa E.
$$
Solving the phase and moment equations gives the unique weights
$$
    \frac12(e+E,\ i+I,\ i-I,\ e-E)
   \quad\text{at}\quad 0,\ T-d,\ T+d,\ 2T.
 \tag{8}
$$
Nonnegativity of the fourth and third weights, respectively, is equivalent to
$$
                    J\ge\rho,\qquad J-\rho(1-\rho)\kappa\le1.
 \tag{9}
$$
Let $v_0$ be the root of equality in the first condition, $v_1$ in the second. There is exactly one of each. Indeed $J$ increases from zero to infinity and $\rho$ decreases. The first crossing precedes $v=u$, and the second must follow it. On $v\ge u$ the second left side is
$\kappa(\cos u/\cos v-\rho(1-\rho))$. Both factors are positive and increasing. To verify the latter, the derivative of $\cos u/\cos v$ is at least
$$
 (1-u')\frac{\sin u}{\cos v}\ \ge\
 (1-u')\frac{4d}{T^2-d^2} \ >\ (1-u')/T\ \ge\ |\rho'|.
$$
The first inequality uses $v\ge u$, the second uses (7) and the third uses $\rho>2/5$. This also proves the roots are separated. Both left sides have the required limits at $\pi/2$.

Use subscripts 0 and 1 for the corresponding solutions and put
$$
 L_n=T_0+d_0,\qquad U_n=2T_0,\qquad C_n=2T_1 .
$$
* For $L_n\le W\le U_n$ take the solution at $v_0$. Its fourth weight is zero. Both the law and the upper bound in (5) are independent of $W$, so the threshold is constant, $1-R_0\cos v_0/T_0^2$. The width of this interval is $T_0-d_0=\pi+v_0-u_0>2\pi/3$.
* For $U_n<W<C_n$ use $T=W/2$ in (7). The answer is $1-R\cos v/T^2$, and all four weights are strictly positive. Equality in (5) forces precisely this law. Since the set of laws with at most three atoms is compact, their optimum is **strictly smaller**. For ratios sufficiently close to the threshold, four internal levels are necessary and sufficient. At $C_n$ the third weight vanishes.
* These intervals do not overlap from one $n$ to the next, since $(2n+1)\pi<L_n<U_n<C_n<(2n+3)\pi$. They exhaust the two-interior case. For an optimizer in that case either the fourth weight is zero or the allowed range reaches $2T$. The latter forces $W=2T$ by $W\le2T$. Contact at $W=T+d$ at the start of a flat interval is already covered by the explicit certificate.
* As $n\to\infty$, both endpoint angle pairs approach $(\arctan(2/\pi),\arctan(2/\pi))$. To see this, $\rho\to1$ uniformly, and (7) bounds $u$ away from zero. Then (9) at either crossing forces $J\to1$, hence $v-u\to0$. Taking the limit in (7) gives $2\cos u=\pi\sin u$. Thus the flat lengths tend to $\pi$ and the four-level intervals shrink. Their nonzero length at each finite $n$ is essential.

## 6. Everything between these intervals

For the remaining $W>2\pi$ the law has three atoms $0,a,W$. Indeed at least three are required, there are no more than two interior contacts, and the preceding cases exhaust the possibility of two. The single interior point satisfies $a<2\pi$. Otherwise $T\ge a$ since $T$ is the average energy with weights proportional to energy times population, and $g(a-2\pi)<g(a)=0$ is impossible.

At odd multiples of $\pi$ use (4). Otherwise let $b$ be $W$ modulo $2\pi$ in $(0,2\pi)$. Multiples of $2\pi$ above $2\pi$ already lie on a flat interval by $u_0+v_0<2\pi/3$. For $b<\pi$ let $a$ range over $[\pi,\pi+b]$. For $b>\pi$ use $[b-\pi,\pi]$. Normalize the vector
$$
               \big(\sin(a-b),\ \sin b,\ -\sin a\big)
 \tag{10}
$$
by its sum. This is the unique solution of the mass and phase equations, nonnegative precisely in the indicated interval. Maximize (1) on this single closed interval. This is an exact rule, with no search over Hilbert spaces or measures. The maximum is interior and unique. The certificate at any optimizer fixes the support of all optimizers by (5), and (10) then fixes the masses. An interior optimum obeys
$$
   (2T-2a)\sin a-a(2T-a)\cos a-S_2(1-\cos a)=0
$$
by eliminating $D$ from $g(a)=g'(a)=0$. One must select the global maximum when using the equation.

The threshold is continuous and strictly increasing except on the listed flat intervals and $[\pi,2\pi]$. Compactness gives upper semicontinuity. From the left at $W>\pi$, contract a feasible law slightly. Correct the small phase error by mixing in a vanishing amount of a law on a fixed, slightly smaller interval whose phase hull contains a disk about the origin. This gives lower semicontinuity. A nontrivial interval of constancy permits an optimizer whose top energy is strictly below the larger width. The preceding classification puts that interval inside a listed one.

## 7. Physical scope

For this calculation the observer may select a space containing $f,Hf$. If it is **exactly** the two-dimensional span, only the two-point case is available. The budget does not bound the ambient Hamiltonian or the physical cost of realizing the measurements. The statement holds for the limit of comparisons along the chosen spaces. It does not imply non-monotone distinguishability at a fixed device as a function of elapsed time. It is the *optimized threshold* which has the flat intervals. At the four-level optimum the spare directions are further input. The real extension (3) is a finite ambient realization. [The continuous realization theorem](REALIZATION.md) covers every rank, including the four-level regions, and gives the separate ceiling on the entire Hamiltonian.


## 8. Checks and prior work

**What is old.** The first-moment inequality used in section 2 comes from [Margolus and Levitin](https://arxiv.org/abs/quant-ph/9710043). [Levitin and Toffoli, equations (33)–(35)](https://arxiv.org/pdf/0905.3417#page=3) [C265-1] already used the equal ground mass and two excited levels at odd multiples of a common phase in studying sharp quantum speed limits at fixed ratio of energy deviation to mean. In particular the three-atom family in (4) is prior art. [Ness, Alberti and Sagi](https://arxiv.org/abs/2206.14803) [C270-1] exploit a spectral ceiling to complement the ordinary mean-energy bound. [Chau](https://doi.org/10.1103/PhysRevA.87.052142) [C271-68] uses several energy observables to obtain forbidden evolution intervals. [Smolić](https://arxiv.org/abs/2611.05462) [C270-4] treats sharpness in spectral-measure terms. The first-variation argument, supporting planes and few-point moment methods are classical too.

**What may be new.** I found no previous derivation of the optimum (1) as a function of the continuously varying width budget, including the repeated flat intervals, the four-level regions and the application to the conditional state in (2). A forbidden interval of times for a fixed set of moments and a plateau in (1) are different assertions. The earlier examples with a high odd level do not by themselves bound all laws at the same width. The attribution remains provisional.

**Lean.** The namespace is `ModularTime.Krylov.Bandwidth`. The formal objects use dimensionless spectral coordinates. There are two independent directions. The obstruction starts with arbitrary finite complex amplitudes satisfying the two mixed moment equations. The positive constructions include an ambient real symmetric operator, positive form, simple ground, projection probability, specified compression and escape at the second power. Complexification and the operational projection limit for a general finite space are written arguments.

* [`odd_exact` and `plateaux`](ModularTime/Plateau.lean) prove the strict threshold at every odd width above $\pi$ and the whole family of nontrivial constant intervals of length $>2\pi/3$. See [Margolus](ModularTime/Margolus.lean), [OddWindow](ModularTime/OddWindow.lean), [Tint](ModularTime/Tint.lean), [ThreeLevels](ModularTime/ThreeLevels.lean), [ArcWall](ModularTime/ArcWall.lean), [ArcEnvelope](ModularTime/ArcEnvelope.lean), [ArcDual](ModularTime/ArcDual.lean), [ArcAttainment](ModularTime/ArcAttainment.lean), [AngleCurve](ModularTime/AngleCurve.lean), [PlateauExistence](ModularTime/PlateauExistence.lean) and [LiftData](ModularTime/LiftData.lean).
* [`minimum_four`](ModularTime/MinimumFour.lean) proves the strict necessity of four at **one width in every such four-level region**, for an open range of $\beta$. Use $v=u$ in (7). At this width $T-d=\pi$, the four phases are two noncollinear antipodal pairs. Hence $q_0=q_\pi$ and $q_{T+d}=q_{2T}$. The second moment constraint forces the total on the latter pair to be $\pi d/[2T(T+d)]$. The maximum (1) here is $(T^2+d^2)/(2T^2)$. [Twin](ModularTime/Twin.lean), [TwinMass](ModularTime/TwinMass.lean), [NeedFour](ModularTime/NeedFour.lean), [WidthRatio](ModularTime/WidthRatio.lean) and [CompactLaws](ModularTime/CompactLaws.lean) include the existence, strict contact set, compactness and uniform separation from all ranks below four.
* The exhaustiveness of the classification, exact endpoints of the four-level regions, asymptotics, continuous laws and the intervening one-dimensional maximization are written proofs. The Lean theorem about minimum rank does not claim every four-level phase has been formalized.

[The numerical reproduction](verification/bandwidth.py) evaluates the formulas at 528 widths over twelve cycles, checks phase closure and moment balance, tests the slack on a dense grid and independently optimizes its linear objective on 48 grids augmented by the candidate support. It uses extra precision near almost collinear phases where solving in double precision can misplace a small mass. The plots and rounded values serve as illustrations.

