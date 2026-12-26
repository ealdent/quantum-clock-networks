# The best continuous clock that also gives perfect ticks

[Study 26](README.md) · [Physical question and units](TimePOVM.md) · [Why a lasting record forces ticks](Latch.md) · [Endpoint corrections](TickLimits.md)

A binary memory can force a sequence of perfectly distinguishable dates. If we also want to use the same preparation for a continuous time reading, what precision has to be sacrificed?

In the [units of the reading problem](TimePOVM.md), let $\lambda\ge0$ be energy above the chosen threshold, $L=1/2+D$ its mean, and $V$ the centered time variance. The optimum at **each** $D>0$ is attained by a unique nonnegative scalar amplitude $f$. Every optimal vector amplitude, in the spectral embedding of the reader, is that same profile times a constant unit vector after centering. It puts nonzero density in **every** energy interval above threshold. A sharp spectral cutoff cannot achieve it.

There is a way to determine the marginal price of energy from the *output statistics of the continuous reading*. With the optimal delay density $p(y)$, put $C_j=|\int e^{ijy}p(y)\,dy|$. Then
$$
\boxed{\quad -V_{\min}'(D)=\frac1{\sum_{j\ge1} j^2 C_j^2},\qquad
1<-\frac{d\log V_{\min}}{d\log D}<2 .\quad} \tag{1}
$$
The harmonics concern the distribution of the continuous reading. They are **not** the overlaps of distinct tick states, which vanish by construction.

## A variational solution at every energy

For $\alpha>0$ minimize
$$
P(\alpha)=\inf\int_0^\infty (|f'|^2+\alpha\lambda |f|^2)\,d\lambda ,
\quad f\in H^1_0,\qquad S_f(x):=\sum_{n\ge0}|f(n+x)|^2=1
$$
for almost every $0<x<1$. Throughout take finite first moment. The fold $S_f$ expresses exactly the tick test. It also gives normalization, and finite two-band competitors exist by [the preliminary construction](TimePOVM.md). Passing to the norm reduces to a nonnegative scalar minimizer. Bounded cost gives weak compactness in the form norm, local strong $L^2$ compactness and a uniform tail bound $\int_R^\infty|f|^2\le P_{\rm trial}/(\alpha R)$ for competitors within a fixed trial budget. Thus a minimizing sequence has a strongly convergent $L^2$ subsequence. Folding squared norms is continuous from $L^2$ to $L^1$ on the unit sphere by Cauchy–Schwarz. Lower semicontinuity gives existence.

**Equation.** Extend periodically from $[0,1)$ the function
$$
W(x)=\sum_{n\ge0}\big(f'(n+x)^2+\alpha(n+x)f(n+x)^2\big).
$$
It is in $L^1$ per period. For a smooth real variation $\phi$ compactly supported in the open half-line, vary $f$ to $(f+t\phi)/\sqrt{S_{f+t\phi}}$, reading the denominator periodically. Since the folded vector lies in $H^1([0,1];\ell^2)$ with norm one, this denominator is bounded away from zero near $t=0$. Its endpoint values agree by the zero trace. The tangent is $\phi-f\sum_n f(n+x)\phi(n+x)$. The derivative of the multiplier paired against the original derivative gives zero by $\sum_n f(n+x)f'(n+x)=0$. Differentiability in the form norm follows by the one-dimensional $H^1$ product rule and boundedness of the periodic multipliers. We can vary through signs since the minimizer over nonnegative profiles also minimizes over all real ones. Hence
$$
-f''+(\alpha\lambda-W(\lambda))f=0. \tag{2}
$$
The equation holds across all integer seams. Local integrability makes $f'$ locally absolutely continuous, up to the origin. An interior zero would have zero slope, contradicting uniqueness for the two-dimensional integral equation with locally integrable coefficients. Thus $f>0$ in the interior and $f'(0)>0$.

**Exact excess.** For every other admissible amplitude $g$, including vector ones,
$$
V_g+\alpha L_g-P(\alpha)
=\int_0^\infty\|g'-(f'/f)g\|^2\,d\lambda. \tag{3}
$$
Here $V_g$ uses the derivative integral in the chosen centered convention. For compactly supported interior functions this follows by parts, with the potential $W$ kept inside the integral on the left. The potential form is continuous in $H^1$: on each unit interval $\sup\|g\|^2\le\int\|g\|^2+2\|g\|_2\|g'\|_2$. Multiply by the same $L^1$ norm of $W$ on each interval and sum. Cut off at infinity and approximate by smooth interior functions in the form norm. Applying the identity to differences makes their first-order residuals Cauchy in $L^2$, and convergence on compact interior sets identifies the limit. Finally $\int W\|g\|^2=\int_0^1 W=P(\alpha)$ by the fold. Equality requires $g/f$ constant. This proves uniqueness and gives an error test for proposed optimizers.

**How to choose $\alpha$.** Write $D(\alpha)$ for the excess mean of this minimizer. Uniform compactness on compact positive $\alpha$ intervals and continuity of the minimum imply continuity of both mean and variance. Indeed any limit minimizes at the limiting parameter by comparison with each fixed competitor. Uniqueness and convergence of the sum of the two lower semicontinuous terms give convergence of each. The two variational inequalities for distinct prices give a nonincreasing mean. Equality forces a common minimizer. Subtract (2) at the two prices and divide by $f>0$ to make a nonzero multiple of $\lambda$ periodic, impossible.

As $\alpha\to\infty$ compare with trials of arbitrarily small positive $D$, so $D(\alpha)\to0$. As $\alpha\downarrow0$ compare with the large-energy trials of variance tending to zero. Thus $V\to0$, implying $L\to\infty$ by the Airy bound in [TimePOVM](TimePOVM.md). Hence every $D>0$ occurs exactly once. At the selected price $\alpha=\alpha(D)$,
$$
V_{\min}(D)=\sup_{\beta>0}\{P(\beta)-\beta(1/2+D)\}
=P(\alpha)-\alpha(1/2+D).
$$
The same two comparison inequalities squeeze the derivatives to $P'(\alpha)=L$ and $V_{\min}'(D)=-\alpha(D)$. This argument does not require differentiating the minimizing profile.

## How the integer seams determine the slope

To justify the sums below, $f$ and $f'$ decay faster than any fixed exponential. Here are details avoiding an assumption that $W$ is already bounded. The preceding interval estimate and Young's inequality give $\int W|g|^2\le \tfrac12\int|g'|^2+C\int|g|^2$. For $\gamma>0$ multiply (2) by $\eta^2 f$ where $\eta=\exp(\gamma\min(\lambda,R))$. Bounded Lipschitz multiplication is allowed in the form domain, and density justifies the test. Completing the derivative square yields
$$
\tfrac12\int|(\eta f)'|^2+\int(\alpha\lambda-C-\gamma^2)|\eta f|^2\le0.
$$
The negative part is confined to a bounded interval, uniformly in $R$. The resulting weighted $H^1$ bound and the interval estimate control the supremum on each cell. To control $f'$ use its $L^2$ average and the integral of $|f''|$ from (2) on that cell. The extra linear factor can be absorbed by increasing $\gamma$. This proves the asserted tails. The series for $W$ now converges uniformly on each closed cell with a possible jump between cells.

Write $s=\sqrt\alpha$, $z=sx$, $u_n(z)=f(n+z/s)$, $0\le z\le s$. Primes on the $u$'s mean derivatives in $z$. Let
$$
A=\sum_n (u_n')^2,\quad B=\sum_n n u_n^2,\quad b=B(s).
$$
The unit vector $u$ solves
$$
u_n''=(n-A-B)u_n,\qquad
u_0(0)=0,\qquad (u_{n+1},u_{n+1}')(0)=(u_n,u_n')(s). \tag{4}
$$
All differentiated series below converge by the tail bounds and (4). Since $\sum u_nu_n'=0$, $A'=B'$. At the seam $B(0)-B(s)=1$ and $A(0)-A(s)=u_0'(0)^2$, so $u_0'(0)=1$, or $f'(0)=s$.

For $i<j$ write $W_{ij}=u_i u_j'-u_j u_i'$. Then $W_{ij}'=(j-i)u_i u_j$. The identity continues on extending $u_i(z)=f(i+z/s)$ to the whole positive ray, since the periodic part cancels even across cells. At infinity $W_{ij}$ tends to zero. Therefore $W_{ij}<0$ at every finite $z$. In particular $B'=2\sum_{i<j}(j-i)u_i u_j W_{ij}<0$. Integrate the identity for $i=0$ to obtain
$$
f(j)=s j\int_0^\infty f(t) f(t+j)\,dt=s j C_j,\quad j\ge1.
$$
The second equality follows by Plancherel, using positivity and the zero extension. The phase introduced by changing the time origin drops out of $C_j$. The fold at zero gives $1=\sum_{j\ge1} f(j)^2$. This proves the first identity in (1).

## A second identity from the constrained motion

The sphere equation (4) is an infinite collection of Neumann equations with diagonal entries of the opposite sign to the index. The following calculation uses the form of the classical Uhlenbeck integrals. For finite-dimensional background see [the undeformed equations and reduction](https://arxiv.org/pdf/1607.05190#page=5). No complete integrability theorem for an infinite-dimensional system is assumed.

Define $W_{ji}=-W_{ij}$ and
$$
I_i=u_i^2+\sum_{j\ne i}\frac{W_{ij}^2}{j-i}.
$$
Differentiation gives $I_i'=2u_i(u_i'+\sum_j W_{ij}u_j)=0$ by the unit norm and tangency. At the seam, the extra term from index zero gives
$$I_i=I_{i-1}-f(i)^2/i\quad(i\ge1),\qquad
I_0=\sum_{j\ge1} f(j)^2/j.$$
Consequently $I_i=\sum_{j>i}f(j)^2/j$. There are two expressions for their first moment,
$$
\sum_{i\ge0} i I_i
=B-\sum_{i<j}W_{ij}^2=B-A
=\tfrac12\sum_{j\ge1}(j-1)f(j)^2=b/2 .
$$
The wedge-square identity here is the expansion of $\|u\|^2\|u'\|^2-\langle u,u'\rangle^2$. It follows that
$$
V_{\min}=\alpha(D-b/2),\qquad
J(s):=\frac{P(s^2)-s^2/2}{s}=s(2D-b/2),\qquad
J'(s)=b/2. \tag{5}
$$
In fact $D$ is the cell average of $B$, and $V/\alpha$ that of $A$. Since $B$ decreases strictly and $b>0$, $0<b<D$. This proves the second inequality in (1). In particular $D V_{\min}$ decreases strictly and $D^2V_{\min}$ increases strictly. Their endpoint behavior is consistent with the [two leading limits](TimePOVM.md). [TickLimits](TickLimits.md) derives the next terms.

This calculation describes an optimal *excitation* and a global covariant reading. It does not construct a bounded room with access to all energies or explain the preparation of the excitation.

## Checks and limits of the calculation

[TickMotion](formal/TickMotion.lean) derives the Wronskian and conservation equations for an arbitrary finite set of distinct band energies. [TickIntegrals](formal/TickIntegrals.lean) proves the first moment identity on the sphere. The diagonal term in the finite sum is zero. [TickPrice](formal/TickPrice.lean) checks the harmonic price rule from the sample and normalization identities, the slope bounds, the derivative in (5) given the envelope derivative and cost, and algebra for the endpoint expansions. The variational proof, the infinite-dimensional passage, estimates and asymptotics remain written arguments.

[The independent numerical test](checks/ticks.py) solves the boundary value problem at nine values of $s$, each with two different band cutoffs. It imposes $u_0(0)=0$, zero at the far end of the last band, all internal value matches, all internal derivative matches except the first, and left normalization. The differential equation uses $(A+B)/\|u\|^2$ instead of $A+B$ during iteration. This makes the second derivative of the squared norm zero. Equal endpoint norms force unit norm throughout. Tangency at both ends then recovers the omitted derivative match when $u_0(s)>0$. The check independently integrates the shifted profiles to recover the seam heights, checks the conserved quantities at four locations, and compares the two cutoffs.

| $s$ | Excess mean $D$ | Time variance $V$ |
| ---: | ---: | ---: |
| 0.15 | 5.02142 | 0.0621145 |
| 1 | 1.06358 | 0.776634 |
| 3 | 0.336150 | 2.96447 |
| 8 | 0.1250001 | 7.999990 |

Near the minimum energy, $2-J$ is only about $5\times10^{-11}$ at $s=12$. The test uses the rescaled endpoint mass $b e^{2s}$ to check the leading exponential coefficient. The numerical results are checks of the equations and limiting predictions. They provide no certified truncation error.
