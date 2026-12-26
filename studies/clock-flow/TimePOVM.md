# Can a clock with perfect ticks also measure a continuous delay?

[Study 26](README.md) · [Energy spectrum](Matter.md) · [Local readers](Velocity.md) · [Optimum for every energy](TickOptimum.md) · [Endpoint corrections](TickLimits.md)

A clock can distinguish **every integer multiple** of a chosen tick interval with zero error while doing very poorly between ticks. At the smallest possible mean energy for those ticks, **every** covariant continuous reading has infinite root mean square error. Increasing the energy even slightly permits finite error. The best variance diverges inversely with the excess energy as that excess goes to zero.

These are two experiments on identically prepared clocks. In one, the delay is promised to be a whole number of ticks and the reader may use that information in choosing a measurement. In the other, every real delay must translate the distribution of readings by the same amount. Rounding that continuous reading can never distinguish even two different ticks perfectly.

## What the reconstructed spectrum provides

Work off the vacuum in the separable representation of [Matter](Matter.md), with a chosen inertial frame. Set $\hbar=1$. Fix a tick interval $\Delta t>0$ and use dimensionless energy and time
$$
\lambda=(E-m_*)\frac{\Delta t}{2\pi},\quad y=\frac{2\pi t}{\Delta t},\quad
L=\mathbb E\lambda .
$$
Here $m_*$ is the bottom of the nonvacuum spectrum. The mean physical energy above the vacuum is $m_*+2\pi L/\Delta t$. Evolution of a state by delay $u$ in dimensionless time multiplies the wave function by $e^{-iu\lambda}$ up to a common phase. This is the Schrödinger convention dual to the action on observables.

A normalized positive operator valued measure $M$ on the real line assigns positive effects to Borel sets, adds them weakly over disjoint sets and has $M(\mathbb R)=I$. Covariance means that for every input the probability of $B$ at delay $u$ equals the original probability of $B-u$. The spectral type here is Lebesgue on the positive half-line. Embed each energy fiber isometrically and measurably in a fixed separable Hilbert space $\mathcal K$. Denote the resulting state by $f(\lambda)$, extended by zero for $\lambda<0$. The probability law is
$$
p(y)\,dy=\|\widehat f(y)\|^2dy,\qquad
\widehat f(y)=\frac1{\sqrt{2\pi}}\int_0^\infty e^{iy\lambda}f(\lambda)\,d\lambda .
$$
The integral is a Fourier transform in $L^2$. The embedding followed by the transform is an isometry $J$, so $M(B)=J^*\mathbf1_B J$ works. The phase shifts give covariance. Conversely **all** normalized covariant readings have this form by the real translation case of [Cassinelli, De Vito and Toigo, Theorem 4.2 and Corollary 4.4](https://arxiv.org/pdf/quant-ph/0212147#page=10).

* On the vacuum the probability law would have to be invariant under every translation. Equal probabilities for the integer translates of $[0,1)$ prevent normalization. One may add a separate stationary “no reading” outcome.
* A projection valued covariant reading even off the vacuum would make $Z_s=\int e^{isy}M(dy)$ unitary for every real $s$. Covariance implies $U_u^* Z_s U_u=e^{isu}Z_s$ for $U_u=e^{-iu\lambda}$. Thus $Z_s$ conjugates the generator to a translate of itself, impossible for a spectrum bounded below.
* The construction is global. It does not give one observer in a fixed bounded laboratory the required access. Nor does the vacuum prepare a moving clock by itself.

For the claim about rounding, each nonzero scalar component of $\widehat f$ is nonzero almost everywhere. Here is a short proof. Continue it analytically to the upper half-plane as $F(z)$ by the displayed integral. $F(x+ih)$ is the Poisson convolution of its boundary function because its frequencies are nonnegative. Choose $z_0=x_0+ir$ with $F(z_0)\ne0$. For $h>0$ the function $F(z+ih)$ is bounded by Cauchy–Schwarz. Map the disk to the upper half-plane with center sent to $z_0$ and apply the submean inequality to $\log(|F(z+ih)|+\delta)$ for $0<\delta<1$. Taking boundary limits gives
$$
\log(|F(z_0+ih)|+\delta)\le\int_{\mathbb R}\log(|F(x+ih)|+\delta)
\frac{r\,dx}{\pi((x-x_0)^2+r^2)} .
$$
The integral of the positive part is bounded independently of $h,\delta$, by $\log^+(a+\delta)\le a$ and the uniform $L^2$ bound. The negative part therefore has bounded integral for all small $h$. Take $h,\delta\to0$ along a subsequence with almost everywhere convergence, available by $L^2$ convergence. Fatou excludes a positive-measure zero set. Thus $p$ and any translate of $p$ have the same null sets. No decision rule on this output separates their supports.

## Perfect ticks and the energy threshold

For a pure clock, distinct tick states are perfectly distinguishable exactly when they are orthogonal. In the positive case use their rank-one projections and the projection onto the remaining space. In the reverse direction an effect returning 1 and 0 with certainty on two states fixes the first vector and annihilates the second. The requirement for ticks $0,1,2,\ldots$ already gives every nonzero integer difference. For $x\in[0,1)$ define
$$
S_f(x)=\sum_{n\ge0}\|f(n+x)\|^2 .
$$
The overlap at separation $k$ ticks, apart from its overall phase, is $\int_0^1 e^{-2\pi i kx}S_f(x)dx$. This nonnegative integrable function has integral one. Uniqueness of Fourier coefficients gives the complete test
$$
\boxed{\quad\text{perfect ticks}\quad\Longleftrightarrow\quad S_f=1\text{ almost everywhere}.\quad}
$$
Thus the fractional part of energy must be uniform. The same argument with finite measures excludes any vacuum component even if it had been allowed, since its atom would remain an atom after taking fractional parts. Integrating the two parts of $n+x$ gives
$$
L=\tfrac12+D,\qquad D=\int_0^1\sum_{n\ge1} n\|f(n+x)\|^2 dx\ge0 .
$$
Equality $D=0$ forces the energy density to be exactly the unit box on $[0,1]$. This is the infinite sequence version of the uniform spectral construction in [Margolus and Levitin, §§2.2–2.3](https://arxiv.org/pdf/quant-ph/9710043#page=6). The physical threshold is $(\langle H\rangle-m_*)\Delta t=\pi$. Requiring just one orthogonal pair gives a different problem.

Center the real reading by a constant offset, equivalent to multiplying $f$ by a linear phase. The centered dimensionless variance $V$ is finite exactly when the zero extension belongs to $H^1(\mathbb R;\mathcal K)$, equivalently the half-line function belongs to $H^1_0$ with trace zero at the origin. Plancherel then gives
$$
V=\int_0^\infty\|f'(\lambda)\|^2 d\lambda,\qquad
\sigma_t=\frac{\Delta t}{2\pi}\sqrt V .
$$
The trace condition already rules out the box at $D=0$, whatever the fiber directions. For a constant direction its density of readings is $(1-\cos y)/(\pi y^2)$.

For optimization over states and readings we can replace $f$ by $\|f\|$. This keeps the energy and all overlaps, and the norm has weak derivative bounded by $\|f'\|$. A real scalar profile has even time density. It is attainable by choosing a measurable unit vector in each nonzero energy fiber and an embedding sending those vectors to one common direction. No multiplicity is needed beyond one. Mixed clocks cannot improve the optimum. Purify with a stationary auxiliary space and use $M\otimes I$. Perfect discrimination downstairs still implies orthogonality upstairs. The pure scalar replacement attains at least as good a variance back in the original space.

## Near the threshold

For nonnegative scalar $f$, put $v(x)=(f(n+x))_{n\ge0}$. This unit vector curve in $\ell^2$ is $H^1$ on $[0,1]$ since the squared norms and derivative energies sum to finite integrals. Its continuous representative satisfies $v_0(0)=0$ and $v_{n+1}(0)=v_n(1)$. At almost every point $v'$ is orthogonal to $v$. Projecting the first coordinate vector onto the tangent space gives
$$
|v_0'|\le\|v'\|\sqrt{1-v_0^2},\qquad \int_0^1(1-v_0^2)dx\le D.
$$
Hence $1-D\le\max v_0^2\le(\int |v_0'|)^2\le VD$. This lower bound has the sharp leading constant at small $D$.

To see attainability, take $v=(\sin\theta,\cos\theta,0,\dots)$ and $0<d<1/2$. Up to $x=1-d$ use $\sin\theta=\tanh(x/d)$, $\cos\theta=\operatorname{sech}(x/d)$. On the remaining interval join $\theta$ linearly to $\pi/2$. This satisfies both endpoint conditions. With $z=(1-d)/d$, the first part gives $D=d\tanh z$ and $V=d^{-1}\tanh z$ before adding the last interval. The joining angle is $O(e^{-z})$, so the additional terms are $O(de^{-2z})$ and $O(d^{-1}e^{-2z})$ respectively. The resulting excess is continuous in $d$ and asymptotic to $d$, covering every small positive target. Thus the infimum at fixed $D$ satisfies
$$
\lim_{D\downarrow0} D\, V_{\min}(D)=1.
$$
Finite variance is possible at every positive excess. For example any such trial can be shifted to larger energy by any nonnegative real amount, preserving zero trace, orthogonality and variance.

## Far above the threshold

Dropping the tick constraint gives a useful inequality. Let $a>0$ be the first positive solution of $\operatorname{Ai}(-a)=0$ and $h(x)$ the normalized positive ground state proportional to $\operatorname{Ai}(x-a)$ on $x>0$. The Dirichlet operator $-\partial_x^2+x$ has ground energy $a$. Equivalently the excess of its quadratic form over $a$ times the squared norm is $\int|g'-(h'/h)g|^2$ on smooth functions compactly supported in the interior, by integration by parts. Density gives the lower bound on the form domain, with equality on $h$. Scaling gives $V+\alpha L\ge a\alpha^{2/3}$ for every $\alpha>0$, hence
$$
V L^2\ge K,\qquad K=4a^3/27 .
$$
The dual problem with a positive time axis and an energy variance uses this same linear potential. [Kiukas, Ruschhaupt, Schmidt and Werner, Eqs. (29)–(30)](https://arxiv.org/pdf/1109.5087#page=7)

For large $L$, imposing **all** the perfect ticks still allows the leading constant $K$. Write $A=\int h'^2$, $B=\int xh^2$. Stationarity under normalized dilations gives $2A=B$, so $A=a/3$ and $B=2a/3$. Start with $f_\epsilon(\lambda)=\sqrt\epsilon h(\epsilon\lambda)$. Divide by $\sqrt{S_{f_\epsilon}(\{\lambda\})}$, with braces denoting fractional part, to satisfy the tick test exactly.

Indeed, writing $w=h^2$, the sums $\epsilon\sum_{n\ge0}w(\epsilon(n+x))$ converge uniformly to 1, with error at most $\epsilon\|w'\|_1$ by integration cell by cell. The same estimate for $w'$ gives $S_{f_\epsilon}'=O(\epsilon^2)$ since $\int w'=0$. These derivatives are integrable by Airy decay. The endpoint values of $S$ match since $h(0)=0$. The periodic multiplier is $1+O(\epsilon)$ with derivative $O(\epsilon^2)$, so the resulting profile has
$$
L=(B/\epsilon)(1+O(\epsilon)),\qquad
V=A\epsilon^2(1+O(\epsilon)).
$$
These depend continuously on small positive $\epsilon$ by locally uniform convergence and decay. Every sufficiently large mean is therefore reached, with $\epsilon\sim B/L$. Combining the two bounds proves
$$
\lim_{D\to\infty}(D+\tfrac12)^2 V_{\min}(D)=K.
$$

The arguments here are written proofs. They concern readings of a nonstationary excitation after an energy generator has been identified. The assumptions already give the comparison between preparations shifted by that generator. Neither perfect discrimination nor continuous covariance explains why a resident experiences successive readings.
