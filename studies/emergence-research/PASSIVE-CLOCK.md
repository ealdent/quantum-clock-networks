# Calibrating a gravitational clock from separate power readings

Can the [false date](LOG-CORRELATION.md) be avoided without a pulse or a joint detector? **Yes, in the specified reduced model.** Use the distributions of two powers, measured on separate, identically prepared copies. Average a bounded function of each outcome. There is no need to know the shape of the clock error, the state of the wave, or how strongly the two were correlated. A finite error certificate can be calculated from the same clipped readings with one additional promise about the clock.

This procedure is pointwise consistent. Without some further control it can be arbitrarily slow on a family of states. The [same-trial ratio](JOINT-CLOCK.md) gives a different guarantee.

## Protocol and limit

Use the [compression on the reduced initial data](LOG-CLOCK.md#1-which-quantum-system-supplies-the-marks) and the [conditional wave state](JOINT-CLOCK.md#1-what-an-observer-would-have-to-measure) $\sigma_\lambda$ at clock offset $\lambda=\log t-u$. Assume any normal physical preparation with $\mathbb E|\lambda|<\infty$, fixed orientation, rate and spatial units. Choose a known harmonic $k\ge1$. The two raw powers are $U_q=(q_c^2+q_s^2)/2$ and $U_p=(p_c^2+p_s^2)/2$. Both spectral families are invariant under spatial translations. Each is inserted separately in the same clock measurement. The raw momentum $p=t\partial_t q$ is a prescribed observable, not a numerical derivative computed by supplying the unknown area. Implementing either observable with a physical reader remains open.

For stage $n=1,2,\ldots$ choose $U=n+2\log(n+1)$ and use $u=U+\log v$ with $v$ uniform on $[1,2]$. Take a fresh draw of the state and of $v$ per trial. Record one of the following scores clipped to $[-n,n]$ by $C_n$.
$$
 Y_p=\log U_p-(u+\log k)-\log(2/\pi),\qquad
 Y_q=\log U_q+(u+\log k)-\log(2/\pi).
$$
Both logs are real almost surely since the regular oscillator quadratures have no zero atom. A fixed unknown common positive power gain is permitted, as is a common conditional random gain included in the angular law. An unknown *relative* gain changes the calibration. The estimator uses outcome logs, so the log of a sample mean power will not suffice.

The claimed limit is
$$
 D_n=\tfrac12(\mathbb E C_n(Y_p)-\mathbb E C_n(Y_q))
        \longrightarrow \mathbb E\lambda=\beta .                       \tag{1}
$$
Averaging $n^4$ independent shots per arm at each stage makes the variance of the empirical difference at most $1/(2n^2)$. Chebyshev and the first Borel–Cantelli lemma give almost sure convergence. No assumption of independence between the clock and its waves occurs here. Repreparing the same ensemble and randomizing settings independently of the preparation are essential to this argument.

## The wave estimates

Use $X=k e^{U+\lambda}$ and $x=Xv$. Let $\rho_j=\pi x(J_j^2+Y_j^2)/2$ and $\phi_j=\arg(J_j+iY_j)$ as in the [joint protocol](JOINT-CLOCK.md#2-why-a-late-sweep-controls-the-phase), with $Y_j$ here denoting a Bessel function. [Nicholson's integral](https://dlmf.nist.gov/10.9#E30) with $y=2x\sinh t$, $r=y^2/(4x^2)$, yields, for $j=0,1$,
$$
 \rho_j(x)=\frac2\pi\int_0^\infty K_0(y)
                  \frac{(1+2r)^j}{\sqrt{1+r}}\,dy .
$$
The positive weight $(2/\pi)K_0(y)dy$ has mass one and second moment one by [DLMF 10.43.19](https://dlmf.nist.gov/10.43#E19). Convexity and squaring positive terms give
$$
 1-r/2\le (1+r)^{-1/2}\le1,\qquad
 1\le(1+2r)(1+r)^{-1/2}\le1+3r/2 .
$$
Hence $|\rho_j(x)-1|\le3/(8x^2)$. The [Wronskian](https://dlmf.nist.gov/10.5#E2) gives $d\phi_j(Xv)/dv=X/\rho_j(Xv)$. For $X\ge1$, $|\log\rho_j|$ and $|1-1/\rho_j|$ are both at most $1/X$. These estimates are uniform throughout the sweep. The momentum formula uses [the order-zero derivatives](https://dlmf.nist.gov/10.6#E3).

For each real member let $Q_\theta=A\cos\theta+B'\sin\theta$ in its unscaled Bessel coefficients. Write $Z_\theta$ for the log of the radial power of this pair at angle $\theta$. Conditional on $\lambda$, the two marginals become
$$
 Y_p=Z_{\phi_1}+\lambda+\log\rho_1,\qquad
 Y_q=Z_{\phi_0}-\lambda+\log\rho_0.
$$
The minus sign in the momentum disappears on squaring. The same state is used on both arms. No simultaneous assignment of values to the quadratures is needed.

Take any 1-Lipschitz score bounded in magnitude by $R\ge0$. For either arm, the difference between the swept mean and the mean at uniform angle without the log-amplitude correction is at most
$$
 A_R(X)=\frac{1+(2+4\pi)R}{X}\qquad (X\ge1).                           \tag{2}
$$
Indeed, the expected score without that correction is a continuous $\pi$-periodic function $g(\theta)$. Continuity follows by strong continuity of oscillator rotations acting on a bounded measurable function of position, extended arbitrarily on a null set. Subtract its period mean $\bar g$. The primitive of $g-\bar g$ starting at zero is periodic and bounded by $2\pi R$. In the integral over $v$ replace $g-\bar g$ by $(g-\bar g)\phi'_j/X$ with error at most $2R/X$. The new integral is an endpoint difference of the primitive divided by $X$. Restoring the amplitude correction costs $1/X$. This proves (2) for highly oscillatory or squeezed states without differentiating their quadrature laws.

## Why arbitrary correlations cancel

Let $\nu_\lambda$ be the distribution of $Z_\theta$ at a uniform angle conditional on $\lambda$. The ideal angular half difference for clipping radius $R$ is
$$
 I_R(\lambda)=\int\frac{C_R(z+\lambda)-C_R(z-\lambda)}2\,d\nu_\lambda(z).
$$
The integrand is between zero and $\lambda$ in either order, by monotonicity and the Lipschitz bound. It eventually equals $\lambda$ for each finite $z$. Thus $I_R(\lambda)\to\lambda$ even if $\mathbb E|Z_\theta|$ diverges. The common conditional law in this expression is a mathematical coupling of two means.

With $R=n$ and $\lambda\ge-n$ the chosen starting mark gives $X\ge(n+1)^2$. Equation (2) bounds the error of the half difference by $(2+4\pi)/(n+1)$. Otherwise the clipped half difference has magnitude at most $n\le|\lambda|$. Dominated convergence over the clock law proves (1). Two preparations whose swept data approach each other must have the same mean log offset. This inference survives additive errors tending to zero in the resulting difference. It does not imply that the entire joint state, the clock distribution or its time ordering is identified.

## A data-dependent error certificate

For any $R,K>0$ choose $U$ with $X_0=k e^{U-K}\ge1$. In addition to the clipped scores record their proximity to either limit,
$$
 e_R(y)=\min(1,\max(0,|y|+1-R)),\qquad
 E=\mathbb E e_R(Y_p)+\mathbb E e_R(Y_q).
$$
This sum is observable since $e_R(C_R(y))=e_R(y)$. Assume $\mathbb E\lambda^2\le B$. For any $T>0$, $L=\max\{(R+K)/K^2,1/(4T)\}$ the population error satisfies
$$
 |D-\beta|\le A_R(X_0)+T(E+2A_1(X_0))+LB.                            \tag{3}
$$
For $\lambda<-K$ the error is at most $R+|\lambda|\le L\lambda^2$. Otherwise apply (2) to clipping and also to the edge scores. The ideal pointwise clipping loss is at most $|\lambda|\min(1,e_R(z+\lambda)+e_R(z-\lambda))$. This follows from the one-sided contraction above and the fact that any clipped input has edge score one. For $0\le h\le1$, $|\lambda|h\le Th+\lambda^2/(4T)$ by completing a square. Integrating these bounds proves (3).

For $m$ independent preparations per arm replace $D,E$ by their sample versions. At confidence $1-\delta$ add
$$
                 (R+T)\sqrt{\log(2/\delta)/m}                           \tag{4}
$$
to the right of (3). Apply [Hoeffding's inequality](https://doi.org/10.1080/01621459.1963.10500830) separately to the two linear combinations $\pm D+TE$ with a union bound. Each summand before division by $m$ has range length at most $R+T$. Use a preselected $T$, or budget failure probabilities simultaneously over the choices and stages. Choosing a favorable certificate after inspecting the data with no adjustment would invalidate this coverage. For each fixed state the observed population edge sum vanishes along the schedule by bounded convergence and (2). One can eventually make (3) small by first choosing $T$ large, then $R=K$ large. A common speed does not follow.

## Why separate shots can be arbitrarily expensive

Here is a lower bound for any procedure that buys **one of the two raw radial powers of this harmonic on each fresh preparation**, even if it keeps all the outcomes and chooses settings adaptively. Take a product with a fixed centered clock packet or its translate by $d$. The wave is a mixture of circular Gaussian pairs, with log covariance scale $S$ uniform in $[0,W]$ and large enough baseline to respect the uncertainty relation. The [charge-balancing construction](LOG-CORRELATION.md#constructing-the-two-preparations) makes these marginals physical. Each finite $W$ uses finite mean wave energy at a reference slice, without a common bound in $W$.

Condition on the same packet error and same unit exponential radial noise in both models. The raw log power is a common term plus $S$ plus $\log M_j(x)$, where $M_0=J_0^2+Y_0^2$ and $M_1=x^2(J_1^2+Y_1^2)$. In the positive Nicholson integral the log derivatives of the respective integrands with respect to $\log x$ are $-1/(1+r)$ and $1/[(1+r)(1+2r)]$. Consequently both log powers translate by at most $|d|$ at **every** setting. This follows also by integrating the multiplicative bounds on the positive integrands. Uniforms of width $W$ separated by at most $|d|$ have total variation distance at most $|d|/W$. Averaging over the coupled noise preserves the bound.

Couple equal past records until the first mismatch. A union bound gives record distance at most $m|d|/W$ in $m$ trials, independent of the policy. Two disjoint accuracy intervals require distance at least $1-2\delta$ at failure probability $\delta$. Increasing $W$ defeats every fixed copy budget. This is a product-state obstruction under a restricted measurement menu. The [joint measurement](JOINT-CLOCK.md) avoids it because both outcomes share the scale on each trial.

## Physical inputs and Lean

* [Primitive bound](verification/GowdyPhaseAverage.lean.in), [sweep averaging](verification/GowdyPhaseTransport.lean.in) and [response assumptions](verification/GowdyPhaseHankel.lean.in) establish (2) given the stated continuity, phase speed and amplitude estimates.
* [Clipping](verification/GowdyPhaseClip.lean.in), [schedule](verification/GowdyPhaseSchedule.lean.in) and [ensemble recovery](verification/GowdyPhaseClock.lean.in) give `recovers`, `common_date` and `perturbed`. In particular the angular law may depend on the offset. The equality to the ideal angular difference is a field of `Sweep`.
* [Edge scores](verification/GowdyPhaseTail.lean.in), [local bound](verification/GowdyPhaseFinite.lean.in) and [certificate](verification/GowdyPhaseConfidence.lean.in) establish the population inequality and combining the two one-sided sampling events. The probability bound for those events, Bessel identities, quantum realization and lower bound are by hand.

See [simulations](verification/phase_clock.py) and [verification scope](VERIFICATION.md). This is a calibration result for one ensemble measurement prescription. The same cancellation mechanism is available for classical random waves under analogous response assumptions.
