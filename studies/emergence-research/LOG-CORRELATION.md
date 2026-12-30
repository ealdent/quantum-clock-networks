# A small preparation error can imitate a different gravitational date

**Exact failure of mean-power dating without independence.** In the [homogeneous clock experiment](LOG-CLOCK.md) one can hold the energy distribution of the clock fixed, keep the full marginal wave state identical between two preparations, and change the clock offset by any prescribed $\ell>0$. A classically correlated preparation at offset zero and an independent preparation at offset $\ell$ give exactly the same power for every clock setting. The correlated preparation can be arbitrarily close in trace distance to the product of its own marginals. This remains possible with a fixed upper limit on the clock energies and bounded *mean* energy in the selected wave at a fixed reference slice.

This compares the clock **shape** up to translation. The two clock density operators themselves differ by the very time translation we are trying to infer. It is important to distinguish an unknown offset of a known **mixed** shape from a fixed pure clock marginal. A pure marginal would force independence. All states here are ordinary mixtures. The example invokes no clock–wave interaction during the observation.

## Constructing the two preparations

Choose a symmetric reference packet as in the [clock construction](LOG-CLOCK.md#1-which-quantum-system-supplies-the-marks), with bounded energy support. Let $C_n$ be its clock density operator displaced by $n\ell$ via the spectral phase $e^{in\ell E}$. These states need not be orthogonal. Set
$$
 p_n=\frac{1-r}{1+r}r^{|n|},\qquad 0<r<1,\quad n\in\mathbb Z.
$$
The mixture $\sum p_n C_n$ is centered. Its blurred time density is the corresponding mixture of translated kernels. It has finite moments of the orders needed in the inverse and its translate has the same centered shape. The positive indices have total probability $p_+=r/(1+r)$.

Let $M$ be a Bessel second-moment matrix large enough that $rM$ is a valid quantum covariance. Choose centered, equal Gaussian states for the two real modes. Their joint state is invariant under the residual rotations, but an invariant density operator alone need not live in the translation-fixed Hilbert subspace. For the physical construction use the following realization instead.

Choose a circular basis of the two real modes in which the spatial charge is the difference in occupation. Purify any rotation-invariant Gaussian pair density in a spectator harmonic of the appropriate opposite charge, or in a collection of spectators. For clarity, if the measured harmonic has index $k$, charge $k d$ can always be balanced by spectators of indices $k+1$ and $k+2$ whose difference is one. Choose opposite integer occupations with total charge $-kd$ and distinct orthogonal spectator states for different eigenvectors, using neutral pairs for extra labels. Diagonalize the Gaussian density in charge sectors. A more economical choice for thermal pairs is a diagonal mixture of the two circular occupation numbers with a fixed compensator for each charge. Equal squeezing on the real pair commutes with the charge. Thus each component is supported on the physical space and the measured pair has the stated reduced Gaussian statistics. For thermal eigenvalues the required compensating mean occupation grows at most linearly with the measured mean. Use the same physical lifts in both preparations. Only the single selected harmonic is read.

Take $0<\delta<1$, $H=r+(1/r-r)/\delta$. Let $A,D$ be physical lifts with measured covariances $rM,HM$. Use
$$
 \rho_n=\begin{cases} A & n\le0,\\ (1-\delta)A+\delta D & n>0,\end{cases}
 \qquad \bar\rho=\sum_n p_n\rho_n .
$$
Then $\rho_n$ has covariance $s_n M$, with $s_n=r$ or $1/r$, respectively. The average is $M$. Compare
$$
 \rho_{\rm corr}=\sum_n p_n C_n\otimes\rho_n,\qquad
 \rho_{\rm shifted}=\left(\sum_n p_n C_{n+1}\right)\otimes\bar\rho .
$$
The nonzero-mode marginal is **exactly** $\bar\rho$ in both cases. Write $F$ for the mean-power response of the reference packet and covariance $M$. The geometric weights satisfy $p_ns_n=p_{n-1}$. Therefore the first preparation gives
$$
 \sum_n p_ns_n F(u+n\ell)
   =\sum_n p_n F(u+\ell+n\ell) ,
$$
which is the response of the second. Exponential weights dominate the at-most-quadratic growth toward the past. Every clock window and every transform of these mean powers agrees. In particular the product decoder can report $e^\ell$ times the correct geometric center.

The trace distance from $\rho_{\rm corr}$ to $(\sum p_n C_n)\otimes\bar\rho$ is at most
$$
 \sum_n p_n\,D_{\rm tr}(\rho_n,\bar\rho)
 \le 2p_+(1-p_+)\delta .
$$
This follows from convexity and $D_{\rm tr}(A,D)\le1$. The high component becomes rare and energetic as $\delta$ decreases. Its mean contribution stays bounded. The construction would violate a common fourth-moment bound in that limit. Without such a bound, trace distance alone cannot control this unbounded readout. The claim is about a sequence of pairs. The common wave marginal may vary with $\delta$.

## A measurement that exposes this example

Keep the individual radial power outcomes $U=(q_c^2+q_s^2)/2$ and measure $\langle U^2\rangle$ too. On a centered equal Gaussian pair, conditional on the log slice, $\langle U^2\rangle=2\langle U\rangle^2$. Average this **before** integrating over the clock distribution. Let $G$ denote the resulting reference curve for covariance $M$. The scaling factors for the two groups are
$$
 t_-=r^2,\quad t_+=(1-\delta)r^2+\delta H^2,\quad
 \bar t=(t_-+rt_+)/(1+r)>r .
$$
The last inequality follows from Jensen and the unit mean of the linear scales. The difference of squared-power curves after reindexing the product curve is
$$
 \sum_n p_n(t_n-\bar t s_n)G(u+n\ell).
$$
The coefficient sum is zero. Its first index moment is $r(\bar t-r)/(1-r)>0$, by the geometric series. The reference $G(u)$ has a quartic past polynomial with positive leading coefficient $g_4$. Expanding the fourth power at $u\to-\infty$ gives a difference with leading term
$4g_4\ell\,r(\bar t-r)u^3/(1-r)$. The packet tails and exponential index weights justify this expansion. Thus the two full distributions differ. Fourth moments separate **this pair**. [Two bounded readings](PASSIVE-CLOCK.md) give a more general solution for the same calibration if raw momentum power is available. [The exact bias criterion](CORRELATION-CRITERION.md) describes which correlations preserve the original cubic.

## Checks and scope

[Lean](verification/GowdyLogCorrelation.lean.in) checks the exact index shift, linear scaling, marginal identity and fourth-moment factor. The physical lift, state distance and large-negative-mark argument are by hand. [Numerical check](verification/logcorrelation.py) integrates a finite-band packet and sums 161 translated components. With $r=1/2,\ \ell=0.8,\ \delta=10^{-5}$, the trace-distance upper bound is $4.45\times10^{-6}$, the mean gaps round to zero at all five tested marks, and the largest gap in squared power is about $3.65\times10^7$. These large numbers reflect the deliberately unbounded fourth-moment cost.

The general risk of interpreting conditional data as a unique history is well known in [relational clock research](RELATIONAL.md). The candidate result here is the explicit offset ambiguity with matching wave marginal and a bound on preparation error. This construction concerns one family of readings on the reduced physical space. It does not establish a fundamental limit on all gravitational clocks.

## A sufficient robustness condition

There is also a useful converse estimate. Let the true preparation be within trace distance $\eta$ of a product reference with the correct clock centering. Assume a common bound $K$ on the **second moment of radial power**, namely the field fourth moment, in both states in each of the four windows. Their outcome distributions $P,Q$ have total variation at most $\eta$. With densities $p,q$ relative to their sum, Cauchy–Schwarz gives
$$
 |\mathbb E_P U-\mathbb E_Q U|
 \le \left[\int U^2(p+q)\right]^{1/2}
      \left[\int (p-q)^2/(p+q)\right]^{1/2}
 \le 2\sqrt{K\eta}.
$$
If a second product model fits these observed means exactly and both product models satisfy [the finite-window bound](LOG-CLOCK.md#4-four-actual-clock-windows), their derivative vectors in that note obey
$$
 \|X-X'\|_\infty\le \frac{42L\sqrt{K\eta}}{1-21\epsilon_L}.
$$
A maximum absolute fitting error $\xi$ in the means adds $21L\xi/(1-21\epsilon_L)$ to this bound. The linear correction and the cubic residual bound then control log-area error on any fixed compact parameter family with $c$ bounded below. This explains which extra physical control rules out the rare-component mechanism. The estimate is a sufficient bound and can be very loose.
