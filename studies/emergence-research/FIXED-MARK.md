# When a correlation can shift a fixed clock reading

**At a single chosen mark it matters whether a wave phase tracks the clock error.** In the simplest physical example with a vacuum and a pair of excitations, a single phase-weighted average gives a necessary and sufficient test for the bias to vanish at late marks. Two separable preparations with exactly the same clock state and exactly the same wave state can approach opposite biases of one log-area unit. One unit means a factor of $e$ in the area label.

There are two ways to control the effect. A bound on the rate at which the conditional wave state and its weight vary with the clock error suffices at a single mark. A common clock energy bandwidth implies such a bound. Alternatively, the [randomized readout](JOINT-CLOCK.md) dispenses with that preparation bound. It is important to say which measurement is permitted before stating necessary physical restrictions.

[The full oscillator calculation](PHASE-LEVELS.md) generalizes the two-state test below under a common mean excitation bound. It shows which correlations can be invisible to every conditional wave moment below a given degree.

## 1. An exact test in a two-state gravitational wave

Use the raw joint readout of [the ratio experiment](JOINT-CLOCK.md#1-what-an-observer-would-have-to-measure), now at exactly $u=U$. Thus $x=k e^{U+\lambda}$, $W=\log|p_s/q_c|-U-\log k$ and $D=C_{2K}(W)$. Keep the same translation averaging of the **joint** effect. The centered target is $\beta=\mathbb E\lambda$. Use the dimensionless Bessel oscillators, with the two real members in the invariant subspace spanned by
$$
 |O\rangle=|0,0\rangle,\qquad
 |R\rangle=(|2,0\rangle+|0,2\rangle)/\sqrt2 .
$$
The second vector is the rotational scalar formed by the sum of two squared creation operators. In the circular basis it is one excitation of each charge. A state supported on this subspace with vacuum spectators obeys the translation constraint.

Let $M(\lambda)d\lambda$ be the unnormalized two-by-two conditional wave density of the [clock compression](JOINT-CLOCK.md#1-what-an-observer-would-have-to-measure). Write $m=\operatorname{tr} M$ and $c=M_{RO}$, so $2|c|\le m$. For the oscillator position $Q$ in vacuum units,
$$
 \langle0|\log|Q||2\rangle
  =\int_{\mathbb R}\frac{e^{-z^2}}{\sqrt{2\pi}}(2z^2-1)\log|z|\,dz
  =1/\sqrt2 .
$$
Integrate by parts separately on both sides of zero using $(2z^2-1)e^{-z^2}=-(ze^{-z^2})'$. At quadrature angle $\theta$ the $O,R$ entry for one member is $e^{-2i\theta}/2$. Its diagonal elements do not depend on the angle and agree between members. Consequently
$$
 \mathbb E W-\beta=\int\left[m b+
 \Re\{c(e^{-2i\phi_1(x)}-e^{-2i\phi_0(x)})\}\right]\,d\lambda ,
 \qquad b=\tfrac12\log(\rho_1/\rho_0).                                  \tag{1}
$$
Here $\phi_j=\arg(J_j+iY_j)$ and $\rho_j=(\pi x/2)(J_j^2+Y_j^2)$. Coherence within each conditional wave, weighted by the clock outcome, enters. Neither the reduced wave coherence $\int c$ nor the width of $m$ alone determines (1).

**Uniform criterion.** For any family of these states with uniformly integrable $|\lambda|$, take $K\to\infty$, $X_0=k e^{U-K}\to\infty$. Define the complex overlap
$$
 \Gamma(U)=\int c(\lambda)e^{-2i\phi_0(k e^{U+\lambda})}\,d\lambda .
$$
Then, uniformly over the family,
$$
  \boxed{\mathbb E D-\beta=-2\Re\Gamma(U)+o(1).}                          \tag{2}
$$
Thus the clipped ratio at a fixed mark has uniformly vanishing bias **if and only if** $\sup|\Re\Gamma(U)|\to0$. If the family is closed under constant phase changes of $|R\rangle$, replace $|\Re\Gamma|$ by $|\Gamma|$. These are statements about this estimator and subspace. They do not classify all fixed-mark experiments.

To prove (2), the [Wronskian](https://dlmf.nist.gov/10.5#E2) gives
$$
 \sin^2(\phi_1-\phi_0)=1/(\rho_0\rho_1),\qquad
 \left|e^{-2i\phi_1}+e^{-2i\phi_0}\right|
      =2\sqrt{1-1/(\rho_0\rho_1)} .
$$
By the [wave estimates](PASSIVE-CLOCK.md#the-wave-estimates), $\rho_0\le1$, $\rho_1\le1+3/(8x^2)$. On $|\lambda|\le K$ the residual in (1) after adding twice the real overlap is at most $2m/X_0$. The conditional second moment of each log quadrature is bounded uniformly in its angle and state. Indeed its one-member number marginal in this subspace involves only levels 0 and 2, and its position density is bounded by the sum of their two squared Hermite functions. Both integrate $\log^2|z|$. Thus the log-ratio noise including $b$ has a common second moment on this central region. Clipping costs at most that moment divided by $K$. Outside the region the clipped error is at most $3|\lambda|$ and $2|c|\le m$ bounds the omitted overlap. This proves the uniform statement. For (1) itself integrability of $b$ follows at small $x$ from the order-zero logarithm and order-one pole [DLMF 10.7](https://dlmf.nist.gov/10.7), and at large $x$ from the same wave estimates.

**Pointwise versus uniform.** For every single fixed preparation here $\Gamma(U)\to0$. The [large-argument expansions](https://dlmf.nist.gov/10.17#E3) give $e^{-2i\phi_0(x)}=i e^{-2ix}+o(1)$. Dominated convergence and the change of variable $r=e^\lambda$ reduce the overlap to the Fourier transform of $c(\log r)/r$ in $L^1(0,\infty)$. Apply the Riemann–Lebesgue lemma. A class can still contain a different state tracking every later mark.

## 2. Opposite errors with both marginals identical

Take a smooth centered displacement density $f(d)$ of compact support. Put $X=k e^U$ and
$$
 z(d)=e^{2i\phi_0(Xe^d)},\qquad \bar z=\int f(d)z(d)\,dd .
$$
Given $d$, prepare a clock packet translated to $d$ with error $\epsilon Y$, where $Y$ has the centered [bounded-energy packet law](LOG-CLOCK.md#product-preparations-and-the-observable-curve). Scaling its positive energy spectrum realizes the width $\epsilon$. For the same $d$, prepare one of two wave density matrices with diagonals $1/2,1/2$ and lower-left entry
$$
      c_\pm(d)=\pm\frac{z(d)-\bar z}{2(1+|\bar z|)} .
$$
The magnitude is at most $1/2$, so these are valid. Integrate the product preparations against $f$. The resulting two states are separable, their full clock marginals coincide, and both wave marginals are exactly $I/2$ on this subspace. In particular the product of the marginals has $c=0$. The clock law $f$ convolved with the scaled error remains smooth, with uniformly bounded derivatives of each fixed order and uniformly integrable first moments.

Take $X\to\infty$ and $\epsilon X\to0$, for instance $\epsilon=X^{-2}$. The exact overlap is the average of $c_\pm(d)\overline{z(d+\epsilon Y)}$. On every fixed bounded range of $Y$, the phase derivative in $d$ is $O(X)$ uniformly on the support, so replacing $z(d+\epsilon Y)$ by $z(d)$ costs $o(1)$. Remove this restriction on $Y$ by bounded convergence. Then
$$
 \Gamma_\pm=\pm\frac{1-|\bar z|^2}{2(1+|\bar z|)}+o(1)
             \longrightarrow\pm\tfrac12 .
$$
Here $\bar z\to0$ by the previous Fourier argument. With $K=U/2$, equation (2) gives limiting biases $-1,+1$, while the product has limiting bias zero. The marginals coincide **within each pair**. Clock bandwidth grows along the sequence. A single fixed state with this persistent limiting bias would contradict the preceding pointwise result.

For a [numerical example](verification/phase_lock.py), take $f(d)$ proportional to $\exp[-1/(1-4d^2)]$ on $|d|<1/2$, the packet of spectral width $\pi$ before scaling, and $\epsilon=X^{-2}$. At $X=128$ the unclipped biases computed from (1) were $-0.9996524$ and $+0.9996854$. The product of these same marginals gave $+0.0000165$. This comparison changes only the correlations. The script also checks positivity and cancellation of the average off-diagonal entry.

### A pure entangled version

For a target conditional vector $g(\lambda)(|O\rangle+e^{2i\phi_0(x)}|R\rangle)/\sqrt2$ with normalized smooth compactly supported $g$, equation (1) gives the interference term $-|g|^2/(\rho_0\rho_1)$. This target is first a vector in the enlarged Fourier space. An arbitrary function there need not be a positive-energy clock.

For each mark approximate it by smoothly cutting off its energy transform to $[-A,A]$ and shifting both bands upward by $2A$. The common carrier cancels from $M$. Smooth compact support in $\lambda$ before approximation gives convergence of the filtered vectors in $L^2$ also with weights $1+|\lambda|^2$, by Fourier differentiation. Choose the approximation error $o(1/K)$ before the common carrier and normalize. The clipped mean changes by $o(1)$ by Cauchy–Schwarz. The clock moments stay controlled. The wave purity tends to $1/2$ by the same oscillatory integral, so the global pure state is entangled. This realizes the limit with ordinary positive, finite-band clocks, again with no common bandwidth cap.

[The simulation](verification/phase_lock.py) uses a Gaussian target centered at zero with standard deviation 0.16, a smooth spectral cutoff at $8X$ and a carrier at $9X$. It computes the **unclipped** mean by (1) for these finite-level wave states. The following are deterministic quadrature results.

| $X$ | Wave purity | Bias at a fixed mark | Bias with $v$ uniform on $[1,2]$ |
|---:|---:|---:|---:|
| 16 | 0.500000023 | −0.997955 | 0.001529 |
| 32 | 0.500000000 | −0.999487 | 0.000385 |
| 64 | 0.500000000 | −0.999872 | 0.0000963 |
| 128 | 0.500000000 | −0.999968 | 0.0000241 |

The grid approximation is a check of the matrix elements, signs and scales. It is not a certified bound. The first two columns describe a sequence of preparations, with each row tested at both settings.

## 3. A sufficient physical condition at one mark for the full wave space

Drop the two-state assumption. Let $M(\lambda)$ now be the unnormalized trace-class density of the entire measured oscillator pair, and define
$$
 \omega(d)=\sup_{|h|\le d}\int\|M(\lambda-h)-M(\lambda)\|_1\,d\lambda .
$$
This is a condition on the distribution of the clock **and the conditional wave state together**. A uniform bound tending to zero with $d$ prevents variation of appreciable weight on arbitrarily fine clock scales. It allows arbitrary entanglement. Smoothness of the scalar trace of $M$ only is insufficient by section 2.

For each fixed mark $U$ and $0<d\le1$ with $d X_0\ge1$, $X_0=k e^{U-K}$, the same clipped ratio obeys
$$
 \boxed{|\mathbb E D-\beta|
 \le \frac{239}{d X_0}+5120e^{-2(K-1)/5}
       +3\,\mathbb E[|\lambda|{\bf1}_{|\lambda|>K}]+d+2K\omega(d).}       \tag{3}
$$
For $\mathbb E\lambda^2\le B$ the second moment is at most
$4B+1100+4Kd+4K^2\omega(d)$. No wave moment is needed.

**Proof.** Compare to a hypothetical narrow randomization $v$ uniform in $[1,1+d]$ at the same starting mark. The phase-density calculation in the joint proof uses $dX$ in place of $X$. The phase advance differs from $dX$ by at most $d$, the count error by at most $d+\pi$, and the amplitude error is still bounded by $1/X\le1/(dX)$. The rest of the joint argument applies unchanged.

For $h=\log v\le d$ translate the integral for the mark $U+h$ by $\lambda\mapsto\lambda+h$. The physical slice and hence the wave effect now match those at $U$. The state density becomes $M(\lambda-h)$, while the classical score argument changes by $-h$. The trace-norm cost in a bounded mean is at most $2K\omega(d)$ and the score changes by at most $d$. The squared score has bound $4K^2$ and changes by at most $4Kd$. Averaging these inequalities proves (3). This comparison uses only one actual setting.

**Bandwidth and clock energy variance.** For a purified Fourier vector $\Phi$, the trace norm of the difference of rank-one densities at two arguments is at most the sum of the two vector norms times the norm of their difference. Partial trace contracts this distance. Remove a common linear phase with frequency $\bar E=\mathbb E E$. Plancherel and $|e^{iy}-1|\le|y|$ bound the $L^2$ translation distance by $|h|\Delta E$. Thus
$$
                    \omega(d)\le2d\,\Delta E\le d\,W_E
$$
if the clock generator has standard deviation $\Delta E$ and energy support in an interval of width $W_E$. The last inequality uses the interval variance bound. For example $U=2K$, $d=e^{-K/2}$ makes the fixed-mark bias vanish uniformly for a common bandwidth and uniformly integrable clock errors. A common second-moment bound gives a uniform finite-copy guarantee by section 4 of the [joint proof](JOINT-CLOCK.md#4-bias-precision-and-sample-cost). Large bandwidth permits a sharper reading but also permits a more rapidly varying conditional wave. Finite bandwidth **per state** and one **common** upper bound have different consequences.

For any class with common moduli $\omega(d)\to0$ and uniformly integrable errors, first choose $K$, then $d$, then $U$ in (3). These are sufficient conditions. Fast variation invisible to the measuring effect need not be excluded.

## 4. Why the limitation can extend beyond this statistic

Consider a detector with access, at **one prescribed mark only**, to arbitrary fixed effects on the raw oscillator pair at that event. It receives the pair after the clock average, with no extra clock label or other mode. In this restricted problem there is no uniform estimator on all normal preparations even if the clock distributions have bounded second moments and smooth densities with bounded first derivative.

For a given $U$ let $T_\tau$ be the finite-mode metaplectic map taking an initial wave to the raw Schrödinger pair at $\tau$. Fix one invariant Schwartz vector $\chi$ in that output representation. For two different centers $\beta_i$ take smooth compactly supported normalized packet amplitudes $g_i(\lambda)=g(\lambda-\beta_i)$ with centered $|g|^2$. Target the conditional vectors
$$
       \Phi_i(\lambda)=g_i(\lambda)\,T_{U+\lambda}^{-1}\chi .
$$
They respect spatial rotations and are smooth on compact intervals by finite-mode linear dynamics. For either target the entire output state after averaging is exactly $|\chi\rangle\langle\chi|$. Implement the smooth spectral approximation and common positive carrier from section 2 for each vector. At each prescribed mark one can make the $L^2$ error, the weighted error and the first-derivative error before the carrier arbitrarily small. Smooth convergence in the scalar density and its first derivative follows by taking enough Sobolev derivatives. The reference target scalar densities are fixed translates independent of the mark. Thus a common bound on those densities, their first derivatives and second moments is possible, even when the joint density varies rapidly.

The actual output states can be made arbitrarily close in trace distance, with a fixed nonzero separation between the two mean labels up to arbitrarily small error. For any finite number $m$ of copies, the distance grows by at most a factor $m$ by tensor telescoping. No decision rule at that single mark can separate the centers uniformly. The adversarial states may depend on the prescribed mark and copy budget. An exact equality of positive-energy outputs is not needed for this uniform impossibility. This construction does not apply if the observer can change the mark after preparation or can read the clock offset directly.

## Evidence and limits

[Fixed mark](verification/GowdyPhaseFixed.lean.in) checks the narrow-sweep angular estimate, clipping and squared-score changes, and the bounded transfer for outcome densities. [Phase dependence](verification/GowdyPhaseLock.lean.in) checks the quarter-turn inequality from the Wronskian input, the signed interference bound, the aligned phase identity and the limiting equivalence given a vanishing remainder. The wave matrix elements, operator contraction, Fourier arguments, class uniformity and physical preparations are written deductions. The criteria refer to preparation correlations in a fixed reduced model. They do not establish how the clock would be read by an observer inside the universe. See [earlier work and alternative notions of time](CORRELATION-LITERATURE.md).
