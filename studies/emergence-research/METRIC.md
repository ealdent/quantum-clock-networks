# Reading area from the short-interval fluctuations of the metric

**A change in the mean logarithmic metric has two distinct short-interval laws.** Any fixed finite group of gravitational harmonics gives a variance quadratic in the area interval. The full field gives a variance linear in its absolute value. Their ratio determines the starting area even when neither the duration nor the lapse relating two successive events is provided. The discontinuity in the rate of growth is important. Differentiating at a fixed cutoff and then removing that cutoff would miss it.

## Observable and scope

Use the nonzero modes of polarized vacuum $T^3$ Gowdy, positive areal coordinate, circle of length $2\pi$ and fixed overall normalization. The two real oscillators at $k$ contribute the sum of $p^2/(2t)+tk^2q^2/2$ to $2\pi\partial_t\bar\gamma$. Here the bar denotes the spatial mean of the logarithmic metric coefficient. Let $G_{[t,t+d]}$ be its renormalized accumulated change in a common Heisenberg picture based at $s>0$, restricted to the translation-invariant sector. For a unit vector $\psi$ let
$$
 V(t,d)=\|(1-|\psi\rangle\langle\psi|)G_{[t,t+d]}\psi\|^2 .
$$
Use $V_M$ for the same quantity retaining only $1\le k\le M$. Centering removes scalar subtractions. The theorem covers the common dense linear span of projected coherent excitations of finite mode support, including the vacuum. It does not claim an extension to every vector in the domain of one accumulated operator. Finite linear combinations are vacuum beyond a state-dependent mode. No state-independent rate of convergence is claimed.

The homogeneous mode is omitted. Nothing here requires a pointwise operator for instantaneous metric energy. Every variance is a norm of a vector obtained by a single application of an accumulated operator. A spectral interpretation requires a self-adjoint realization. The result does not require a common eigenbasis for changes on different intervals.

## The two limits

For each such vector, independently of the positive preparation area $s$,
$$
 \boxed{\lim_{d\to0,\ d\ne0}\frac{V(t,d)}{|d|}
            =\frac{1}{32\pi t^2}},\qquad
 \boxed{\lim_{M\to\infty}\frac1M
       \lim_{d\to0,\ d\ne0}\frac{V_M(t,d)}{d^2}
            =\frac{1}{16\pi^2t^2}} .                                    \tag{1}
$$
Measure both on the **same** interval and form
$$
 \mathcal T_M=\frac{\sqrt{V_M/M}}{8V},\qquad
 \mathcal D_M=\frac{\pi V_M}{2M V}.                                     \tag{2}
$$
Then $\mathcal T_M\to t$ and $\mathcal D_M/|d|\to1$ in the displayed iterated order. The first statement and uniqueness are in Lean. The second is direct division of (1). Any approach of distinct events to the base event works. The observer need not know a differentiable parameterization. With known spatial and metric units the two inputs are just variances. If both observed **amplitudes** carry the same unknown multiplicative gain $g$, $\mathcal T_M$ instead tends to $t/|g|$ while $\mathcal D_M$ is unchanged. The [pulse experiment](PULSE.md) has a different calibration requirement.

## Proof

Use scaled evolution from $s$ with $y=\sqrt t\,q$. For its real matrix in $(\sqrt{k}\,y,y'/\sqrt{k})$ let $X$ and $R$ be the first and second rows evaluated on $(1,i)$. Thus $X'=kR$ and $R'=-(k+1/(4kt^2))X$. The coefficient of the creation pair in the raw one-member quadratic and a convenient primitive are
$$
 z_k=\frac k4\left[X^2+\left(R-\frac{X}{2kt}\right)^2\right],\qquad
 J_k=\frac{kt}{4}(X^2+R^2)-\frac{X^2}{16kt}.
$$
Differentiation gives $J_k'=z_k$. Set $I_k=J_k(t+d)-J_k(t)$. This endpoint calculation also gives an independent way to check the integral used by Lean. For the analytic bound write $E=X^2/(8kt)$. The exact identity $z_k=J_k/t-E'$ and the transfer estimates give $|J_k/t|\le C/k$ and $|R-iX|\le C/k^2$ on any compact positive range containing $s,t,t+d$. Consequently
$$
 X(t+d)=e^{ikd}X(t)+O(|d|/k),\qquad
 I_k=(1-e^{2ikd})\frac{X(t)^2}{8kt}+O(|d|/k).
$$
The determinant-one identity gives $|X|^2=1+O(k^{-2})$. In particular
$$
 \left||I_k|-\frac{|\sin(kd)|}{4kt}\right|\le C |d|/k.                   \tag{3}
$$
Uniformity in $k$ matters. Squaring and summing (3), split the cross term at $k=1/|d|$ using $|\sin(kd)|\le\min(1,k|d|)$. The total error is $O(d^2[1+|\log|d||])$. The exact Fourier sum
$$
 \sum_{k\ge1}\sin^2(kd)/k^2=|d|(\pi-|d|)/2,\qquad |d|\le\pi
$$
gives $\sum |I_k|^2\sim\pi|d|/(32t^2)$. Lean uses a summable envelope for convergence. The log rate here is a paper estimate.

For a vacuum harmonic, a creation pair has squared norm two in one real member. Orthogonality doubles that contribution across the two members. The spatial mean divides amplitudes by $2\pi$. All cross terms with the excited head disappear after centering, because above the head the centered terms excite mutually orthogonal vacuum modes. The finite head correction is $O(d^2)$ by differentiability. Thus $V=\sum |I_k|^2/\pi^2+O(d^2)$, proving the first formula. At fixed $M$ each term is differentiable in amplitude. The high-frequency Cesàro limit of the squared derivative gives the second formula. Finally the two different powers of $d$ cancel exactly in (2).

## Further consequences by hand

These consequences use the estimates above. They are separate from the Lean statements of the iterated limits.

1. **Finite bandwidth.** With $M\to\infty$ and $M|d|\to0$, the relative error of the low-frequency expression in (1) is $O((M d)^2+(1+\log M)/M)$. Use the Taylor bound on $\sin(kd)$ in (3) and sum the head error. Truncating the full field at $N$ costs $O(1/N)$ in absolute variance. Hence $N|d|\to\infty$ suffices for the joint version of (2). At fixed $N$ the linear term is lost. Choosing the cutoffs without a good duration estimate is an additional experimental problem.
2. **Quadratic variation of the centered vectors.** On a compact interval $[a,b]$ the error estimate is uniform. The sum of $V(t_i,t_{i+1}-t_i)$ over a partition tends to $(1/a-1/b)/(32\pi)$ as its mesh tends to zero. Along finitely many monotone pieces add the absolute changes in reciprocal area and divide by $32\pi$. This is a sum of squared Hilbert-space distances. No assertion about a stochastic sample path or independent increments is implied.
3. **Ordering.** Let $Z(t,d)$ be the centered vector defining $V$, and use the inner product linear in its second argument. For adjacent intervals,
$$
 \frac{\langle Z(t,d),Z(t+d,d)\rangle}{V(t,d)}
       \longrightarrow i\,\operatorname{sgn}(d)\,\frac{2\log 2}{\pi}
$$
on each side. For simultaneous comparisons separated by a fixed $h$ with $t+h>0$, replacing $t+d$ by $t+h$ gives $t/(t+h)$ if $h\in\pi\mathbb Z$ and zero otherwise. The imaginary part would require an ordered correlation protocol. A variance-only record cannot supply it.

To see these last statements, replace $X(t)$ by $e^{ik(t-s)}+O(1/k)$ on the compact interval. The vector of coefficient errors is $O(|d|)$ in $\ell^2$ by the frozen approximation and $|1-e^{2ikd}|\le 2k|d|$. Meanwhile the leading norm is of order $\sqrt{|d|}$. Cauchy–Schwarz therefore makes the normalized cross error vanish. For adjacent intervals the ratio becomes a quotient of Riemann sums with weight $(\sin x/x)^2$ and phase $e^{2i\,\operatorname{sgn}(d)x}$. The denominator integral on $(0,\infty)$ is $\pi/2$. The real numerator vanishes by expanding into $1-\cos(2x)$ and $1-\cos(4x)$. Integrating the imaginary numerator by parts gives $\int_0^\infty(\cos 2x-\cos 4x)\,dx/x=\log2$, for example by exponential damping and then taking its limit. For fixed separation the phase is $e^{2ikh}$. Off resonance its partial sums are bounded and summation by parts applies since the weight has finite total variation. At resonance only the ratio of inverse areas remains.

## Numerical checks

[The independent program](verification/metric.py) differentiates the exact Bessel primitive at 20 parameter choices and compares a stable high-frequency implementation. It then sums in blocks through $N=4,194,304$ for the finest spacings. The table uses vacuum moments. The two ratios compare finite sums with the respective leading predictions in (1).

| $s$ | True $t$ | Signed $d$ | $M$ | $N$ | Full ratio | Low ratio | Inferred $t$ | Inferred width |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1.125 | 0.5 | 1/64 | 16 | 1,024 | 0.934315 | 0.899107 | 0.507438 | 0.015036 |
| 1.125 | 0.5 | 1/32768 | 1,024 | 4,194,304 | 0.997429 | 0.998681 | 0.500958 | 0.00003056 |
| 0.75 | 1.375 | −1/64 | 16 | 1,024 | 0.990242 | 1.029709 | 1.409026 | 0.016248 |
| 0.75 | 1.375 | −1/32768 | 1,024 | 4,194,304 | 0.997543 | 1.000313 | 1.378602 | 0.00003060 |

At the two finest spacings the adjacent imaginary ratios are $0.442352$ and $-0.442376$, compared with $\pm0.441271\ldots$. The higher-band sums are numerical tests, with no statistical or instrumental uncertainty included.

## Relation to the other work

[Torre, section VII](https://arxiv.org/abs/gr-qc/0206083) discusses the difficulties with metric observables in the earlier Gowdy quantization. [Corichi, Cortez and Mena Marugán](https://arxiv.org/abs/gr-qc/0603006) develop the unitary scaled-field description. The branch snapshot `4642c45e` supplies the physical operator, domain, counterterms, the failure of a strong instantaneous derivative and the averaged high-frequency derivative law. The candidate addition here is the full accumulated short-interval law and its use together with the band-limited law to remove the unknown interval.

The later snapshot `693bfd51` on `research/quantum-gravity` includes `pending/time-gauge/gravity/GowdySpectrum.md` and `GowdyProbe.md`. Those describe self-adjointness of the accumulated change, joint spectral inference, and preparation-based estimation of both interval endpoints. They address different data. Those additions were read separately and are outside this replay. This separation prevents double counting results from parallel work.

* The Fourier estimate is in [GowPulse](ModularTime/GowPulse.lean) and [GowPulseError](ModularTime/GowPulseError.lean).
* The uniform transfer and cusp bounds are in [Carrier](verification/GowdyCarrier.lean.in), [Frozen](verification/GowdyFrozen.lean.in) and [Cusp](verification/GowdyCusp.lean.in).
* The physical operator comparison and inverse are in [Truncated](verification/GowdyTruncated.lean.in), [MetricBand](verification/GowdyMetricBand.lean.in), [MetricLimit](verification/GowdyMetricLimit.lean.in) and [Lapse](verification/GowdyLapse.lean.in). See `physical_cusp`, `physical_rate`, `unknown_lapse` and `unique_area`.
* Standalone Lean formalizations of the adjacent $\pm(2\ln 2)/\pi$ commutator limit, non-echo vanishing for all $h\notin\pi\mathbb Z$, equal-width $\pi$-echo area recovery $t=m\pi\rho_m/(1-\rho_m)$, and phase-factored perturbed-sequence transfer from item 3 above (together with the self-matching coherence diagnostic and $r\ge2$ Hilbert kernel) are in [METRIC-ARROW.md](METRIC-ARROW.md) ([GowKernelSum](ModularTime/GowKernelSum.lean) and [GowArrow](ModularTime/GowArrow.lean)).

[Verification scope](VERIFICATION.md) · [Overview](README.md)
