# Which clock correlations must be controlled?

**For the mean log area in this model, no bound on preparation correlations with the waves is needed.** The decisive change is to read two different parts of the same wavelength in the same preparation. Position of the cosine part and momentum of the sine part commute. A large wave can make both readings large. Taking the logarithm of their ratio removes the common scale. Quantum fluctuations can still make the denominator tiny. The central calculation below bounds that risk independently of the wave state.

There is a limit even for an independent clock. Rare preparations with an arbitrarily displaced clock can carry a finite part of the mean. For a class of clock mixtures specified in section 5, **a common bound on the contribution of the distant tails, tending to zero as the cutoff grows, is necessary and sufficient** for a uniform finite experiment. This says which restriction is needed for this task and this class. It does not require a hard cutoff on clock readings.

These are proposed mathematical results in reduced polarized vacuum $T^3$ Gowdy gravity. Sections 1–4 give the construction and proof. Section 5 gives a converse for any measurement on a fixed number of copies. Section 6 separates the physical inputs from the Lean checks. [Comparison with earlier work](CORRELATION-LITERATURE.md) · [Separate measurements](PASSIVE-CLOCK.md) · [What goes wrong with mean powers](LOG-CORRELATION.md).

## 1. What an observer would have to measure

Use the [zero-mode clock and its covariant compression](LOG-CLOCK.md#1-which-quantum-system-supplies-the-marks). A setting $u$ samples a distribution of log areas $\tau=u+\lambda$. The mean offset sought is $\beta=\mathbb E\lambda$. A single mark remains uncertain even after calibration. The area label is $\exp(u+\beta)$ in fixed spatial units. The orientation and rate of the zero mode are given. The reduction already has an area coordinate.

Here is why this law allows arbitrary correlations. For a pure initial state including any purifying system, write
$$
 \Phi(\lambda)=\frac1{\sqrt{2\pi}}\int_0^\infty e^{-iE\lambda}\Psi(E)\,dE,\qquad
 d\mu(\lambda)=\|\Phi(\lambda)\|^2d\lambda .
$$
The integral is in the $L^2$ sense. The conditional wave state $\sigma_\lambda$ is the normalized reduced state of $\Phi(\lambda)$ wherever the weight is positive. Neither the offset law nor these states change when $u$ is varied. This is a consequence of the specified isometry, including its measure. There is no assumption that $\sigma_\lambda$ is constant or Gaussian. Tracing out the other modes of a physical state leaves the measured pair invariant under real rotations mixing its cosine and sine members. The full constraint is stronger than this marginal symmetry.

Select one nonzero harmonic $k\ge1$. For a cutoff $K\ge1$, choose a starting mark $U$ with $X_0=k e^{U-K}\ge1$. On each fresh preparation draw $v$ uniformly on $[1,2]$, independently of the state, and set $u=U+\log v$. Read the **raw** $q_c$ and $p_s$ in this pair. Return
$$
 W=\log|p_s/q_c|-u-\log k,\qquad D=C_{2K}(W),
 \qquad C_R(y)=\max(-R,\min(y,R)).
$$
The average of $D$ estimates $\beta$. For coarser output, threshold comparisons of $|p_s|$ with $k e^{u+z}|q_c|$ suffice to round the score to a grid of step $\Delta$, at most $\Delta$ additional bias. Exactly zero outcomes have probability zero in the regular finite-mode representation.

The two spectral measures commute on different real members **before** reduction by translations. Average their joint spectral effects over a common spatial rotation, or equivalently compress the joint effects to the invariant subspace, then use the clock compression. This defines a normalized physical positive operator-valued measure. Multiplying separately compressed operators would not justify the joint law. No choice of spatial origin affects the predictions. The two measured components must have the same relative orientation on a trial. A common multiplicative amplitude gain cancels on that trial. An unknown constant relative amplitude gain $g_p/g_q$ adds $\log(g_p/g_q)$ before clipping. The experiment requires calibrated raw variables, including the correct momentum. Calling a scaled-field momentum the raw momentum would change the result. See [Corichi, Cortez and Mena Marugán, sections II–III](https://arxiv.org/pdf/gr-qc/0603006#page=3).

### The bound

For every normal physical state with $\mathbb E|\lambda|<\infty$,
$$
 \boxed{|\mathbb E D-\beta|\le a(K,X_0)+3\,\mathbb E[|\lambda|\,{\bf1}_{|\lambda|>K}]},
 \qquad
 a(K,X_0)=239/X_0+5120\exp[-2(K-1)/5].                         \tag{1}
$$
For example take $U=2K$ and increase $K$. A **single sweep** of width $\log 2$ in the mark, with randomized settings across trials, suffices at each cutoff. There is no bound on the conditional wave energy, the average wave energy, the dimensions occupied, the entropy of entanglement or the degree of classical dependence. The oscillator pair must have an ordinary density operator in the specified representation.

If $\mathbb E\lambda^2\le B$, then
$$
  |\mathbb E D-\beta|\le a(K,X_0)+3B/K,\qquad
  \mathbb E D^2\le 4B+1100.                                           \tag{2}
$$
$B$ includes the unknown center squared. A variance about an arbitrarily distant unknown center does not supply it. The constants are loose analytic upper bounds. The marks and detector dynamic range can be extreme.

## 2. Why a late sweep controls the phase

With $x=k e^{u+\lambda}=Xv$, $X=k e^{U+\lambda}$, the raw wave satisfies $q=A J_0(x)+B'Y_0(x)$, $p=-x(A J_1(x)+B'Y_1(x))$ on each member. Here $B'$ denotes a wave coefficient and $[A,B']=i\pi/2$. Write $C_\theta$ and $S_\theta$ for $(A\cos\theta+B'\sin\theta)/\sqrt{\pi/2}$ on the cosine and sine members. These are dimensionless oscillator quadratures with vacuum variance $1/2$. Put
$$
 \rho_j(x)=(\pi x/2)(J_j(x)^2+Y_j(x)^2),\quad
 \phi_j(x)=\arg(J_j(x)+iY_j(x))
$$
with a continuous lift. Direct substitution gives
$$
 W=\lambda+L+b,\quad L=\log |S_{\phi_1(x)}/C_{\phi_0(x)}|,
 \quad b=\tfrac12\log(\rho_1(x)/\rho_0(x)).
$$
For $X\ge1$, the [Bessel estimates](PASSIVE-CLOCK.md#the-wave-estimates) give $|b|\le1/X$, $|\rho_j-1|\le3/(8X^2)$ and $|1-1/\rho_j|\le1/X$. The phase speed in $v$ is $X/\rho_j$. Its total advance differs from $X$ by at most one. Modulo $\pi$ the density $d_j$ relative to a uniform angle is $(\pi/X)\sum \rho_j$ over preimages. Writing $n$ for $\pi$ times their count, $|n-X|\le 1+\pi$ away from endpoints. Thus
$$
             |d_j-1|\le 7/X,\qquad d_j\le8 .
$$
The phases of the two channels need not be independent. Only their marginal density bounds enter.

## 3. A uniform bound on small denominators

Fix a conditional state. We first show that, for any pair of phase settings sampled independently of that state with each marginal density at most $D_*$ relative to uniform modulo $\pi$,
$$
        \Pr(|L|>h)\le\min(1,168D_* e^{-2h/5}),\qquad h\ge0.             \tag{3}
$$
The joint law of the angles may even be supported on a curve. A bound on just the numerator's mean square would depend on the excitation. The following split removes that dependence.

**Oscillator estimate.** For the normalized real Hermite function $f_n$ let $s_n=\sqrt{n+1}$. Its equation is $f_n''+(2n+1-x^2)f_n=0$ [DLMF 18.8](https://dlmf.nist.gov/18.8). Set $H=f_n'^2+(2n+1-x^2)f_n^2$. Then $H'=-2xf_n^2$ so $H(x)\le H(0)$. With $c_m=4^{-m}\binom{2m}m$, the values of $H(0)$ for $n=2m,2m+1$ respectively are $(4m+1)c_m/\sqrt\pi$ and $(4m+2)c_m/\sqrt\pi$. These follow from [normalization](https://dlmf.nist.gov/18.3#T1), [Hermite values](https://dlmf.nist.gov/18.6#T1) and [the derivative](https://dlmf.nist.gov/18.9#E25). Induction using $c_{m+1}/c_m=(2m+1)/(2m+2)$ gives $c_m\le1/\sqrt{m+1}$. Thus $H(0)\le3s_n$. On $|x|\le s_n/2$, $2n+1-x^2\ge3s_n^2/4$ so $f_n^2\le4/s_n$. For every $b>0$, including $b>s_n/2$ by the trivial probability bound, $\Pr_n(|x|<b)\le8b/s_n$.

**Spatial symmetry.** At a fixed total excitation $N$ of the two oscillators let $s=\sqrt{N+1}$. Within that subspace the state may have coherences. Split a vector into the part with cosine occupation $n\ge N/2$ and its complement, where sine occupation exceeds $N/2$. This works also on a purification. In the first part the cosine marginal is diagonal in number because different $n$ have orthogonal sine partners. Its small-interval probability is at most $8\sqrt{2}\,b/s$ times its weight. Use the sine marginal for the complement. For the event of position radius below $b$, both coordinates must be smaller than $b$ in magnitude. Bound the squared norm of the sum of the two projected vectors by twice the sum of their squared norms. This gives at most $16\sqrt{2}\,b/s\le23b/s$.

In a rotationally invariant state the conditional polar angle of the position vector is uniform. At radius at least $b$ the chance of a coordinate smaller than $a$ in absolute value is at most $a/b$, using $2\arcsin(z)/\pi\le z$ for $0\le z\le1$. With $b=\sqrt{as}/5$ this gives
$$
  \Pr_N(|C|<a)\le10\sqrt{a/s}.
$$
Also $\mathbb E_N S^2\le N+1=s^2$. The members can be interchanged. All these bounds hold at any fixed common quadrature angle on the shell.

**Summing over an unknown energy.** Consider the event $|S|>e^h|C|$ with $b\le|S|<4b$, $b$ a power of four. Set $r=e^{-h/5}$. Split the state by the projections $s<rb$ and $s\ge rb$ on the **total** excitation, independently of the angles. Pay a factor two for the sum of the projected vectors as above. On the low part drop everything except $|S|\ge b$. On the high part retain only $|C|<4br^5$. The two retained events each involve a single member, so their probabilities after phase averaging are at most $D_*$ times the uniform averages. At this step the original phase dependence across the members has dropped out.

A uniform angle dephases the single-member absolute-value test between total excitation shells. Indeed rotate both members together, which has no effect on the identity on the unused member. A full turn kills off-diagonal $N$ terms and an absolute-value test has period $\pi$. The projected states on each $N$ remain spatially invariant, as total excitation commutes with those rotations. Thus the bin probability is bounded by $2D_* r^2\,\mathbb E_N c(rb/s)$, where the expectation uses the original shell probabilities and
$$
 c(x)=
 \begin{cases}20\sqrt x & x\le1,\\ x^{-2} & x>1.\end{cases}
$$
The first branch comes from the small-coordinate bound and the second from Markov's inequality. For
$$
 F(x)=20\min(2,\sqrt{x})-2\min(1,x^{-2})
$$
one has $c(x)\le F(4x)-F(x)$ and $-2\le F\le40$. This bounds every consecutive sum of bin costs by 42 at **every** $N$. Take increasing finite ranges, then the reverse ratio. This proves (3) without any moment assumption on $N$.

## 4. Bias, precision and sample cost

For any nonnegative $Y$ with survival bounded by $\min(1,A e^{-2h/5})$, $A\ge1$, integrating from $h=0$ and splitting at $5\log A/2$ gives
$$
 \mathbb E Y\le\tfrac52(1+\log A),\qquad
 \mathbb E Y^2\le\tfrac{25}4[(\log A)^2+2\log A+2].
$$
Take $Y=|L|$. Independent uniform angles give $\mathbb E|L|\le17$ using $A=256$. The actual late sweep gives $\mathbb E L^2\le500$ using $A=2048$. These constants are rounded up.

**Mean of the ratio.** For a cutoff $m$, let $g_m(\theta)$ be the conditional expectation of $C_m(\log|S_\theta|)$. The same function applies to $C_\theta$ by spatial symmetry. For the actual sweep the expected difference of the separately clipped logs is $\int(d_1-d_0)g_m$ in uniform angle measure. Subtract the uniform mean of $g_m$ inside the integral. More explicitly, at independent uniform angles $\theta,\eta$ this equals
$$
 \mathbb E[(d_1(\theta)-d_0(\theta))
  (C_m(\log|S_\theta|)-C_m(\log|C_\eta|))].
$$
The absolute value is bounded by $(14/X)17$. Clipping is 1-Lipschitz. The integrable dominating variable for the actual sweep as $m\to\infty$ is $|L|$ itself. Therefore $|\mathbb E L|\le238/X$, even when the two separate log means are undefined. Adding the Bessel correction contributes at most $1/X$. Also $\mathbb E(L+b)^2\le(\sqrt{500}+1)^2\le550$.

**Clip the ratio actually reported.** On $|\lambda|\le K$, $X\ge X_0$. The clipping loss is at most $(|L|+1-K)_+$. Integrating (3) from $K-1$ gives the second term of $a$. On the complementary clock tail the returned magnitude is at most $2K$, so the error is at most $3|\lambda|$. This proves (1). On the good part $\mathbb E[D^2\mid\lambda]\le2\lambda^2+1100$, on the rest $D^2\le4\lambda^2$. Integration proves (2).

**Finite copies.** For a desired error $\epsilon$ choose $K,U$ so (2)'s bias is at most $\epsilon/2$. A block of $\lceil32(4B+1100)/\epsilon^2\rceil$ independent trials has probability at most $1/8$ of a sampling error exceeding $\epsilon/2$ by Chebyshev. For $j$ independent blocks, $j$ odd, the median of their means fails with probability at most $2^j(1/8)^{j/2}=2^{-j/2}$ by a union bound over subsets. This is a copy bound. It ignores the physical cost of reaching $U$, synchronizing a reader, and resolving a ratio across a growing range. The bounded-score estimate also works without $B$ if a common first-moment tail envelope is supplied, using $4K^2$ as a crude second-moment bound.

## 5. When is clock-tail control necessary?

Specify the reliability requirement. For every tolerance and failure probability there must be a finite number of copies and a protocol working for **all** preparations in the class. The protocol is allowed to depend on the class. Pointwise convergence for each one state is weaker.

Fix a centered normalizable clock packet with finite first absolute moment, for instance the [bounded-energy example](LOG-CLOCK.md). Form arbitrary mixtures of its time translates with displacement law $P$ in a family $\mathcal P$. Allow any physical joint extension with the specified clock marginal, including products with one fixed wave state. Suppose each $P$ has finite first absolute moment and the family is closed under the following operation. Given displacement $d$, keep it with any measurable probability $q(d)$, otherwise replace it by zero. Assume the family is nonempty. This closure describes a preparation that can reset any fraction of a group of displaced clocks. It is a substantive hypothesis.

**Criterion for this class.** Uniform reliability for $\beta$ holds if and only if
$$
           \lim_{H\to\infty}\sup_{P\in\mathcal P}
              \int_{|d|>H}|d|\,dP(d)=0.                                \tag{4}
$$
This is uniform integrability. The clock mark law is the convolution of the translated label and the fixed packet error even for a correlated extension, since it is a marginal measurement. The mean is $\mathbb E d$. Sufficiency follows from (1) and bounded sampling. In passing to the convolution use $|x+y|{\bf1}_{|x+y|>2H}\le 2|x|{\bf1}_{|x|>H}+2|y|{\bf1}_{|y|>H}$. The same inequality applied to $d=\lambda-(\lambda-d)$ gives equivalence of the two tail conditions.

If (4) fails, for arbitrarily large $H$ one of the signed tails carries absolute first moment $M\ge c>0$. Retain the displacements in only this tail with probability $c/M$. The resulting preparation has mean $c$ or $-c$ but uses a displaced packet with probability $\eta\le c/H$. Compare it to the all-reset preparation, with exactly the same independent wave. On $m$ copies the mixture contains the complete reference state with weight $(1-\eta)^m$. Any measurement, even collective, giving error strictly below $c/2$ except with probability $\delta<1/2$ on both states must satisfy
$$
          (1-\eta)^m(1-\delta)\le\delta .
$$
For fixed $m$ this fails at large $H$. The bound is independent of how the clocks are measured. The energy distribution of every translated packet is the same. Bounded clock energy bandwidth alone cannot provide uniform reliability for a mean.

**Quantitative converse.** If the fixed centered packet has variance $V<B$ and the family contains all displacement laws with second moment at most $B-V$, use a shift $d=(B-V)/(3\epsilon)$ with probability $\eta=9\epsilon^2/(B-V)<1$ and zero otherwise. The mean gap is $3\epsilon$. Hence $m\ge\log((1-\delta)/\delta)/[-\log(1-\eta)]$. For fixed $B>V$ this matches the $\epsilon^{-2}$ order and logarithmic confidence cost of section 4 at small errors. It does not match the constants or prove any lower bound on the starting mark. Without the closure in (4), a class with a known mean can trivially evade necessity.

## 6. Scope of the proof

| Step | What Lean checks |
|---|---|
| [Oscillator and angle bounds](verification/GowdyPhaseShell.lean.in) | `hermite_bulk` from the energy-density inequalities, `strip` from the radial and angular estimates, `rescale` and `angular_distortion` |
| [Amplitude bins](verification/GowdyPhaseBins.lean.in) | The telescoping bound and `ratio_tail` for any probability mixture given the individual bin estimates |
| [Ratio bias](verification/GowdyPhaseContrast.lean.in) | `phase_bias`, `remove_cutoffs` and `late_bias` given the stated domination and moment inputs |
| [Finite uniform bound](verification/GowdyPhaseUniform.lean.in) | `trimmed` and `uniform_clock` transfer conditional error and second moment to the whole preparation |
| [Tail criterion](verification/GowdyPhaseReliability.lean.in) | `tail_bound`, `tail_vanish` and `reliable` establish the upper-bound transfer and limit under their displayed assumptions |
| [Lower bound](verification/GowdyPhaseRare.lean.in) | Thinning, the rare shift at fixed second moment, and the resulting copy inequalities given reference-branch overlap |

The Hilbert-space construction, Bessel input, spectral projections, oscillator identities and their probabilistic interpretation, extension to infinite bins, tail integrations, concentration and construction of the class of preparations are written arguments. **The end-to-end physical theorem has not been formalized in Lean.** The [numerical checks](verification/phase_clock.py) use simulated states. Raw variables in a reduced observable may implicitly require geometric calibration in a real apparatus. A controlled material pointer that realizes this effect without an external area reference is an open problem.

This estimates a mean on repeated preparations. It supplies no repeated nondisturbing clock, ordering of events, thermal arrow or origin of fundamental time. It shows why a restriction inferred from one lossy readout need not be a law about the universe. A change of the clock dynamics or the measure in the compression requires a fresh calculation. The conclusion is a candidate for independent review, with priority unresolved.
