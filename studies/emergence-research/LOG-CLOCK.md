# Calibrating one gravitational clock against another

## The question that changes the experiment

In a polarized vacuum Gowdy universe, can we date an event **without telling the measuring device which area slice to use**?

Here is a candidate answer within one reduced model. Use the homogeneous part of the gravitational wave as a quantum clock. Measure the power of one nonzero harmonic when that clock reads within a chosen range. Both degrees of freedom belong to the vacuum geometry. An unknown preparation of the harmonic can imitate a change of the clock's zero. In the model below, three disjoint windows of mean power cannot in general separate these effects. **Four adjacent windows suffice** on a compact parameter range once the windows are sufficiently wide. The clock can have bounded energy support.

The label inferred is the center of a distribution in **log area**. A clock with finite resolution has no definite area at a reading. For the symmetric clock used below, the exponential of the center is the median area. Even the arithmetic mean area can diverge for a clock with slowly decaying tails. The result gives a relative calibration between two geometric degrees of freedom. The choice of cosmological branch, area normalization and reduced evolution are inputs. No claim is made that an unreduced theory must have time, that a measuring device has been built, or that any experimental evidence favors this model.

**Proof status.** The analysis below connects a covariant clock observable, Bessel waves and four power measurements. The analytic steps and the physical interpretation are written proofs. Lean checks the inverse, its stability, a matching ambiguity for the first three transform data and the four-window result conditional on the tail bound. The tail bound is proved below by hand. Two independent numerical constructions test the connection. I found no exact match for this combination in the sources checked. Priority is unresolved.

**Follow-up on correlations.** [The cubic criterion](CORRELATION-CRITERION.md) gives the precise mixed moments that matter for the original score. [Separate power distributions](PASSIVE-CLOCK.md) or [two commuting readings in the same preparation](JOINT-CLOCK.md) give alternatives. At [one fixed mark](FIXED-MARK.md) the wave phase can track the clock error.

## 1. Which quantum system supplies the marks?

Use the real orthonormal Fourier frame on the circle of period $2\pi$ and a positive areal coordinate $t$. In raw canonical variables, a real oscillator of frequency $k$ contributes
$$
 H_k(t)=p_k^2/(2t)+tk^2 q_k^2/2 .
$$
The spatially constant polarization $q_0$ has only the first term. It is invariant under rigid translations. It is distinct from the separate global point-particle variables of the reduction. Retain this zero mode in **raw** variables and use the unitary scaled quantization for the nonzero towers. These choices are compatible since the zero mode is a single, decoupled canonical pair. See [Corichi, Cortez and Mena Marugán, equations (2.5)–(2.8)](https://arxiv.org/pdf/gr-qc/0603006#page=3). The raw equations, the nonzero-mode quantization and the distinction between raw and scaled momentum are prior results.

Use $\tau=\log t$ for the calculation. Then the homogeneous generator is $E=p_0^2/2$. Fix one sign of $p_0$ and pass unitarily to the energy representation with Lebesgue measure $dE$ on $(0,\infty)$, incorporating the Jacobian in the wavefunction. A covariant time measurement uses the half-line Fourier transform. This positive-energy clock construction is standard. See [Höhn, Smith and Lock, section III](https://arxiv.org/pdf/2007.00580#page=9).

Here is an explicit choice of relational measurement. Let $\mathcal H$ denote the physical, translation-invariant nonzero-mode space, in the Heisenberg picture at $\tau=0$. On the initial-data Hilbert space $L^2(\mathbb R_+,dE;\mathcal H)$ define
$$
 (V_u\Psi)(\tau)=(2\pi)^{-1/2}\int_0^\infty e^{iE(u-\tau)}\Psi(E)\,dE .
$$
For each setting $u$ this is an isometry into $L^2(\mathbb R,d\tau;\mathcal H)$ by zero extension and Plancherel. If $M_\tau(B)$ is the spectral effect of the radial power of a fixed harmonic at $t=e^\tau$, use
$$
  A_u(B)= V_u^*\,\bigg(\int^\oplus M_\tau(B)\,d\tau\bigg)V_u .             \tag{1}
$$
Positivity, countable additivity in the weak sense and normalization follow by compression. In the finite pair, the commuting real positions give an ordinary radial multiplication operator. Linear canonical evolution gives the measurable family by strongly continuous finite-mode implementers. Radial power is invariant under spatial translations, so its spectral effects restrict to the physical space. One can first take bounded truncations and then use monotone convergence for the mean. A whole window $I$ uses the normalized average of (1) over $u\in I$.

Only $u$, or the window, is a setting. The variable $\tau$ in (1) is integrated out. Moving the reference slice to $\tau_0$ multiplies the clock state by $e^{-iE\tau_0}$ and replaces $\tau$ by $\tau-\tau_0$ in its propagation, which cancels that phase. The wave effects and state undergo the corresponding common unitary change. Thus the prediction is independent of the arbitrary initial-data reference. Equation (1) is one specified measurement in the reduced theory. Its flat $d\log t$ weight is part of the covariant construction. It is not a derivation of a unique group-averaging prescription in full gravity. The different $u$ are separate measurement settings. A joint nondisturbing record at all $u$ does not follow.

### Product preparations and the observable curve

Take an initial product $\Psi(E)=e^{iE\beta}f(E)\psi$ with $\|f\|_2=\|\psi\|=1$. The reference shape is centered and has density
$$
 w(x)=\frac1{2\pi}\left|\int_0^\infty e^{iEx}f(E)\,dE\right|^2,\qquad
 \int xw(x)\,dx=0 .
$$
Write $\sigma^2,\kappa_3$ for its variance and third central moment. The unknown offset $\beta$ places the center of $\log t$ at $u+\beta$. For the finite-window theorem fix the shape and assume $w$ and $w'$ have finite absolute third moments. A Gaussian shape is unnecessary. An explicit positive-energy example is a real amplitude proportional to $\sin^4(\pi(E-E_0)/W)$ on $[E_0,E_0+W]$, zero outside, $E_0,W>0$. Then $w$ is even, has tails $O(|x|^{-10})$, and $\sigma^2=\|f'\|_2^2=16\pi^2/(7W^2)$. A smooth compactly supported energy amplitude also works.

For the measured harmonic each raw member has $q(t)=A J_0(kt)+B Y_0(kt)$ with constant operators $A,B$. Measure the average of the two real powers. Put $a=\langle A^2\rangle$, $b=\langle(AB+BA)/2\rangle$, $c=\langle B^2\rangle$, averaged over members. An unknown constant positive gain may be absorbed in all three coefficients. We need $c>0$ and $ac\ge b^2$. In the canonical units with no gain, the Bessel Wronskian gives $[A,B]=i\pi/2$ and $ac-b^2\ge\pi^2/16$. The states need finite second moments. All other nonzero modes may be entangled with the measured harmonic. The product assumption is between the homogeneous clock and the nonzero modes.

At a fixed known $k>0$, put $\alpha=\beta+\log k$. The measured mean in (1) is exactly
$$
 F(u)=\int w(u-x)P(x+\alpha)\,dx,\quad
 P(z)=a J_0(e^z)^2+2bJ_0(e^z)Y_0(e^z)+cY_0(e^z)^2.                       \tag{2}
$$
The sought area label is $e^{u+\alpha}/k$. No date, state covariance, external pulse or prescribed area increment is supplied to the decoder. The spatial scale, clock rate and centering convention are supplied. An arbitrary unknown displacement of $w$ would be indistinguishable from changing $\beta$.

## 2. Four numbers in the exact record

This section first solves the inverse problem given the whole function. Section 4 proves a finite-window replacement.

The Bessel series at zero and large-positive-argument estimates give a quadratic past and decaying future. Specifically, $P(x+\alpha)$ equals
$$
 a+\frac{4b}{\pi}d+\frac{4c}{\pi^2}d^2,\qquad
 d=x+\alpha+\gamma-\log 2 ,
$$
up to $O((1+x^2)e^{2x})$ at $-\infty$, and is $O(e^{-x})$ at $+\infty$. Here $\gamma$ is Euler's constant. See [DLMF 10.8.2](https://dlmf.nist.gov/10.8#E2) and [10.17.3–4](https://dlmf.nist.gov/10.17#E3). Convolve the past polynomial on the entire line with $w$ to obtain $Q(u)=p_0+p_1u+p_2u^2$. Define
$$
 R(u)=F(u)-{\bf1}_{u<0}Q(u),\quad R_0=\int R(u)\,du,\qquad
 X=(2p_2,-p_1,2p_0,6R_0).                                                \tag{3}
$$
The remainder is integrable. Indeed the unsmoothed remainder is integrable. Convolving the cut polynomial instead of cutting the convolved polynomial gives an extra error supported, for each displacement $y$, between zero and $y$. Its integral in absolute value is bounded by $C(|y|+|y|^3)$. Average over $w$.

To calculate $X$, use a transform with sign $e^{sx}$. The Mellin integral of $J_0^2$ is
$$
 A(s)=2^{s-1}\Gamma(1-s)\Gamma(s/2)/\Gamma(1-s/2)^3,\qquad 0<\Re s<1 .
$$
Divide the analogous transforms of $J_0Y_0$ and $Y_0^2$ by $A(s)$. They are $-\cot(\pi s/2)$ and $1+2\cot^2(\pi s/2)$. To verify, apply [Weber–Schafheitlin, DLMF 10.22.57](https://dlmf.nist.gov/10.22#E57) with equal scales and $\lambda=1-s$. Differentiate in one and then both independent Bessel orders at zero, using [DLMF 10.15.3](https://dlmf.nist.gov/10.15#E3). The first logarithmic derivative is $-\pi\cot(\pi s/2)/2$, the mixed logarithmic derivative is $\pi^2\csc^2(\pi s/2)/4$ by gamma reflection. The product rule supplies the remaining cotangent square. Differentiation is dominated locally inside the strip using small-order bounds at zero and the oscillatory asymptotic expansions at infinity.

Let $J(s)$ stand for the first four coefficients encoded as derivatives at zero of the *regularized* transform $s^3\widehat F(s)$. Its derivative vector is $X$. The formulas just derived give, through order three,
$$
 J(s)=\widehat w(s)\frac{s^3 A(s)}{2\sin^2(\pi s/2)}\,Z(s),\qquad
 Z(s)=e^{-\alpha s}\big[(a+3c)+(c-a)\cos(\pi s)-2b\sin(\pi s)\big].      \tag{4}
$$

**Why this is valid for finite clock bandwidth.** A two-sided Laplace transform of the smoothed data may not exist at **any** positive real $s$. Use $s=i\omega$ on the punctured imaginary axis. The cut polynomial contributes $p_0/s-p_1/s^2+2p_2/s^3$ there, interpreted by convergence from positive real part. The integrable remainder has continuous Fourier transform with value $R_0$ at zero. Multiplication by $s^3$ gives the four coefficients in (3). Equivalently, take the third forward difference with any fixed $h>0$ before transforming. It commutes with convolution, has finite absolute moments through order three, and multiplies the raw transform by $(e^{-sh}-1)^3$. For the unsmoothed function take the limit to the imaginary axis after differencing, justified by exponential tails there. The convolved result follows by ordinary Fourier multiplication. For the cut polynomial alone the third difference has compact support. For its integrable remainder the transform is continuous. This proves (4) through order three without differentiating a divergent raw integral.

For explicit computation write the first factor of (4) as
$$
 C(s)=\frac{2}{\pi^2}\exp\!\left[
 (\log2-\gamma)s+\frac{\pi^2/4+\sigma^2}{2}s^2+
 \frac{\zeta(3)+\kappa_3}{6}s^3+o(|s|^3)\right].
$$
This follows by expanding $\log\Gamma(1+z)$ at zero [DLMF 5.7](https://dlmf.nist.gov/5.7). Divide the cubic Taylor series with derivatives $X$ by $C$ to obtain $Z_0,Z_1,Z_2,Z_3$, the **derivatives** of $Z$ at zero. For direct differenced integrals use $X_j=\int u^j\Delta_h^3F(u)\,du$ instead and multiply $C$ by $[(e^{-sh}-1)/s]^3$. This changes the scale, first and second log derivatives to $-2h^3/\pi^2,\ \log2-\gamma-3h/2,\ (\pi^2+h^2)/4+\sigma^2$.

## 3. The absolute log offset is the unique real root

The undelayed factor $e^{\alpha s}Z(s)$ is a constant plus a sine and a cosine. Its third derivative plus $\pi^2$ times its first derivative vanishes. Define
$$
 S(x)= Z_3+3x Z_2+(3x^2+\pi^2)Z_1+(x^3+\pi^2x)Z_0 .
$$
Then $S(\alpha)=0$. The key point is that this equation cannot choose the wrong root even for a strongly squeezed input. Direct expansion gives
$$
 S(\alpha+q)=4c q^3-6\pi b q^2+\pi^2(3a+c)q,\qquad
 S'(\alpha+q)=12c(q-\pi b/(2c))^2+\pi^2[c+3(a-b^2/c)]\ge\pi^2c>0.
$$
Thus
$$
 \boxed{\beta=\alpha-\log k,\quad |\alpha-x|\le |S(x)|/(\pi^2c),\qquad c=Z_0/4.}       \tag{5}
$$
The first three derivatives of $e^{\alpha s} Z(s)$, counting order zero, are $(4c,-2\pi b,\pi^2(a-c))$. They recover the effective second moments after solving for the offset. Detector gain multiplies the entire score and leaves its zero alone.

There is a sharp ambiguity if one discards the fourth number in (3). Replace $\alpha$ by $\alpha+\pi q/2$ and $(a,b,c)$ by $(a-2qb+q^2c,b-qc,c)$. The first three entries are unchanged for every real $q$. The determinant is preserved. The fourth entry must change for $q\ne0$ by (5). This describes three **transform data**. The argument for three literal clock windows is separate.

## 4. Four actual clock windows

**Finite-window claim.** Fix the clock shape above, one harmonic, and a compact family of $(\alpha,a,b,c)$ with $c>0,\ ac\ge b^2$. For all sufficiently large finite $L$, the four mean powers on consecutive, disjoint windows of equal length $L$ centered at $0,-L,-2L,-3L$ uniquely determine all four parameters on this family. Endpoints of measure zero may be assigned either way. The window size may depend on the family. There is no universal numerical threshold in this proof.

Use integrals $B_j$ of $F$ on these windows, equal to the measured means times $L$. First form a reference vector $B^*(X)$ by putting the entire remainder integral $R_0$ in the central window and integrating the cut polynomial exactly. Then
$$
 B_0^*=Lp_0/2-L^2p_1/8+L^3p_2/24+R_0,\quad
 B_j^*=Lp_0-jL^2p_1+(j^2+1/12)L^3p_2,\quad j=1,2,3 .
$$
The inverse is explicit. Substituting the actual integrals for the reference integrals gives the large-window estimator
$$
 \begin{aligned}
 \widehat X_0&=(B_1-2B_2+B_3)/L^3,\\
 \widehat X_1&=(-5B_1+8B_2-3B_3)/(2L^2),\\
 \widehat X_2&=(71B_1-70B_2+23B_3)/(12L),\\
 \widehat X_3&=6B_0-57B_1/8+6B_2-15B_3/8 .
 \end{aligned}                                                           \tag{6}
$$
At $L\ge1$ the operator norm for maximum absolute error is at most 21. The fourth row explains why very precise measurements of large integrals can be necessary. Applying (6) directly has finite-width bias. The exact finite-window inverse uses the full forward model (2), for example by minimizing the distance to the four observations over the compact family.

**Proof of the tail bound.** Write $\theta=(\alpha,a,b,c)$, $E_L=B-B^*$. Every component of $E_L$ is an integral of the remainder outside $[-L/2,L/2]$, with a possible minus sign. We need a bound for *differences* of remainders. A small absolute error alone cannot prove injectivity.

First, $\theta\mapsto R_\theta$ is continuously differentiable into $L^1$ on bounded parameter boxes. To check the shift derivative, write $F_\theta$ as a translate of the convolution at offset zero. Differentiate the kernel, avoiding the rapidly oscillating derivative of the wave. The same cut-polynomial calculation following (3), with $w'$ in place of $w$, proves integrability of the differentiated remainder. The subtracted polynomial is the derivative of the translated polynomial. For continuity use translation continuity in $L^1$ on the integrable pieces and the bounded displaced-cut error on compact displacement ranges. Equivalently, translate the fixed remainder and add the polynomial on the short interval between the two cuts. This also applies to the differentiated profile. The fundamental theorem of calculus on parameter segments then gives the asserted derivative in $L^1$. The other three derivatives follow by linearity.

On a compact box covering the convex hull these four derivative families have uniformly vanishing $L^1$ tails, by a finite cover in $L^1$. Integration along the segment between any two parameters implies
$$
 \|E_L(\theta)-E_L(\eta)\|_\infty
 \le o(1)\|\theta-\eta\|_\infty \quad(L\to\infty)
$$
uniformly. On the allowed compact family (5) bounds offset differences by a constant times $\|X_\theta-X_\eta\|_\infty$. Indeed evaluate the first score at the second root, use linearity of the score in $X$, bounded roots and the positive minimum of $c$. The recovered coefficients are polynomial in the derivatives and offset, giving the same bound for the other three parameters. Hence
$$
 \|E_L(\theta)-E_L(\eta)\|_\infty
 \le\epsilon_L\|X_\theta-X_\eta\|_\infty,\qquad \epsilon_L\to0 .
$$
By (6),
$$
 (1-21\epsilon_L)\|X_\theta-X_\eta\|_\infty
 \le 21\|B(\theta)-B(\eta)\|_\infty .                                     \tag{7}
$$
For $\epsilon_L<1/21$ the claim follows. This last implication is `finite_clock` in Lean. The analytic convergence proof here supplies existence, not a certified value of $L$ for a particular family.

**Why three disjoint windows fail in general.** Suppose the parameter family contains an open set of physically allowed offsets and covariances, and the clock has the compact energy support and regularity of the example. For any three fixed nonoverlapping intervals of positive width, at a given offset the three readings are linear in $(a,b,c)$. The determinant of their matrix is real analytic in $\alpha$. In fact the finite-band kernel extends to an entire function by multiplying its Fourier amplitude at $z$ by the conjugate amplitude at $\bar z$. For the sine-power packet it decays at least as $|\Re z|^{-10}$ on every horizontal strip, by integration by parts. Convolution with the polynomially bounded wave power preserves analyticity. The same holds for smooth compact energy packets.

This determinant is not identically zero. As $\alpha\to-\infty$ the three columns have leading terms given by averaging $1,\ (4/\pi)d,\ (4/\pi^2)(d^2+\sigma^2)$ in the respective intervals. Their determinant is a nonzero constant independent of the translation. By multilinearity it is a constant times the average Vandermonde determinant for one point in each of the three intervals. Its sign is fixed after ordering the windows. The error in each entry for the sine-power packet is $O(|\alpha|^{-7})$ by splitting the convolution at half the distance to the past cut and using the polynomial bound on the other side. Even after multiplication by the two other columns the error vanishes. Thus any open offset interval contains an invertible point. At that point a small change of offset can be compensated by solving the invertible three-by-three linear system for a nearby covariance. Strict physical inequalities persist by continuity. Interior second moments are realized, for instance, by equal Gaussian **reduced** states of the measured pair, with any angular charge balanced on spectator modes as in [the physical lift](LOG-CORRELATION.md#constructing-the-two-preparations). For a pure-state physical realization one may use invariant radial number superpositions followed by equal squeezing and rotation. A radial superposition with occupation numbers separated by more than one pair permits continuous variation of the isotropic covariance without a pair mean.

Consequently four is minimal for **this class of preselected disjoint window means**, with an open nuisance family and these regular clock shapes. The lower bound also applies to fewer windows by adding disjoint intervals. It does not apply to richer statistics within a window, independent knowledge of the initial state, adaptive controls or a different relational observable.

### Short windows, many settings

There is a complementary existence argument when only a short open range of marks is available. For the analytic clocks above, almost every choice of **eight point settings** in that range separates the full parameter family. Average over identical translated finite windows instead if desired. Such averaging is another centered convolution with finite moments and the same whole-record identification applies.

Here is the dimension argument. For two different models, divide their six moment coefficients by the positive sum of the two $c$ coefficients. This leaves seven real parameters including the two offsets. The response difference is analytic in a mark, and cannot vanish identically by (5). At each of eight zeros take the derivative one below its finite multiplicity. This derivative vanishes with nonzero next derivative. On the stratum with those fixed multiplicities, the implicit function theorem expresses each of the eight marks locally as a smooth function of the seven parameters. Countably many multiplicity patterns and a countable cover suffice. Each such image has eight-dimensional measure zero. This is the analytic generic-experiment argument used in system identification, with one dimension removed by the common scale. See [Sontag](https://arxiv.org/abs/math/0111135). The argument provides no useful conditioning guarantee on a very short interval.

## 5. Numerical attempts to falsify the result

The forward calculations use Bessel functions and a normalized finite-energy wavepacket. They compute expectations without drawing samples. The two widths are $W=\pi$ and $2\pi$ for $k=1$ and 3. The target is $e^\beta$ at the clock's zero.

| Input area | Four windows, $L=6$ | $L=12$ | $L=24$ | Third differences, cutoff 20 |
|---:|---:|---:|---:|---:|
| 0.65 | 0.684718 | 0.652872 | 0.650008 | 0.650002 |
| 1.9 | 1.735677 | 1.896623 | 1.900002 | 1.900000 |

* [Four bins](verification/logbins.py) convolves the raw power before integrating. It uses (6) and the cubic, holding the finite-width bias in place. It also changes the first area to 0.78 and solves for a physically allowed second-moment matrix. The past three integrals agree within $4\times10^{-12}$ in the discretized calculation. The central integral changes by 0.267824. For 1.9 versus 2.28 the central gap is 0.254172. Both alternatives pass the canonical uncertainty bound.
* [Third differences](verification/logclock.py) takes the difference before convolution, then integrates the first four weighted moments on a clipped record. The order is legitimate because the convolution is translation invariant. It tests the distinct, exact shear ambiguity of section 3.
* The two programs share an algebraic decoder. Their log grids eventually undersample the fast positive-area oscillations. Cutoffs and grid refinement test convergence. Neither program certifies quadrature errors, the uniform threshold in (7), or finite-copy performance.

The $L=24$ design spans 96 units of log area. It would be a mistake to call this economical or near a demonstrated laboratory regime. The cost of subtracting large backgrounds, reach toward the singular regime, conditioning on the clock, and shot noise are open design problems. For example an absolute error $\delta$ in each mean can introduce up to $21L\delta$ error in (6) before the tail correction. Uniform finite-copy utility needs more state control than the second moments used in the inverse.

## 6. What would invalidate or extend this interpretation?

1. [An explicit counterexample](LOG-CORRELATION.md) shows that an arbitrarily small classical correlation can produce the entire mean-power curve of a different offset for a known mixed clock shape. The full marginal wave state can agree. The counterexample has a large fourth-moment cost. A pure clock marginal forces a product.
2. Measuring a radial power at a fixed **scaled** threshold would change the model. A raw threshold converted into scaled variables depends on area. The compressed observable is a well-defined mathematical prescription. Deriving a local interaction that realizes it using dynamical apparatus remains a separate problem.
3. The product model predicts the same $\beta$ from all available harmonics after subtracting $\log k$. Disagreement beyond uncertainties falsifies some combination of the chosen reduction, product preparation, detector and clock calibration. Agreement is not unique evidence for quantum gravity. A classical random time shift applied to the same classical waves reproduces the means.
4. The preparation uses an oriented positive-energy time observable. There is no inference of the thermodynamic arrow from these data. Testing nonclassical time correlations would require additional, incompatible measurements with their intervention rules specified.

## 7. Proof and literature boundaries

| Part | Evidence |
|---|---|
| Physical interpretation, gamma-function identity, convolution regularity, limits and three-window lower bound | Derivations above. The zero mode is an extension of the two-tower study, outside its existing Hilbert-space formalization |
| Monotone score, error bound, unique offset and coefficients | [LogClock](verification/GowdyLogClock.lean.in) |
| Undoing the known clock response and finite differences | [LogRead](verification/GowdyLogRead.lean.in) |
| Alternative covariance, same first three transformed data, different fourth | [LogSharp](verification/GowdyLogSharp.lean.in) |
| Explicit four-bin inverse with norm at most 21 and conditional stability | [LogBins](verification/GowdyLogBins.lean.in), [LogStability](verification/GowdyLogStability.lean.in) |

The free zero mode in logarithmic area, covariant clock measurement, Bessel integral, and general idea of reconstructing geometry from quantum correlations all have precedents. The candidate contribution is the calibrated offset inverse with arbitrary second moments, the precise ambiguity, and the finite observation design under the assumptions above. The [literature search record](CONSENSUS.md) covers the wider project. Follow-up primary searches used combinations of polarized Gowdy, internal clock, homogeneous mode, log area, Mellin transforms, Bessel products, covariance, and finite identifiability. A search cannot exclude equivalent arguments in other notation.

[Verification scope](VERIFICATION.md) · [Pulse alternative](PULSE.md) · [Overview](README.md)
