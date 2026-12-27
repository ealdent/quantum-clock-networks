# How much dilaton gain must a clock reading cost?

A record about geometry and destruction of coherence across geometries make distinct demands. In this model either can be bounded without assuming a detector was ever in a ready state.

- Suppressing a specified coherence completely by homogeneous geometric dephasing requires an increase in gain **variance** of at least $\pi^2\hbar^2/(4a^2)$, where $a$ is the separation in log reading. Two equally likely opposite momentum shifts attain it.
- If a memory following the fractional matter labels can predict the absolute log reading with root mean square error $\epsilon$, the total gain standard deviation is at least $\hbar/(2\epsilon)$. A full-rank mixed memory attains equality. This second bound is on a joint state, independent of any story about how it came about.

These are tests of consistency and resources. They do not grant an observer the power to measure a total gravitational charge.

## 1. Which charge?

Use the [proposed JT clock](../../jt-clock-review/README.md) without a cap, with $s=\log(u_*/L)\in\mathbb R$ and a self-adjoint matter boost $K$ including the observer. Assume the momentum and boundary conventions of that model. Write $A_s=e^{isK/\hbar}$. On the extended space $L^2(\mathbb R,ds;\mathcal H_{\rm matter})$ let $U$ multiply by $A_s$ and take
$$
G=U(i\hbar\partial_s)U^\dagger.
$$
This defines the self-adjoint gain operator by unitary equivalence, with its domain transported from the first Sobolev space. On a common smooth core it is $i\hbar\partial_s+K$. Strip off $U$ in what follows. A sector $g$ has generalized wavefunction $e^{-igs/\hbar}\psi$ in these coordinates. It is a spectral fiber, not a normalizable constant-density state on the real line. Quantitative variances below concern normalized packets. No parameter describing the passage of time is used.

## 2. Unread geometric dephasing

Consider the class of comparisons
$$
\rho'(s,t)=D(s-t)\rho(s,t),\quad
D(a)=\int e^{-iqa/\hbar}\,\nu(dq),
$$
where $\nu$ is any probability law. The multiplier is a scalar on *all* matter and observer indices. These maps are mixtures of phase shifts, homogeneous under shifts of the log coordinate. They include Gaussian coarse measurements. An instantaneous collapse rule, its rate, and a choice of earlier state are absent. This model addresses a specified candidate for dephasing. Disturbance with outcome-dependent matter feedback need not have this form.

The conditional matter data at a fixed $s$ are unchanged since $D(0)=1$, as is every probability for a bounded effect acting separately at each $s$. This diagonal statement follows directly from the phase shifts commuting with each such effect, without requiring a continuous kernel. The two candidates differ in gain. Multiplying a packet by $e^{-iqs/\hbar}$ translates its gain law by $q$, so
$$
\mu_{G}'=\mu_G*\nu,\qquad
\operatorname{Var}'G=\operatorname{Var}G+\operatorname{Var}_\nu q
$$
when the variances exist. Arbitrary old correlations are allowed. Even without moments, $\mu_G'=\mu_G$ forces $\nu=\delta_0$. Indeed the characteristic function of $\mu_G$ is nonzero in a neighborhood of zero and cancels there. Thus $D=1$ there. At two nonzero separations with irrational ratio, the phases must both equal one almost surely, forcing $q=0$.

For a generalized sharp sector the spectral translation sends $g$ to $g+q$. Only the zero shift stays within that sector. A nontrivial channel of this form therefore fails as a physical operation *within* a single fixed sector. A model allowing compensating changes elsewhere in the constraint must include those degrees of freedom explicitly. An exact continuous-position pinching with $D(a)=0$ for every nonzero $a$ cannot arise from a probability law, by continuity at zero. Sharp bins and Gaussian resolution are different cases.

**Sharp one-separation cost.** At $a\ne 0$ set $V=|D(a)|$, $\theta=\arccos V$ and $X=a(q-\mathbb E q)/\hbar$. Then
$$
\boxed{\operatorname{Var}'G-\operatorname{Var}G\ \ge
\frac{\hbar^2}{a^2}\arccos^2 V.}
$$
For all real $x$ and $0\le\theta\le\pi/2$,
$$
\sin\theta\,(x^2-\theta^2)+2\theta(\cos x-\cos\theta)\ge 0.
$$
The even left side takes its minimum at $\theta$ on the positive half-line. Its derivative has the sign of $x\sin\theta-\theta\sin x$, using concavity of sine up to $\pi/2$ and $\sin x\le 1$ beyond it. Integrate at $x=X$ and use $\mathbb E\cos X\le V$. The zero-angle case follows from nonnegative variance. Equal weights at $q=\pm\hbar\theta/|a|$ attain the result. At complete suppression these shifts still give $D(2a)=-1$. Erasing one separation is weaker than erasing an entire continuum.

If gain measurements are available, the total variation distance of their distributions obeys
$$
d_{\rm TV}(\mu'_G,\mu_G)
\ge \tfrac12 |1-D(a)|\left(1-\frac{a^2\operatorname{Var}G}{2\hbar^2}\right)_+ .
$$
Test against the unit complex exponential and use $\cos x\ge1-x^2/2$ on the centered original gain. An internal algebra with no access to this exponential cannot claim this advantage. The same multiplier can arise from a classical unknown phase choice. For instance a degenerate, already mixed two-valued label can control the opposite shifts. Ignoring that label gives the same visibility as the channel. This representation requires a specified joint correlation structure and is not a dynamical explanation within a sharp sector.

## 3. A memory inside the model

Take any joint density operator including memory. A finite set of fixed orthogonal label projectors $P_j$ in the stripped frame means physical effects $A_sP_jA_s^\dagger$ in the affine frame. Such a pointer follows the fractional description and commutes with the total gain. The joint density $w_j(s)$ of reading and label may be arbitrary. Choose estimates $m_j$ and define $\epsilon^2=\sum_j\int (s-m_j)^2w_j(s)ds$. Then
$$
\boxed{\operatorname{Var}G\,\epsilon^2\ \ge\ \hbar^2/4.}
$$
No state of the memory at some other reading is specified. The estimates require a convention for the scale of $u_*$ and need not be available without calibration.

**Proof with finite translations.** Purify the density matrix mathematically into a vector $F(s)$ in the stripped frame. The purifying factor is not acted on or measured. Put $w_j(s)=\|P_jF(s)\|^2$ and define the overlap of the translated square roots
$$
B(a)=\sum_j\int\sqrt{w_j(s)w_j(s+a)}\,ds.
$$
By Cauchy–Schwarz applied separately at each label and coordinate, $|\langle e^{-iaG/\hbar}\rangle|\le B(a)$, since the exponential translates by $a$ in this frame. This comparison uses coordinate displacement only. Thus the trigonometric proof in §2 applied to the gain law yields $\operatorname{Var}G\ge\hbar^2\arccos^2 B(a)/a^2$.

For a direct bound on $B$, put $f_j=\sqrt{w_j}$, $k_j(s)=f_j(s+a)$, and let $R$ multiply by $s-m_j$. The two unit vectors have means $r$ and $r-a$ for $R$, and common variance $E\le\epsilon^2$. Write $B=\langle f,k\rangle$. The real numbers
$$
u=\langle f,(R-r+a)k\rangle,\qquad v=\langle (R-r)f,k\rangle
$$
obey $u-v=aB$. Both squares are at most $E(1-B^2)$ by removing the component parallel to the centered vector's source. Hence
$$
B(a)^2(4E+a^2)\le 4E.
$$
This implies the boxed result by taking $a\to0$, using $\arccos(1/\sqrt{1+x^2})=\arctan x$ for $x\ge0$. If $E=0$, continuity of the gain characteristic function already rules the state out. This proof needs no differentiability of the recorded densities.

**Attainment without a blank.** Take a classical mixture with positive weights $\pi_j$ of packet-label states $f_j(s)|j\rangle$, with $|f_j|^2$ normal densities of means $m_j$ and common variance $\epsilon^2$, and common phase $e^{-igs/\hbar}$. The memory marginal has full rank, even maximal mixing for equal weights. Every label has positive conditional probability at every finite reading. Direct differentiation gives variance $\hbar^2/(4\epsilon^2)$. This exhibits a complete joint state. Its correlations are supplied, and no claim is made about an acquisition process. Narrow conditional packets reveal a reading at the stated gain cost even when the record is already classical.

**Boundary of the result.** In the affine frame a pointer fixed relative to matter may fail to commute with $K$. For $K=K_M+K_{\rm rest}$ with commuting terms and a pointer on $M$, strip off only the rest boost. The preceding bound then concerns $G-K_M$. In particular $(\sigma_G+\sigma_{K_M})\epsilon\ge\hbar/2$ for finite spreads, by the triangle inequality. A memory with its own boost spread can supply a phase reference. This distinction prevents excluding internal clocks by the choice of a transported readout alone. An internal comparison of two material phases is also different from estimating the absolute coordinate $s$.

## 4. Local information and a noisy measurement

There is a useful strengthened form for smooth packets. Write $w(s)=\sum_j w_j(s)$ and $p_j(s)=w_j(s)/w(s)$ where $w>0$. Let $I(w)=\int (w')^2/w$ be the Fisher information for translations and $I(p;s)=\sum_j (p_j')^2/p_j$ the sensitivity of the memory probabilities. Then
$$
\frac{4\operatorname{Var}G}{\hbar^2}\ \ge
\sum_j\int\frac{(w'_j)^2}{w_j}
= I(w)+\int w(s)I(p;s)\,ds .
$$
Indeed take $H=F'+i\langle G\rangle F/\hbar$ in the stripped frame. Its integrated squared norm equals $\operatorname{Var}G/\hbar^2$. Since $w'_j=2\operatorname{Re}\langle P_jF,P_jH\rangle$, Cauchy–Schwarz bounds each term by $4\|P_jH\|^2$. Use the zero contribution where the density vanishes and expand $w_j=wp_j$, with $\sum_j p'_j=0$ on positive support. Given any such densities with square roots in the derivative domain, form a mixture of the normalized branch amplitudes $\sqrt{w_j}$ with weights $\int w_j$, orthogonal labels and a common linear phase. Equality follows. A broad marginal clock packet can therefore still demand substantial gain spread when the labels reveal fine position.

An alternate proof of the estimation inequality uses
$$
0\le \|P_j H+c(s-m_j)P_j F\|^2
= \|P_jH\|^2+c(s-m_j)w'_j+c^2(s-m_j)^2w_j .
$$
Integrate, discarding the boundary term only for vanishing boundary densities or sufficient decay. Sum over labels. The result is the nonnegative quadratic $\operatorname{Var}G/\hbar^2-c+c^2\epsilon^2$ for every real $c$, giving the same constant as §3.

**Exact cost for a calibrated collapse instrument.** For finitely many smooth nonnegative amplitudes $M_j(s)=\sqrt{p_j(s)}$ with $\sum_j M_j^2=1$, define the nonselective comparison by summing $M_j\rho M_j$ over all labels. Allow arbitrary existing correlations in $\rho$. Assuming integrability, the gain mean is unchanged and
$$
\operatorname{Var}'G-\operatorname{Var}G
=\hbar^2\int w(s)\sum_j(M'_j(s))^2\,ds
=\frac{\hbar^2}{4}\int w(s)I(p;s)\,ds .
$$
In the derivative norm replace $H$ in each branch by $M_jH+M'_j F$. The cross term vanishes by $\sum_j M_j M'_j=0$, the same identity that leaves the mean unchanged. Here $p$ prescribes the response of a hypothetical instrument. In the preceding argument it described a memory already present in the joint state. Equating those two uses requires a physical way to store the outcome.

More generally let the scalar amplitudes form a unit vector $m(s)$ with complex components. Put $b(s)=i\hbar\langle m,m'\rangle$ with the inner product linear in its second slot. The same orthogonal decomposition gives
$$
\operatorname{Var}'G=\operatorname{Var}_\rho(G+b(s))
+\hbar^2\int w(s)\big(\|m'\|^2-|\langle m,m'\rangle|^2\big)\,ds .
$$
The integrand dominates $I(p;s)/4$ for $p_j=|m_j|^2$, by projecting the derivative perpendicular to $m$ and applying the real-part inequality componentwise. An $s$-dependent phase can cancel a preexisting phase gradient, so a universal lower bound on the *increase* would fail without additional assumptions. For example the one-component amplitude $e^{-i\phi(s)}$ erases the phase of a packet $e^{i\phi(s)}f(s)$ with real $f$, lowering its gain variance when $\phi'$ varies across the support.

**Example of an unread finite-resolution measurement.** Compare geometry against the family of scalar multiplication operators
$$
M_y(s)=(2\pi d^2)^{-1/4}\exp[-(y-s)^2/(4d^2)].
$$
They satisfy $\int M_y^\dagger M_y\,dy=I$. Integrating out $y$ gives $D(a)=\exp[-a^2/(8d^2)]$ by completing the square. The kicks have a Gaussian law with variance $\hbar^2/(4d^2)$. The response density $|M_y(s)|^2$ has conditional variance $d^2$ and Fisher information $1/d^2$, consistent with the additional gain variance for an ideal Gaussian response. A mathematical outcome label $y$ is not a physical memory provided to an observer. The separate finite-register examples in §3 count the actual labels.

An exactly sharp bin measurement generally gives infinite gain second moment if a smooth packet is nonzero at a cut. The projected branch acquires a jump, so its weak derivative contains a point mass and fails to be square integrable. This need not happen at a node. Nonselective bin projection is not generally homogeneous, and the convolution formula does not apply to it.

## 5. What could be observed?

No record of an unread geometric dephasing appears in a single diagonal matter test. One mathematical witness is the unitary *displacement* $e^{-iaG/\hbar}$. It compares values of the stripped wavefunction at two different log coordinates. Its real and imaginary parts commute with the total gain. This algebraic property does not produce an apparatus capable of the required coherent comparison. Within a single exact gain sector the displacement is scalar. Observing a different distribution there would instead be evidence that the sector description failed.

Even an ideal gain measurement compares specified candidates. For example, a normalizable packet supported in gain within $[g-r,g+r]$ and two equal kicks $\pm q$ with $|q|>2r$ have disjoint original and disturbed supports. A spectral projection distinguishes them perfectly on paper. The same gain distribution can be supplied by a law of phase fluctuations. It cannot identify collapse as a fundamental cause. None of these tests assumes that measuring geometry starts time.

[Gain.lean](Gain.lean) proves the pointwise supporting inequality and its integral over an arbitrary probability space, the finite-shift scalar bound, the complex-component square identity, the derivative estimate integrated on an interval with zero endpoint densities and the aggregation over a finite register. Fourier reduction, the Hilbert-space arguments, the smoothness extensions and the physical interpretation are written proofs. [check.py](check.py) checks 315 exact cyclic examples of gain convolution after removing the matter phase, 360 nonperiodic estimates of the finite-shift bound and 2,205 complex response derivative identities. These are arithmetic diagnostics. The physical derivation uses the real log line. No cyclic ordering of observer events is assumed.
