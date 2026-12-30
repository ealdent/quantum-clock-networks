# Which random delays stop arbitrarily fast clocks from passing the test?

Here is the harmonic-analysis part of [the stability theorem](RETURN-STABLE.md), along with the failure mechanism when the timing resource is too weak. The clock and the distribution of settings are independent. The experimenter knows the delay law but need not read a high frequency directly.

## 1. The translation estimate

Let $\mu$ be a compactly supported probability measure on the line. Set
$$
               e_\mu(\xi)=\int(1-\cos(\xi s))\,d\mu(s).
$$
The condition $\liminf_{|\xi|\to\infty} e_\mu(\xi)>0$ is the strong nonlattice or Cramér condition in the form relevant here. Since $|1-\widehat\mu|^2\le 2 e_\mu\le 2|1-\widehat\mu|$, this agrees with the formulation using distance of the characteristic function from one. See [Boyer, section 2](https://arxiv.org/pdf/1506.07625) and, for weaker polynomial conditions, [Song](https://arxiv.org/abs/1806.01431).

**Equivalence.** The following three conditions are equivalent.

1. The delay law satisfies the condition above.
2. $e_\mu(\xi)\ge c\min(\xi^2,1)$ for some $c>0$ everywhere.
3. There is $C<\infty$ such that for every strongly continuous unitary or orthogonal group $V$ and vector $w$,
$$
        \|(V_t-I)w\|^2 \le C(1+t^2)\int\|(V_s-I)w\|^2\,d\mu(s)
                                   \qquad(t\in\mathbb R).                             \tag{1}
$$

For 1 to 2, no nonzero frequency can have zero defect, since all its integer multiples would too. At zero the ratio to $\xi^2$ tends to half the second moment, strictly positive. Continuity and the tail bound cover the rest. For 2 to 3 apply the spectral theorem to the complexified group. With spectral measure $\nu_w$, both sides before the constant are integrals against $2\,d\nu_w$ of $1-\cos(t\xi)$ and $e_\mu(\xi)$ respectively. Use $1-\cos(t\xi)\le\min(2,t^2\xi^2/2)$. For 3 to 1 take a one-frequency rotation and $t=\pi/|\xi|$.

To apply (1) to the experiment, act on the real Hilbert space of Hilbert–Schmidt maps from the finite reference density span to the rival density space by
$$
                           V_t L=T'_t L T_{-t}.
$$
This action is orthogonal and strongly continuous, and the norm defect is exactly $\|T'_tL-LT_t\|_{\rm HS}$. Thus the one randomized statistic controls the translation error for *every* delay, even if some parts of the rival have unbounded energy.

**Uniform delays have a short direct proof.** Let $F(t)=\|(V_t-I)w\|$ and let $\mu$ be uniform on $[-a,a]$, $a>0$. Then $F$ is even and subadditive. For $|t|\le a$, integrate $F(t)^2\le2F(s)^2+2F(t-s)^2$ over the overlap of $[-a,a]$ and $[t-a,t+a]$, which has length at least $a$. It follows that $F(t)^2\le8\int F^2 d\mu$. Divide a larger $t$ into $\lceil|t|/a\rceil$ pieces. This exhibits the loss for a narrow time window without any spectral calculation.

## 2. Which laws qualify?

Any probability with a positive absolutely continuous component qualifies. Its density component has transform tending to zero, and the remaining mass is strictly less than one. A mixture that uses such a component with probability $\alpha$ inherits at least $\alpha$ times that component's defect.

Every purely atomic law fails, including countably many dense dates. First capture all but a small tail probability on finitely many dates. Simultaneous phase recurrence makes every one of those phases arbitrarily close to one at arbitrarily large frequencies. The tail contributes at most twice its mass. This is a quantitative issue even if the dates have irrational ratios.

An atomless distribution can fail as well. Take $N_1=4$, $N_{j+1}=N_j^2$, independent fair bits $\eta_j$, and
$$
                                S=\sum_{j\ge1}\eta_j/N_j .
$$
Each term dominates the tail after it, so the bit string is unique and the law has no atoms. At $\xi_n=2\pi N_n$ the first $n$ phases multiply to one and the total remaining angle is $O(1/N_n)$ uniformly. Thus $e_\mu(\xi_n)\to0$. These phenomena belong to the established study of Fourier rigidity. See [rigidity sequences and Kazhdan sets](https://arxiv.org/abs/1812.09014) and [continuous measures with large coefficients](https://arxiv.org/abs/1804.01369).

## 3. A converse for experiments with this delay resource

Consider any finite set of protocols, each with bounded depth, finitely many fixed dates and finitely many independent draws from $\mu$. A label may be a fixed date plus an integer linear combination of these delays from a fixed finite list of possibilities. Decisions and bounded postprocessing may depend on the draws and the earlier outcomes. This covers the statistic in [RETURN-STABLE](RETURN-STABLE.md#what-the-randomized-test-measures). It also covers fixed settings alone. Arbitrary nonlinear conversions of one source of randomness into a new delay distribution would be a different timing resource.

If the strong nonlattice condition fails, choose $D_n\to+\infty$ with
$$
                \mathbb E|e^{iD_n S}-1|^2=2e_\mu(D_n)\to0.
$$
We can impose recurrence of all fixed dates too. For a target phase tolerance $\eta>0$, the torus pigeonhole argument supplies an integer $1\le q\le Q(\eta)$ that puts $qD_n$ within that tolerance in phase at all the fixed dates, for any $n$. Take $n$ large enough that the delay error in root mean square is below $\eta/Q(\eta)$. Multiplication by $q$ increases this error by at most $q$. Let $\eta\to0$ to obtain a common escaping sequence of frequencies $D$. All allowed labels now have phase error tending to zero in mean, by the triangle inequality. The assertion remains true for adaptive choices from the finite list by bounding by its sum.

Use a two-level clock prepared at its unique ground with one rank-one question onto $(g+e)/\sqrt2$. Replace the gap $\omega>0$ by $\omega+D$. Each projection difference has norm at most the corresponding phase error. Telescoping any fixed length sequence and summing the finitely many branches shows convergence of every test statistic. Yet at lag $\pi/D$, the all-yes two-question return probabilities approach $1/4$ and zero. Thus even the prediction of one probability on a fixed bounded interval is not uniformly stable. The conclusion holds for this simple reference regardless of the number of levels one allows the competitor.

The quantifiers matter. The result concerns the *expected statistics* of independent, freshly randomized trials. If a device can first see a finite table of realized dates and then be chosen adversarially to fit those dates, ordinary simultaneous recurrence applies again. An ideal continuous distribution rounded to fixed machine ticks is atomic. An energy cutoff or a separately justified description of actual timing jitter would be needed to transfer the result to such a device.

## 4. Sharpness of the power and forecast scale

**Square-root error even at fixed delay.** Use energies $0,\pm1$, $g$ at zero and a projection onto a unit vector with populations $p,(1-p)(1+\theta)/2,(1-p)(1-\theta)/2$, where $0<p<1$. The two-question amplitude at a lag $s$, with a choice of lag sign, is
$$
                    p^2+p(1-p)(\cos s-i\theta\sin s).
$$
The reference has $\theta=0$. Every all-yes amplitude is $p$ times a product of one-lag characteristic functions. Changing $\theta$ to $-\theta$ conjugates each amplitude. Consequently every signed return probability is an even polynomial in $\theta$ with coefficients bounded uniformly in all dates at fixed depth. Ordinary ordered probabilities have the same property by expanding $W^*W$. Discrepancies are $O_m(\theta^2)$ even if the whole tables are supplied. But at $s=\pi/2$ the amplitude changes by $p(1-p)|\theta|$, for either orientation. Thus no exponent greater than $1/2$ is possible in general for complex recovery. This example uses an interior prepared energy.

**Forecast scale even for a ground.** Start from the two-level ground clock of section 3. Keep the preparation population fixed and split the excited population equally between $\omega-\theta$ and $\omega+\theta$, with $0<\theta<\omega$. The excited part of the characteristic function is multiplied by $\cos(\theta s)$. Every fixed-depth statistic within a bounded time window changes by $O(\theta^2)$. At lag $\pi/\theta$ the excited contribution reverses, a complex amplitude gap of $1/2$ for the equal-population preparation. In fact setting $\theta=\omega/(2n)$ makes the original phase one there, so the measured all-yes probability gap is exactly $1/4$. All measured energy levels remain in a fixed bounded interval. Thus the sufficient vanishing-error range $R=o(\varepsilon^{-1/2})$ from (3) of [the stability theorem](RETURN-STABLE.md#1-statement-and-limitations) has the right general scale.

## 5. Prior work and interpretation

Random sampling to manage aliasing is much older than this model. [Srivastava and Sengupta](https://arxiv.org/abs/1004.4686) analyze alias-free sampling under spacing constraints. Sparse positive measures and stability of support recovery have substantial theory, including [Denoyelle, Duval and Peyré](https://arxiv.org/abs/1506.08264) and [Azaïs, de Castro and Gamboa](https://arxiv.org/abs/1301.5873). The harmonic condition in section 1 is established. What is proposed here is its use as a necessary and sufficient timing resource **for the stated class of protocols to work for every finite reference**, together with the one-bit implementation, phase control through arbitrary fixed depth and the prediction law for stationary rivals. This comparison is evidence of related prior results and does not establish priority.

The test exchanges an assumption about the rival's fastest dynamics for a calibrated external random timing resource. It does not permit stable inference of unlimited time resolution from finitely accurate fixed dates. In particular it gives no bound on a derivative at zero.

