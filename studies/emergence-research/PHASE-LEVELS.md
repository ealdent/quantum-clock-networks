# The exact correlation test across all oscillator levels

**The fixed-mark log ratio sees a specific part of the joint state.** Coherence between levels separated by 2, 6, 10, 14, … excitations can bias this reading. A separation of 4, 8, 12, … cancels to leading order, as does every odd separation. Even within a contributing separation only a particular weighted sum matters. The clock errors have to align the surviving contributions in phase for the effect to persist at late marks.

This extends [the two-state calculation](FIXED-MARK.md) to the entire measured pair with a common bound on mean excitation. It explains why checking a few moments can miss a problem. Section 4 constructs examples agreeing on **all** conditional moments up to any prescribed finite degree and still giving different calibrated means from this detector.

## 1. Scope and statement

Use the raw commuting $q_c,p_s$ measurement at **one fixed** mark $U$, with the joint spatial averaging and units of [the joint clock](JOINT-CLOCK.md). Set $x=k e^{U+\lambda}$, $D=C_{2K}(\log|p_s/q_c|-U-\log k)$, $\beta=\mathbb E\lambda$. Take $K\to\infty$, $X_0=k e^{U-K}\to\infty$. We want the bias $\mathbb E D-\beta$ to vanish **uniformly over a class**. Copies can control sampling error at each fixed cutoff. No inference about other detectors follows from failure of this particular test.

Use an unnormalized one-member density $\rho(\lambda)$ after the clock Fourier transform, tracing out the other member, remaining modes and any purification. Spatial rotations give the same density for either real member. Its trace $m(\lambda)$ is the clock density. Use the dimensionless oscillator of Bessel coefficients with $Q=(a+a^\dagger)/\sqrt2$ and $N=a^\dagger a$. Assume
$$
 \sup_{\rm class}\int\mathrm{tr}[(N+1)\rho(\lambda)]\,d\lambda\le M<\infty,
 \qquad \lim_{K\to\infty}\sup_{\rm class}\int_{|\lambda|>K}|\lambda|m(\lambda)\,d\lambda=0 .
$$
This is a mean excitation bound for a selected mode, not for all of gravity. A reference-slice energy bound on that pair suffices because the fixed linear canonical transformation has finite coefficients. No conditional energy bound is required.

Write $\ell_{nm}=\langle n|\log|Q||m\rangle$. For each positive odd $j$ define
$$
 F_j(U)=\int_{\mathbb R} e^{2ij(k e^{U+\lambda}-\pi/4)}
          \sum_{n\ge0}\ell_{n+2j,n}\,\rho_{n,n+2j}(\lambda)\,d\lambda .
                                                                            \tag{1}
$$
The criterion takes two forms.

* For an arbitrary class, the exact asymptotic condition is $\sup_{\rm class}|\Re\sum_{j\ {\rm odd}}F_j(U)|\to0$. There can be cancellation.
* For a class closed under all **common** rephasings $e^{-i\delta(N_c+N_s)}$ of the measured pair, uniform reliability is equivalent to
$$
 \boxed{\text{for every positive odd }j,\qquad
     \sup_{\rm class}|F_j(U)|\longrightarrow0 .}                           \tag{2}
$$
Equivalently require reliability of a given class under all those rephasings. They commute with spatial translations. A per-entry vanishing condition on the density matrix is too strong.

**When is this really about correlations?** If the scalar clock densities form a relatively compact set in $L^1$ (for example, a fixed shape translated over a compact range), one can replace $\rho(\lambda)$ in (1) by its connected part
$$
       \rho(\lambda)-m(\lambda)\int\rho(s)\,ds
$$
without changing (2). Indeed the removed contribution factors into a bounded wave coefficient and the Fourier transform of $m(\log r)/r$ at frequency $2jke^U$. The map to the latter density is an $L^1$ isometry. A finite approximation net and the Riemann–Lebesgue lemma give uniform decay on a compact set. This separates the part of the initial clock–wave dependence that can spoil this readout from oscillations already present in the clock alone. The connected matrix refers to the specified conditional measurement, not to every possible correlation in a global state.

## 2. The log-quadrature matrix and its bound

Parity gives zero for odd level differences. Write $n=2l+r$ with $r=0,1$, $\alpha=r-1/2$ and $h_l=\Gamma(l+\alpha+1)/l!$. For $j\ge1$,
$$
     \ell_{n+2j,n}=\frac{(-1)^{j+1}}{2j}\sqrt{h_l/h_{l+j}} .             \tag{3}
$$
Use the [Hermite–Laguerre relation](https://dlmf.nist.gov/18.7) and substitute $t=Q^2$. In this parity sector the normalized functions become $(-1)^l L_l^\alpha(t)/\sqrt{h_l}$ in the weight $t^\alpha e^{-t}dt$ and $\log|Q|=\tfrac12\log t$. Differentiate the orthogonality between degrees $l$ and $l+j$ with respect to $\alpha$. The derivative of the lower polynomial is still of lower degree. The derivative of the upper polynomial has coefficient $1/j$ at degree $l$ in the Laguerre basis, by differentiating [DLMF 18.18.18](https://dlmf.nist.gov/18.18#E18) in the upper parameter at equality. The integral with $\log t$ is therefore $-h_l/j$. Differentiation is justified locally at both values of $\alpha>-1$ by polynomial growth and the integrable logarithm at zero. This calculation is a consequence of standard orthogonality and connection formulas. For earlier formulas for integrals of this type see [Adkins et al., section V](https://arxiv.org/pdf/1908.02324#page=11).

The ratio $h_l/h_{l+j}$ is at most one in the odd sector. In the even sector it is $\prod_{i=1}^j(l+i)/(l+i-1/2)$, at most $2\sqrt j$ by the case $l=0$ and induction. For the induction step use $j(j+1)\le(j+1/2)^2$. Consequently $4j^3|\ell_{n+2j,n}|^4\le1$. Positivity, Cauchy–Schwarz in $(n,\lambda)$ and the mean occupation bound give
$$
 \int\sum_n|\rho_{n,n+2j}(\lambda)|\,d\lambda
 \le\sqrt{\int\sum_{m\ge 2j}\rho_{mm}(\lambda)\,d\lambda}
 \le\sqrt{M/(2j)} .
$$
The resulting absolute contribution for each gap **before any phase cancellation** is at most $\sqrt M/(2j^{5/4})$. The sum is uniformly convergent. Keeping $j\le J$ costs at most $8\sqrt M\, J^{-1/4}$ in the final bias bound, by the integral comparison. This conservative truncation error does not require measuring infinitely many individual matrix elements.

## 3. Proof of the criterion

First justify the unbounded log. For any measurable choice of angle $\theta(\lambda)$, the integrated second moment of $\log|Q_{\theta(\lambda)}|$ is bounded by $C_M=2M+8\sqrt{2M}$. For $|Q|\ge1$ use $\log^2|Q|\le Q^2$. On $|Q|<1$ the integral of $\log^2|Q|$ against Lebesgue measure is 4. For a wavefunction, the supremum of position density is at most $2\|f\|_2\|f'\|_2$ by the fundamental theorem of calculus and Cauchy–Schwarz. The derivative norm squared is the conjugate quadrature second moment. Apply this estimate also to mixtures and integrate the conditional densities using Cauchy–Schwarz. Each rotated quadrature square is bounded as a form by $2N+1$. These arguments also hold for the unnormalized projection onto levels $0,\ldots,L$. To replace the state by this projection in a log expectation costs at most $2\sqrt{C_M M/(L+2)}$ by inserting the projection on each side and applying Cauchy–Schwarz on a purification. Thus finite matrix calculations pass to the physical expectation.

On $|\lambda|\le K$ the scalar Bessel term is at most $1/X_0$. The bounded integrated second moments for each channel give clipping error $O((1+C_M)/K)$ there, because a log-ratio error $Y$ beyond the cutoff costs at most $(|Y|-K)_+\le Y^2/K$. On the complement the clipped error is at most $3|\lambda|$. For extending the uncorrected log difference back to that complement use $2\sqrt{C_M\Pr(|\lambda|>K)}$. All these errors vanish uniformly under the hypotheses.

The rotated matrix entry is $e^{2ij\theta}\ell_{n+2j,n}$. In the difference of the two expected logs the equal diagonals cancel. For any fixed finite number of gaps use the [Bessel phase asymptotics](https://dlmf.nist.gov/10.17#E3) on the central region, $\phi_0=x-\pi/4+O(1/x)$ and $\phi_1=x-3\pi/4+O(1/x)$ modulo $2\pi$. Each gap acquires the factor $(-1)^j-1$. Odd $j$ survive. The omitted clock tails in the resulting ideal expressions vanish by Cauchy–Schwarz or the same log moment estimate. Finally use the summable bound to remove the gap cutoff. This order avoids an unjustified expansion in $j/x$ at arbitrarily high occupation. For a common phase shift $\delta$,
$$
  \mathbb E_\delta D-\beta =
     -4\Re\sum_{j\ge1,\ j\ {\rm odd}} e^{2ij\delta}F_j(U)+o(1),         \tag{4}
$$
uniformly in $\delta$ and the preparation. At $\delta=0$ this proves the first criterion. Using oscillator phase to resolve matrix elements is standard in [homodyne tomography](https://doi.org/10.1103/PhysRevA.52.4899). The Fourier coefficient of the main term at $2j$ is $-2F_j$. Its magnitude is bounded by the largest absolute bias plus the uniform remainder. Conversely if each coefficient vanishes uniformly, the summable majorant makes the entire series vanish uniformly. This proves (2).

A useful consequence is that **every single fixed state** satisfying the moment hypotheses has vanishing bias at late marks, even without a bandwidth bound. Each coefficient in (1) is a Fourier transform of an integrable function after the change $r=e^\lambda$. A class can fail by allowing the preparation to vary with the tested mark. Invariance of each conditional one-member state under a quarter period is another sufficient condition, since it removes exactly the relevant gaps.

## 4. Correlations invisible to any prescribed finite list of moments

Let $|R_j\rangle$ be the invariant pair with $j$ quanta in each circular direction, of total excitation $2j$. In the real basis it equals
$$
 \frac{(a_c^{\dagger 2}+a_s^{\dagger 2})^j}{2^j j!}|0,0\rangle .
$$
Its overlap with $|2j,0\rangle$ is $\sqrt{\binom{2j}{j}}/2^j$. By (3) this cancels the normalization ratio, so
$$
 \langle O|\log|C_\theta||R_j\rangle=
       \frac{(-1)^{j+1}}{2j}e^{-2ij\theta}.
$$
Here $C_\theta$ is the cosine-member quadrature. Use the [matched-marginal preparations](FIXED-MARK.md#2-opposite-errors-with-both-marginals-identical) on $|O\rangle,|R_j\rangle$ with $z(d)=e^{2ij\phi_0(Xe^d)}$. Keep each diagonal at $1/2$, and subtract the mean of $z$ as there. The opposite signs and the product have identical full marginals at each stage.

Every polynomial of degree below $2j$ in wave quadratures and momenta has zero matrix element between the two states since each factor changes total excitation by at most one. Thus the **conditional** moments of every such polynomial agree even after conditioning on the clock, and agree after any common linear canonical transformation. This assertion concerns the pair and moments that exist. Averaging a raw momentum power over a very broad area law can itself diverge.

For fixed odd $j$, the two biases relative to the product tend to $\mp 1/j$ by the same phase tracking argument as in the two-state example. For even $j$ the leading effect cancels. Choosing an odd $j$ above half any prescribed degree proves the claim. The effect shrinks with $j$. For the displayed half-and-half family the mean occupation of one member is $j/2$. If a single common mean bound $M>1$ is required across all $j$, use excited population $p=\min(1/2,(M-1)/j)$ and rescale the off-diagonal entry by $2\sqrt{p(1-p)}$. This respects positivity and leaves a nonzero limiting shift at every chosen odd $j$. There is no contradiction with the uniform truncation estimate.

[Direct quadrature](verification/phase_levels.py) checked 144 off-diagonal Hermite integrals. The largest absolute disagreement with (3) was $4.2\times10^{-14}$ rounded up. With $X=128$, translated packet width scale $X^{-2}$ and the displacement law in the fixed-mark example, the following are computed **unclipped** biases minus the corresponding product bias.

| Level gap | Degrees guaranteed invisible | Computed difference | Limit |
|---:|---:|---:|---:|
| 2 | 0–1 | −0.999669 | −1 |
| 4 | 0–3 | +0.000033 | 0 |
| 6 | 0–5 | −0.332380 | −1/3 |
| 10 | 0–9 | −0.198416 | −1/5 |
| 18 | 0–17 | −0.108286 | −1/9 |

The six-excitation example preserves the conditional second moments. The original [mean-power clock](CORRELATION-CRITERION.md) therefore has its ordinary product response, while this particular fixed-mark log ratio is biased. The [randomized joint protocol](JOINT-CLOCK.md) controls both failure mechanisms. A condition on correlations is meaningful only in relation to the physical measurement.

## Verification boundary

[Level bounds](verification/GowdyPhaseLevels.lean.in) proves the normalization-ratio estimate by induction, the element and per-gap algebraic inequalities and the parity filter. [Spectrum](verification/GowdyPhaseSpectrum.lean.in) proves summability of the envelope and the limiting equivalence from the projection and synthesis inequalities. The oscillator matrix formula, positivity and energy estimates, uniform approximation, Fourier projection, physical realization and higher-gap examples are analytic arguments. This is a proposed result for review. Priority and physical realizability remain open.
