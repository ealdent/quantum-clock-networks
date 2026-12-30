# Quantum noncommutativity as a lapse-free arrow of expansion and topological echo chronometry

**Short-interval quantum fluctuations of the Gowdy spatial-mean metric behave classically like symmetric Brownian motion, yet their quantum commutator carries a universal, state-independent, lapse-independent arrow of expansion — and their topological $\pi$-echo recovers absolute cosmic area with zero gain calibration and no mode spectrometer.**

In polarized vacuum $T^3$ Gowdy gravity, the renormalized change of the spatial-mean logarithmic metric coefficient $\Delta\bar\gamma(a,b)$ is a well-defined symmetric operator on the physical Hilbert space even though its instantaneous derivative $\partial_t\bar\gamma$ does not exist (`GowdyOperator`). As established in `ADM.Gowdy.Short` ([GowdyLapse.lean.in](verification/GowdyLapse.lean.in)) and benchmarked in [metric.py](verification/metric.py), a single short increment $X_1=\Delta\bar\gamma(t,t+\delta)$ has a universal **linear variance cusp**
$$
  \operatorname{Var}(X_1) \sim \frac{|\delta|}{32\pi t^2},                 \tag{1}
$$
in contrast to the **quadratic** variance $W_N\sim \frac{N\delta^2}{16\pi^2 t^2}$ at any fixed mode cutoff $N$. While the ratio $\sqrt{W_N/(64 N \operatorname{Var}(X_1)^2)}\to t$ cancels the unknown interval $|\delta|$ and recovers $t$, it still requires (i) a calibrated gain on $\Delta\bar\gamma$, (ii) a mode-cutoff spectrometer $N$, and (iii) it is completely blind to the **sign** of $\delta$ (expansion vs. contraction).

Analyzing **two-interval** correlations $\langle X_{I_1}\psi, X_{I_2}\psi\rangle_{\rm conn}$ resolves all three limitations at once:

1. **Classical symmetry vs. quantum arrow (`adjacent_arrow_limit`):** For any disjoint short intervals — in particular consecutive steps $I_1=[t,t+\delta]$, $I_2=[t+\delta,t+2\delta]$ — the **real (symmetrized) covariance** vanishes at leading order $O(|\delta|)$ by an exact Bernoulli cancellation (`disjoint_real_sum`, $-\delta^2/2$). In stark contrast, the **imaginary part (quantum commutator)** obeys the exact integral identity $\sum_{k\ge1}\frac{\sin^2(k\delta)\sin(2k\delta)}{k^2}=\int_0^\delta\ln(2\cos u)\,du$ (`adjacent_imag_integral`), producing a universal dimensionless sign:
$$
  \boxed{\quad
  \lim_{\delta\to 0^\pm}
  \frac{\langle [\Delta\bar\gamma(t,t+\delta),\,\Delta\bar\gamma(t+\delta,t+2\delta)]\rangle}
       {2i\,\operatorname{Var}(\Delta\bar\gamma(t,t+\delta))}
  = \pm\frac{2\ln 2}{\pi} \approx \pm 0.4412712 .
  \quad}                                                                 \tag{2}
$$
More generally, at integer separation $r\ge1$ ($I_2=[t+r\delta,t+(r+1)\delta]$), the symmetrized covariance still vanishes at $O(|\delta|)$ while the quantum commutator decays as the universal **Hilbert-transform causal kernel**
$$
  \operatorname{sign}(\delta)\,\frac{(r+1)\ln(r+1)+(r-1)\ln(r-1)-2r\ln r}{\pi}
  \sim \frac{\operatorname{sign}(\delta)}{\pi r} .                        \tag{3}
$$
2. **Gain-free, spectrometer-free topological echo chronometry (`echo_limit`, `echo_area_recovery`, `nonecho_limit`):** For intervals separated by a macroscopic lag $\tau$:
   * Whenever $\tau\notin\pi\mathbb Z$, **both** real and imaginary short-interval cross-correlations vanish at $O(|\delta|)$ (`nonecho_limit`).
   * At every integer half-period $\tau=m\pi$ ($t+m\pi>0$), counter-propagating gravitational waves wrap half-way around the compact $2\pi$ spatial circle and re-interfere coherently, producing a sharp self-locating peak:
   $$
     \rho_m := \lim_{\delta\to 0}
     \frac{\langle X(t,t+\delta),\,X(t+m\pi,t+m\pi+\delta)\rangle_{\rm conn}}
          {\operatorname{Var}(X(t,t+\delta))}
     = \frac{t}{t+m\pi} .                                                 \tag{4}
   $$
   Inverting the first forward echo $\rho_1=t/(t+\pi)$ recovers the exact cosmic area with **no mode spectrometer, no gain calibration, and no differentiable lapse**:
   $$
     \boxed{\quad
     t = \frac{\pi\,\rho_1}{1-\rho_1},\qquad
     \rho_{+1}<1\text{ (forward/expanding)},\qquad
     \rho_{-1}>1\text{ (backward/contracting, }t>\pi\text{)}.
     \quad}                                                              \tag{5}
   $$
3. **Unsigned elapsed width (`elapsed_width_identity`):** Together with the low-band variance $W_N$, $\frac{\pi W_N}{2NV}\to|\delta|$, completing the formal explanation of all observables benchmarked in [metric.py](verification/metric.py).

## 1. Origin of the universal correlation kernel

On any quiet-tail unit state $\psi$ in the physical Hilbert space (`GowdyMetricBand.lean.in`), the high-frequency pair-creation amplitude on $[a,b]$ satisfies the doubly small frozen approximation ([GowdyCarrier.lean.in](verification/GowdyCarrier.lean.in), [GowdyFrozen.lean.in](verification/GowdyFrozen.lean.in)):
$$
  e_k(a,b) = \bigl(1-e^{2ik(b-a)}\bigr)\frac{X_k(a)^2}{8ka} + O\!\left(\frac{|b-a|}{k}\right),
  \qquad X_k(t+\tau)=e^{ik\tau}X_k(t)+O\!\left(\frac{|\tau|}{k}\right).
$$
Using `inner_comparison` (complex Cauchy–Schwarz lifting the $O(|\delta|/k)$ mode errors to an $O(|\delta|^{3/2})$ total inner-product error, strictly $o(|\delta|)$) and `perturbed_ratio_limit` (combining `inner_comparison` with the `GowPulseError.window` denominator convergence), any perturbed or exact-Bessel pair-amplitude sequences obeying the `GowdyFrozen` envelope share the exact same correlation-ratio limits as the frozen sum (`shiftedAmp_inner`):
$$
  \sum_{k=1}^\infty \overline{u_k(t,0,\delta)}\,u_k(t,\tau,\delta)
  = \frac{1}{16\,t(t+\tau)}\sum_{k=1}^\infty
    \frac{\sin^2(k\delta)\,e^{2ik\tau}}{k^2} .                            \tag{6}
$$

## 2. Exact Fourier proofs of all three regimes

### A. Real white-noise cancellation (disjoint intervals and non-echoes)
Using $\sin^2(x)\cos(2y)=\frac12\bigl(\sin^2(y+x)+\sin^2(y-x)-2\sin^2(y)\bigr)$ together with the exact Bernoulli sum $\sum_{k\ge1}\sin^2(ku)/k^2=|u|(\pi-|u|)/2$ ([GowPulse.lean](ModularTime/GowPulse.lean)), for **every** shift $\tau$ and step $\delta$ satisfying $|\delta|\le\tau$ and $\tau+|\delta|\le\pi$, the linear $\pi|u|$ terms cancel identically (`disjoint_real_sum`):
$$
  \sum_{k=1}^\infty \frac{\sin^2(k\delta)\cos(2k\tau)}{k^2} = -\frac{\delta^2}{2} . \tag{7}
$$
In particular, for every integer separation $r\ge1$ (`separated_real_sum`), the real/symmetrized covariance of disjoint short increments is $O(\delta^2)$ — asymptotically zero relative to the $O(|\delta|)$ auto-variance.

### B. Adjacent quantum commutator ($\pm 2\ln 2/\pi$)
From $\sin^2(x)\sin(2x)=\frac12\sin(2x)-\frac14\sin(4x)$, splitting into odd and even harmonics yields the exact alternating series (`adjacent_imag_eq_alt`):
$$
  \sum_{k=1}^\infty \frac{\sin^2(k\delta)\sin(2k\delta)}{k^2}
  = \sum_{k=1}^\infty \frac{(-1)^{k-1}\sin(2k\delta)}{2k^2} .
$$
Integrating the finite damped geometric series $\sum_{n=0}^{N-1}(-1)^n s^n\cos(2(n+1)u)\to\frac{\cos(2u)+s}{1+2s\cos(2u)+s^2}=\partial_s\bigl(\frac12\ln(1+2s\cos(2u)+s^2)\bigr)$ in $s\in[0,r]$ (`dampedCos_approx`) and then in $u\in[0,\delta]$ (`dampedSin_hasSum`), and taking $r\uparrow 1$ on $|\delta|\le\pi/3$ where $1+2r\cos(2u)+r^2\ge 3/4>0$ uniformly, proves the exact identity (`adjacent_imag_integral`):
$$
  \sum_{k=1}^\infty \frac{\sin^2(k\delta)\sin(2k\delta)}{k^2}
  = \int_0^\delta \ln(2\cos u)\,du \qquad (|\delta|\le\pi/3).           \tag{8}
$$
Since $0\le -\ln(\cos u)\le u^2$ for $|u|\le\pi/4$, we obtain the explicit non-asymptotic bound $|\frac{1}{\delta}\int_0^\delta\ln(2\cos u)\,du-\ln 2|\le\delta^2/3$ (`adjacent_imag_bound`). Dividing by the single-step cusp $|\delta|(\pi-|\delta|)/(32t^2)$ proves (2) (`adjacent_arrow_limit`).

**Physical meaning:** Because pair creation only populates positive spatial frequencies $k\ge1$ (a **one-sided** spectrum), the real Brownian white-noise kernel $\delta(x-y)$ is mathematically paired via the Hilbert transform with the antisymmetric causal kernel $\frac{1}{\pi}\mathrm{p.v.}\frac{1}{x-y}$. Classical Brownian metric fluctuations are time-symmetric and independent across consecutive intervals; **quantum noncommutativity** breaks that symmetry with the universal ratio $\pm(2\ln 2)/\pi$.

### C. Non-echo vanishing and self-locating $\pi$-echoes
For any shift $\tau\in(0,\pi)$ and $[\tau-|\delta|,\tau+|\delta|]\subset(0,\pi)$ with $\sin x\ge c>0$ on that interval, the damped partial sums $U_N(r,x)=\sum_{k=1}^N r^k\sin(2kx)/k^2$ ($r\in[1/2,1)$) have uniformly bounded second derivative $|U_N''(r,x)|=4|\operatorname{Im}\frac{re^{2ix}(1-(re^{2ix})^N)}{1-re^{2ix}}|\le 8/c$. A two-step mean-value bound on the second central difference $2U_N(r,\tau)-U_N(r,\tau+\delta)-U_N(r,\tau-\delta)$ gives (`nonecho_imag_bound`):
$$
  \left|\sum_{k=1}^\infty \frac{\sin^2(k\delta)\sin(2k\tau)}{k^2}\right|
  \le \frac{4}{c}\,\delta^2 .
$$
Combining with (7) proves that the entire complex cross-correlation ratio vanishes as $O(|\delta|)$ for every $\tau\notin\pi\mathbb Z$ (`nonecho_limit`). Conversely, at $\tau=m\pi$, $e^{2ikm\pi}=1$ (`echo_phase`), immediately restoring the full cusp attenuated by $t/(t+m\pi)$ (`echo_limit`, `echo_area_recovery`, `echo_direction`).

## 3. Independent numerical verification on exact Bessel modes

[metric_arrow.py](verification/metric_arrow.py) evaluates the exact Bessel endpoint primitive (without any high-frequency approximation in the transfer) up to $N=524{,}288$ modes at $|\delta|=2^{-13}$:

| Regime | $r=1$ (target $\pm 0.44127$) | $r=2$ ($\pm 0.16656$) | $r=3$ ($\pm 0.10816$) | $r=5$ ($\pm 0.06409$) | $\rho_{+1}\to \hat t$ | $\rho_{-1}\to \hat t$ | Non-echo ($\tau=1.23$) |
|---|---:|---:|---:|---:|---:|---:|---:|
| $t=0.5$, $\delta>0$ | $+0.0024+0.4435i$ | $-0.0002+0.1673i$ | $-0.0001+0.1086i$ | $-0.0001+0.0643i$ | $0.13732\to 0.50007$ | — | $1.1\times 10^{-5}$ |
| $t=4.2$, $\delta<0$ | $+0.0030-0.4433i$ | $+0.0004-0.1673i$ | $+0.0005-0.1086i$ | $+0.0005-0.0644i$ | $0.57224\to 4.20267$ | $3.96723\to 4.20036$ | $3.1\times 10^{-4}$ |

## 4. Prior results and scope of the claim

* **Smeared quantum stress-tensor fluctuations:** [Fewster, Ford and Roman (arXiv:1004.0179, Phys. Rev. D 81, 121901)](https://arxiv.org/abs/1004.0179) and [arXiv:1204.3570](https://arxiv.org/abs/1204.3570) study probability distributions of smoothly smeared stress-energy operators in 1+1D and 3+1D QFT, noting that sharp switching produces UV divergences for pointwise local densities. In polarized $T^3$ Gowdy, spatial averaging over the circle first lowers the UV degree by one so the sharply switched temporal integral $\Delta\bar\gamma(a,b)$ remains UV-finite while $\partial_t\bar\gamma$ does not — producing the exact borderline linear cusp and finite universal commutator ratio $\pm(2\ln 2)/\pi$.
* **Polarized Gowdy quantization:** [Torre (gr-qc/0206083)](https://arxiv.org/abs/gr-qc/0206083), [Corichi, Cortez and Mena Marugán (gr-qc/0603006)](https://arxiv.org/abs/gr-qc/0603006), and [Barbero, Gómez Vergel and Villaseñor (Phys. Rev. D / CQG)](https://arxiv.org/abs/0707.3755) develop the exact Fock quantization and evolution operators of polarized Gowdy models. The local `GowdyOperator` and `ADM.Gowdy.Short` files ([GowdyLapse.lean.in](verification/GowdyLapse.lean.in)) prove the single-interval cusp and lapse-canceling area ratio.
* **Limitations:** The standalone Lean theorems in [GowArrow.lean](ModularTime/GowArrow.lean) prove the exact frozen-kernel limits and the full perturbed-sequence ratio transfer (`inner_comparison`, `perturbed_ratio_limit`) for arbitrary complex sequences obeying the `GowdyFrozen` error envelope `cap C δ n = C |δ| / (n+1)`; wiring them into the external `research/quantum-gravity` physical Hilbert-space `quiet`-tail operator definitions (analogous to [GowdyMetricBand.lean.in](verification/GowdyMetricBand.lean.in)) is straightforward and follows the same quiet-tail orthogonality. As with all reduced-model results, measuring the imaginary part (commutator) operationally requires an interferometric or linear-response probe sensitive to $\langle[X_1,X_2]\rangle$, not classical commuting readouts alone.

## 5. Verification map

| Result | Source |
|---|---|
| Exact real cancellation (`disjoint_real_sum`, `separated_real_sum`), exact adjacent integral (`adjacent_imag_integral`, `adjacent_imag_bound`), non-echo $O(\delta^2)$ bound (`nonecho_imag_bound`), and $\pi$-echo phase (`echo_phase`) | [GowKernelSum.lean](ModularTime/GowKernelSum.lean) |
| Complex inner-product perturbation (`inner_comparison`), perturbed-sequence ratio transfer (`perturbed_ratio_limit`), adjacent quantum arrow $\pm(2\ln 2)/\pi$ (`adjacent_arrow_limit`), topological $\pi$-echo & gain-free area/direction recovery (`echo_limit`, `echo_area_recovery`, `echo_direction`), non-echo vanishing (`nonecho_limit`), and elapsed width (`elapsed_width_identity`) | [GowArrow.lean](ModularTime/GowArrow.lean) |
| Exact-Bessel numerical verification of $r\in\{1,2,3,5\}$ Hilbert kernel, forward/backward $\pi$-echoes, and non-echo vanishing | [metric_arrow.py](verification/metric_arrow.py), [metric.py](verification/metric.py) |
