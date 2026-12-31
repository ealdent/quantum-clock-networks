# Universal quantum commutator order-reading and topological $\pi$-echo chronometry

**Short-interval quantum fluctuations of the Gowdy spatial-mean metric behave classically like symmetric white-noise increments, yet their quantum commutator carries a universal, state- and gain-independent dimensionless constant $\pm(2\ln 2)/\pi$ that reads the order of area change relative to the canonical symplectic orientation — and equal-width topological $\pi$-echoes recover absolute cosmic area with zero gain calibration and no mode spectrometer.**

In polarized vacuum $T^3$ Gowdy gravity, the renormalized change of the spatial-mean logarithmic metric coefficient $\Delta\bar\gamma(a,b)$ is a well-defined symmetric operator on the physical Hilbert space even though its instantaneous derivative $\partial_t\bar\gamma$ does not exist (`GowdyOperator`). As established in [METRIC.md](METRIC.md) and `ADM.Gowdy.Short` ([GowdyLapse.lean.in](verification/GowdyLapse.lean.in)) and benchmarked in [metric.py](verification/metric.py), the physical spatial-mean variance is $\operatorname{Var}(\Delta\bar\gamma) = \frac{4}{(2\pi)^2}\sum_{k\ge1}|e_k|^2 = \frac{1}{\pi^2}\sum_{k\ge1}|e_k|^2$, giving a single short increment $X_1=\Delta\bar\gamma(t,t+\delta)$ a universal **linear variance cusp**
$$
  \operatorname{Var}(X_1) \sim \frac{|\delta|}{32\pi t^2},                 \tag{1}
$$
in contrast to the **quadratic** variance $W_N\sim \frac{N\delta^2}{16\pi^2 t^2}$ at any fixed mode cutoff $N$. (The overall factor $1/\pi^2$ between Eq. (1) and the unnormalized pair-amplitude sum $\sum_{k\ge1}|u_k|^2 = |\delta|(\pi-|\delta|)/(32t^2)$ in §1–§2 cancels identically in every correlation ratio below.) While the single-interval ratio $\sqrt{W_N/(64 N \operatorname{Var}(X_1)^2)}\to t$ cancels the unknown interval $|\delta|$ and recovers $t$, it requires a calibrated gain on $\Delta\bar\gamma$, a mode-cutoff spectrometer $N$, and is blind to the **sign** of $\delta$.

[METRIC.md](METRIC.md) §3 derived by hand that two-interval correlations $\langle X_{I_1}\psi, X_{I_2}\psi\rangle_{\rm conn}$ yield the adjacent imaginary ratio $\pm(2\ln 2)/\pi$ and the fixed-shift $\pi$-echo ratio $t/(t+m\pi)$. Here we formalize those limits (together with a phase-factored perturbed-sequence transfer theorem) in standalone Lean 4, derive the exact closed-form integral $\int_0^\delta\ln(2\cos u)\,du$ and the $r\ge 2$ Hilbert-transform causal kernel, and analyze the equal-width echo area inversion and its operational self-matching coherence diagnostic:

1. **Classical symmetry vs. universal quantum commutator constant (`adjacent_arrow_limit`):** For any disjoint short intervals — in particular consecutive equal-width steps $I_1=[t,t+\delta]$, $I_2=[t+\delta,t+2\delta]$ — the **real (symmetrized) covariance** vanishes at leading order $O(|\delta|)$ by an exact Bernoulli cancellation (`disjoint_real_sum`, $-\delta^2/2$). In contrast, the **imaginary part (quantum commutator)** obeys the exact integral identity $\sum_{k\ge1}\frac{\sin^2(k\delta)\sin(2k\delta)}{k^2}=\int_0^\delta\ln(2\cos u)\,du$ (`adjacent_imag_integral`), producing a universal dimensionless constant:
$$
  \boxed{\quad
  \lim_{\delta\to 0^\pm}
  \frac{\langle [\Delta\bar\gamma(t,t+\delta),\,\Delta\bar\gamma(t+\delta,t+2\delta)]\rangle}
       {2i\,\operatorname{Var}(\Delta\bar\gamma(t,t+\delta))}
  = \pm\frac{2\ln 2}{\pi} \approx \pm 0.4412712 .
  \quad}                                                                 \tag{2}
$$
*(Interpretational note: a commutator that reverses sign under temporal order reversal is generic in quantum mechanics — e.g. a single oscillator obeys $[x(t),x(t+\delta)]\propto i\sin(\omega\delta)$ — and presupposes the fixed canonical symplectic orientation $[q,p]=+i$ together with an ordered/interferometric two-interval probe. The nontrivial content of (2) is that the UV-borderline metric increment produces a sharp, finite, state- and gain-independent constant $\pm(2\ln 2)/\pi$ even though the classical symmetrized covariance cancels completely at $O(|\delta|)$.)*
For unequal adjacent area widths $\delta_2 = c\delta_1$ ($c>0$), the **sign** of the commutator is unchanged while the limiting ratio becomes $\operatorname{sign}(\delta_1)\frac{(1+c)\ln(1+c)-c\ln c}{\pi}$ (reducing to $\pm(2\ln 2)/\pi$ at $c=1$). For equal-width intervals at integer separation $r\ge1$ ($I_2=[t+r\delta,t+(r+1)\delta]$), the symmetrized covariance still vanishes at $O(|\delta|)$ (`separated_real_sum`), while the commutator follows the analytical **Hilbert-transform causal kernel** (proved in Lean for $r=1$ and verified numerically for $r\in\{1,2,3,5\}$ in [metric_arrow.py](verification/metric_arrow.py)):
$$
  \operatorname{sign}(\delta)\,\frac{(r+1)\ln(r+1)+(r-1)\ln(r-1)-2r\ln r}{\pi}
  \sim \frac{\operatorname{sign}(\delta)}{\pi r} .                        \tag{3}
$$
2. **Gain-free, spectrometer-free equal-width topological echo (`echo_limit`, `echo_area_recovery`, `nonecho_limit_all`):** For two **equal-area-width** intervals $I_1=[t,t+\delta]$ and $I_2=[t+\tau,t+\tau+\delta]$ separated by a macroscopic lag $\tau$ ($t+\tau>0$):
   * Whenever $\tau\notin\pi\mathbb Z$, **both** real and imaginary short-interval cross-correlations vanish at $O(|\delta|)$ (`nonecho_limit`, `nonecho_limit_all`).
   * At every integer half-period $\tau=m\pi$ ($t+m\pi>0$), counter-propagating gravitational waves wrap half-way around the compact $2\pi$ spatial circle and re-interfere coherently, producing a sharp self-locating peak:
   $$
     \rho_m := \lim_{\delta\to 0}
     \frac{\langle X(t,t+\delta),\,X(t+m\pi,t+m\pi+\delta)\rangle_{\rm conn}}
          {\operatorname{Var}(X(t,t+\delta))}
     = \frac{t}{t+m\pi} .                                                 \tag{4}
   $$
   Inverting the **first nonzero** forward echo ($m=+1$, $\rho_1=t/(t+\pi)$) — or any $m$-th echo with known nonzero harmonic index $m\in\mathbb Z$ (`echo_area_recovery`, `echo_area_recovery_m`) — recovers the exact cosmic area with **no mode spectrometer and no gain calibration**:
   $$
     \boxed{\quad
     t = \frac{m\pi\,\rho_m}{1-\rho_m}
       \;\xrightarrow{\;m=1\;}\; \frac{\pi\,\rho_1}{1-\rho_1},\qquad
     \rho_{+1}<1\text{ (forward/expanding)},\qquad
     \rho_{-1}>1\text{ (backward/contracting, }t>\pi\text{)}.
     \quad}                                                              \tag{5}
   $$
   **Equal-width, alignment, and echo-order requirements (and operational self-matching diagnostic):** Equation (4) requires **equal area widths ($\delta_2=\delta_1$) and aligned starts ($\tau=m\pi$)** — it is **not** automatically invariant under an unknown nonlinear clock whose lapse varies between $t$ and $t+m\pi$ (for example, at true $t=1.375$ and $m=1$, $\delta_2=0.8\delta_1$ biases the naive inversion to $\hat t=1.014$, $\delta_2=0.5\delta_1$ to $0.564$, and a start shift of $\delta/4$ to $0.936$). Measuring $V_2=\operatorname{Var}(X_{I_2})$ alongside $V_1$ and $C=\langle X_{I_1},X_{I_2}\rangle_{\rm conn}$ supplies a direct operational check: tuning the second interval's endpoints until the Cauchy–Schwarz coherence $|C|/\sqrt{V_1 V_2}\to 1$ certifies $\delta_2=\delta_1$ and $\tau\equiv 0\pmod\pi$ directly from the data (`0.99996` when matched vs. `0.775–0.914` under width/start mismatches in [metric_arrow.py](verification/metric_arrow.py)). Because coherence near $1$ determines $\tau$ only **modulo $\pi$** — and applying the $m=1$ formula $\pi\rho/(1-\rho)$ to the $m$-th echo returns $t/m$ (`echo_area_recovery_m`) — recovering $t$ requires either selecting the **first nonzero echo** ($m=\pm 1$, by scanning continuously from lag $0$) or knowing the echo order $m$ in $t = m\pi\rho_m/(1-\rho_m)$.
3. **Unsigned elapsed width algebra (`elapsed_width_identity`):** Combining the asymptotic low-band variance $W_N\sim N\delta^2/(16\pi^2 t^2)$ with the full-band cusp $V\sim |\delta|/(32\pi t^2)$ gives $\frac{\pi W_N}{2NV}=|\delta|$, matching the width estimator benchmarked in [metric.py](verification/metric.py).

## 1. Origin of the universal correlation kernel

On any quiet-tail unit state $\psi$ in the physical Hilbert space (`GowdyMetricBand.lean.in`), the high-frequency pair-creation amplitude on $[a,b]$ satisfies the doubly small frozen approximation ([GowdyCarrier.lean.in](verification/GowdyCarrier.lean.in), [GowdyFrozen.lean.in](verification/GowdyFrozen.lean.in)):
$$
  e_k(a,b) = \bigl(1-e^{2ik(b-a)}\bigr)\frac{X_k(a)^2}{8ka} + O\!\left(\frac{|b-a|}{k}\right),
  \qquad X_k(t+\tau)=e^{ik\tau}X_k(t)+O\!\left(\frac{|\tau|}{k}\right).
$$
Notice that exact Bessel amplitudes carry the mode-dependent unit base phase $c_k = e^{2ik(t-s)}$ ($|c_k|=1$). Using `inner_comparison` (complex Cauchy–Schwarz lifting $O(|\delta|/k)$ mode errors to $O(|\delta|^{3/2})=o(|\delta|)$), `perturbed_ratio_limit`, and `perturbed_ratio_limit_phased` (exact cancellation $\overline{c_k}c_k=1$ of any unit per-mode base phase), **any** perturbed complex sequences obeying the phase-factored `GowdyFrozen` envelope share the exact same correlation-ratio limits as the frozen sum (`shiftedAmp_inner`):
$$
  \sum_{k=1}^\infty \overline{u_k(t,0,\delta)}\,u_k(t,\tau,\delta)
  = \frac{1}{16\,t(t+\tau)}\sum_{k=1}^\infty
    \frac{\sin^2(k\delta)\,e^{2ik\tau}}{k^2} .                            \tag{6}
$$
(Physical spatial-mean covariances multiply (6) and the single-step sum $|\delta|(\pi-|\delta|)/(32t^2)$ by the common factor $1/\pi^2 = 4/(2\pi)^2$.)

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

**Physical origin:** Because pair creation only populates positive spatial frequencies $k\ge1$ (a **one-sided** spectrum), the real white-noise kernel $\delta(x-y)$ is mathematically paired via the Hilbert transform with the antisymmetric causal kernel $\frac{1}{\pi}\mathrm{p.v.}\frac{1}{x-y}$. Thus even though classical symmetrized metric increments are asymptotically uncorrelated across consecutive steps, the canonical commutator remains $O(1)$ relative to the single-step variance with the universal ratio $\pm(2\ln 2)/\pi$.

### C. Non-echo vanishing (all $\tau\notin\pi\mathbb Z$) and self-locating $\pi$-echoes
For any shift $\tau\in(0,\pi)$ and $[\tau-|\delta|,\tau+|\delta|]\subset(0,\pi)$ with $\sin x\ge c>0$ on that interval, the damped partial sums $U_N(r,x)=\sum_{k=1}^N r^k\sin(2kx)/k^2$ ($r\in[1/2,1)$) have uniformly bounded second derivative $|U_N''(r,x)|=4|\operatorname{Im}\frac{re^{2ix}(1-(re^{2ix})^N)}{1-re^{2ix}}|\le 8/c$. A two-step mean-value bound on the second central difference $2U_N(r,\tau)-U_N(r,\tau+\delta)-U_N(r,\tau-\delta)$ gives (`nonecho_imag_bound`):
$$
  \left|\sum_{k=1}^\infty \frac{\sin^2(k\delta)\sin(2k\tau)}{k^2}\right|
  \le \frac{4}{c}\,\delta^2 .
$$
Combining with (7) proves that the entire complex cross-correlation ratio vanishes as $O(|\delta|)$ for every $\tau\in(0,\pi)$ (`nonecho_limit`), and by $\pi$-periodicity of $e^{2ik\tau}$ (`echo_phase`) for **every** $\tau\in\mathbb R\setminus\pi\mathbb Z$ with $t+\tau>0$ (`nonecho_limit_all`). Conversely, at $\tau=m\pi$, $e^{2ikm\pi}=1$, restoring the full equal-width cusp attenuated by $t/(t+m\pi)$ (`echo_limit`, `echo_area_recovery`, `echo_direction`).

## 3. Independent numerical verification on exact Bessel modes

[metric_arrow.py](verification/metric_arrow.py) evaluates the exact Bessel endpoint primitive (without high-frequency approximations in the transfer) up to $N=524{,}288$ modes at $|\delta|=2^{-13}$:

| Regime | $r=1$ (target $\pm 0.44127$) | $r=2$ ($\pm 0.16656$) | $r=3$ ($\pm 0.10816$) | $r=5$ ($\pm 0.06409$) | $\rho_{+1}\to \hat t$ | $\rho_{-1}\to \hat t$ | Non-echo ($\tau=1.23$) |
|---|---:|---:|---:|---:|---:|---:|---:|
| $t=0.5$, $\delta>0$ | $+0.0024+0.4435i$ | $-0.0002+0.1673i$ | $-0.0001+0.1086i$ | $-0.0001+0.0643i$ | $0.13732\to 0.50007$ | — | $1.1\times 10^{-5}$ |
| $t=4.2$, $\delta<0$ | $+0.0030-0.4433i$ | $+0.0004-0.1673i$ | $+0.0005-0.1086i$ | $+0.0005-0.0644i$ | $0.57224\to 4.20267$ | $3.96723\to 4.20036$ | $3.1\times 10^{-4}$ |

It also verifies (i) the self-matching echo coherence diagnostic $|C|/\sqrt{V_1 V_2}$ at $t=1.375$ (`0.99996` matched vs. `0.914`, `0.776`, `0.844` under width/start mismatches) plus far non-echo vanishing at $\tau=4.37>\pi$ (`4.7×10⁻⁵`), and (ii) that factoring out the unit base phase $c_k=e^{2ik(t-s)}$ keeps $\sup_k k|e_k-c_k u_k|/|\delta|\approx 0.72$ uniformly across $\delta\in\{2^{-8},2^{-11},2^{-14}\}$ (vs. `255`–`16383` unphased), confirming the exact hypothesis of `perturbed_ratio_limit_phased`.

## 4. Prior results and scope of the claim

* **Smeared quantum stress-tensor fluctuations:** [Fewster, Ford and Roman (arXiv:1004.0179, Phys. Rev. D 81, 121901)](https://arxiv.org/abs/1004.0179) and [arXiv:1204.3570](https://arxiv.org/abs/1204.3570) study probability distributions of smoothly smeared stress-energy operators in 1+1D and 3+1D QFT, noting that sharp switching produces UV divergences for pointwise local densities. In polarized $T^3$ Gowdy, spatial averaging over the circle lowers the UV degree by one so the sharply switched temporal integral $\Delta\bar\gamma(a,b)$ remains UV-finite while $\partial_t\bar\gamma$ does not — producing the exact borderline linear cusp and finite universal commutator ratio $\pm(2\ln 2)/\pi$.
* **Polarized Gowdy quantization:** [Torre (gr-qc/0206083)](https://arxiv.org/abs/gr-qc/0206083), [Corichi, Cortez and Mena Marugán (gr-qc/0603006)](https://arxiv.org/abs/gr-qc/0603006), and [Barbero G., Gómez Vergel and Villaseñor (gr-qc/0606068, Phys. Rev. D 74, 024003; arXiv:0707.3333)](https://arxiv.org/abs/gr-qc/0606068) develop the exact Fock quantization and evolution operators of polarized Gowdy models. [METRIC.md](METRIC.md) and the local `GowdyOperator` / `ADM.Gowdy.Short` files ([GowdyLapse.lean.in](verification/GowdyLapse.lean.in)) prove the single-interval cusp and lapse-canceling area ratio and state the adjacent $\pm(2\ln 2)/\pi$ and $\pi$-echo limits by hand; this note supplies their standalone Lean formalization on the frozen and phase-factored perturbed kernel together with the closed-form integral, $r\ge2$ Hilbert kernel, echo inversion, and coherence test.
* **Limitations:** The standalone Lean theorems in [GowKernelSum.lean](ModularTime/GowKernelSum.lean) and [GowArrow.lean](ModularTime/GowArrow.lean) prove the exact frozen-kernel Fourier limits and the phase-factored perturbed-sequence ratio transfer (`inner_comparison`, `perturbed_ratio_limit`, `perturbed_ratio_limit_phased`) for complex sequences obeying the `GowdyFrozen` envelope; the reduction from physical Hilbert-space `quiet`-tail operators to those amplitudes lives in the `.lean.in` files ([GowdyMetricBand.lean.in](verification/GowdyMetricBand.lean.in), [GowdyFrozen.lean.in](verification/GowdyFrozen.lean.in)), which build against the external `research/quantum-gravity` tree outside `verify.py`. The $r\ge2$ imaginary Hilbert-transform formula (3) is analytical and numerically verified rather than formalized in Lean (`GowArrow.lean` formalizes $r=1$ and real cancellation for all $r\ge1$). Operationally, reading the imaginary part (commutator) requires an ordered interferometric or linear-response probe sensitive to $\langle[X_1,X_2]\rangle$, and equal-width echo inversion requires matching the two interval widths (e.g., via $|C|/\sqrt{V_1 V_2}\to 1$). Priority assessment is bounded by the web and arXiv searches performed (not covered in `CONSENSUS.md`).

## 5. Verification map

| Result | Source |
|---|---|
| Exact real cancellation (`disjoint_real_sum`, `separated_real_sum`), exact adjacent integral (`adjacent_imag_integral`, `adjacent_imag_bound`), non-echo $O(\delta^2)$ bound (`nonecho_imag_bound`), and $\pi$-echo phase (`echo_phase`) | [GowKernelSum.lean](ModularTime/GowKernelSum.lean) |
| Complex inner-product perturbation (`inner_comparison`), perturbed-sequence ratio transfer with arbitrary unit per-mode base phase (`perturbed_ratio_limit`, `perturbed_ratio_limit_phased`), adjacent commutator constant $\pm(2\ln 2)/\pi$ (`adjacent_arrow_limit`), equal-width topological $\pi$-echo & general-$m$ area/direction recovery (`echo_limit`, `echo_area_recovery`, `echo_area_recovery_m`, `echo_direction`), non-echo vanishing for all $\tau\notin\pi\mathbb Z$ (`nonecho_limit`, `nonecho_limit_all`), and elapsed-width algebraic identity (`elapsed_width_identity`) | [GowArrow.lean](ModularTime/GowArrow.lean) |
| Exact-Bessel numerical verification of $r\in\{1,2,3,5\}$ Hilbert kernel, forward/backward $\pi$-echoes, self-matching coherence diagnostic $|C|/\sqrt{V_1V_2}$, far non-echo vanishing, and phase-factored `GowdyFrozen` envelope | [metric_arrow.py](verification/metric_arrow.py), [metric.py](verification/metric.py) |

[Other gravitational clocks](README.md) · [Verification scope](VERIFICATION.md)
