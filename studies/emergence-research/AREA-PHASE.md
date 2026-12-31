# The exact $[3, 5)$ regularity window and minimax area resolution in quantum Gowdy gravity

> The [areal-time working draft](../../papers/areal-time/README.md) resolves the first-order propagation question below and extends the measurement analysis to uncertain calibration and finite samples. This note records the earlier instantaneous result.

**Both endpoints of the instantaneous-oscillator regularity window in polarized vacuum $T^3$ Gowdy gravity are sharp.** [AREA.md](AREA.md) established that area inference from the fixed binary cosine test succeeds if and only if the weighted excitation sum $\sum_{k\ge1}k^p e_k(t)$ converges with $p\ge3$, while noting that propagation held below $p=5$ and leaving the finite-budget statistical problem open.

Here we close **both** halves of the phase diagram:

1. **Exact dynamical ceiling / time-locking at $p=5$:** The domain $\mathcal D_p(s)=\{\psi:\sum_{k\ge1}k^p e_k(s)<\infty\}$ is dynamically invariant ($\mathcal D_p(s)=\mathcal D_p(t)$) for **every** $p<5$, and **pairwise disjoint** ($\mathcal D_p(s)\cap\mathcal D_p(t)=\emptyset$ for every $s\ne t$) for **every** $p\ge5$. No physical state — pure, mixed, entangled, or non-Gaussian — can be $k^5$-regular relative to the instantaneous oscillator at two distinct cosmic areas.
2. **Exact finite-$N$ minimax area-recovery rate for $p\in[3,5)$ on the calibrated $(X_k, Y_k)$ algebra:** Restricting to observables on the **calibrated sheared scaled oscillator algebra** of [AREA.md](AREA.md) — namely $y_k=\sqrt t\,q_k$, $X_k=\sqrt k\,y_k=\sqrt{kt}\,q_k$, and $Y_k=\partial_t(\sqrt t\,q_k)/\sqrt k = p_k/\sqrt{kt} + X_k/(2kt)$ — for modes $1\dots N$, over any bounded-below area domain $t\ge t_0>0$ at fixed budget $E>0$ ($\sum_{k=1}^N k^p e_k(t)\le E$) and $N\ge N_0(E, t_0)$, resolves the nowhere-continuity obstruction of [AREA.md](AREA.md) with matching upper and lower bounds:
$$
  \epsilon_N^*(p,E; t_0) = \Theta\!\left(\sqrt{\frac{E}{W_N(p)}}\right),
  \qquad W_N(p):=\sum_{k=1}^N k^{p-4}, \qquad 3\le p<5,                   \tag{1}
$$
giving a **logarithmically slow** critical rate $\Theta(\sqrt{E/\ln N})$ at $p=3$ and a **polynomial** rate $\Theta(\sqrt{E/N^{p-3}})$ for $3<p<5$ (including parametric $1/\sqrt{N}$ scaling at $p=4$). *(The choice of canonical pair $(X_k, Y_k)$ is essential for the lower bound: it fails both on raw coordinates $(q_k, p_k)$ and on the unsheared scaled pair $(X_k, p_k/\sqrt{kt})$, because $Y_k - p_k/\sqrt{kt} = X_k/(2kt)$ introduces an area-dependent cross-covariance $\operatorname{Cov}(X_k, p_k/\sqrt{kt}) = -\operatorname{Var}(X_k)/(2kt)$ that allows a single high mode to beat $4\sqrt{E/W_N(p)}$. The upper bound uses only $X_k$ and is unaffected.)*

| Exponent $p$ | Domain $\mathcal D_p(t)$ | Weighted budget $\sum k^p e_k(t)$ | Area identifiable? | Scaled-algebra minimax error $\|\widehat{t^{-2}}_N-t^{-2}\|$ ($t\ge t_0$, fixed $E>0$, $N\ge N_0$) | Distinguished slice? |
|---|---|---|---|---|---|
| $p<3$ | Time-independent | Finite at all $t$ | **No** | Does not converge to $0$ (unidentifiable; bias does not vanish) | No |
| $p=3$ | Time-independent | Finite at all $t$ | **Yes** (critical) | **$\Theta(\sqrt{E/\ln N})$** | No |
| $3<p<5$ | Time-independent | Finite at all $t$ | **Yes** (supercritical) | **$\Theta(\sqrt{E/N^{p-3}})$** | No |
| $p\ge5$ | **Pairwise disjoint** ($\mathcal D_p(s)\cap\mathcal D_p(t)=\emptyset$) | Finite at $s$; **diverges** at every $t\ne s$ | **Yes** (at all $t$, via $p'<5$) | Not governed by $W_N(p)$ at $t\ne s$ (budget diverges, yet area error still $\to 0$ via $p'<5$; for $p>7$, $O(N^{-2})$ curvature bias also dominates $1/\sqrt{W_N(p)}$) | **Yes — unique $s$** |

## 1. Proof of the exact $p=5$ time-locking theorem

Use the exact moment equations of [AREA.md](AREA.md) and [GowMoments.lean](ModularTime/GowMoments.lean) for each mode $h=1/k$:
$$
  P'=2R/h,\qquad Q'=-2r^2 R/h,\qquad R'=(Q-r^2P)/h,
  \qquad r(z)=\sqrt{1+h^2/(4z^2)},
$$
with load $E(z)=rP+Q/r=2+e(z)$ and Heisenberg inequality $PQ\ge 1+R^2$.

### Sub-quintic invariance ($p<5$)
From [GowPropagation.lean](ModularTime/GowPropagation.lean), $e(t)\le 2e(s)+2C(s,t)^2 h^6$ once $C(s,t)h^3\le1$. Since $\sum_{k\ge1}k^{p-6}<\infty$ for every $p<5$, $\mathcal D_p(s)=\mathcal D_p(t)$ holds across the entire range $p<5$ (`Waves.conserved_subfive`).

### Exact complex anisotropy ODE and disjointness at $p\ge5$
Introduce the **complex instantaneous anisotropy** (`Moments.aniso`):
$$
  Z(z):=\bigl(r(z)P(z)-Q(z)/r(z)\bigr)+2i\,R(z).
$$
Heisenberg uncertainty $PQ-R^2\ge1$ gives (`Moments.aniso_norm_sq`):
$$
  \|Z(z)\|^2=(rP+Q/r)^2-4(PQ-R^2)\le E(z)^2-4 = e(z)^2+4e(z).           \tag{2}
$$
Direct differentiation gives the exact one-line linear ODE (`Moments.aniso_deriv`):
$$
  Z'(z)+\frac{2i\,r(z)}{h}\,Z(z)=\frac{r'(z)}{r(z)}\,E(z)
       =-\frac{h^2}{4z^3 r(z)^2}\bigl(2+e(z)\bigr).                      \tag{3}
$$
Now introduce the elementary monomial integrating-by-parts primitive (`Moments.shifted`):
$$
  G_0(z):=e^{2iz/h}\!\left(Z(z)-i\,\frac{h^3}{4z^3}-\frac{3h^4}{8z^4}\right).
$$
Differentiating $G_0$ cancels **both** the $O(h^2)$ and $O(h^3)$ oscillatory forcing terms identically (`Moments.shifted_deriv`):
$$
  G_0'(z)=e^{2iz/h}\!\left(
    -\frac{2i(r(z)-1)}{h}\,Z(z)
    -\frac{h^2}{4z^3 r(z)^2}\,e(z)
    +\left(\frac{1}{8r(z)^2}+\frac32\right)\frac{h^4}{z^5}
  \right).                                                                \tag{4}
$$
On the slab $z\in[\min(s,t),\max(s,t)]$ with $m=\min(s,t)>0$:
* If $e(s)\ge h^5$, then immediately $e(s)+e(t)\ge h^5$.
* If $e(s)<h^5$, then by `transport` we have $e(z)\le E_{\max}:=2h^5+2C^2h^6$ on the entire slab, so $\|Z(z)\|\le\sqrt{5E_{\max}}=O(h^{5/2})$ and $\|G_0'(z)\|=O(h^{7/2})+O(h^4)=o(h^3)$.
* Meanwhile, the reverse triangle inequality on the two endpoint phases gives
  $$
    \left\|e^{2it/h}\frac{h^3}{4t^3}-e^{2is/h}\frac{h^3}{4s^3}\right\|
    \ge \frac{h^3}{4}\left|\frac{1}{t^3}-\frac{1}{s^3}\right| > 0
  $$
  with **no resonance cancellations** at any integer multiple of $\pi$ because $s\ne t$ forces $t^{-3}\ne s^{-3}$.

Applying the mean-value theorem to $G_0$ on $[s,t]$ yields (`Moments.two_slice_floor`)
$$
  e_k(s)+e_k(t) \ge \min\!\left(k^{-5},\;\frac{(t^{-3}-s^{-3})^2}{640}\,k^{-6}\right)
                = \frac{(t^{-3}-s^{-3})^2}{640}\,k^{-6}
$$
for all sufficiently large $k$. Multiplying by $k^5$ bounds the sum below by a positive multiple of the divergent harmonic series $\sum 1/k$, proving (`Waves.disjoint_five`):
$$
  \mathcal D_p(s)\cap\mathcal D_p(t)=\emptyset
  \qquad \forall\,p\ge5,\; \forall\,s\ne t.                               \tag{5}
$$

**Why $p=5$ occurs physically (and 1st-order adiabatic shear):** The $O(k^{-3})$ forcing in (3) is the exact mismatch between the 0th-order instantaneous oscillator ($b=0$) and the 1st-order adiabatic vacuum with momentum shear $b_k(z)=\frac12 r_k(z)\operatorname{correction}(h,z)=\frac{1}{8k^3z^3r_k(z)^2}$. In [GowAdiabatic.lean](ModularTime/GowAdiabatic.lean) (`adLoad_deriv`, `adExcess_nonneg`) we prove formally that adding this exact shear preserves Heisenberg nonnegativity and cancels the $O(h^3)$ $R'$ driving term in the sheared load identically, leaving `-slopeW h z * R` (whose non-oscillating $O(h^6)$ component cancels against the $O(h^6) P$ shear-squared term) plus $O(h^5) R$ corrections. Proving a full $O(h^8)$ transport and $p=7$ disjointness theorem remains open; independent exact-Bessel numerics in [area_phase.py](verification/area_phase.py) confirm both $k^6 e_k(t)\to\frac{1}{64}|e^{2ik(t-s)}/t^3-1/s^3|^2$ (ratio $1.000000$ at the $\pi$-resonance) and log-log slope `-8.000` (vs `-6.000` for `e_inst`) across multiple sheared initial states.

## 2. Sharp finite-$N$ minimax area resolution for $p\in[3,5)$

Fix $p\in[3,5)$, a positive area floor $t_0>0$, and a finite numerical budget $E>0$. Assume the unknown state at area $t\ge t_0$ satisfies $\sum_{k=1}^N k^p e_k(t)\le E$, and we observe measurements on the **calibrated $(X_k, Y_k)$ oscillator algebra** of [AREA.md](AREA.md) ($X_k=\sqrt{kt}\,q_k$, $Y_k=\partial_t(\sqrt t\,q_k)/\sqrt k = p_k/\sqrt{kt} + X_k/(2kt)$) on modes $1\dots N$.

### Upper bound: budget-optimal $k^{p-2}$ estimator
For the fixed binary cosine probabilities $f_n=p_{n+1}$ ($k=n+1$) obeying $(f_n-\operatorname{fringe}(\operatorname{base} t\,n))^2\le e_n(t)/8$ (`ModeState.response_bound`), replace the fixed weight $k$ of [AREA.md](AREA.md) by the **budget-optimal weight** $w_k=k^{p-2}$ (`optSignal`):
$$
  \widehat S_N(p,f):=\frac{\sum_{k=1}^N k^{p-2}(p_k-p_0)}{W_N(p)},
  \qquad W_N(p)=\sum_{k=1}^N k^{p-4},\qquad p_0=\frac{1+e^{-1/4}}{2}.     \tag{6}
$$
Splitting $p_k-p_0$ into state deviation plus deterministic curvature error gives (`budget_estimator_error`):
* **State-deviation error:** writing $k^{p-2}=k^{(p-4)/2}\cdot k^{p/2}$, Cauchy–Schwarz yields
  $$
    \left|\frac{\sum_{k=1}^N k^{p-2}(p_k-F(1/r_k(t)))}{W_N(p)}\right|
    \le \sqrt{\frac{E}{8\,W_N(p)}} .
  $$
* **Deterministic curvature bias:** elementary algebra (`exp_quad_upper`, `fringe_linear_error`, `reference_linear_error`, `mode_curvature_bias`) proves $|F(1/r_k(t))-p_0-\frac{e^{-1/4}}{64t^2}k^{-2}|\le \frac{1}{16 t^4 k^4}$, contributing at most $\frac{1}{16 t_0^4}\frac{B_N(p)}{W_N(p)}$ with $B_N(p)=\sum_{k=1}^N k^{p-6}$ — which is bounded uniformly in $N$ throughout $p<5$ and uniformly over $t\ge t_0$, hence strictly subleading $O(t_0^{-4}/W_N(p))\ll O(\sqrt{E/W_N(p)})$ for all $N\ge N_0(E,t_0)$.

Converting $\widehat S_N$ to $\widehat{t^{-2}}_N=64e^{1/4}\widehat S_N$ gives:
$$
  \left|\widehat{t^{-2}}_N-\frac{1}{t^2}\right|
  \le \frac{64 e^{1/4}}{\sqrt8}\sqrt{\frac{E}{W_N(p)}}
      + \frac{4 e^{1/4}}{t_0^4}\,\frac{B_N(p)}{W_N(p)} .                  \tag{7}
$$
Exact two-sided weight bounds are proved in [GowMinimax.lean](ModularTime/GowMinimax.lean):
* At $p=3$: $\ln(N+1)\le W_N(3)\le 1+\ln N$ (`signalWeight_three_ge_log`, `signalWeight_three_le_log`), yielding $\Theta(\sqrt{E/\ln N})$.
* At $p=4$: $W_N(4)=N$ (`signalWeight_four_eq`), yielding parametric $\Theta(\sqrt{E/N})$ (whereas the fixed-$k$ estimator of [AREA.md](AREA.md) remains logarithmic even at $p=4$).
* For all $3<p<5$: $\min(1,(p-3)^{-1})N^{p-3}\le W_N(p)\le \max(1,(p-3)^{-1})N^{p-3}$ (`signalWeight_poly_bounds`), yielding $\Theta(\sqrt{E/N^{p-3}})$.

### Matching minimax lower bound: adversarial Gaussian squeezing on the $(X_k, Y_k)$ algebra
Fix any $N\ge1$, $p\in[3,5)$, $t_0>0$, $E>0$, and any two areas $t_1,t_2\ge t_0$ satisfying
$$
  \left|\frac{1}{t_1^2}-\frac{1}{t_2^2}\right| = 8\sqrt{\frac{E}{W_N(p)}}
$$
(which always exist once $N\ge N_0(E,t_0)$ so $8\sqrt{E/W_N(p)} < t_0^{-2}$). Take the instantaneous oscillator vacuum at $t_2$ (budget $0\le E$), and at $t_1$ squeeze modes $1\dots N$ to the **exact same** $(X_k, Y_k)$ covariance $\frac12\operatorname{diag}(1/r_k(t_2),r_k(t_2))$ (leaving modes $k>N$ in the $t_1$ vacuum). Both states have identical zero-mean $(P, Q, R)$ covariance data in $(X_k, Y_k)$ on modes $1\dots N$ (`modeLaw w₁ t₁ N = modeLaw w₂ t₂ N`), and therefore — since a centered Gaussian Weyl state is uniquely determined by its covariance matrix (standard prose step) — induce **identical probability laws on the entire $(X_k, Y_k)$ Weyl algebra of modes $1\dots N$**, including arbitrary adaptive, entangled, or multi-copy measurements on $(X_k, Y_k)$. (In contrast, neither raw $(q_k, p_k)$ nor the unsheared scaled pair $(X_k, p_k/\sqrt{kt})$ matches between the two states, because $Y_k = p_k/\sqrt{kt} + X_k/(2kt)$ shifts the $(X_k, p_k/\sqrt{kt})$ cross-covariance by an explicit $1/(2kt)$ term.)

Modewise (`squeezeCost_eq_excess`, `squeezeCost_le`), the `Moments.excess` of this squeezed covariance at $t_1$ is
$$
  e_k(t_1)=\frac{(r_k(t_1)-r_k(t_2))^2}{r_k(t_1)r_k(t_2)}
          \le \frac{1}{64 k^4}\left(\frac{1}{t_1^2}-\frac{1}{t_2^2}\right)^2,
$$
so the total weighted `Moments.excess` budget on modes $1\dots N$ obeys $\sum_{k=1}^N k^p e_k(t_1)\le \frac{W_N(p)}{64}(t_1^{-2}-t_2^{-2})^2=E$ (`prefix_squeeze_budget`), while the $t_2$-vacuum has budget $0$. In Lean (`minimax_cov_estimator_lower`), the equality `modeLaw w₁ t₁ N = modeLaw w₂ t₂ N` and both `Moments.excess` budgets are **derived** directly from the mode covariances, proving that every estimator $\widehat\theta_N$ depending on the $N$-mode $(X_k, Y_k)$ covariance law — and hence every estimator on the $(X_k, Y_k)$ Weyl algebra (`minimax_estimator_lower`) — suffers worst-case error
$$
  \sup_{t\ge t_0,\,\psi\in\mathcal B_p(t, E)}\left|\widehat\theta_N(L(\psi))-\frac{1}{t^2}\right|
  \ge 4\sqrt{\frac{E}{W_N(p)}} .                                          \tag{8}
$$
*(Without the lower bound $t\ge t_0$, the supremum over all $t>0$ is infinite for any $E>0$, because squeezing cost depends only on $t_1/t_2$ as $t\to 0$ while $|t_1^{-2}-t_2^{-2}|\to\infty$.)* On $t\ge t_0$ for fixed $E>0$ and $N\ge N_0(E,t_0)$, upper bound (7) (leading constant $64e^{1/4}/\sqrt8\approx 29.06$) and lower bound (8) (constant $4$) match up to a universal constant factor across the entire propagating window $p\in[3,5)$, even though (7) uses a single fixed binary bit per mode (in $X_k$ only) while (8) permits arbitrary joint measurements on the $(X_k, Y_k)$ algebra.

## 3. Prior results and scope of the claim

* **Gowdy Fock uniqueness and adiabatic regularity:** [Corichi, Cortez and Mena Marugán (gr-qc/0603006)](https://arxiv.org/abs/gr-qc/0603006), [Cortez, Mena Marugán and Velhinho (gr-qc/0702117)](https://arxiv.org/abs/gr-qc/0702117), [Torre (gr-qc/0607084)](https://arxiv.org/abs/gr-qc/0607084), [Junker and Schrohe (math-ph/0109010)](https://arxiv.org/abs/math-ph/0109010), and [Gérard and Wrochna (1209.2604)](https://arxiv.org/abs/1209.2604) establish Fock uniqueness, measure equivalence, and general adiabatic/Hadamard regularity in curved spacetimes.
* **What is new here:** (a) the exact dynamical disjointness theorem $\mathcal D_p(s)\cap\mathcal D_p(t)=\emptyset$ at $p\ge5$ via the complex anisotropy ODE (3)–(4), completing the sharp phase boundaries $[3,5)$ of instantaneous-oscillator regularity in Gowdy; and (b) the matching finite-$N$ minimax rate $\Theta(\sqrt{E/W_N(p)})$ on the calibrated $(X_k, Y_k)$ algebra ($t\ge t_0$, $3\le p<5$), resolving the open finite-budget question of [AREA.md](AREA.md).
* **Limitations:** The upper bound uses exact probabilities $p_k$ (infinite-shot limit per harmonic); finite-shot sampling adds a binomial variance term $\sum w_k^2 p_k(1-p_k)/m_k$ that can be optimized jointly with $w_k$. The lower bound applies strictly to the calibrated sheared scaled algebra $(X_k, Y_k)$ of [AREA.md](AREA.md) ($Y_k = p_k/\sqrt{kt} + X_k/(2kt)$) and requires $t\ge t_0>0$; both raw variables $(q_k, p_k)$ and the unsheared scaled pair $(X_k, p_k/\sqrt{kt})$ break the squeezing indistinguishability (raw-variable chronometry is treated directly in [COSMOLOGY-CLOCK.md](COSMOLOGY-CLOCK.md) and [METRIC-ARROW.md](METRIC-ARROW.md)). In Lean, `minimax_cov_estimator_lower` takes the two trajectories `w₁, w₂ : Waves` and areas `t₁, t₂ ≥ t₀` with the specified slice covariances as inputs (existence of trajectories solving the linear moment ODE while conserving $PQ-R^2$ is standard, and $t_1,t_2\ge t_0$ exist once $8\sqrt{E/W_N(p)}<t_0^{-2}$) and derives the equality of the $N$-mode $(P,Q,R)$ covariance data and both budgets directly; extending from identical Gaussian covariances to identical full Weyl-algebra laws is standard and argued in prose. Priority assessment is bounded by the web and arXiv searches performed (not covered in `CONSENSUS.md`).

## 4. Verification map

| Result | Source |
|---|---|
| Two-way propagation for all $p<5$ (`Waves.conserved_subfive`) | [GowTimeLock.lean](ModularTime/GowTimeLock.lean) |
| Complex anisotropy ODE, monomial primitive, non-asymptotic $O(h^6)$ two-slice floor (`Moments.two_slice_floor`), and exact $p\ge5$ domain disjointness (`Waves.disjoint_five`) | [GowTimeLock.lean](ModularTime/GowTimeLock.lean) |
| First-order adiabatic momentum shear (`adShear`) exact cancellation of the $O(h^3)$ `R'` forcing (`adLoad_deriv`) and nonnegativity (`adExcess_nonneg`) | [GowAdiabatic.lean](ModularTime/GowAdiabatic.lean) |
| Optimal $k^{p-2}$ estimator, curvature bias bound, finite-$N$ upper bound (`budget_estimator_error`), exact excess link (`squeezeCost_eq_excess`), derived-equality $N$-mode $(X_k,Y_k)$ covariance lower bound (`minimax_cov_estimator_lower`, `minimax_squeezed_lower`, `minimax_estimator_lower`), and two-sided weight rates (`signalWeight_three_ge_log`, `signalWeight_three_le_log`, `signalWeight_four_eq`, `signalWeight_poly_bounds`) | [GowMinimax.lean](ModularTime/GowMinimax.lean) |
| 50-digit exact Bessel check of $p=5$ floor (generic + $\pi$-resonant), log-log slope `-8.000` for 1st-order adiabatic shear across 3 initial states, and minimax rates across $p\in\{3.0,3.5,4.0,4.5\}$ | [area_phase.py](verification/area_phase.py) |

[Other gravitational clocks](README.md) · [Verification scope](VERIFICATION.md)
