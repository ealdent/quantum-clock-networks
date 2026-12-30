# The exact $[3, 5)$ regularity window and minimax area resolution in quantum Gowdy gravity

**Both endpoints of the instantaneous-oscillator regularity window in polarized vacuum $T^3$ Gowdy gravity are sharp.** [AREA.md](AREA.md) established that area inference from the fixed binary cosine test succeeds if and only if the weighted excitation sum $\sum_{k\ge1}k^p e_k(t)$ converges with $p\ge3$, while noting that propagation held below $p=5$ and leaving the finite-budget statistical problem open.

Here we close **both** halves of the phase diagram:

1. **Exact dynamical ceiling / time-locking at $p=5$:** The domain $\mathcal D_p(s)=\{\psi:\sum_{k\ge1}k^p e_k(s)<\infty\}$ is dynamically invariant ($\mathcal D_p(s)=\mathcal D_p(t)$) for **every** $p<5$, and **pairwise disjoint** ($\mathcal D_p(s)\cap\mathcal D_p(t)=\emptyset$ for every $s\ne t$) for **every** $p\ge5$. No physical state — pure, mixed, entangled, or non-Gaussian — can be $k^5$-regular relative to the instantaneous oscillator at two distinct cosmic areas.
2. **Exact finite-$N$ minimax area-recovery rate for $p\in[3,5)$:** Imposing an explicit numerical budget $\sum_{k=1}^N k^p e_k(t)\le E$ resolves the nowhere-continuity obstruction of [AREA.md](AREA.md) with matching upper and lower bounds:
$$
  \epsilon_N^*(p,E) = \Theta\!\left(\sqrt{\frac{E}{W_N(p)}}\right),
  \qquad W_N(p):=\sum_{k=1}^N k^{p-4},                                    \tag{1}
$$
giving a **logarithmically slow** critical rate $\Theta(\sqrt{E/\ln N})$ at $p=3$ and a **polynomial** rate $\Theta(\sqrt{E/N^{p-3}})$ for $3<p<5$ (including parametric $1/\sqrt{N}$ scaling at $p=4$).

| Exponent $p$ | Domain $\mathcal D_p(t)$ | Area identifiable? | Minimax error $\|\widehat{t^{-2}}_N-t^{-2}\|$ (budget $E$) | Distinguished slice? |
|---|---|---|---|---|
| $p<3$ | Time-independent | **No** | $\Theta(\sqrt{E})$ (no convergence) | No |
| $p=3$ | Time-independent | **Yes** (critical) | **$\Theta(\sqrt{E/\ln N})$** | No |
| $3<p<5$ | Time-independent | **Yes** (supercritical) | **$\Theta(\sqrt{E/N^{p-3}})$** | No |
| $p\ge5$ | **Pairwise disjoint** ($\mathcal D_p(s)\cap\mathcal D_p(t)=\emptyset$) | Yes (at its unique slice) | $\Theta(\sqrt{E/N^{p-3}})$ at $s$; **diverges** at $t\ne s$ | **Yes — unique $s$** |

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

**Why $p=5$ occurs physically (and how adiabatic order shifts it):** The $O(k^{-3})$ forcing in (3) is the exact mismatch between the 0th-order instantaneous oscillator ($b=0$) and the 1st-order adiabatic vacuum with momentum shear $b_k(z)=\frac12 r_k(z)\operatorname{correction}(h,z)=\frac{1}{8k^3z^3r_k(z)^2}$. In [GowAdiabatic.lean](ModularTime/GowAdiabatic.lean) (`adLoad_deriv`) we prove formally that adding this exact shear cancels the $O(h^3)$ $R'$ driving term in the sheared excess identically, leaving only a purely oscillatory $-W'R$ term plus $O(h^5)R, O(h^6)P$ corrections; independent exact-Bessel numerics in [area_phase.py](verification/area_phase.py) confirm both $k^6 e_k(t)\to\frac{1}{64}|e^{2ik(t-s)}/t^3-1/s^3|^2$ (ratio $1.000000$ at the $\pi$-resonance) and that the 1st-order sheared excess drops to $O(k^{-8})$, shifting the disjointness ceiling from $p=5$ to $p=7$.

## 2. Sharp finite-$N$ minimax area resolution for $p\in[3,5)$

Assume the unknown state at area $t>0$ satisfies the finite-$N$ numerical budget $\sum_{k=1}^N k^p e_k(t)\le E$ ($E\ge0$), and we observe the fixed binary cosine probabilities $f_n=p_{n+1}$ ($k=n+1$) obeying $(f_n-\operatorname{fringe}(\operatorname{base} t\,n))^2\le e_n(t)/8$ (`ModeState.response_bound`).

### Upper bound: budget-optimal $k^{p-2}$ estimator
Replace the fixed weight $k$ of [AREA.md](AREA.md) by the **budget-optimal weight** $w_k=k^{p-2}$ (`optSignal`):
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
* **Deterministic curvature bias:** elementary algebra (`exp_quad_upper`, `fringe_linear_error`, `reference_linear_error`, `mode_curvature_bias`) proves $|F(1/r_k(t))-p_0-\frac{e^{-1/4}}{64t^2}k^{-2}|\le \frac{1}{16 t^4 k^4}$, contributing at most $\frac{1}{16 t^4}\frac{B_N(p)}{W_N(p)}$ with $B_N(p)=\sum_{k=1}^N k^{p-6}$ — which is bounded uniformly in $N$ throughout $p<5$, hence strictly subleading $O(1/W_N(p))\ll O(\sqrt{E/W_N(p)})$.

Converting $\widehat S_N$ to $\widehat{t^{-2}}_N=64e^{1/4}\widehat S_N$ gives:
$$
  \left|\widehat{t^{-2}}_N-\frac{1}{t^2}\right|
  \le \frac{64 e^{1/4}}{\sqrt8}\sqrt{\frac{E}{W_N(p)}}
      + \frac{4 e^{1/4}}{t^4}\,\frac{B_N(p)}{W_N(p)} .                    \tag{7}
$$
In particular, $W_N(3)\ge\ln(N+1)$ (`signalWeight_three_ge_log`) yields $O(\sqrt{E/\ln(N+1)})$ at $p=3$, while $W_N(4)=N$ (`signalWeight_four_eq`) yields the parametric rate $O(\sqrt{E/N})$ (whereas the fixed-$k$ estimator of [AREA.md](AREA.md) remains stuck at logarithmic speed even at $p=4$).

### Matching minimax lower bound: adversarial Gaussian squeezing
Fix any $N\ge1$, $p\in\mathbb R$, $E\ge0$, and any two positive areas $t_1,t_2$ satisfying
$$
  \left|\frac{1}{t_1^2}-\frac{1}{t_2^2}\right| = 8\sqrt{\frac{E}{W_N(p)}} .
$$
Take the instantaneous oscillator vacuum at $t_2$ (budget $0\le E$), and at $t_1$ squeeze modes $1\dots N$ to the **exact same** scaled covariance $\frac12\operatorname{diag}(1/r_k(t_2),r_k(t_2))$ (leaving modes $k>N$ in the $t_1$ vacuum). Both states have **identical probability distributions on every observable supported on modes $1\dots N$** — including arbitrary adaptive, entangled, or multi-copy measurements.

Modewise (`squeezeCost_le`),
$$
  e_k(t_1)=\frac{(r_k(t_1)-r_k(t_2))^2}{r_k(t_1)r_k(t_2)}
          \le \frac{1}{64 k^4}\left(\frac{1}{t_1^2}-\frac{1}{t_2^2}\right)^2,
$$
so the total weighted budget on modes $1\dots N$ obeys $\sum_{k=1}^N k^p e_k(t_1)\le \frac{W_N(p)}{64}(t_1^{-2}-t_2^{-2})^2=E$ (`prefix_squeeze_budget`). By the triangle inequality (`minimax_squeezed_lower`), **every** estimator $\widehat\theta_N$ of $t^{-2}$ using modes $1\dots N$ suffers worst-case error
$$
  \sup_{\psi\in\mathcal B_p(E)}\left|\widehat\theta_N(\psi)-\frac{1}{t^2}\right|
  \ge 4\sqrt{\frac{E}{W_N(p)}} .                                          \tag{8}
$$
Upper bound (7) (leading constant $64e^{1/4}/\sqrt8\approx 29.06$) and lower bound (8) (constant $4$) match up to a universal constant factor across the entire propagating window $p\in[3,5)$, even though (7) uses a single fixed binary bit per mode while (8) permits arbitrary joint quantum measurements.

## 3. Prior results and scope of the claim

* **Gowdy Fock uniqueness and adiabatic regularity:** [Corichi, Cortez and Mena Marugán (gr-qc/0603006)](https://arxiv.org/abs/gr-qc/0603006), [Cortez, Mena Marugán and Velhinho (gr-qc/0702117)](https://arxiv.org/abs/gr-qc/0702117), [Torre (gr-qc/0607084)](https://arxiv.org/abs/gr-qc/0607084), [Junker and Schrohe (math-ph/0109010)](https://arxiv.org/abs/math-ph/0109010), and [Gérard and Wrochna (1209.2604)](https://arxiv.org/abs/1209.2604) establish Fock uniqueness, measure equivalence, and general adiabatic/Hadamard regularity in curved spacetimes.
* **What is new here:** (a) the exact dynamical disjointness theorem $\mathcal D_p(s)\cap\mathcal D_p(t)=\emptyset$ at $p\ge5$ via the complex anisotropy ODE (3)–(4), completing the sharp phase boundaries $[3,5)$ of instantaneous-oscillator regularity in Gowdy; and (b) the matching finite-$N$ minimax rate $\Theta(\sqrt{E/W_N(p)})$ resolving the open finite-budget question of [AREA.md](AREA.md).
* **Limitations:** The upper bound uses exact probabilities $p_k$ (infinite-shot limit per harmonic); incorporating finite-shot sampling noise per harmonic would add an extra binomial variance term $\sum w_k^2 p_k(1-p_k)/m_k$ that can be optimized jointly with $w_k$. As in [AREA.md](AREA.md), the cosine effect uses calibrated scaled variables $X_k=\sqrt{kt}\,q_{\rm raw}$; raw-variable chronometry without scaled calibration is treated in [COSMOLOGY-CLOCK.md](COSMOLOGY-CLOCK.md) and [METRIC-ARROW.md](METRIC-ARROW.md).

## 4. Verification map

| Result | Source |
|---|---|
| Two-way propagation for all $p<5$ (`Waves.conserved_subfive`) | [GowTimeLock.lean](ModularTime/GowTimeLock.lean) |
| Complex anisotropy ODE, monomial primitive, non-asymptotic $O(h^6)$ two-slice floor, and exact $p\ge5$ domain disjointness (`Waves.disjoint_five`) | [GowTimeLock.lean](ModularTime/GowTimeLock.lean) |
| First-order adiabatic momentum shear (`adShear`) exact cancellation of the $O(h^3)$ `R'` forcing (`adLoad_deriv`) and nonnegativity (`adExcess_nonneg`) | [GowAdiabatic.lean](ModularTime/GowAdiabatic.lean) |
| Optimal $k^{p-2}$ estimator, curvature bias bound, finite-$N$ upper bound (`budget_estimator_error`), squeezed-state lower bound (`minimax_squeezed_lower`), and `W_N(3) ≥ log(N+1)`, `W_N(4) = N` | [GowMinimax.lean](ModularTime/GowMinimax.lean) |
| 50-digit exact Bessel check of $p=5$ floor (generic + $\pi$-resonant), 1st-order adiabatic shear lift to $p=7$, and minimax rates across $p\in\{3.0,3.5,4.0,4.5\}$ | [area_phase.py](verification/area_phase.py) |
