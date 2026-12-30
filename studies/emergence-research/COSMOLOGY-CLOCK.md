# Cosmological time and expansion from one raw quantum wave mode

**In any spatially flat FLRW cosmology — and in polarized vacuum $T^3$ Gowdy gravity — a single finite wave mode suffices.** Record the real symmetrized two-point correlation function (or connected covariance) of one raw field mode $q_k$ at nearby event marks $u$ distorted by an unknown nonlinear $C^3$ clock. With unknown constant detector gain, unknown cosmic expansion history, and **any** unknown pure or mixed quantum state, a $2\times2$ Gram inversion recovers the exact conformal lapse $|d\eta/du|$ and the exact **signed** cosmic expansion rate $\dot a(u)/a(u)$ — tracking expansion, contraction, and nonsingular bounces ($\dot a=0$) smoothly.

The reason no quantum state can defeat the inversion is the **Heisenberg uncertainty principle**. Whereas a classical trajectory can momentarily have $(q,\dot q)$ collinear and collapse the $2\times2$ determinant to zero, the canonical commutator $[q,p]=i$ imposes a universal positive determinant floor $\det G_2 \ge g_k^4 v^2/(4M^2) > 0$ on every normalized pure or mixed state, including the vacuum. That floor both guarantees rank 2 and yields an explicit quantitative noise-stability bound.

Compared with [the finite-harmonic energy-integral clock](CLOCK-GEOMETRY.md), moving from composite energy integrals $\int H_k\,dz$ to the linear field correlator strictly lowers every operational requirement: from two harmonics to **one**, from $C^4$ (8th mixed derivative) to **$C^3$**, from a $3\times3$ Gram system to **$2\times2$**, and from uncentered pure Schwartz states to **every pure or mixed state, centered or uncentered** — while generalizing from Gowdy to arbitrary flat cosmologies $a(\eta)$.

## 1. Unified canonical model and reparameterized ODE

Let $\eta$ be conformal (or areal) time and let $M(\eta)>0$ be the geometric kinetic inertia of a real mode pair $(q,p)$ with dispersion $\Omega_k(\eta)$:
$$
  q'(\eta)=\frac{p(\eta)}{M(\eta)},\qquad
  p'(\eta)=-M(\eta)\,\Omega_k(\eta)\,q(\eta),
  \qquad [q,p]=i .                                                       \tag{1}
$$
This single canonical system covers:
* **Polarized vacuum $T^3$ Gowdy gravity:** $\eta=t>0$ (orbit area), $M(t)=t$, $\Omega_k=k^2$.
* **3+1D spatially flat FLRW cosmology** ($ds^2=a(\eta)^2(-d\eta^2+d\mathbf{x}^2)$): minimally coupled scalar or tensor gravitational-wave polarizations have $M(\eta)=a(\eta)^2$, $\Omega_k(\eta)=k^2+V(\eta)$ with $V(\eta)=m^2a(\eta)^2+\xi R(\eta)a(\eta)^2$.
* **$(d+1)$-dimensional flat FLRW:** $M(\eta)=a(\eta)^{d-1}$.

Eliminating $p$ gives $q''(\eta)+(M'/M)q'(\eta)+\Omega_k(\eta)q(\eta)=0$ (`canonical_second_order`). Now observe events at marks $u$ related to $\eta$ by an unknown $C^3$ chart $u\mapsto\eta(u)$ with nonzero rate $v(u)=\dot\eta(u)\ne0$ (either sign allowed), chart acceleration $n(u)=\dot v(u)/v(u)$, and signed logarithmic inertia rate $\mu(u)=\dot M(u)/M(u)=v(u)M'(\eta(u))/M(\eta(u))$. Chain differentiation (`reparam_ode`) yields
$$
  \ddot F(u)=\alpha(u)\,\dot F(u)+\beta_k(u)\,F(u),\qquad
  \alpha(u)=n(u)-\mu(u),\qquad \beta_k(u)=-v(u)^2\Omega_k(\eta(u)).     \tag{2}
$$
Equation (2) is linear and homogeneous, so it holds identically for:
1. any pure state vector trajectory $F(u)=g_k q_k(\eta(u))\psi$,
2. any **centered** trajectory $F(u)=g_k(q_k(\eta(u))-\langle q_k(\eta(u))\rangle_\psi)\psi$,
3. any translation-invariant cosine+sine direct sum $F(u)=g_k(q_{k,c}\psi\oplus q_{k,s}\psi)$ (which survives the Gowdy residual $S^1$ translation constraint), and
4. any **mixed state** $\rho=\sum_j w_j|\psi_j\rangle\langle\psi_j|$ via its purification $F(u)=\sum_j\sqrt{w_j}\,g_k(q_k(\eta(u))-\operatorname{Tr}(\rho q_k))\psi_j\otimes e_j$ in $\mathcal H\otimes\mathcal H$.

## 2. The Heisenberg determinant floor and $2\times2$ Gram inversion

The observable data are the real symmetric two-point correlation function (or connected covariance)
$$
  W_k(x,y)=\operatorname{Re}\langle F(x),F(y)\rangle
          =\frac{g_k^2}{2}\operatorname{Tr}\!\left(\rho\,\{\tilde q_k(x),\tilde q_k(y)\}\right)
$$
at nearby marks $(x,y)$ near $u$. Its local derivatives form the Gram entries
$$
  G_{ij}=\left.\partial_x^i\partial_y^j W_k(x,y)\right|_{x=y=u}
        =\operatorname{Re}\langle F^{(i)}(u),F^{(j)}(u)\rangle,
  \qquad 0\le i,j\le 2.
$$
By Cauchy–Schwarz (`det_ge_im_sq`),
$$
  \det G_2 := G_{00}G_{11}-G_{01}^2
            = \|F\|^2\|\dot F\|^2 - (\operatorname{Re}\langle F,\dot F\rangle)^2
            \ge (\operatorname{Im}\langle F,\dot F\rangle)^2 .
$$
Because $\dot F(u)=\frac{g_k v(u)}{M(\eta(u))}\tilde p_k(\eta(u))\psi$ and the weak canonical commutator gives $\operatorname{Im}\langle\tilde q_k\psi,\tilde p_k\psi\rangle=\frac12\|\psi\|^2$ (for both uncentered and centered operators, and with $\|\Psi\|^2=\operatorname{Tr}\rho=1$ for every mixed-state purification), we obtain the **Heisenberg Gram floor** (`gram_heisenberg`):
$$
  \det G_2 \ge g_k^4\,\frac{v(u)^2}{4 M(\eta(u))^2} > 0
  \qquad (\text{or } g_k^4\,\frac{v(u)^2}{M(\eta(u))^2}\text{ for a cosine+sine pair}). \tag{3}
$$
In particular, pure Gaussian states (vacuum or arbitrarily squeezed) saturate $\det G_2 / \Delta_{\rm Heis} = 1$ identically, while mixed thermal states sit strictly above $1$.

Since $\det G_2>0$, Cramer's rule (`gram_recover`) uniquely extracts $(\beta_k,\alpha)$ at every mark $u$:
$$
  \beta_k(u)=\frac{G_{11}G_{02}-G_{01}G_{12}}{G_{00}G_{11}-G_{01}^2},\qquad
  \alpha(u)=\frac{G_{00}G_{12}-G_{01}G_{02}}{G_{00}G_{11}-G_{01}^2}.      \tag{4}
$$
Both the unknown gain $g_k^2$ (`gain_invariant`) and the unknown quantum state $\rho$ cancel identically.

## 3. Exact recovery theorems

### A. Single massless mode ($\Omega_k=k^2$)
Differentiating $\beta_k(u)=-k^2v(u)^2$ once gives $\dot\beta_k(u)=2n(u)\beta_k(u)$ (`beta_deriv`), yielding exact local recovery from **one** wavenumber $k$ (`single_lapse`, `single_accel`, `single_inertia_rate`, `flrw_expansion_rate`):
$$
  \boxed{\quad
  \left|\frac{d\eta}{du}\right|=\frac{\sqrt{-\beta_k(u)}}{k},\qquad
  \frac{\ddot\eta(u)}{\dot\eta(u)}=\frac{\dot\beta_k(u)}{2\beta_k(u)},\qquad
  \frac{\dot M(u)}{M(u)}=\frac{\dot\beta_k(u)}{2\beta_k(u)}-\alpha(u).
  \quad}                                                                 \tag{5}
$$
* **3+1D flat FLRW ($M=a^2$):** $\displaystyle\frac{\dot a(u)}{a(u)}=\frac{\dot\beta_k(u)}{4\beta_k(u)}-\frac{\alpha(u)}{2}$. Notably, **both $\ddot\eta/\dot\eta$ and $\dot a/a$ are completely independent of $k$**: even when the spatial wavenumber $k$ is unknown, one single wave mode recovers conformal time $\eta(u)$ up to an affine transformation and the entire scale factor $a(u)$ up to an overall normalization, including the exact sign of expansion, contraction, and nonsingular bounces ($\dot a=0$).
* **Polarized $T^3$ Gowdy ($M=t$, $\eta=t$, $\mu=r=\dot t/t$):** whenever $r(u)\ne0$ (`gowdy_single_mode`),
  $$
    t(u)=\frac{\sqrt{-\beta_k(u)}}{k\,|r(u)|},\qquad
    \frac{dt}{du}=t(u)\,r(u).
  $$

### B. Two modes with unknown mass or curvature potential ($\Omega_k=k^2+V(\eta)$)
If the mode obeys $\Omega_k(\eta)=k^2+V(\eta)$ with an arbitrary unknown potential $V(\eta)=m^2a^2+\xi Ra^2$, two distinct wavenumbers $k\ne l$ cancel $V$ (`two_mode_potential`):
$$
  \left|\frac{d\eta}{du}\right|=\sqrt{-\frac{\beta_k-\beta_l}{k^2-l^2}},\qquad
  \frac{\dot M}{M}=\frac{\dot\beta_k-\dot\beta_l}{2(\beta_k-\beta_l)}-\alpha_k,\qquad
  V(\eta(u))=\frac{\beta_l k^2-\beta_k l^2}{\beta_k-\beta_l},            \tag{6}
$$
with the exact consistency check $\alpha_k(u)=\alpha_l(u)$.

### C. Increment-only observations (unknown additive detector offset)
Suppose the detector only reports variances of **changes** between events, $D_k(x,y)=\|F_k(x)-F_k(y)\|^2$, so any constant offset $F_k\mapsto F_k+c$ is invisible. Setting $Y_k=\dot F_k$, eliminating $F_k$ from (2) with $\dot\beta_k=2n\beta_k$ gives a closed **second-order** ODE (`increment_ode`):
$$
  \ddot Y_k = A\,\dot Y_k + B_k\,Y_k,\qquad
  A=\alpha+2n=3n-\mu,\qquad B_k=\dot\alpha-2n\alpha-k^2v^2 .
$$
The $2\times2$ increment Gram matrix $H_{ij}=-\frac12\partial_x^i\partial_y^j D_k(x,y)|_{x=y=u}$ ($1\le i,j\le2$) inherits the Heisenberg floor (`increment_heisenberg`):
$$
  \det H_2 \ge \beta_k^2\,(\operatorname{Im}\langle F_k,\dot F_k\rangle)^2
           \ge g_k^4\,\frac{k^4 v^6}{4M^2} > 0 .
$$
Two harmonics $k\ne l$ then recover $|v|=\sqrt{-(B_k-B_l)/(k^2-l^2)}$, $n=(\dot B_k-\dot B_l)/(2(B_k-B_l))$, and $\mu=3n-A$ (`increment_two_mode`).

## 4. Quantitative stability stabilized by the Heisenberg floor

Suppose the measured Gram entries $\tilde G_{ij}$ satisfy $|\tilde G_{ij}-G_{ij}|\le\delta$ with $\max(|G_{00}|,|G_{01}|,|G_{11}|)\le M_G$ and $(4M_G+2\delta)\delta < \Delta := \det G_2$. Then (`det_perturb`, `cramer_stability`, `lapse_stability`):
$$
  \max\bigl(|\tilde\beta-\beta|,\,|\tilde\alpha-\alpha|\bigr)
  \le \frac{2(M_G+\delta)(1+|\alpha|+|\beta|)}{\Delta-(4M_G+2\delta)\delta}\,\delta,
  \qquad
  \left|\frac{\sqrt{-\tilde\beta}}{k}-\frac{\sqrt{-\beta}}{k}\right|
  \le \frac{|\tilde\beta-\beta|}{k\sqrt{-\beta}} .                       \tag{7}
$$
Because $\Delta\ge \Delta_{\rm Heis}=g_k^4 v^2/(4M^2)>0$, the denominator in (7) has a strictly positive quantum lower bound on every state. Thus quantum uncertainty plays a direct operational role: it prevents the rank-collapse singularity that afflicts classical single-mode trajectories.

## 5. Prior results and scope of the claim

* **UV Hadamard metric reconstruction:** [Saravani, Aslanbeigi and Kempf (arXiv:1506.01441 / 1510.02725)](https://arxiv.org/abs/1506.01441), [Kempf (arXiv:2110.08278)](https://arxiv.org/abs/2110.08278), and [Perche and Martín-Martínez (arXiv:2111.12724)](https://arxiv.org/abs/2111.12724) reconstruct the spacetime metric tensor from the **short-distance UV singularity** of the full-field two-point Wightman function (requiring Hadamard states and arbitrarily high-frequency resolution). Here no UV limit and no Hadamard condition are used: a single finite wavenumber $k$ suffices in any finite-second-moment state.
* **Asymptotic / holographic inverse problems:** [Ageeva and Stepanov (arXiv:2612.00124)](https://arxiv.org/abs/2612.00124) study reconstructing cosmological expansion histories from asymptotic particle-production spectra, which is phase-blind and non-unique up to KdV isospectral deformations. ["Can one hear the shape of a wormhole?" (arXiv:2207.02225)](https://arxiv.org/abs/2207.02225) reconstructs Euclidean/FLRW scale factors from boundary CFT spectral poles across two masses via inverse Sturm–Liouville theory. Here local two-time correlations at finite $k$ determine $|d\eta/du|$ and signed $\dot a/a$ locally without scattering-phase ambiguity.
* **Comparison with [CLOCK-GEOMETRY.md](CLOCK-GEOMETRY.md):** The energy-integral clock recovers $(t, dt/du, t''/t')$ in polarized Gowdy from uncentered second moments of $\int H_k\,dz$ using two harmonics at $C^4$ (or one at $C^6$). We also formalized its algebraic core (`su11_rank_nonzero`, `energy_two_harmonic`, `energy_one_harmonic`) in [CosmoEnergyClock.lean](ModularTime/CosmoEnergyClock.lean) and verified it numerically alongside the linear theorem in [cosmology_clock.py](verification/cosmology_clock.py). The linear correlator theorem reduces order, mode count, and state hypotheses strictly, and extends to arbitrary flat FLRW cosmologies.
* **Limitations:** Like all local inverse theorems, this result is conditional on access to two-event correlation statistics $W_k(x,y)$ and their local derivatives (up to order 3 in $u$) on a spatially homogeneous mode $k$. Constructing physical triggers and bulk couplings inside an unreduced diffeomorphism-invariant quantum constraint remains an open problem. Priority assessment is bounded by the web and arXiv searches performed.

## 6. Verification map

| Result | Source |
|---|---|
| Canonical 2nd-order ODE, nonlinear clock reparameterization, Heisenberg Gram floor, Cramer recovery, gain invariance | [CosmoClock.lean](ModularTime/CosmoClock.lean) |
| Single-mode FLRW/Gowdy recovery, two-mode unknown potential `V`, increment-only ODE & Heisenberg floor | [CosmoRecovery.lean](ModularTime/CosmoRecovery.lean) |
| Explicit determinant perturbation and Cramer/lapse stability bounds | [CosmoStability.lean](ModularTime/CosmoStability.lean) |
| Algebraic formalization of `CLOCK-GEOMETRY.md` (`su(1,1)` rank, Eqs. (3) and (6)) | [CosmoEnergyClock.lean](ModularTime/CosmoEnergyClock.lean) |
| 50-digit numerical check (Gowdy Bessel modes on vacuum/squeezed/thermal states, FLRW bounce through $\dot a=0$, massive 2-mode, increment-only, stability bound, `CLOCK-GEOMETRY.md`) | [cosmology_clock.py](verification/cosmology_clock.py) |
