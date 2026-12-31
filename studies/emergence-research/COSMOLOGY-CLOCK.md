# Cosmological time and expansion from one raw massless quantum wave mode

**For a massless, minimally coupled scalar field (or tensor gravitational-wave polarization) in any spatially flat FLRW cosmology — and in polarized vacuum $T^3$ Gowdy gravity — a single finite wave mode suffices.** Record the real symmetrized two-point correlation function (or connected covariance) of one raw field mode $q_k$ at nearby event marks $u$ distorted by an unknown nonlinear $C^3$ clock. With unknown constant detector gain, unknown cosmic expansion history, and **any** unknown pure or mixed quantum state with finite second moments, a $2\times2$ Gram inversion recovers the exact conformal lapse $|d\eta/du|$ and the exact expansion rate $\dot a(u)/a(u) = \frac{d}{du}\ln a$ signed **relative to the ordering of the event mark $u$** — tracking expansion, contraction, and nonsingular bounces ($\dot a=0$) smoothly. (For a massive or non-minimally coupled mode with unknown potential $\Omega_k(\eta)=k^2+V(\eta)$, two distinct wavenumbers $k\ne l$ recover $|d\eta/du|$, $\dot a/a$, and $V(\eta)$ simultaneously.)

The reason no quantum state can defeat the inversion is the **Heisenberg uncertainty principle**. Whereas a classical trajectory can momentarily have $(q,\dot q)$ collinear and collapse the $2\times2$ determinant to zero, the canonical commutator $[q,p]=i$ imposes a universal positive determinant floor $\det G_2 \ge g_k^4 v^2/(4M^2) > 0$ on every normalized pure or mixed state, including the vacuum. That floor guarantees rank 2 and yields an explicit quantitative noise-stability bound on $(\alpha,\beta,|v|)$ (and, with an additional derivative-error bound on $\dot\beta$, on $\dot a/a$).

Compared with [the finite-harmonic energy-integral clock](CLOCK-GEOMETRY.md) — which uses composite quadratic energy integrals $\int H_k\,dz$ on uncentered pure Schwartz states in polarized Gowdy (two harmonics at $C^4$, or one harmonic at $C^6$ via a $3\times3$ Gram system) — working instead with linear field two-point correlators $W_k(x,y)$ uses a different observable class that requires only one massless harmonic at $C^3$ (two for arbitrary $V(\eta)$), a $2\times2$ Gram system, and arbitrary pure or mixed states (centered or uncentered), while generalizing directly to flat FLRW cosmologies $a(\eta)$.

## 1. Unified canonical model and reparameterized ODE

Let $\eta$ be conformal (or areal) time and let $M(\eta)>0$ be the geometric kinetic inertia of a real mode pair $(q,p)$ with dispersion $\Omega_k(\eta)$:
$$
  q'(\eta)=\frac{p(\eta)}{M(\eta)},\qquad
  p'(\eta)=-M(\eta)\,\Omega_k(\eta)\,q(\eta),
  \qquad [q,p]=i .                                                       \tag{1}
$$
This single canonical system covers:
* **Polarized vacuum $T^3$ Gowdy gravity:** $\eta=t>0$ (orbit area), $M(t)=t$, $\Omega_k=k^2$.
* **3+1D spatially flat FLRW cosmology** ($ds^2=a(\eta)^2(-d\eta^2+d\mathbf{x}^2)$): minimally coupled scalar or tensor gravitational-wave polarizations have $M(\eta)=a(\eta)^2$, $\Omega_k(\eta)=k^2+V(\eta)$ with $V(\eta)=0$ for massless minimally coupled modes and $V(\eta)=m^2a(\eta)^2+\xi R(\eta)a(\eta)^2$ in general.
* **$(d+1)$-dimensional flat FLRW:** $M(\eta)=a(\eta)^{d-1}$.

Eliminating $p$ gives $q''(\eta)+(M'/M)q'(\eta)+\Omega_k(\eta)q(\eta)=0$ (`canonical_second_order`). Now observe events at marks $u$ related to $\eta$ by an unknown $C^3$ chart $u\mapsto\eta(u)$ with nonzero rate $v(u)=\dot\eta(u)\ne0$ (either sign allowed), chart acceleration $n(u)=\dot v(u)/v(u)$, and signed logarithmic inertia rate $\mu(u)=\dot M(u)/M(u)=v(u)M'(\eta(u))/M(\eta(u))$. Chain differentiation (`reparam_ode`, `reparam_first_deriv`) yields
$$
  \ddot F(u)=\alpha(u)\,\dot F(u)+\beta_k(u)\,F(u),\qquad
  \alpha(u)=n(u)-\mu(u),\qquad \beta_k(u)=-v(u)^2\Omega_k(\eta(u)).     \tag{2}
$$
Equation (2) is linear and homogeneous, so it holds identically for:
1. any pure state vector trajectory $F(u)=g_k q_k(\eta(u))\psi$,
2. any **centered** trajectory $F(u)=g_k(q_k(\eta(u))-\langle q_k(\eta(u))\rangle_\psi)\psi$ (`centered_im_inner`),
3. any translation-invariant cosine+sine direct sum (`ensemble_det_ge_im_sq`, `ensemble_gram_recover` with weights $w=(1,1)$, surviving the Gowdy residual $S^1$ translation constraint), and
4. any **mixed state** with finite second moments (density operator with countable spectral decomposition $\rho=\sum_{j=0}^\infty w_j|\psi_j\rangle\langle\psi_j|$, $w_j\ge0$, $\sum_j w_j=1$ — covering both finite ensembles via `ensemble_det_ge_im_sq`, `ensemble_gram_recover` and infinite-level mixtures such as thermal Gibbs states via `tsum_det_ge_im_sq`, `tsum_gram_recover`, as well as directly via any Hilbert-space purification $\Psi\in\mathcal H\otimes\mathcal H$ since `gram_heisenberg` and `gram_recover` are polymorphic over arbitrary complex inner-product spaces).

## 2. The Heisenberg determinant floor and $2\times2$ Gram inversion

The observable data are the real symmetric two-point correlation function (or connected covariance)
$$
  W_k(x,y)=\operatorname{Re}\langle F(x),F(y)\rangle
          =\frac{g_k^2}{2}\operatorname{Tr}\!\left(\rho\,\{\tilde q_k(x),\tilde q_k(y)\}\right)
$$
at nearby marks $(x,y)$ near $u$. Its local partial derivatives at $(u,u)$ (`correlator_gram_derivs`) form the Gram entries
$$
  G_{ij}=\left.\partial_x^i\partial_y^j W_k(x,y)\right|_{x=y=u}
        =\operatorname{Re}\langle F^{(i)}(u),F^{(j)}(u)\rangle,
  \qquad 0\le i,j\le 2.
$$
By Cauchy–Schwarz (`det_ge_im_sq`, `ensemble_det_ge_im_sq` for finite mixtures/direct sums, and `tsum_det_ge_im_sq` for countable/infinite mixed states),
$$
  \det G_2 := G_{00}G_{11}-G_{01}^2
            \ge \left(\sum_j w_j\operatorname{Im}\langle F_j,\dot F_j\rangle\right)^2 .
$$
Because $\dot F_j(u)=\frac{g_k v(u)}{M(\eta(u))}\tilde p_k(\eta(u))\psi_j$ and the weak canonical commutator gives $\operatorname{Im}\langle\tilde q_k\psi_j,\tilde p_k\psi_j\rangle=\frac12\|\psi_j\|^2$ (invariant under subtracting real expectations by `centered_im_inner`), we obtain the **Heisenberg Gram floor** (`gram_heisenberg`, `ensemble_det_ge_im_sq`, `tsum_det_ge_im_sq`):
$$
  \det G_2 \ge g_k^4\,\frac{v(u)^2}{4 M(\eta(u))^2} > 0
  \qquad (\text{or } g_k^4\,\frac{v(u)^2}{M(\eta(u))^2}\text{ for a cosine+sine pair}). \tag{3}
$$
Pure Gaussian states (vacuum or arbitrarily squeezed) saturate $\det G_2 / \Delta_{\rm Heis} = 1$ identically, while mixed thermal states sit strictly above $1$.

Since $\det G_2>0$, Cramer's rule (`gram_recover`, `ensemble_gram_recover`, `tsum_gram_recover`) uniquely extracts $(\beta_k,\alpha)$ at every mark $u$:
$$
  \beta_k(u)=\frac{G_{11}G_{02}-G_{01}G_{12}}{G_{00}G_{11}-G_{01}^2},\qquad
  \alpha(u)=\frac{G_{00}G_{12}-G_{01}G_{02}}{G_{00}G_{11}-G_{01}^2}.      \tag{4}
$$
Both the unknown gain $g_k^2$ (`gain_invariant`) and the unknown quantum state $\rho$ cancel identically.

## 3. Exact recovery theorems

### A. Single massless, minimally coupled mode ($\Omega_k=k^2$)
Differentiating $\beta_k(u)=-k^2v(u)^2$ once gives $\dot\beta_k(u)=2n(u)\beta_k(u)$ (`beta_deriv`), yielding exact local recovery from **one** wavenumber $k$ (`single_lapse`, `single_accel`, `single_inertia_rate`, `flrw_expansion_rate`):
$$
  \boxed{\quad
  \left|\frac{d\eta}{du}\right|=\frac{\sqrt{-\beta_k(u)}}{k},\qquad
  \frac{\ddot\eta(u)}{\dot\eta(u)}=\frac{\dot\beta_k(u)}{2\beta_k(u)},\qquad
  \frac{\dot M(u)}{M(u)}=\frac{\dot\beta_k(u)}{2\beta_k(u)}-\alpha(u).
  \quad}                                                                 \tag{5}
$$
* **3+1D flat FLRW ($M=a^2$):** $\displaystyle\frac{\dot a(u)}{a(u)}=\frac{\dot\beta_k(u)}{4\beta_k(u)}-\frac{\alpha(u)}{2}$. Here the sign of $\dot a/a$ is **relative to increasing mark $u$** (reversing $u\mapsto -u$ negates $\dot a/a$ since only $|d\eta/du|$ is determined by $W_k$). Both $\ddot\eta/\dot\eta$ and $\dot a/a$ are completely independent of $k$: even if the spatial wavenumber $k$ is unknown, one massless mode recovers conformal time $\eta(u)$ up to an affine transformation and $a(u)$ up to an overall normalization, including expansion, contraction, and nonsingular bounces ($\dot a=0$).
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

Suppose the measured Gram entries $\tilde G_{ij}$ satisfy $|\tilde G_{ij}-G_{ij}|\le\delta$ with $\max(|G_{00}|,|G_{01}|,|G_{11}|)\le M_G$ and $(4M_G+2\delta)\delta < \Delta := \det G_2$. Then (`det_perturb`, `cramer_stability`, and — provided $\tilde\beta \le 0$ — `lapse_stability`):
$$
  \max\bigl(|\tilde\beta-\beta|,\,|\tilde\alpha-\alpha|\bigr)
  \le \frac{2(M_G+\delta)(1+|\alpha|+|\beta|)}{\Delta-(4M_G+2\delta)\delta}\,\delta,
  \qquad
  \left|\frac{\sqrt{-\tilde\beta}}{k}-\frac{\sqrt{-\beta}}{k}\right|
  \le \frac{|\tilde\beta-\beta|}{k\sqrt{-\beta}}\quad (\tilde\beta\le 0). \tag{7}
$$
Because $\Delta\ge \Delta_{\rm Heis}=g_k^4 v^2/(4M^2)>0$, the denominator in (7) has a strictly positive quantum lower bound on every state. Thus quantum uncertainty prevents the rank-collapse singularity that afflicts classical single-mode trajectories.

Bounding the expansion rate $\dot a/a = \dot\beta/(4\beta)-\alpha/2$ additionally requires controlling the **derivative error** $|\dot{\tilde\beta}-\dot\beta|$ (small pointwise noise in $\beta$ does not by itself bound $\dot\beta$). Given $\tilde\beta<0$, $\beta<0$, and an explicit derivative error $|\dot{\tilde\beta}-\dot\beta|$, we obtain (`expansion_rate_stability`):
$$
  \left|\left(\frac{\dot{\tilde\beta}}{4\tilde\beta}-\frac{\tilde\alpha}{2}\right)
       -\left(\frac{\dot\beta}{4\beta}-\frac{\alpha}{2}\right)\right|
  \le \frac{|\dot{\tilde\beta}-\dot\beta|}{4|\tilde\beta|}
      + \frac{|\dot\beta|\,|\tilde\beta-\beta|}{4|\tilde\beta|\,|\beta|}
      + \frac{|\tilde\alpha-\alpha|}{2} .                                \tag{8}
$$

## 5. Prior results and scope of the claim

* **UV Hadamard metric reconstruction:** [Saravani, Aslanbeigi and Kempf (arXiv:1510.02725, Phys. Rev. D)](https://arxiv.org/abs/1510.02725), [Kempf (arXiv:2110.08278)](https://arxiv.org/abs/2110.08278), and [Perche and Martín-Martínez (arXiv:2111.12724)](https://arxiv.org/abs/2111.12724) reconstruct the spacetime metric tensor from the **short-distance UV singularity** of the full-field two-point Wightman function (requiring Hadamard states and arbitrarily high-frequency resolution). Here no UV limit and no Hadamard condition are used: a single finite wavenumber $k$ suffices in any finite-second-moment state for massless minimally coupled modes (two wavenumbers for arbitrary unknown $V(\eta)$).
* **Asymptotic / holographic inverse problems:** [Ageeva and Stepanov (arXiv:2612.00124)](https://arxiv.org/abs/2612.00124) study reconstructing cosmological expansion histories from asymptotic particle-production spectra, which is phase-blind and non-unique up to KdV isospectral deformations. ["Can one hear the shape of a wormhole?" (arXiv:2207.02225)](https://arxiv.org/abs/2207.02225) reconstructs Euclidean/FLRW scale factors from boundary CFT spectral poles across two masses via inverse Sturm–Liouville theory. Here local two-time correlations at finite $k$ determine $|d\eta/du|$ and $\dot a/a$ locally without scattering-phase ambiguity.
* **Comparison with [CLOCK-GEOMETRY.md](CLOCK-GEOMETRY.md) and [PULSE.md](PULSE.md):** The energy-integral clock in [CLOCK-GEOMETRY.md](CLOCK-GEOMETRY.md) recovers $(t, dt/du, t''/t')$ in polarized Gowdy from uncentered second moments of $\int H_k\,dz$ using two harmonics at $C^4$ (or one at $C^6$); we formalized its algebraic core (`su11_rank_nonzero`, `energy_two_harmonic`, `energy_one_harmonic`) in [CosmoEnergyClock.lean](ModularTime/CosmoEnergyClock.lean) and verified it numerically alongside the linear theorem in [cosmology_clock.py](verification/cosmology_clock.py). [PULSE.md](PULSE.md) uses active controlled shear pulses on raw Gowdy modes and cancels arbitrary drifting pointwise gains (with two harmonics or a moving pulse), whereas the protocol here is purely passive on $W_k(x,y)$ with constant detector gain and extends directly to spatially flat FLRW cosmologies.
* **Limitations:** Like all local inverse theorems, this result is conditional on access to two-event correlation statistics $W_k(x,y)$ and their local derivatives (up to order 3 in $u$) on a spatially homogeneous mode $k$; recovering $\dot a/a$ in the presence of noise additionally requires stable numerical differentiation of $\beta_k(u)$. Constructing physical triggers and bulk couplings inside an unreduced diffeomorphism-invariant quantum constraint remains open. Priority assessment is bounded by the web and arXiv searches performed (not covered in `CONSENSUS.md`).

## 6. Verification map

| Result | Source |
|---|---|
| Canonical 2nd-order ODE, nonlinear clock reparameterization, Heisenberg Gram floor, Cramer recovery, gain invariance, centering invariance (`centered_im_inner`), finite & countable/infinite mixed-state ensemble floor and recovery (`ensemble_det_ge_im_sq`, `ensemble_gram_recover`, `tsum_det_ge_im_sq`, `tsum_gram_recover`), repeated partial-derivative correlator-to-Gram link (`correlator_gram_derivs`) | [CosmoClock.lean](ModularTime/CosmoClock.lean) |
| Single-mode massless FLRW/Gowdy recovery, two-mode unknown potential `V`, increment-only ODE & Heisenberg floor | [CosmoRecovery.lean](ModularTime/CosmoRecovery.lean) |
| Explicit determinant perturbation, Cramer/lapse stability bounds (`det_perturb`, `cramer_stability`, `lapse_stability`), and derivative-error expansion-rate stability (`expansion_rate_stability`) | [CosmoStability.lean](ModularTime/CosmoStability.lean) |
| Algebraic formalization of `CLOCK-GEOMETRY.md` (`su(1,1)` rank, Eqs. (3) and (6)) | [CosmoEnergyClock.lean](ModularTime/CosmoEnergyClock.lean) |
| 50-digit non-circular numerical check: Gowdy Bessel modes (vacuum/squeezed/thermal), flat 3+1D FLRW via direct 8th-order finite-difference differentiation of integrated $W_k(x,y)$ across radiation, de Sitter, bounce through $\dot a=0$, massive 2-mode, negative non-solution control, increment-only, all 32 Gram perturbation corners + `expansion_rate_stability`, and `CLOCK-GEOMETRY.md` Eqs. (3) & (6) | [cosmology_clock.py](verification/cosmology_clock.py) |

[Other gravitational clocks](README.md) · [Verification scope](VERIFICATION.md)
