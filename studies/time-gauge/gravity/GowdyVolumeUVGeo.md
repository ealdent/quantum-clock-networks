# Geometric volume resolution and calibration

For a fixed log area $b$ set $\alpha_b=e^{-b}/(16\pi)$. In the [regular chart](GowdyVolumeUVShear.md) prepare $p\otimes\Omega$, where $p$ is **any** normalized packet on the full signed scale momentum line. Let $Y$ have the scalar Fourier position law $|\mathcal Fp|^2\,dG$. Let $E$ be an independent unit-rate exponential variable and let $\gamma$ be Euler's constant.

[`geoLaw_vacuum`](GowdyVolumeUVGeoVac.lean) proves equality of Borel probability measures
$$
 G_{\rm geom}\ \overset{\rm law}{=}\ Y+\alpha_b(\log E+\gamma).
$$
The second term is a reflected centered Gumbel random variable. This is a representation of the outcome probabilities. No classical source of random error has been postulated. The observable on the left is the original geometric mean of log volume density, transported with the change of chart. [`geoLaw_cdf`](GowdyVolumeUVGeoVac.lean) checks that its half-line probabilities are exactly the previous `geo` detector.

## How the radiation contributes

In the regular picture the exponential of the geometric observable acts by a momentum shift together with a radiation unitary. [The characteristic function](GowdyVolumeUVGeoLaw.lean) for a product $p\otimes v$ is
$$
 \widehat{\mu}_{p}(t)\,\langle v,\mathrm{chart}(-t,b)v\rangle .
$$
Here $\widehat{\mu}_p$ is the characteristic function of $Y$. The minus sign follows from the Fourier convention and the use of the inverse chart on the wave function. On the radiation vacuum each frequency $\nu\ge1$ contributes $e^{i\alpha_b t/\nu}/(1+i\alpha_b t/\nu)$. The [product limit](GowdyVolumeUVGammaProd.lean) is
$$
 e^{i\gamma\alpha_b t}\Gamma(1+i\alpha_b t).
$$
[The Gamma integral](GowdyVolumeUVGumbel.lean) gives the same characteristic function for the [stated noise law](GowdyVolumeUVGumbelBase.lean). In particular the sign fixes the asymmetry of its tails. The cumulative probability of the added term at $c$ is $1-\exp[-\exp(c/\alpha_b-\gamma)]$.

A related centered product occurs for periodic Gaussian $1/f$ roughness in [Antal et al., equations 13–14](https://arxiv.org/pdf/cond-mat/0105599#page=2) [[1]](https://consensus.app/papers/noise-and-extreme-value-statistics/w:26c70598-0ea8-41da-9ac9-9cf830748c4b/?utm_source=chatgpt). Here the product comes from the quantum canonical shear, with scale and sign fixed by the gravitational variables.

## What an observer can infer

* **Finite resolution.** On any interval of length $d$, the [probability](GowdyVolumeUVGeoWindow.lean) is at most $d/(e\alpha_b)$. This follows from the [maximum of the noise density](GowdyVolumeUVConcentrationBase.lean). The linear coefficient is [optimal even over normalized physical packets](GowdyVolumeUVNoiseOpt.lean). Packets concentrating at a point in the Fourier coordinate approach the underlying density bound. There is no claim that the linear estimate is the exact optimum at a prescribed nonzero width.
* **Excitations cost probability.** For any normalized state of this sector, including entangled states, let $P_{\rm out}$ be the probability of radiation outside the regular vacuum at this reading. [`volume_excitation`](GowdyVolumeUVGeoTrade.lean) gives
$$
 \Pr(G_{\rm geom}\in[l,u])\le P_{\rm out}+
 \sqrt{\frac{u-l}{e\alpha_b}}.
$$
  The bound comes from the norm of the product of the two projections. They need not commute. The two probabilities concern separate measurements on equally prepared states.
* **Known preparation.** If exactly the same nonzero $p$ and the regular vacuum are prepared at different readings, the full distributions distinguish the readings. In fact a sufficiently small nonzero Fourier frequency suffices. The [modulus of the radiation factor decreases strictly with its scale](GowdyVolumeUVNoiseStrict.lean). At known area, the noise factor is nowhere zero, so equality of two measured laws is equivalent to equality of the two scalar position laws. This is uniqueness with exact data, without a stability estimate.
* **Unknown preparation.** At any two log areas $a,b$ there are normalized regular-vacuum packets with identical full geometric distributions. Prepare the scalar position law at $a$ to be the noise law for $b$ and conversely. The [square-root density construction](GowdyVolumeUVNoisePacket.lean) produces actual packets, and convolution commutes. [`geo_area_iff` and `geo_ambiguous`](GowdyVolumeUVGeoArea.lean) give both statements.

These are preparation comparisons. They do not require the later state to be the evolution of the earlier one. The [three coincidences along a single strong history](GowdyVolumeUVRow.md) concern one threshold probability. The question of what can identify area within one evolving state needs its own test.
