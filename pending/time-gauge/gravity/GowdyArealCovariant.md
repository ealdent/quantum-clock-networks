# A clock for the entire positive orbit-area range

[The finite mean detector](GowdyArealReadout.md) has an observation window. A different measurement, conjugate to the positive homogeneous energy, removes the restriction. The result uses the [polarized vacuum Hilbert space](GowdyArealHilbert.md), a marked torus, fixed orientation $\epsilon$ and a known reference log area $a$. No numerical scale or radiation vacuum is prescribed.

## The measurement

Write $M=2\pi e^\ell$. At each quantum log scale $\ell$, resolve momentum by sign $\sigma=\pm1$ and change from $p$ to $k=p^2/(2M)$, the homogeneous energy for log-area translations up to orientation. For $k>0$ set

$$
Y_\sigma(\ell,k)=\sqrt{\frac{M}{\sqrt{2Mk}}}\,X(\ell,\sigma\sqrt{2Mk}).
$$

Use zero extension for $k\le 0$. The Jacobian, treatment of null sets, inverse and strong dependence on positive mass are in [Energy](GowdyArealEnergy.lean). [Channels](GowdyArealCovariantChannels.lean) proves preservation of the inner product after summing both signs, reconstruction and surjectivity onto pairs with positive support. The sign of momentum differs from the chosen orientation of the geometry.

Apply the inverse Fourier transform in $k$ separately to get $Z_\sigma(\ell,q)$. For a Borel set $S$, sum the squared norms in $S$ over both signs and integrate over scale. [POVM](GowdyArealCovariantPOVM.lean) proves that these are expectations of positive operators with identity total effect and strong countable additivity. [History](GowdyArealCovariantHistory.lean) places the effects in the group-averaged theory and proves invariance under endpoint phases depending on scale.

## The theorem

[Law](GowdyArealCovariantLaw.lean) proves the exact translation rule at every pair $a,b\in\mathbb R$,

$$Z_{\sigma,b}(\ell,q)=V_\epsilon(e^{a-\ell},e^{b-\ell}) Z_{\sigma,a}(\ell,q-\epsilon(b-a)).$$

The equality is almost everywhere for each pair of readings. The radiation unitary cancels in the probability. Unlike the ordinary position distribution, the clock distribution does not spread.

[Clock](GowdyArealCovariantClock.lean), `global_clock`, proves that for every $\delta,\eta>0$ there is a **single** normalized pulse $f$ of finite bandwidth $[0,K]$ with the following property. Choose any unit scale and radiation state $w(\ell)$, prepare $Y_+=f(k)w(\ell)$ and $Y_-=0$, and estimate $b$ by $\hat b=a+\epsilon q$. Then

$$\Pr(|\hat b-b|\ge\delta)<\eta$$

for **all** log areas $a,b$ and both orientations with the corresponding calibration. This is uniform in the scale and radiation state. It is an existence theorem for $K$. It neither bounds total gravitational energy nor makes the real-valued output alphabet finite. The proof takes the Fourier transform of a localized packet, cuts off its tails and translates the band into positive energy. The [launch map](GowdyArealCovariantLaunch.lean) implements the Jacobian for the full quantum superposition.

This measures elapsed log area relative to a preparation. It compares internal observables within an already reduced evolution. It does not derive a preferred time for arbitrary spacetimes.

## Prior work

[Höhn, Smith and Lock, pp. 9–10](https://arxiv.org/pdf/2007.00580#page=9) [[1]](https://consensus.app/papers/höhn-smith-equivalence-of-approaches-to-relational-quantum/w:4eac2774-422a-4c23-b8d6-cc63479333ed/?utm_source=chatgpt) treat covariant time measurements for quadratic clocks with two momentum sectors. The calculation here adapts this mechanism to the scale-dependent gravitational mass and the translation-invariant radiation space. The [reduction bibliography](GowdyArealReduction.md) covers the polarized model. No priority claim is intended.
