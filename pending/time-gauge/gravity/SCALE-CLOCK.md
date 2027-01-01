# A quantum clock on a nonlinear gravitational constraint surface

**Result.** At any chosen value of the log scale, a single fixed occupation measurement distinguishes nearby values in one normalized solution of the reduced quantum constraints. The test can be purely cubic. It survives including five homogeneous shear pairs, imposing all three residual constraints and taking arbitrarily large **finite** cutoffs. Its sensitivity also gives an obstruction to a differentiable continuum vacuum.

## Which system is quantized?

Use the [torus initial data](TorusModuli.md) with \(\Lambda=3c^2/16>0\), no matter, \(r=\log a\), and either branch \(c\ne0\). On the chart \(r\) can be read from the metric as \(\tfrac12\log(\mathrm{tr}_{\delta}q/3)\) at every spatial point. This uses the fixed reference metric and coordinate condition. It is invariant under the residual translations. The Liouville form after the volume shift is \(p\,dx-\kappa H\,dr\), \(\kappa=-4/c\), including the homogeneous pairs in \(x,p\). Retain the scale momentum constraint \(\pi_r+\kappa H=0\) and the three momentum constraints \(Q_j=0\).

I use the following quantization choices. Fix a finite set \(S\) of wave sites (each ray and polarization includes sine and cosine), a diagonal width per site, a positive common shear width, and \(d>0\) with \(\hbar=d^2\). Choose those widths **once** for the evolution. Use circular oscillator coordinates for the waves. At each \(r\), take normalized mixed complex derivatives at \(z=0\) of
\[
 K(r,z)= e^{\sum_i |z_i|^2}\, H(r,x(z),p(z)).
\]
The outgoing labels differentiate in \(\bar z\), the incoming ones in \(z\). Divide by both square-root occupation factorials. Restrict to total occupation at most \(L\). All five shear oscillators participate. This is a choice of ordering and of quantum state space for shear, including a choice of reference Gaussian for the homogeneous modes. No ground state property is assumed.


* [Bargmann](Bargmann.md) and [CoherentTaylor](CoherentTaylor.md) prove that these entries are precisely the coefficients required by the retained coherent jets. Higher derivatives at the origin matter even with finitely many sites.
* [TorusQuantum](TorusQuantum.md) proves that the choice of analytic chart drops out on overlaps. This gives a smooth Hermitian matrix \(M(r)\) on the entire real line, even though the individual classical charts are local.
* [QuantumMoment](QuantumMoment.md) applies the **same** prescription directly to \(Q_j\). It gives \(-\hbar\) times the signed integer total wave vector on each occupation, with no off-diagonal terms. `TorusQuantum.gauge_period` proves \(2\pi\)-periodicity in the three directions.
* [BargmannNeutral](BargmannNeutral.md) and [ScaleQuantum](ScaleQuantum.md) identify the positive physical space with neutral data at **any** one scale. Evolution is unitary and composes exactly. The zero extension is the unique full history with these data obeying
\[
 i\partial_r\Psi(r)=\frac{-4}{c d^2} M(r)\Psi(r),\qquad
 \widehat Q_j\Psi(r)=0 \quad (j=1,2,3).
\]
The charge conditions need only be tested on one slice. The claim concerns the constraints remaining after classical reduction. The construction does not quantize all local lapse and shift equations before reduction.

## How to read the clock

Import `TorusQuantumClock`, namespace `ADM.Quantum.TorusQuantum`. Let \(n\ge1\), let \(S\) contain both polarizations of the three rays \((3n,0,0),(0,4n,0),(3n,4n,0)\), and take \(L\ge3\). Fix \(r\) arbitrarily. Theorem `clock` gives a normalized neutral occupation \(p\) containing only two or three waves on these sites. Two preparations have different purposes.

1. Prepare \((|p\rangle+\zeta|0\rangle)/\sqrt2\) at \(r\). At least one of \(\zeta=1,i\) gives nonzero slope \((-4/c)/d^2\,\mathrm{Im}(\zeta M_{p0})\) for the probability of \(p\). At the preparation slice the probability equals \(1/2\). Holding both preparation and projector fixed, the probability is injective on an open interval about \(r\) (`Reads` and `balanced_clock`).
2. For a vacuum launch at \(r\), the same detector has zero first derivative there. The measurable coefficient is
\[
 \lim_{h\to0}\frac{\Pr(p\mid r+h;\,0,r)}{h^2}
 = \left(\frac{-4}{c d^2}\right)^2 |M_{p0}(r)|^2
 \ \ge\ \left(\frac{-4}{c d^2}\right)^2 C(r,d)n .
\]
The [width estimate](ScaleTTWidth.md) gives a strictly positive \(C\) independent of all widths, the cutoff and the polarization basis. The detector and the time neighborhood can depend on them.


At widths \(w_i^2=e^{2r}|k_i|/2\) on \(S\), `cubic_clock` proves **every** vacuum entry to at most two pure wave quanta vanishes at \(r\), yet a three-wave readout still works. The [pair formula](ScaleTTPair.md), [triple contraction](ScaleTTTriple.md), [3–4–5 test](ScaleTTWave.md) and [lower bound](ScaleTTUV.md) compute this from the nonlinear gravitational Hamiltonian. Shear transitions are unrestricted. The detector uses a chosen epoch and a calibrated preparation. There is no global single-valued time inferred from one unknown state, nor a uniform resolution claim.

## What fails when removing the regulators?

* Theorem `leakage` in `TorusQuantumLeakage` gives positive probability outside an old block immediately on both sides of the preparation scale when a fresh triangle is added. Individual matrix entries agree under inclusion. Exact evolution fails to commute with that inclusion.
* `TorusQuantumSpeed` proves divergence of the squared velocity along **every** exhaustion by finite sets. This holds for all \(L\ge3\), even when widths are changed with the cutoff, at fixed \(c,r,d\). Adding any complex multiple of the initial vector to the velocity cannot remove it.
* `TorusQuantumDistance` proves a conditional continuum obstruction. If a Hilbert trajectory reproduces even one such initially dark quadratic response per \(n\), then
\[
 \inf_{z\in\mathbb C}\frac{\|\Psi(r+h)-z\Psi(r)\|^2}{h^2}\ \longrightarrow\ +\infty.
\]
No mutual orthogonality between detectors at different \(n\) is needed. `infinite_speed` gives the bound simultaneously for all \(z\), and `no_derivative` rules out strong differentiability. A limit taken before the short-time limit could lose these rates.
* [TorusForm](TorusForm.md) also rules out a uniform free-energy form bound after arbitrary occupation-diagonal subtractions.

These failures already occur at occupation ceiling three. They leave open a strongly continuous evolution with a different generator domain, a different representation, or corrections to the off-diagonal couplings. A separate classical issue is whether the family used in reduction is invariant under Einstein evolution.
