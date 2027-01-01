# Translation energy in the positive-frequency subspace

Use the project's unitary Fourier map, fixed by its Weyl covariance. The
shift acts in position by $x(y)\mapsto x(y-t)$ and on the Fourier side by
$\widehat x(r)\mapsto e^{-itr}\widehat x(r)$. Thus the sign convention
$U'(0)=-iH$ gives $H$ frequency $r$. The Hardy space here is the closed
subspace of $L^2(\mathbb R,dy)$ supported in $r\ge 0$ after the transform.
This is a choice of sector.

## Domain and energy

In `SliceHardyEnergyModulation` and `SliceHardyEnergyFormula`, a strong
derivative $w$ in the ambient Hilbert space implies
$\widehat{w}(r)=-ir\widehat{x}(r)$ almost everywhere. Strong convergence of
difference quotients gives convergence in measure. Take an almost everywhere
convergent subsequence and apply the scalar derivative only along that
countable sequence. This avoids choosing pointwise representatives compatible
at uncountably many times. Unitarity and integrability of the pointwise
inner product then give

$$-\operatorname{Im}\langle x,w\rangle
  = \int_{\mathbb R} r\,|\widehat x(r)|^2\,dr.$$

The integral is finite everywhere on the strong domain. In the positive
sector it is strictly positive when $x\ne 0$, since $\{0\}$ has Lebesgue
measure zero. `SliceHardyEnergy` transfers the result through the inclusion
into the ambient space and proves `floor`, `miss`, `miss_zero` and
`attain_pos`. More generally every real energy eigenvector would have
Fourier support in a singleton, so `no_eigen` forces it to vanish.

## Sharpness

For any $0\le a<b$, `ADM.Slice.Hardy.band_packet` from
`SliceHardyEnergyPackets` constructs a nonzero strongly differentiable packet
with Fourier support in $[a,b]$. It starts from an interval pulse in
frequency space, transforms back, and takes a short orbit average.
The complement-band projection is bounded and annihilates the whole
orbit, so the average retains the band. Convergence of the averages to
the original pulse ensures a nonzero choice.

* `SliceHardyEnergyRange` proves `attains_iff t e`, namely
  $\mathrm{Attains}(U,t,e)\iff e>0$. Normalized packet expectations in
  adjacent bands bracket $e$, and the interval property of the numerical
  range fills the gap. The group law transports witnesses to any time.
  `lower_iff` says that zero is the largest lower bound.
* `SliceHardyEnergyApprox` proves `near_iff e` for complex $e$. The
  approximate point spectrum is exactly $[0,\infty)$. For each
  $e\ge0$ and $\epsilon>0$, a normalized domain packet supported in
  $[e,e+\epsilon/2]$ has $\|(H-e)x\|<\epsilon$. Conversely for every
  unit domain vector this defect is at least $|\operatorname{Im}e|$ and
  at least $-\operatorname{Re}e$. These estimates follow from the
  multiplier $r-e$ on nonnegative frequencies.

The edge at zero therefore has approximate eigenvectors even though no
normalized state attains it. These conclusions concern the translation
model and its chosen sector. No geometric realization of its meters or
derivation of a gravitational constraint is assumed here.
