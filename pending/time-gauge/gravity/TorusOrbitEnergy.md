# The de Sitter center of the reduced Einstein clock

Import `TorusOrbitEnergy` and open `ADM.Quantum.Osgood`. These results use
the physical charge-zero subspace, the nonlinear clipped Hamiltonian of the
torus atlas, and its continuum unitary `clockU`. Within this model the
classical comparison and the initial localization can both be proved.
The separate `TorusOrbitEnergyStatic` series concerns anisotropy.

## Results

Take `u : TorusAtlas.Atlas s c`, `w : TorusAtlas.Clip.Window u a` and
`0 ≤ T ≤ a`. In particular `c ≠ 0`. The log scale is `r=s+t`. Fix any
`β : ScaleTT.Frame` and `ρ : TorusQuantum.Width`, independent of Planck
parameter h. All five homogeneous traceless pairs and both quadratures of
both polarizations of every nonzero mode are included.

- `vacuum_propagation` proves `Propagates` for every `Localized 0 ψ`,
  simultaneously for one comparison detector family. This gives unit norm,
  vanishing initial energy, spectral selection and uniform concentration
  of all bounded continuous physical detector readings.
- `vacuum_prepared` supplies an actual `Initialized` neutral family starting
  from the exact vacuum Einstein data, using `center_vacuum`. In this usage
  vacuum refers to Einstein's equations in the absence of matter.
- `vacuum_husimi` gives convergence of the evolved Husimi laws against each
  bounded continuous real test on the product label space to its value at
  zero, uniformly for `|t| ≤ T`. Such tests need not respect translations.
  The orbit law reduces to the point law because all translations fix zero.
- `center_localized` proves the initial hypothesis for every strongly
  converging normalized family. A bounded multiplier for the complement
  of an open neighborhood tends strongly to zero under the label dilation.
  This dominates the entire class of tests in `Packet.Controls`.
  `fixed_husimi` applies to every fixed unit physical vector, even without
  finite expected occupation in a single mode.
- `vacuum_strong` gives, for every fixed physical vector v and bounded
  continuous translation-invariant detector B,
  \[
   \sup_{|t|\le T}
   \left\|U_h(t)^{-1}\mathrm{Op}(B(\sqrt h\,\cdot))U_h(t)v
                -B(0)v\right\|\longrightarrow0.
  \]
  The quantization is the existing anti-Wick compression. The limit is
  strong in v. No operator norm convergence is asserted.

This is a semiclassical statement for the reduced clock in its chart
window. It does not imply finite-h stationarity, a fixed state under
`clockU`, uniformity in arbitrary h-dependent unit vectors, or uniqueness
of the quantization.

## Energy and the nonlinear estimate

Use physical coefficients after multiplying normalized slots by their
envelopes. Write K for the spatial wavenumber on a standing mode and put
K=0 on a shear. `vacuumEnergy` evaluated at `weaken d` is
\[
 E(r,x,p)=\sum_j\big[(1+K_j^2)|x_j|^2+4e^{-4r}|p_j|^2\big].
\]
`sizeTT` is \(y=(\sum_j |x_j|^2+|p_j|^2)^{1/2}\).
`mass_frame` relates the sum to the flat averaged tensor pairing.
`vacuum_regular` and `vacuum_path` give the required chart differentiability,
slot control and time continuity. `clockJet` is the differential of
\((-4/c)\,u.H\). At the center its Hamiltonian linearization is
\[
 \dot x_j=(-4/c)\,2e^{-3r}p_j,\qquad
 \dot p_j=-(-4/c)\,\tfrac12 e^r K_j^2 x_j.
\]
`linear_speed` and `linear_force` use the true atlas derivative from
`TorusLinearCenter`, including the zero spatial frequency.

For every integer \(n\ge0\), `rapid_remainder` proves a uniform estimate
on the entire closed admissible clipping box,
\[
 \left|\nabla_{x,p}\big((-4/c)u.H\big)-A_r(x,p)\right|_j
 \le B_n y^{5/4}\max(1,K_j)^{-2n}.
\]
Here \(A_r\) denotes the linearized gradient, and `magBand` adds absolute
values for both quadratures and the two canonical components. The proof
uses the following steps.

1. `JetBound s a n` records uniform bounds on every fixed spatial
   derivative by a constant times \(y^{n/8}\). Analytic regularity on
   compact weak chart sets supplies the zeroth bounds. The quantitative
   interpolation theorems convert an averaged square bound into derivative
   bounds at any strictly lower exponent. In particular the input fields
   X and K in the atlas, with K now denoting the free momentum field, have
   order 7.
2. Both linear Christoffel traces vanish on the transverse traceless input.
   `core_scalar` obtains order 14 for the scalar curvature. Evaluating
   the scalar and vector constraints at the bare momentum gives order 14
   residuals. `TorusInterpolation.chart_component` then controls the
   complement and `Z_small` gives order 13. This argument uses the exact
   reconstructed momentum.
3. `speed_decomp` splits off the linear transverse traceless drift.
   The residual elliptic equation for the lapse correction and shift has
   the flat gauge operator and an error of order \(n+7\) once the unknowns
   have order \(n\le6\). `GaugeEstimate.upgrade` uses the torus coercivity
   estimate to raise the order by six. Two applications give order 12 for
   the gauge corrections and the nonlinear speed error.
4. `TaylorJet` controls the second difference
   \(F(d)-2F(d/2)+F(0)\), where only the canonical data are halved and
   the scale stays fixed. The local variational adjoint and ADM momentum
   formula yield `force_taylor` with order 10 in every spatial derivative.
   These algebraic estimates pass through products, spatial derivatives,
   integration by parts, the inverse metric and the determinant.
5. Repeated Laplacians transfer derivative bounds to all nonzero modes.
   The homogeneous tests are estimated directly. `modal_remainder` uses
   the dyadic secant telescoping theorem `TorusInterpolation.second_bound`
   and the true derivative at the center. This gives the exponent
   \(10/8=5/4\), with the frequency decay retained.

Finally `oscillator_split` identifies the differential of E, up to its
position mass term, with \((-c)e^{-r} A_r\) on canonical directions.
The bracket of that part with \(A_r\) vanishes by skew symmetry even after
the two Jacobian factors from the separate clips. The mass term and the
explicit time derivative are bounded by E times a constant. The remainder
is summable using `rapid_remainder` at n=3. `vacuum_transport` therefore
bounds the absolute transported derivative by \(C E\), which suffices for
`vacuum_nine`. `vacuum_barrier` and the established packet theorems complete
the passage to quantum dynamics without a choice of differentiable
minimizing translation.

## Verification

The central series comprises 37 modules through `TorusOrbitEnergy.lean`.
They use `TorusOrbitBoundTail`, `TorusLinearCenter` and
`TorusInterpolation` with its Chart, Flat, Exponent and Dyadic extensions.
No further Mathlib overlay is needed beyond `TorusOsgoodOverlay`.
Incremental Lean checks used `--trust=0 -DwarningAsError=true -j2`.
The audit of 292 named declarations reported only `propext`,
`Classical.choice` and `Quot.sound`.
