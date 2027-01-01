# Positive quantization without a particle cutoff

The root `TorusAntiWick` imports the complete verification. The namespace is
`ADM.Quantum.AntiWick`, with `Infinite` for the product representation.

## Finite phase planes

Use dimensionless coordinates from the chart's existing `decode`. A mode in
this file is one complex plane. Widths, generator sign and the value of
\(\hbar\) enter through the supplied symbol and time convention. There is no
second factor of \(\hbar\) in the frame resolution.

For \(D=\#\iota\), the measure `area` is \(\pi^{-D}\) times ordinary product
Lebesgue measure on \(\mathbb C^\iota\). An occupation is a finite multiset
\(\mu\), with multiplicities \(\mu_i\). Set
\[
 \phi_\mu(z)=e^{-\sum_i |z_i|^2/2}\prod_i z_i^{\mu_i}/\sqrt{\mu_i!}.
\]
The normalization uses the same `Bargmann.coherentCoeff` and `weight` as the
chart calculations. Polar integration gives the factorial moments. Rotations
annihilate off-diagonal entries for the constant symbol. `phi_sum` proves
\(\sum_\mu|\phi_\mu(z)|^2=1\) for every \(z\). `resolution` proves the
resolution of identity for arbitrary Hilbert vectors. In particular the vector
`coherent z` is a unit vector and the analysis map
\(x\mapsto\langle\phi(z),x\rangle\) is an isometry.

For measurable real \(f\) with \(|f|\le C\), compress multiplication by \(f\)
through this isometry. Then
\[
 M_{\mu\nu}=\int \phi_\mu(z) f(z) \overline{\phi_\nu(z)}\,d\mathrm{area}(z).
\]
`operator_matrix` identifies the entries of a single bounded self-adjoint
operator on the complete occupation space. `order_bounds` proves its
quadratic forms lie in \([a,b]\) on unit vectors when \(a\le f\le b\).
`operator_norm` gives \(\|A_f\|\le C\). If \(f=0\) off a finite-volume set
\(E\), `operator_small` also gives \(C\,\mathrm{vol}(E)/\pi^D\). Both bounds
hold for every particle compression by `compress_norm_le`. `compress_strong`
gives strong convergence as the occupation cap increases.

`coherent_limit` identifies the exact limit of the envelope-normalized
`Bargmann.coherentForm` of these matrices at \(w\) with
\[
 \int f(z)\exp(-\sum_i |w_i-z_i|^2)\,d\mathrm{area}(z).
\]
This Gaussian smoothing matters. The positivity result changes the
quantization prescription from Taylor coefficient extraction. It does
not prove the Taylor matrix bounded or the lower symbol identical to \(f\).

## All modes on one Hilbert space

`Infinite.law κ` is the product of probability measures
\(e^{-|z|^2}d^2z/\pi\). `marginal` proves exact compatibility along every
injection. `law_finite` derives the joint density. Removing the Gaussian
from each \(\phi_\mu\) gives finite-support monomials `coeff μ` on this
product. Their conjugates are orthonormal. `analyze` extends their synthesis
to an isometry from \(\ell^2(\mathrm{Multiset}\,\kappa)\). No assumption
that a sample itself belongs to \(\ell^2(\kappa)\) enters the argument.

`Infinite.operator` compresses any bounded measurable real multiplier
through this isometry. It preserves order and constants, is self-adjoint,
and obeys the uniform norm and difference estimates. `matrix_finite`
recovers the previous entries. For an injection \(e:\iota\hookrightarrow\kappa\)
from a finite set, `operator_tensor` proves
\[
 \langle e\mu+a|A_{f\circ e^*}|e\nu+b\rangle
   =\mathbf 1_{a=b}\langle\mu|A_f|\nu\rangle
\]
for all spectator occupations \(a,b\) outside the image. `split_occupation`
proves the formula covers the whole occupation basis. The argument uses
independence of disjoint coordinate sets.

`AllMode` consists of the five homogeneous modes and both circular signs
at every polarized site. `component_embed` and `momentum_embed` match the
finite torus conventions. Invariance of the symbol under each spatial
rotation implies charge selection by `selection` and `matrix_sector`.
`neutral` is closed with a unit vacuum. `physical` restricts the full
operator there. `physical_one`, `physical_order`, `physical_selfAdjoint` and
`physical_distance` give the corresponding normalized bounds.
`cylinder_physical_tensor` includes all spectator occupations consistent
with total zero momentum, even if their selected part carries nonzero
momentum. `cylinder_compare` needs only the finite symbol estimate on the
larger cutoff for nested sets.

## Which limits follow

* `physical_tendsto` accepts uniform symbol convergence along any filter,
  including finite subsets ordered by inclusion. The conclusion is
  operator norm convergence.
* `physical_derivative` accepts uniform convergence of difference
  quotients and gives an operator norm derivative.
* `operator_square` proves \(\|A_f x\|^2\le\int |f|^2|\mathrm{analyze}(x)|^2\).
  `physical_strong` allows bounded almost-everywhere convergence instead,
  along a countably generated filter. `physical_strong_derivative` gives
  the derivative on every fixed vector when scalar derivatives exist
  almost everywhere and the difference quotients admit an eventual
  common almost-everywhere bound.

These are conditional statements for the specified symbols. They do not
establish that the unclipped classical Hamiltonian extends globally,
that any particular family of clippings converges, or that its limit
is independent of the chosen clipping.
