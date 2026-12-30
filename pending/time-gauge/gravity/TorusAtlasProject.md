# Continuum TT rates from individual mode tests

Import `TorusAtlasProject`. The public namespace is
`ADM.Quantum.TorusAtlas.Project`. All results are on the real, smooth $2\pi$-periodic
three-torus with the repository's normalized spatial average. No analytic
input norm is imposed on the tensor being detected.

## What can be identified

Write $E_j$ for the five constant orthonormal trace-free tensors
`TorusModuli.basis j`. Write $e_i$ for `LatticeAtlas.atomTT i`, with one
forward representative of each pair $\{p,-p\}$, the two transverse
polarizations, and the sine and cosine quadratures. Each polarization has
matrix norm squared two. The quadrature has spatial mean square one half,
so $\langle e_i,e_i\rangle=1$ under $\langle A,B\rangle=\mathrm{avg}(A:B)$.

* `orthogonal hz ha` applies `LatticeChart.Complement.cut` to any
  `LatticeAtlas.Free` field. The hypotheses on this field are symmetry, zero
  flat trace and zero flat divergence. There is no truncation or ball restriction.
* `free_ext` and `free_zero` determine a smooth free tensor by the five
  homogeneous tests and all the $e_i$ tests. `cut_iff` proves the converse
  test for the orthogonal complement. Vanishing of these same moments
  characterizes `LatticeChart.Cut` on an arbitrary smooth tensor.
* `projection A` is a smooth free tensor with the measured moments of $A$.
  `projection_test` preserves its pairing against every smooth free tensor.
  `projection_complement` puts $A-\mathrm{projection}(A)$ in the chart
  complement for symmetric $A$. `projection_unique` proves uniqueness, and
  `test_modes` gives the exact pairing series against every smooth free test.
  A non-TT raw force determines its TT projection. The discarded part cannot
  be recovered from these tests alone.

## Reconstruction and error

`TorusAtlasProjectTorus` and `TorusAtlasProjectDensity` realize the torus as
the image of all real trigonometric evaluations. Coordinate sine and cosine
detect the period identifications. Stone–Weierstrass then gives uniform
trigonometric approximation and `scalar_zero`. `scalar_modes` and `sine_zero`
give equivalent detector tests, with the latter using all phases and the zero
wavevector. In `tt_moment`, periodic integration by parts imposes transversality
on every Fourier moment of a free field. `forward_moment` and `mean_identity`
use the finite-dimensional polarization and homogeneous bases to recover
all scalar moments entry by entry.

Let $K_i=|p_i|$ and $x_i=\langle e_i,A\rangle$. The condition `Rapid x` means
$\sum_i K_i^n |x_i| < \infty$ for every natural $n$. `readout_rapid` proves
it for every smooth $A$, using the symmetric TT Hessian with eigenvalue
$K_i^2$, repeated integration by parts, Bessel's bound and $\sum_i K_i^{-4}<\infty$.
Conversely `synth h hx` constructs smooth TT series from any five means $h$
and any rapid amplitudes $x$. `jet_sum` differentiates the series to every
order. `reconstruction` recovers the original field for every free $A$.

`sectionTT S h x` keeps both quadratures of every retained site in $S$.
For any component and any list of $k$ coordinate derivatives, `tail` bounds
the uniform truncation error multiplied by $L^m$ by
\[
  2\sum_{\mathrm{site}(i)\notin S} K_i^{k+m}|x_i|
\]
whenever every omitted frequency is at least $L\geq 0$. The Lean right side
is the full convergent sum minus the finite retained sum.
`above_eventually` and `smooth_error` work for the directed net of arbitrary
finite sets ordered by inclusion. The bound tends to zero for every $k,m$.
`smooth_reconstruction` expresses uniform convergence of each derivative
as `LatticeAtlas.SmoothLimit`.

## Actual chart Hamiltonian

For a rate covector $D$, `means D` reads the `shearUnit` directions,
`modes D` reads `modeUnit`, and `sectionD D S` is the finite sum of those
continuum coefficients. `velocity_reconstruction` takes a smooth free $A$ and

\[
  \langle E_j,A\rangle = u.\mathrm{velocity}(d,\mathrm{shearUnit}(j)),\qquad
  \langle e_i,A\rangle = u.\mathrm{velocity}(d,\mathrm{modeUnit}(i)).
\]

It gives `SmoothLimit` of each entry of `sectionD (u.velocity d) S` to $A$.
`force_reconstruction` gives the same implication for the momentum rate.
For a smooth tensor without the free hypothesis, `matches_limit` gives the
limit `projection A`.

On the physical ball, `velocity_weak` and `force_weak` extend the individual
identities to every analytic chart test $p$, giving
$\langle\mathrm{frame}(p),A\rangle = D(p)$. The normalization of the two
covectors is $(-4/c)D_pH$ and $-(-4/c)D_xH$ as in `TorusAtlasForce`.
Finite support is insufficient to prove this step by density in the weighted
supremum norm. The proof uses the actual convergent coordinate expansion
`Atlas.velocity_series` or `Atlas.force_series`.

Finally, `velocity_iff` and `force_iff` prove that a unique smooth free
representative of each covector exists exactly when its continuum mode
samples are rapid. This does not establish rapid decay of arbitrary chart
derivatives without a smooth force or further estimates. Nor does it show
convergence in all spatial derivatives of the rates obtained by recomputing
the Hamiltonian after truncation. The earlier `TorusAtlasDynamics` controls
that different approximation in a weighted dual norm. Time evolution on a
common analytic ball remains a separate question.
