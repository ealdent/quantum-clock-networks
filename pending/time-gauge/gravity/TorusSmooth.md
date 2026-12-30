# Spatial convergence of recomputed finite Hamiltonian rates

Import `TorusRateLimit` and open `ADM.Quantum.TorusAtlas`.
The main result is `Gauge.recomputed_rates`. The intermediate lemmas
in `TorusSmooth` are in the `Smooth` namespace.
For an infinite atlas $u$, a gauge $b$ and a compact subset $C$ of the
physical ball, decode $v_S,w_S$ by applying `TorusModuli.field` to the
two coordinate outputs of `u.flow S (project S d)`. At $d=(r,x,p)$,

\[
 v_S(d)\longrightarrow b.\mathrm{speed}(d),\qquad
 w_S(d)\longrightarrow
 \mathcal P_{\rm TT}\big(e^{2r} b.\mathrm{momentum}(d)+2\,\mathrm{frame}(p)\big).
\]

Here $\mathcal P_{\rm TT}$ is `TorusAtlas.Project.projection` including all
five homogeneous shears. `SpatialLimit` means convergence of each component
and each spatial derivative, uniformly in $d\in C$ and all spatial points.
The net runs over arbitrary finite sets of sites ordered by inclusion.
Both quadratures of each retained site are active.

* `speed_limit` and `speed_point` give compact and fixed-input results
  for the metric coordinates.
* `metricTangent_derivative` differentiates the spatial metric along the
  finite canonical direction. `metric_limit` gives convergence of this full
  metric derivative $2q(C_Sd)+e^{2r}v_S(d)$ to `b.metric d`, the ADM motion
  in the chosen gauge.
* `force_limit` and `force_point` require `hm : HasJets s u.t b.canonicalMomentum`.
  `Gauge.canonicalMomentum_jets` proves precisely this joint state and
  position jet convergence. `Gauge.recomputed_rates` supplies it internally.
* `velocity_spectrum` and `force_spectrum` give `RapidLimit`. At every
  polynomial order $m$, the absolute sum
  $\sum_i |k_i|_2^m |a_{S,i}(d)-a_i(d)|$ tends to zero uniformly on $C$.
  Finite coefficients are extended by zero. Homogeneous rates also converge
  uniformly. `RapidLimit.summable` verifies summability at every cutoff.
  The force conclusion uses the same `hm`.

The combined interface is `recomputed_rates b hm hk hd` with
`hk : IsCompact C` and `hd : ∀ d ∈ C, Ball s u.t d`. Given the corresponding
momentum theorem use `fun hk hd => b.canonicalMomentum_jets hk hd` for `hm`.

## Why recomputation matters

`retained_shear` and `Atlas.retained` identify the finite derivatives with
the continuum derivatives at $C_Sd$. `speed_section` and `force_section`
therefore project fields that themselves vary with $S$.

`jet_identity` selects spatial directions in the joint Fréchet jets.
`HasJets.local_bound` bounds each derivative over all sufficiently large
sections, using compactness of the input set and a period cell.
`readout_lap` moves two derivatives from a TT mode to the field by periodic
integration by parts. Iteration gives `LocalBound.decay`. At every fixed
weight $m$ the resulting majorant $B_m |k_i|_2^{-4}$ is summable in three
dimensions including multiplicities. `HasJets.test` controls individual
modes. `dominated` and `HasJets.error_mass` combine these bounds while
allowing the input to vary arbitrarily over the compact set. `total_dist`
bounds each spatial derivative error of the oscillatory part by twice its
corresponding mode sum. `HasJets.mean_limit` handles the homogeneous part.
Together they prove the general `HasJets.section_limit`.

These are instantaneous rates. Neither convergence of finite trajectories
nor persistence of the exponential input envelope follows. The force
limit identifies the projected canonical momentum rate only. The theorem
does not assume neutrality and makes no claim of vacuum evolution for
inputs violating the residual charge constraint.

## Why recomputing the force is allowed

A spatial Euler derivative may act on the lapse and the shift, even when
the Hamiltonian variation holds both fixed. A bound on the values of the
Hamiltonian along the cutoff net would miss this effect.

For a local expression \(f\) in the metric, `TorusRateAdjoint` works
with the Euler derivative \(E_q(wf)\) for *every* smooth analytic-family
smearing \(w\). `Local.Regular` asks for joint analyticity of its
components and of \(f(q)\) in both state and spatial coordinates.
Stokes' identity and the product rule give
\[
 E_q(w\partial_j f)=-E_q((\partial_j w)f),\qquad
 E_q(wfg)=E_q((w g(q)) f)+E_q((w f(q))g).
\]
In the last two terms the evaluated factors are held fixed in the
variation. The inverse square root has the analogous weighted chain
rule. `Local.volume_gradient` reduces the shift of physical momentum
to \(\tfrac12\sqrt{\det q}\,q^{-1}\) entrywise. These rules cover the
actual Ricci expression, the quadratic kinetic term, the cosmological
term and the Lie derivative of the metric. They give `Local.momentum`.

`Gauge.momentum_jets` now uses the weaker input coordinates of
[TorusAtlas](TorusAtlas.md), where the input-cutoff maps converge in
operator norm. The same argument applies after changing the canonical
momentum. `Jets.transfer` uses equality of germs at each point and at
every cutoff to work with the physically decoded field. This yields
`Gauge.canonicalMomentum_jets` including all mixed Fréchet derivatives.
The final projection estimate above concerns spatial derivatives and
polynomially weighted sums of physical coefficients.
