# Binary constraints with unrestricted first-jet dependence

## Statement

Import `SliceLocalSlopeAuto` in `ADM.Slice.Local.Slope`. The theorem
`projective_auto hz hd hh hexact` proves \(Q(z)^2=Q(z)\) whenever two
frames differ in ambient metric at the event **or** in the chosen unit
normal at the jet. For a self-adjoint effect this means orthogonal
projection. The theorem imposes no continuity or uniform norm hypothesis
on \(Q\), no regularity of \(B\), and no positivity, mutual commutativity
or completeness of the inner product fiber.

The domain hypothesis is essential to the argument. In `SliceLocalSlopeBase`,
`Acts` requires endomorphisms \(K,L_k\) of the full common smooth test domain
at the marked point 0. On every good surface \(A\), write \(z=j_0A\),
\(Q_0=Q(z)\), \(Q_1=I-Q(z)\), and \(G_{i,N}=-i h\,\delta_{Nn_i}\).
The stipulated actions are

\[
 K\Psi=\sum_i Q_i G_{i,1}\Psi+B(z)\Psi,\qquad
 L_k\Psi=\sum_i Q_i G_{i,2+\sin x_k}\Psi+2B(z)\Psi .
\]

Here \(h\ne0\) and the shifts are zero. `Exact` compares \([K,L_k]\)
with the instantaneous weighted raised generator on centered event
coordinates, evaluated at their centering surfaces. It suffices to require
this for three \(k\)'s. The identity also tests any proposed right-hand
side differing there by a zeroth-order term, since centered coordinates
vanish at the evaluation surface.

## Why the variable action gives the frozen defect

Let \(\Phi(A)=m(A(0)-R(0))v\), \(z=j_0R\), and choose
\(m(n_0(z))=m(n_1(z))\). On surfaces fixing the event, the difference
between \(K\Phi\) and the uncorrected generator with weights fixed at \(z\)
is exactly

\[
 -ih\,m(n_0(j_0A)-n_1(j_0A))\,[Q(j_0A)-Q(z)]v .
\]

The correction acts on zero. The first factor vanishes to first order and
the second tends to zero as soon as the single vector orbit is continuous
in slope. Thus the product has zero derivative along every regular
variation fixing the event. Also \(L_k\Phi=2K\Phi\) on the whole good
patch. In the outer action the two corrections therefore cancel, while
the remaining derivative tests the lapse \(\sin x_k\), zero at the marked
point. `Acts.difference`, `Acts.still` and `Acts.freeze_vector` formalize
these steps. Combining with `Multi.anomaly_probe` gives

\[
 ([K,L_k]-\mathrm{raised})\Phi(R)
 =-h^2\,m\!\left(z_2\,\mathrm{response}_{01}(z,dx_k)\right)
     [Q(z)-Q(z)^2]v .
\]

`Acts.anomaly` records this formula under ordinary norm continuity.
`projective_fiber` only needs that continuity on one slope neighborhood.

## Why the required continuity follows

For a real linear jet reading \(a\), multiply sections by \(a(j_0 A)\)
using `Auto.jet_measure`. Let \(J_i(A)=j_0(n_i\circ jA)\), the first
spatial jet of the unit normal deformation. Subtracting the branch-1
commutator from the actual commutator with this multiplier gives, on
**every** section,

\[
 [K-G_{1,1},M_a]\Psi(A)=\lambda(A)\,Q(j_0A)\Psi(A),\qquad
 \lambda(A)=-ih\,a(J_0(A)-J_1(A)).
\]

The commutator preserves the domain. Its \(n\)-th iterate on a constant
\(v\) therefore realizes \(\lambda^n Q^n v\) as a smooth test
(`Auto.sample_eq` and `Auto.iterate_eq`).

To make \(\lambda\ne0\), use the plot
\(A_w(x)=w_1+w_2x+\tfrac12\ell(x)^2 e\), with \(e=n_0(z)\) fixed.
It realizes every nearby jet \(w\). If the two \(J_i(A_z)\) agreed for
every bend, evaluation would identify the two normals. Subtracting the
unbent spatial derivatives would then identify the inverse induced metrics
by `Frame.dn_tilt`. The common normal and induced metric determine the
ambient form by the normal plus tangent decomposition.
`Auto.normalJet_bend`, `Auto.recover` and `Auto.distinguish` make this
argument pointwise. Some bend and some linear \(a\) thus give a nonzero
smooth scalar on a neighborhood. Division proves `Acts.smooth_power` for
every \(n,v\). In particular both \(Qv\) and \((Q-Q^2)v\) are smooth
without interchanging operator limits.

A nonzero defect on one vector consequently persists under small slope
changes. `near_response` uses `Sample.Binary.metric_of_response` and
`normal_of_response` to find a nearby pulse with nonzero geometric
response. `Local.blind_at` extends a tangent reading to kill the normal
difference while still detecting that response. The frozen identity now
contradicts exactness. No density assertion about a family of states is
used.

## Additional conclusions and limits

* `SliceLocalSlopeAutoOrientation` proves `opposite_response`. With equal
  metrics and distinct normals, \(n_1=-n_0\) and the response is exactly
  \(4\,\mathrm{up}_0\ell\). `opposite_read` attains the factor 4 for
  every coordinate pulse at the original jet. `Acts.projective_opposite`
  therefore needs just one pulse, with no perturbation of slope.
* `SliceLocalSlopeAutoNorm` proves vector smoothness of \(B\) everywhere
  on the patch by testing constants. For complete fibers, the Baire
  argument `Direct.uniform_plot_bound` gives local operator-norm Lipschitz
  bounds for \(B\) everywhere and for \(Q\) at contrast jets. This
  strengthening is independent of the idempotence proof.
* The result is necessary for this shared-domain representation. It gives
  no sufficiency theorem for arbitrary variable projections. It leaves
  coincident metric and orientation, smaller domains, modified principal
  actions and higher-jet weight dependence open.

The [first-order extension](SliceLocalTilt.md) identifies the missing
condition for the centered tests with self-adjoint weights. It treats
the case where the two normals agree separately. The bracket on general
sections still requires further analysis.
