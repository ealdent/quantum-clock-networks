# An exact torus trajectory with a moving Fourier mode

Import `TorusHelix` and open `ADM.Quantum.TorusAtlas.Helix`. For any existing
`Atlas s c`, `exists_einstein` gives a smooth solution on a two-sided interval
about zero. The initial metric is flat. Its canonical momentum includes a
nonzero transverse wave of arbitrarily small amplitude. At each sufficiently
small positive time the metric has a nonzero Fourier coefficient on the
fundamental axial ray and strictly negative spatial scalar curvature.
The four-dimensional Ricci tensor equals `(3*c^2/16) g` for every normalized
atlas gauge. The time coordinate is the chart's log scale relative to launch.

## Why this family closes

Write
\[
 C(x_0)=\begin{pmatrix}\cos x_0&\sin x_0\\
                       \sin x_0&-\cos x_0\end{pmatrix},\qquad
 S(h,a,b)=\operatorname{diag}(h,a I_2+bC).
\]
The transverse eigendirections turn by half the axial angle. The tensor is
single-valued on the torus even though a choice of oriented eigenvectors on
the cover need not return to itself. The matrix algebra uses \(C^2=I\).
For a positive metric of this form the spatial curvature computation gives
\[
 \det q=h(a^2-b^2),\qquad R(q)=-\frac{b^2}{2h(a^2-b^2)} .
\]
The connection, Ricci tensor and contractions here use the existing ADM
fields and their actual torus derivatives.

The finite parameters are the log scale \(r\), two free metric amplitudes
\((v,w)\), and their two momentum amplitudes. The metric is
\(q=e^{2r}S(1-2v,1+v,w)\). The free shape directions
\(S(-2,1,0)\) and \(S(0,0,1)\) have squared norms 6 and 2.
The second direction uses both polarizations and sine and cosine in the
atlas basis. The shifted momentum is \(e^{-2r}K+Z\), where \(K\) uses these
same two directions and \(Z\) is a spatially constant multiple of the identity.

* `small_root` solves a scalar equation by a sign change near the center.
  `solve_trace` checks the projection and cost conditions and uses uniqueness
  of the atlas constraint solution to identify the correction.
* `Prepared.lapse_shift` proves that the normalized lapse is spatially constant
  and the shift vanishes. The momentum force also closes, including curvature
  and the canonical volume correction. Testing against all free directions
  removes only the trace and gives the full rate equations.
* `family` obtains a common positive interval and Lipschitz dependence on the
  finite initial parameters near the center. `Trajectory.full` proves the
  infinite Hamilton equations. The initial translation charge vanishes, so
  `Trajectory.spacetime` applies the Noether and spacetime theorems.
  `Trajectory.finite` also gives the exact projected ODE for every cutoff
  retaining the two axial polarization sites.

## A local clock and the change in lapse

For a pure helical momentum \(p\) on the flat slice the correction is nonzero
when \(p\ne0\). If \(Z=zI\), the initial identities are
\[
 3cz=e^{-s}(4e^{-4s}p^2-3z^2),\qquad
 (c+2e^{-s}z)N=-4,\qquad
 (c^2+\tfrac{16}{3}e^{-6s}p^2)N^2=16.
\]
Thus the lapse magnitude falls strictly below \(4/|c|\).
See `trace_quadratic`, `lapse_eq`, `lapse_square` and `lapse_smaller`.

The wave velocity is \(w'(0)=2Ne^{-3s}p\). Choose the sign giving positive
velocity. The signed quantity \(e^{2r}w/\sqrt{2\det q}\) starts at zero and
has positive derivative near launch. Its square is \(-R(q)\), so
`Clock.intrinsic` separates forward slices even at independently chosen
spatial points. The second metric-only reading is
\[
 \frac{\operatorname{avg}[(q_{11}-q_{22})^2+(q_{12}+q_{21})^2]}
      {4(\operatorname{avg}[\operatorname{tr}q]/3)^2}=w^2 .
\]
`Clock.no_alias` rules out identifying distinct forward slices by a residual
translation combined with a nonzero constant rescaling.

This is a special family with local screw symmetry on the cover. The fields
vary in space, while scalar curvature is spatially constant on each slice.
The theorem gives local existence for these data and makes no assertion of
generic inhomogeneous well-posedness, global continuation, a preferred
foliation, or a quantum origin for the chosen clock.

## Relation to existing solutions

The rotation of the two transverse eigendirections is a known way to
describe local spatial homogeneity in a coordinate-dependent metric.
[Rendall, section 3](https://arxiv.org/pdf/1011.2317#page=8)
relates the circular loop vacuum Gowdy metrics to Bianchi type VII\(_0\).
The comparison concerns the spatial symmetry. The calculation here uses the
positive cosmological term \(3c^2/16\), the trace scale, the chart's
constraint projection, and the normalized lapse. Neither the theorem
nor the comparison asserts that the family describes generic radiation.
