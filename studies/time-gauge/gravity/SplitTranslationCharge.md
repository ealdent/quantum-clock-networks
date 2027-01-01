# Axial translation charge at flat data

Import `SplitTranslationCharge` and open `ADM.Split.TranslationCharge`.
Use `original n` for `SplitADM.shift e0` or `nodal n` for
`NodeShift.spatial e0`. Their readings agree at every site because the
constant axial vector has zero derivative in both prescriptions.

Write \(N=n+1\), \(h=2\pi/N\), and \(\theta=kh\). Let \(v\) be
`TraceWave.withMomentum` on the two profiles
\(a\cos(kx_0+\delta)\), \(b\cos(kx_0+\varepsilon)\) with any constant
tensor \(P\). Under \(N\nmid 2k\), `Translation.charge` gives

\[
Q(v)=-\frac{ab\sin\theta}{2h}\,
        \sin(\delta+8\theta-\varepsilon).
\]

Here \(Q\) is the degree-two coefficient of the actual grid constraint
expanded about `diagStep n`. Its value equals evaluation on the direction
alone. In fact `Translation.scaling` gives exact scaling by \(t^2\) for
every straight line through the flat point. The factor \(8\theta\) comes
from moving the centered difference eight sites before pairing it with
the momentum. The additional constant tensor multiplies a difference of
zero mean, so it drops out even without symmetry.

For any curve differentiable at zero with this tangent,
`Translation.curve_limit` identifies the same coefficient as the limit of
the constraint divided by \(t^2\). With both amplitudes nonzero, accumulating
solutions force \(\varepsilon=\delta+8\theta\pmod{\pi}\) by
`Translation.curve_phase`. Equal phases give zero charge precisely when
\(N\mid16k\), which cannot occur under nonaliasing on odd-sided grids.
There `Translation.standing_obstruction` excludes every sufficiently close
nonzero parameter, independently of the homogeneous tensor.

Choosing \(\varepsilon=\delta+8\theta\) gives zero translation charge by
`Translation.aligned`. The same phase choice can be used in
`TraceWave.old_balanced` or `TraceWave.edge_balanced` to cancel the respective
uniform normal coefficient. These are tests of two quadratic coefficients.
They do not construct a curve solving the full constraints.
