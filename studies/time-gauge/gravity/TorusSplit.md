# Separating the ADM momentum equation on the torus

Fix an actual nonlinear atlas point `u : Atlas s c`, `d : State` with
`Ball s u.t d`. In particular the branch has \(c\ne0\). Let \(r=d_1\),
\(h=u.X(d)\) and \(B=\mathrm{drift}(r,u.\mathrm{core}(d),u.P(d))\).
The metric is \(e^{2r}(\delta+h)\). Here TT means symmetric, trace-free
and divergence-free with respect to the flat torus. It includes the five
homogeneous trace-free directions.

## Exact test decomposition

`Atlas.split_trig` splits every finite real symmetric trigonometric tensor
\(A\) as
\[
 A=T+\operatorname{motion}(z,M,U,\pi),\qquad T\ \text{TT}.
\]
Here \(z=u.z(d)\), \(\pi=(u.W(d)).P\), and motion is the actual canonical
metric velocity in the ADM chart. The lapse and shift are smooth.
`Atlas.split_mean` additionally fixes the three shift means to zero.
`Atlas.split_cost` only needs finite Fourier cost for the constant test
family. The test amplitude can be arbitrarily large.

The elliptic solver uses the small atlas coefficients \(h\) and
\(Z=h-(2/c)B\) and arbitrary source \(A\). It returns \(f,X\) for which
\[
 T=A+f(\delta+h)-(2/c)f B+\mathcal L_X(\delta+h)
\]
is TT. Choosing \(M=(2/c)e^{-2r}f\) and \(U=-e^{-2r}X\) gives the
identity by the checked rescaling formula for motion.
For a whole symmetric family \(Y\) of cost \(b>0\),
`Atlas.split_family` controls \(f,X,\partial X\) at cost \(96b\) and
\(T\) at cost \(290b\) before the explicit physical rescaling.
The bounds on the atlas coefficients come from `Atlas.coefficients`.

## Consequence for a smooth momentum residual

`Atlas.separates` proves that a smooth symmetric tensor \(D\) vanishes
if its averaged contraction vanishes against every smooth TT tensor
and every gauge velocity. `Atlas.identify` compares two such momenta.
It suffices to use the controlled TT families and shifts of mean zero
(`Atlas.separates_family`). Indeed each symmetric trigonometric test
splits into those two parts. Testing a one-entry tensor plus its transpose
then probes twice each component of \(D\) against every scalar trigonometric
polynomial. Scalar Fourier completeness finishes the proof.

`Atlas.separates_modes` reduces the tests further to countably many scalars.

* Test the five homogeneous shears and every TT standing wave.
* Test lapse one and both quadratures of each nonzero lapse wave.
* Test both quadratures of each nonzero shift wave in each of the three axes.

The first tests use the smooth TT projection theorem. For the others,
integration by parts gives
\[
 \langle D,\operatorname{motion}(M,U)\rangle
 =\operatorname{avg}\big[M\,\operatorname{pair}(D,\operatorname{motion}(1,0))\big]
 +\operatorname{avg}[U\cdot \operatorname{flux}(q,D)].
\]
The oscillatory shift tests force each flux component to be spatially
constant. This suffices because the decomposition uses shifts of mean zero.
This is an exact implication from the infinite collection of mode tests.
No finite cutoff, uniqueness of a trajectory, or extension to distributional
momenta follows. The application still needs to prove that the smooth
symmetric residual obeys the two sets of tests.

The Lean order is `TorusSplitPatch`, `TorusSplitMotion`, `TorusSplitDetector`,
`TorusSplit`, `TorusSplitModes`. The detector imports `TorusAtlasProjectDensity`.
Only the last module needs `TorusAtlasProjectOrthogonal`.
