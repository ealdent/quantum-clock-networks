# A smooth torus stretch that changes the unweighted mean

For every real \(a\) with \(|a|<1\), let
\[
\phi_a(x)=(x_0+a\sin x_0,x_1,x_2),\qquad
\sigma_a f=f\circ\phi_a,\qquad
J_a(x)=1+a\cos x_0.
\]
[SplitStretch](SplitStretch.lean) proves the exact identity
\[
\operatorname{avg}(J_a\,\sigma_a f)=\operatorname{avg}(f)
\]
for every smooth real periodic \(f\). If \(a\ne0\), the choice \(f=\sigma_a^{-1}(\cos x_0)\) gives \(\operatorname{avg}(f)=a/2\) and \(\operatorname{avg}(\sigma_a f)=0\). Thus the mean genuinely changes when the Jacobian is omitted.

## Proof and interface

Import `SplitStretch` and open `ADM.Split.Finite.GNS.Stretch`. The parameter proof `ha` has type \(|a|<1\).

* [SplitStretchLine](SplitStretchLine.lean) bounds the derivative of the one-dimensional displacement by \(|a|\). The smooth inverse theorem [diffeo_near_id](DiffJetDiffeomorphism.lean) gives a global inverse on the real line. Both lifts commute with shifts by \(2\pi\).
* [SplitStretchPull](SplitStretchPull.lean) constructs the three-dimensional smooth maps `φ a` and `ψ ha`, proves both inverse identities and the three period identities, and defines the ring equivalence `σ ha` on `TorusSpace.R`. The map \((t,x)\mapsto\phi_{ta}(x)\) is jointly smooth. For \(0\le t\le1\), the same bound \(|ta|<1\) applies by [along_valid](VolumeLawGauge.lean), giving a path from the identity through diffeomorphisms.
* [SplitStretchJac](SplitStretchJac.lean) proves `J_det` by computing the diagonal matrix of the actual Fréchet derivative. The reciprocal `b ha` satisfies `J a * b ha = 1`. Its value at \(x\) is the determinant of the inverse derivative **at** \(\phi_a(x)\), as proved by `b_det`. Both fields are strictly positive.
* [SplitStretch](SplitStretch.lean) integrates the last two coordinates first using [the continuous marginal](VolumeLawIntegrate.lean). The remaining substitution has fixed endpoints \(0,2\pi\). The results are `avg_change`, `avg_inverse`, `avg_inverse_cos` and `changes_mean`.

These results supply a concrete spatial pullback and its density factor. A claim about unitary implementation also requires a representation and a specified transformation law for the lapse.
