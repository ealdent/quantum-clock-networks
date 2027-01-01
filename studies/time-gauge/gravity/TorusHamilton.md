# Can a finite wave chart follow Einstein evolution?

**No, in general.** Every finite set that contains both polarizations of each of its rays and at least two nonparallel directions contains arbitrarily small, exact vacuum initial data for which the full metric equation and **one** momentum equation already contradict confinement to that set. The result allows all five homogeneous shear pairs. It holds for every smooth nonzero lapse, including sign changes, and every smooth shift, at once for each of the data constructed.

The Lean entry is `TorusHamiltonEscape` in `ADM.Quantum.TorusModuli.Hamilton`. The proof uses [the wave sum coefficient](TorusMix.md) and the following link between the larger reduced chart and the full ADM generator. A discrepancy between two reduced evolutions by itself would leave open whether a different choice of lapse and shift could keep the smaller set closed.

## Test against the full generator

Use \(a=e^r,\ q=a^2(\delta+F(x)),\ P=\pi-c\,dV,\ \Lambda=3c^2/16\). Here \(c\ne0\), \(dV\) is the volume gradient, \(F\) synthesizes the flat transverse traceless (TT) field including its constant part, and \(\langle\cdot\rangle\) denotes normalized torus integration. The shift of momentum is exact, so the force for \(P\) is obtained by differentiating **at fixed \(P\)** in
\[
 G(q,P)=H_{\rm ADM}[N](q,c\,dV+P)+D[X](q,c\,dV+P).
\]
`motion_eq` gives its metric velocity. For two shifted momenta at the same metric, `difference` proves
\[
 2(G(q,P')-G(q,P))=
 \langle(P'-P):(\dot q(P')+\dot q(P))\rangle .
\]
`PeriodicJet` and `PeriodicJetSpatial` justify differentiating the integrated expressions along the chart. `change_momentum` removes the contribution of varying \(P\) using this identity. `physical_line` identifies the frozen-momentum variation with the actual metric line in the positive cone. In particular `actual_force` computes a derivative of the full Hamiltonian with both smearing fields held fixed.

On the chart, `on_chart` gives \(G=\langle X\rangle\cdot Q\) with \(Q\) the residual translation charge. Write \(R_X\) for the infinitesimal translation by the mean shift. Suppose the full metric velocity is the chart tangent for a candidate rate \(w=(\dot r,\dot x,\dot p)\). `projected` and `iff_predicted` then show that the retained TT momentum tests are equivalent to
\[
 (\dot x,\dot p)=
 \dot r\,(-4/c)(H_p,-H_x)+(R_X x,R_X p)
\]
where \(H\) is the reduced Hamiltonian. In a fixed test \(a^2F(y)\) the momentum derivative is \((\dot p-2\dot r\,p)\cdot y\). The scale derivative of the test must **not** be included.

Extend by zero to a larger chart \(T\) on the overlap and take \(y\) orthogonal to all smaller chart modes. The left side of that fixed momentum test vanishes identically on every smaller chart curve. `omitted` evaluates the required full force exactly as
\[
 -\partial_q G[a^2 F(y)] =\dot r\,(\mathrm{flow}_T)_p\cdot y .
\]
Both the translation and the scaling corrections vanish. This equality only needs a metric match in the smaller chart.


## Why choosing a lapse cannot freeze the scale

At \(x=0\), apply \(A:A-(\operatorname{tr}A)^2\) to the normal part of the rescaled metric velocity. The scalar constraint fixes this quadratic form pointwise. Orthogonality of traceless transverse modes and periodic integration by parts give `timelike`
\[
 \tfrac32 c^2\langle N^2\rangle
 +\langle |F(\dot x)|^2\rangle
 +\langle |\partial X-(\partial X)^T|^2\rangle=24\,\dot r^2 .
\]
Hence a nonzero lapse implies \(\dot r\ne0\) even if it has zero mean. This identity uses the flat position slice, at arbitrary allowed momentum.

## Failure at the initial instant

For independent retained rays \(p,k\) whose sum is absent, choose pure kinetic data of size \(b\) as in [TorusMix](TorusMix.md). Their charge vanishes. The larger chart momentum rate in the omitted test, divided by \(b^2\), tends to
\[
 \frac{4e^{-3r}}c
 \frac{|p\times k|^2(|p|^2+|k|^2+p\cdot k)}
 {|p+k|^2 |p|^2 |k|^2}\ne0.
\]
`missing_sum` proves failure for all sufficiently small \(b\ne0\). `obstruction` finds such a pair in every finite set above. `every_radius` specializes to each positive integer radial cutoff. `Possible` only asks for a differentiable coordinate curve, its pointwise metric derivative and a single integrated shifted momentum derivative at the initial instant. Even this weak demand fails.

Individual invariant sectors can exist. The result leaves open other embeddings of a finite model, and says nothing against the existence of the full Einstein development. The finite quantum systems constructed in [SCALE-CLOCK](SCALE-CLOCK.md) still have their stated internal dynamics. An exact continuum claim would require controlling their omitted modes and both quantum regulator limits.
