# A dynamical cost for curvature in the comparison of metric readings

Import `SliceHolonomyCost` and open `ADM.Slice.Holonomy`. The main results are `vacuum` and `vacuum_isolated`. They concern the spatial \(01\) entry of the nonlinear reduced vacuum evolution `NeutralPoint.evolved β ρ w h t x 0 1` under the chart hypotheses of `Reduction.response` (a clipping window and wave bounds). Existence of a calibrated instrument is a separate question.

## Hypotheses and observable

For the geometric instrument use the [geometric assumptions in SliceHolonomy](SliceHolonomy.md). In particular, the periodic embedded surfaces have a smooth compact history family, coherent unitary comparison at shared events, separated product tests and exact centered marks with central radial response. Loops can act nontrivially on the meters. For a fixed geometric patch, `patch` gives positive cone and size constants \(k,R\), independent of the instrument, anchor and deformation parameter. For \(A_r=\mathrm{horizontal}(r)\), write \(D_{r,x}\) for the untransported reading in that fiber, and \(P_r(x)=T(O,A_r)D_{r,x}T(A_r,O)\) for `meter` at the anchor \(O\). The reading is the spatial metric component on the admissible band by `Events.component_eq`. Both operator norms are bounded by \(R\).

The physical Hilbert space embeds by an isometry \(J\) as the whole simultaneous fixed subspace for spatial shifts (`Reduction.Fixed`). Only the reference operator family \(P_r\) has to transform covariantly on \(J\)-inputs (`Reduction.Moves`). At the two times, require only
\[
 J^*P_r(x)J=G_r(x),\qquad J^*P_t(y)J=G_t(y)
\]
for one event each. The two sites may differ. The physical response hypothesis is \(\|[G_r(x),G_t(y)]\|\ge c|t-r|\) on an interval for all sites. In `vacuum`, \(c=C h\) with \(C>0\) independent of sufficiently small positive \(h\). Band widths in the response and the geometry are chosen independently of \(h\). The eventual closeness of \(t\) to \(r\) need not be uniform in \(h\).

## Quantitative result

Set \(\Delta=|t-r|>0\). `Patch.outside` uses the translated grid estimate `Reduction.Response.outside`, giving some \(z\) with \(\Delta< k\,\mathrm{chord}(z,y)\) and \(\|[P_r(z),P_t(y)]\|>c\Delta/2\) when
\[
 \Delta\le k/(4\pi),\qquad 2R^2(4\pi/k)^3\Delta^2<c/2 .
\]
The estimate does not infer ambient noncommutation directly from a compressed commutator. The fixed-space and covariance hypotheses control leakage via averaging. For direct uncompressed measurements `Patch.direct` instead works at every calibrated spacelike pair with the full response \(c\Delta\).

For **every** admissible joint surface \(B\) through the selected events, even with other labels or tangents, the loop
\[
 J_t=T(A_t,O)T(O,A_r)T(A_r,B)T(B,A_t)
\]
has `price` \(\|[D_{t,y},J_t]\|\ge c\Delta/(4R)\). This equals the norm difference of the two transported readings by `price_eq`. The reversed comparison has the same lower bound. `Charged` includes existence of at least one joint surface with both horizontal jets.

`Patch.shrinking` proves more. For any \(0\le\sigma<c/(2R)\), all sufficiently close distinct calibrated times force both prices to be at least \(\sigma\Delta\), and there are constants \(\alpha,L>0\) and a witness with
\[
 \mathrm{chord}(z,y)>\alpha\Delta^{1/3},\qquad
 \Delta\le L\Delta^{2/3},\qquad
 \|\mathrm{jet}(B)(u)-\mathrm{jet}(A_r)(u)\| < L\Delta^{2/3}
 \quad\text{for every }u.
\]
Indeed the excluded ball of radius \(d=\alpha\Delta^{1/3}\) costs at most \(2R^2(4\pi d)^3\) in `Patch.scan`. Choose \(\alpha\) small enough that \(2R\sigma+2R^2(4\pi\alpha)^3<c\). The explicit smooth periodic graph in `joint` has slope \(O(\Delta/d)\) and height at most \(\Delta\). No uniform control of higher jets or of an arbitrary choice of joint surface follows.

## Implications for transport

* `Patch.phase_obstruction` rules out a uniform quadratic loop estimate even modulo arbitrary scalars. For any \(C_0\) and any small neighborhood, a nearby second calibration forces a joint surface at first-jet distance below \(d\), with \(\Delta\le d\), such that \(\|J_t-\lambda I\|>C_0d^2\) for every \(\lambda\in\mathbb C\). The reason is \(d^2=O(\Delta^{4/3})\) for the selected witness. The graph shrinking does not on its own imply that the loop acts nearly trivially, especially for a remote \(O\).
* `Transport.TimeRegular` is an optional local smoothness condition. Only the operator-norm derivative in \(s\) of \(T(A_r,B)T(B,A_s)\) must exist nearby and approach a common value as \(B\to A_r\) in the uniform first jet and \(s\to r\). There is no derivative in the surface argument. The two legs via \(B\) and \(A_r\) coincide at \(s=r\), so the mean value bound makes their difference \(o(\Delta)\) on shrinking witnesses. `Patch.triangle` therefore forces the same subcritical price \(\sigma\Delta\) on the horizontal loop \(T(A_t,O)T(O,A_r)T(A_r,A_t)\). At \(O=A_r\) this is the identity, giving `Patch.isolated` and `vacuum_isolated`. At a remote anchor the triangle can carry first-order cost. Strong continuity alone does not give the required norm estimate.
* `Patch.separation` gives the explicit minimum spacing `Reduction.gap (c-2*R*σ) k R` when for every spacelike \(z,y\) at the two times some admissible joint surface and at least one orientation have price at most \(\sigma\Delta\). If \(0\le 2R\sigma<c\), this gap is positive. `Patch.capacity` bounds the number of such exactly calibrated times in \([-D,D]\) by \(\lfloor2D/\mathrm{gap}\rfloor+1\), with covariance at the calibrated times.
