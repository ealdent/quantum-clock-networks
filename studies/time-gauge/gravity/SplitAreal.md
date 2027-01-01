# From exact gravitational data to a clock made from the metric

Import [SplitAreal](SplitAreal.lean), namespace `ADM.Split.Areal`. The main theorems are `constraints`, `polarized`, `grid_rate` and `determine`. This joins the [axial initial data](SplitAxialShell.md) to a smooth [polarized Gowdy spacetime](GowdyCauchy.md). It is a classical vacuum result. No scalar matter or test clock is supplied.

## What has been matched

At every point of the three-torus choose \(p,t\ne0\) and a smooth periodic function \(a(x)\) of the first coordinate. The two real constants are common to the entire slice. The parameter \(t\) here labels the momentum amplitude. Write
\[
 v=p/2+2a^2/p,\quad q=I,\quad
 P=t\operatorname{diag}(p,v/2+a,v/2-a).
\]
`constraints` gives all the continuum vacuum constraints, and both discretizations of the normal constraint and the nodal shift constraint on every grid. The restriction to diagonal polarization sets the second polarization \(b\) to zero.

Set \(L=|tp|,\ s=1/L,\ \epsilon=-\operatorname{sign}(tp)\). The spacetime is written in Gowdy coordinates \(T>0,x,y,z\) with the same marked spatial circles,
\[
 g=L\,\operatorname{diag}(-e^{\gamma-\phi},e^{\gamma-\phi},
                      T^2 e^{-\phi},e^\phi).
\]
At \(T=s\) impose
\[
 \phi=\log s,\quad s\phi_T=u(x)=1+2a(x)/p,\quad \gamma=2\log s .
\]
The periodicity obstruction \(\int s\phi_T\phi_x\,dx\) vanishes because \(\phi_x=0\) on this slice. The field \(\phi\) here describes the gravitational polarization.

[The evolution proof](GowdyFlowDerivative.lean) commutes spatial derivatives through the periodic Cauchy flow using the conserved symplectic pairing and the inverse flow. [Joint smoothness](GowdyFlowSmooth.lean) follows by the wave equation and the first derivatives of the reconstructed potential. The scaled metric and inverse are smooth on the entire positive half-plane, with Lorentzian signature, zero Ricci tensor, and for nonconstant \(a\) a nonzero Riemann component somewhere on **each** slice. These are spacetime curvature statements. The initial three-metric is flat. Uniqueness is for the normalized polarized areal chart.

The choice \(T=s+\epsilon\tau\) gives unit lapse in magnitude at the initial slice. With its indicated orientation and vanishing shift, [the metric derivative](SplitArealMatch.lean) agrees entry by entry with the actual ADM normal generator at unit lapse. In detail,
\[
 V=\partial_\tau q|_0=\epsilon L\operatorname{diag}(u^2/2-u,2-u,u)
   =2P-\operatorname{tr}(P)I,\qquad
 P=(V-\operatorname{tr}(V)I)/2 .
\]
This checks the trace as well as the wave amplitude and fixes which way the area changes. The parameter \(\tau\) need not be proper time away from this slice.

## Two geometric quantities

The orbit area per coordinate area is \(r=\sqrt{g_{yy}g_{zz}}=LT=1-tp\tau\). It has squared gradient \(-L\exp(\phi-\gamma)<0\). Every \(r>0\) is reached once along each coordinate line and determines \(T=sr\). The initial rate \(-tp\) agrees exactly with the canonical bracket of the finite mean area on every grid for either normal and **every** added nodal shift. See [SplitArealClock](SplitArealClock.lean). The finite identity is instantaneous. It gives no finite-grid global flow.

Read the squared length per unit coordinate of the marked \(z\) circle at this area,
\[
 Z(x,r)=L\exp(\phi(sr,x)),\quad
 Z(x,1)=1,\quad \partial_r Z(x,1)=1+2a(x)/p .
\]
Thus the slope of one length against another geometric quantity recovers \(a\) once \(p\) is fixed. For nonconstant \(a\), two points have unequal slopes. [SplitArealChange](SplitArealChange.lean) proves that at every sufficiently close area other than one, \(Z\) varies across space. Even arbitrary surjections relabeling \(x\) at each reading preserve the fact of variation. Any assignment of positive Gowdy times giving the same specified area gives exactly the same length function up to those labels.

The symmetry axes remain marked. The pointwise reading depends on the spatial label, whereas the presence of variation does not. Establishing all Dirac observables involves more than identifying a good time coordinate, as illustrated by [Torre's phase-space analysis](https://arxiv.org/abs/gr-qc/0508008) [[1]](https://consensus.app/papers/torre-observables-for-the-polarized-gowdy-model/w:7ac00943-e51d-47d2-891c-e8e810daa76e/?utm_source=chatgpt). The construction assumes polarized symmetry, a positive geometric area and a choice of orientation. It does not extend through zero area, quantize the scale, or establish clock independence under arbitrary four-dimensional changes of slicing.
