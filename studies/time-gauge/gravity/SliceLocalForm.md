# A one-vector bound for local fields

Suppose the subspace included by \(J\) is exactly the fixed space of the
isometries \(T\). A single physical input supplies vectors \(w_x,b\) in
the larger Hilbert space. Only \(T_d w_x=w_{d+x}\) is required of this
pair. No common product domain, operator norm, or measurability in \(x\)
enters. In a smeared-field application the two evaluated fields must
produce Hilbert vectors on this input.

Write \(\sigma(u,v)=\langle u,v\rangle-\langle v,u\rangle\).
If \(|\sigma(w_x,b)|\le\varepsilon\) for \(\mathrm{chord}(x,y)>d\) with
\(0<d\le1/(4\pi)\), `LocalForm.cubic` proves
\[
 |\sigma(J^*w_0,J^*b)|\le\varepsilon+2\|w_0\|\|b\|(4\pi d)^3.
\]
Every translate of a suitable cubic grid has at most one exceptional
site. Its weight is at most \((4\pi d)^3\). All those averages have the
same projection. Their closed convex hull contains the projected vector
and preserves the form bound.

For a time separation \(\Delta=|t-r|>0\), `growth_time` takes
\(J^*w_0=a(r)\), \(J^*b=a(t)\), response at least \(c\Delta\),
error at most \(\varepsilon\Delta\) outside radius \(L\Delta\), and gives
\[
 \|w_0\|\|b\|\ge \frac{c-\varepsilon}{2(4\pi L)^3\Delta^2}.
\]
`growth_with_error` subtracts a further \(\eta\) in the numerator when
the two projected vectors incur a calibration penalty bounded by
\(\eta\Delta\), quantified in `calibration`. Positivity of the remaining
coefficient is needed for divergence. If smearing enlarges the exceptional
region, the radius must include that enlargement. A fixed positive radius
does not imply this inverse-square cost as \(\Delta\to0\).

## Resolving a point in the vacuum chart

Import `SliceLocalFormPrice`. The following theorems in `ADM.Slice.LocalForm` extend the [bounded readout test](SliceReduction.md). They use the same clipped vacuum dynamics and the same translation constraint. They impose no marked bracket equations. Instead they ask directly for locality of forms on a domain. The only test component is \(G_r=\) `metric β ρ w h r`, the neutral \(01\) metric entry at the origin.

Write \(U\) for any common dense set of physical inputs, \(S\) for any set of calibrated times in the open study interval, and \(W(r,d,x;v)\) for a full-space output at time \(r\), resolution \(d\), site \(x\) on input \(Jv\). A field defined just on the domain can be extended arbitrarily as a function off \(U\). There is no linearity requirement on this function, and no assumption about the size of the output at other times. The model uses a common Hilbert space to compare the output vectors.

`LocalOn` requires the following for each \(v\in U\), \(r\in S\) and all sufficiently close \(t\in S\) different from \(r\), with \(d=|t-r|,\ w_x=W(r,d,x;v),\ b=W(t,d,0;v)\).

1. \(T_a w_x=w_{a+x}\). As above, \(JE\) is the whole simultaneous fixed subspace.
2. \(|\sigma(w_x,b)|\le\varepsilon d\|v\|^2\) for \(\mathrm{chord}(x,0)>Ld\), for a fixed \(L>0\) and \(\varepsilon\ge0\).
3. \(|\sigma(G_rv,G_tv)|\le|\sigma(J^*w_0,J^*b)|+\eta d\|v\|^2\).

The third requirement is one-sided. Exact compression suffices. A family with better locality at fixed spatial resolution need only meet these tests **along the diagonal** where resolution equals elapsed time. In using a genuinely smeared observable, \(L\) must allow for the two support radii in addition to propagation. The conditions permit state-dependent and epoch-dependent thresholds for how close the comparison times must be.

### What the lower bound says

There are \(C,D>0\), chosen before taking \(h\to0^+\), such that `vacuum_excess` applies for every sufficiently small positive \(h\), \(S\subset(-D,D)\). Take \(K>0\) satisfying
\[
 8(4\pi L)^3 K^2+\varepsilon+\eta\le Ch.
\]
Except at countably many times \(r\in S\), **some fixed nonzero** \(v\in U\) has arbitrarily small resolutions \(d>0\) with
\[
 \|W(r,d,0;v)-JG_rv\|>K\|v\|/d .
\]
With exact calibration and locality, one can take \(K=\sqrt{Ch/(8(4\pi L)^3)}\). If \(J^*W=G_rv\), the residual is orthogonal to the physical space and
\[
 \|W-JG_rv\|^2=\|W\|^2-\|G_rv\|^2
\]
by `variance_cost`. For a unit vector and a symmetric meter acting on it, the right side is its surplus variance because the means coincide. The estimate only forces the cost along a sequence, with the vector allowed to depend on \(r,h\). For the total output norm `vacuum_budget` improves 8 to 2.

`point_times` removes the resolution parameter altogether. Suppose \(W(r,x;v)\) is a finite-norm vector at every tested event, even if the underlying operator is unbounded. Require exact compression at the origin, shift covariance and vanishing skew form outside the local cone. Then \(S\) is countable. There is no assumed regularity of this point field in time. This excludes any nondegenerate interval. It does not rule out a countable dense sample by itself.

### Why countability survives nonuniform limits

* `motion_fast` and `sensitive_exists` use the [reduced velocity](SliceSiteResponse.md) to find a vector giving a strictly linear lower bound near each epoch. Separability and density let one choose that vector from one countable subset of \(U\). A separate vector is allowed at each epoch.
* `Match.price` forces the product of the two rescaled output norms to exceed the squared budget on that input. A budget at both endpoints would be impossible if both thresholds had been reached.
* For that vector, restrict to the times obeying the budget. At each such time choose a positive threshold. All sufficiently close other times in the restricted set must have thresholds smaller than their distance to this time. The subset with thresholds bounded below by \(1/n\) is discrete and therefore countable. `spikes_countable` and `scarce` implement this argument without measuring or integrating in the time variable. A countable union over thresholds and inputs finishes `countable_budget`.
* The target vector itself has finite norm at each fixed time. Its rescaled norm tends to zero. The triangle inequality yields `excess.budget`, which permits the stated factor of two in amplitude. A single point output with no \(d\) dependence has sublinear growth automatically (`point_sublinear`).

### Scope

Quantum fields on spacetime are usually tested after smearing. The distributional and test-function framework is explained by [Khavkine and Moretti](https://arxiv.org/abs/1412.5945). [Fewster and Loveridge](https://arxiv.org/abs/2611.21768) consider a different mechanism in which finite precision of a quantum reference frame affects localization and operational tests. The estimates here concern translation reduction, a given nonzero response, and a specified skew form on a shared class of physical inputs. Neither reference is a premise in the proofs. Spatially smeared fields may pay the required cost. Bounds on a physical form alone also leave full operator commutators and higher products undetermined.
