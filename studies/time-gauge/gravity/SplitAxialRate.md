# Instantaneous transverse area rate on the finite lattice

Import `SplitAxialRate` and open `ADM.Split.AxialData`. The area density is the actual square root of the determinant of the symmetrized transverse metric,

\[
 A_x=\sqrt{Q_{11}(x)Q_{22}(x)-Q_{12}(x)^2}.
\]

At the identity metric, `Flat.area_derivative` gives the first variation \((\delta Q_{11}+\delta Q_{22})/2\) in every direction. The convention for the rate is \(\{A,H\}\). In `Flat.area_poisson` this becomes half the site count times the sum of the two ordinary diagonal momentum derivatives of \(H\).

For either normal stencil and arbitrary projected momentum \(P\), `Flat.coord_normal` and `Flat.coord_normalEdge` give

\[
 M\,\partial_{P_{ii}(x)}H[f]=(2P_{ii}(x)-\operatorname{tr} P(x))f(x),
 \qquad M=\#\text{sites}.
\]

Varying one diagonal entry by \(u\) changes the kinetic density at that site by \((2P_{ii}-\operatorname{tr} P)u+u^2/2\). Both potentials vanish along this variation. The exact bracket is therefore \(-P_{00}(x)f(x)\) at every site. Theorems `area_normal` and `area_normalEdge` specialize it to \(-t p f(x)\) on `data p a b t`, including zero scales. The corresponding `_general` theorems allow an independent transverse trace. No axial condition on the momentum profiles is needed for these rate identities.

For the nodal spatial shift, `Flat.area_spatial` gives \(D_1 X^1 + D_2 X^2\). Periodicity makes this contribution vanish in the mean and in any average whose weight depends only on coordinate zero. The cancellation holds at the identity metric for every momentum. The local response need not vanish.

`meanArea_rate` gives \(-tp\,\operatorname{mean}(f)\) with an arbitrary nodal shift added to either normal. At unit lapse, `meanArea_clock` gives \(-tp\), independent of the grid and profiles. This establishes instantaneous transversality when \(tp\ne0\). It does not establish monotonicity along a finite trajectory, global gauge fixing, or a quantum clock.
