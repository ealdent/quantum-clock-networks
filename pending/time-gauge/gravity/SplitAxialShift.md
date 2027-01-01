# Axial solutions of the nodal spatial constraints

Import `SplitAxialShift` and open `ADM.Split.AxialData`. For every finite grid, every real longitudinal momentum parameter and scale, and both axial polarization profiles, `spatial_data p ha hb t X` gives zero for the grid spatial generator against every smooth vector field \(X\). The stronger `spatial_general` allows an independent axial transverse trace. These spatial statements impose no division or nonzero assumptions on the parameters.

For arbitrary raw fields let \(P\) be the symmetrized momentum, \(Q\) the symmetrized metric at the displaced site, and \(D_i\) the centered radius-one difference. Periodic summation by parts gives `spatial_pairing`, the grid average of \(\sum_k X^k F_k\), with

\[
F_k=\sum_{i,j}\left(P^{ij}D_kQ_{ij}
       -D_i(P^{ij}Q_{kj})-D_j(P^{ij}Q_{ik})\right).
\]

For the identity metric, `Flat.density` reduces this coefficient to \(-2\sum_iD_i P^{ik}\). For axial data the longitudinal row is constant. All other rows depend only on the longitudinal coordinate, so each transverse derivative in the divergence vanishes.

Import `SplitAxialShiftTest` for the converse. Theorem `spatial_iff` says vanishing for all shifts is equivalent to pointwise vanishing of all three coefficients for arbitrary data. At the identity metric this is exactly the centered divergence condition (`Flat.spatial_iff`). The same test still works after independently fixing every sampled smooth first derivative of the shifts (`spatial_iff_prescribed`, `Flat.spatial_iff_prescribed`). The selecting shifts depend on the grid. These are exact classical spatial identities and do not establish the normal constraints.
