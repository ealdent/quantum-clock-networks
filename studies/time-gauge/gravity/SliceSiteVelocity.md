# Full-space time derivative of a spatial metric reading

At fixed Fock label and clock window, set
\(u(t)=\max(s-a,\min(s+a,s+t))\).
The clipped data have the form \((u(t),Q,P)\) with the same \(Q,P\) for every
time. In `metric_scale` the strong-chart identities `Atlas.physical_metric`
and `Atlas.X_eq` apply to every such datum. They give
\[
 q_t=e^{2u(t)}(\delta+\mathrm{frame}(Q)).
\]
The anti-Wick integral therefore obeys
\(A_r(x)=e^{2(u(r)-u(t))}A_t(x)\)
in every component, before restricting to the neutral sector. No derivative
of the compactified chart is used.

Write \(B_t=U_t^*A_t U_t\) and let \(H_t\) be the same bounded clipped
Hamiltonian on the full Fock space as in `SliceSpatialAction`. For \(h>0\),
`evolvedFull_deriv` proves the operator-norm derivative on \(|t|<a\),
\[
 B'_t=2B_t+\frac{i}{h}U_t^*[H_t,A_t]U_t.
\]
`evolvedFull_derivWithin` also gives this one-sided derivative at the two
endpoints, from inside the interval. Outside the window the scale is held
fixed, so this formula is not asserted as the two-sided derivative there.

For \(0<h\le1\), `siteVelocity_bound` gives \(\|B'_t\|\le C/h\) and
`evolvedFull_lipschitz` gives the corresponding finite-difference bound on
the closed interval. One may take \(C=1+2M(1+\mathrm{pathPrice}(w))\)
for the raw norm bound \(M\) from `pointFull_uniform`. This estimate holds
simultaneously at all sites and all allowed frame widths. `siteVelocity_covariant`
transports the same velocity by the spatial translation action.
