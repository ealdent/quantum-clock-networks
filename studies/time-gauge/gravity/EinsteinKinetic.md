# Why the TT cubic action has only a spatial vertex

In `ADM.Quantum.EinsteinKinetic`, `adm_limit` computes a two-sided Taylor coefficient of the fixed-time vacuum ADM Lagrangian on actual smooth torus configurations. The proof includes spatially varying lapse and shift corrections with arbitrary controlled second and third coefficients.

Set \(a=e^s\), \(H=\dot a/a\), \(\Lambda=3H^2\). Use a dimensionless perturbation amplitude \(t\), distinct from physical time \(u\). At \(u=0\) the TT field is \(h\) and its TT velocity is \(k\). The metric path through cubic order is
\[
 g(t,u)=e^{2(s+Hu)}Q(t,h+uk),\qquad
 Q(t,h)=I+th+\tfrac{t^2}2h^2+\tfrac{t^3}6h^3.
\]
Here \(h,k\) are real, symmetric, trace-free and transverse. Both can be arbitrary smooth functions on the periodic box. `physical_velocity` and `rate_derivative` realize the time derivative on actual positive metrics for each sufficiently small \(t\). The path is a cubic truncation of the exponential, with no global matrix-exponential regularity assumption. In this note \(o(t^3)\) refers to a two-sided scalar limit after spatial averaging or at the explicitly tested point.

We use the mixed tensor \(E=\frac12 g^{-1}(\dot g-\mathcal L_Yg)\), \(K=E/N\) and \(D(E)=\operatorname{tr}(E^2)-(\operatorname{tr}E)^2\). The shift sign follows the ADM velocity convention. With the normalized coordinate average and no overall coupling, `adm` is
\[
 L=\operatorname{avg}\sqrt g\left[N(R(g)-2\Lambda)+N^{-1}D(E)\right].
\]
Theorems `scaled_v`, `scaled_ric`, `rate_exact` and `lagrangian_eq` derive the scale factors. For \(N=1+t^2 n(t)\), \(Y=t^2 X(t)\), with `JetVariation` of \(n\) and componentwise `VecJet` of \(X\), the result is
\[
 L=-12a^3H^2+
 t^2\!\left(a\,Q_2(h)+\frac{a^3}{4}\operatorname{avg}(k_{ij}k_{ij})\right)
 +t^3 a\,C(h)+o(t^3).
\]
Here \(Q_2,C\) are `EinsteinVertex.quadratic` and `EinsteinVertex.cubic`. The six-order polarization of \(C\) gives the spatial vertex also for distinct waves. The lapse is proved positive near zero. `JetVariation` controls the amplitude derivative together with all finite spatial derivatives. In particular it includes affine profiles \(n_2+t n_3\), \(X_2+t X_3\).

## Cancellations and checks

* `det_newton` and `det_traceless` give a factorization of the volume correction as \(t^2 f(t)\) with \(f(0)=f'(0)=0\). `volume_cubic` gives \(\sqrt{\det Q}=1+o(t^3)\) pointwise. This makes no claim that the polynomial has determinant one away from zero.
* `commutator` gives \(Q^{-1}\dot Q=tk+t^2[k,h]/2+O(t^3)\) at each point. Cyclicity gives \(\operatorname{tr}(k[k,h])=0\) without a commutativity assumption. `trace_next` checks the third-order trace too, needed for the cross term with \(H\). `trace_cubic` and `square_cubic` prove \(\operatorname{tr}(Q^{-1}\dot Q)=o(t^3)\) and \(\operatorname{tr}((Q^{-1}\dot Q)^2)=t^2\operatorname{tr}(k^2)+o(t^3)\).
* The kinetic background and the cosmological term combine through \(N+N^{-1}-2=(N-1)^2/N\). The scalar-curvature variation at the origin vanishes **locally** for TT \(h\) by contracting the ADM variation of Ricci. Thus the term \(t^2 n(t)R\) has no cubic part. `shift_integral` uses the closed-slice divergence identity for the volume and `spatial_orthogonal` uses transversality of \(k\) to remove the remaining integrated shift contribution.
* `constraints_linear` checks zero background and first variation of \(R-D(K)-2\Lambda\) and of \(\nabla_j K^j{}_i-\partial_i\operatorname{tr}K\). This verifies that vanishing linear lapse and shift are consistent with TT data. `independent` directly proves that the change from setting \(n=X=0\), divided by \(t^3\), tends to zero. These statements are local in amplitude. They neither solve the higher-order constraints nor prove that every linearized TT datum extends to a nonlinear solution on the compact torus.

[Maldacena and Pimentel, §2.4, equations (2.8)–(2.9)](https://arxiv.org/pdf/1104.2846#page=9) give the pure tensor cancellation in the exponential gauge. [Maldacena, §3.2](https://arxiv.org/pdf/astro-ph/0210603#page=14) explains the order counting for lapse and shift in the scalar calculation. The TT result here follows directly from the field identities and integrated estimates above. The calculation is at a single physical time. It does not perform time integration, choose boundary data, quantize the cubic interaction, or fix an overall gravitational coupling.
