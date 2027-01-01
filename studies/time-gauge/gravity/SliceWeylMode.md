# Tidal fields of the linearized torus vacuum

Import `SliceWeylMode` for the spacetime calculation and `SliceWeylModePacket` for the bridge to `SliceWeylPacket`. All new definitions and theorems are in `ADM.Slice.Tidal.Mode`. The spatial period is \(2\pi\) in each marked direction, with normalized spatial average.

## The metric and its dynamics

Write \(a=\exp(Ht)\), \(H=-c/4\), \(\Lambda=3H^2\), \(d\eta/dt=1/a\), and \(k=|p|\) for \(p\in\mathbb Z^3\). For a real symmetric trace-free polarization \(A\) with \(p^iA_{ij}=0\), take \(S=\sin(p\cdot y+r)\), \(S_\perp=\cos(p\cdot y+r)\). The mode has \(A:A=2\) for \(p\ne0\). Phases \(0,\pi/2\) give the two unit standing quadratures. For \(p=0\) take \(r=\pi/2\) and \(A:A=1\).

`canonical_form` and `adm_limit` identify the canonical two-form and the actual moving ADM coefficient
\[
  \mathcal H=P^2/a^3 + a k^2 x^2/4 .
\]
The pairing premise follows from `LatticeTT.normalized` or `normalized_homogeneous`. `spatial_direction` identifies the metric tangent in that limit with the one in
\[
  g_e=a^2[-d\eta^2+(\delta_{ij}+ e x(t)A_{ij} S)\,dy^i dy^j].
\]
`spacetime_jet` verifies the first and second partials by differentiating the functions. `spacetime_dual` verifies the actual inverse near \(e=0\) at each event. From Hamilton's equations we get \(x'=2P/a^2\) and \(x''+2Ha x'+k^2x=0\), with primes denoting conformal derivatives. `background_vacuum` and `linearized_vacuum` verify that every component of \({\rm Ric}(g_e)-\Lambda g_e\) has value and first derivative zero at \(e=0\). No higher-order Einstein equation is imposed.

## Curvature, gauge, and the two fields

Use signature \((-+++)\) and \(R^i{}_{jkl}=\partial_k\Gamma^i_{lj}-\partial_l\Gamma^i_{kj}+\cdots\). `riemann` uses the all-lowered coordinate formula with the first-kind connection. `curvature_connection` checks its derivative part. `weyl` subtracts \(g\owedge{\rm Ric}/2\) and adds \(R\,g\owedge g/12\), with the four-term product `kul`. `Dual.weyl_trace_free` and `Dual.conformal` prove trace cancellation and exact conformal scaling of that formula.

`spacetimeWeyl_deriv` computes the derivative of the resulting tensor. For a local \(C^3\) vector \(X\), `move_jacobian` and `pull_derivative` differentiate the pullback of \(e^{2f}\eta_{\rm flat}\) along \(z\mapsto z+eX(z)\) and divide by the background factor. The result is \(\partial_i X_j+\partial_j X_i+2X(f)\eta_{{\rm flat},ij}\). `pull_invariant` proves its Hessian contributes zero linear Weyl. `invariant` permits any \(C^2\) scalar instead of \(X(f)\). This is infinitesimal coordinate and conformal gauge independence on the conformally flat background.

Define \(\mathcal E_{ij}=C_{0i0j}\) and \(\mathcal B_{ij}=\epsilon_i{}^{kl}C_{klj0}/2\) for the **conformal** linear Weyl tensor. Let \(J_p\) be cross product with \(p\) on the first spatial index, as in `LatticeTT.turn`. The projections give
\[
  \mathcal E=(k^2x-x'')S A/4,\qquad
  \mathcal B=x'S_\perp J_p A/2 .
\]
For \(k>0\), let \(C,D\) rotate by \(C'=kD,\ D'=-kC\). Then \(x=(C-HaD/k)/a\), \(P=akD/2\). `solution_complete` covers every real solution. `electric_solution` and `magnetic_solution` give
\[
  \mathcal E=k^2 C S A/(2a),\qquad
  \mathcal B=k D S_\perp J_p A/(2a).
\]
`response_eq` multiplies by \(a^2\) for the all-lowered physical coordinate tensor. `local_solution` instead multiplies by \(a^{-2}\) for the orthonormal tetrad relative to the conformal components. A varied frame would multiply zero at background order, as in `tetrad_weight`.

`electric_zero` and `magnetic_zero` give \(\mathcal E=H P A/a,\ \mathcal B=0\) for the homogeneous mode. Its momentum is constant. `homogeneous_commutes` proves the zero Poisson bracket, and `momentum_commutes` gives the algebraic counterpart for commuting momenta on a common invariant domain.

## Exact radiative normalization

`determinant` gives \(k/2\) for the map from the rotating plane to \((x,P)\). `unit_determinant` therefore uses \(C_0=\sqrt{2/k}\,Q,\ D_0=\sqrt{2/k}\,P_0\) for a canonical free pair. Adopt \(Q=\sqrt{\hbar/2}(a+a^\dagger)\), \(P_0=i\sqrt{\hbar/2}(a^\dagger-a)\). For a real reading \(F(r,Q,P_0)\), the standing creation coefficient is
\[
 L(r)=\sqrt{\hbar/2}\,[F(r,1,0)+i F(r,0,1)].
\]
`signedCreation` selects \((L(\pi/2)-i L(0))/\sqrt2\). At the opposite momentum the sign changes. `signed_norm` proves both coefficients together preserve the squared norm. The magnetic sign is positive for these conventions.

For the spatial profile multiplier \(b_p=\) `Tidal.area` and the actual polarizations `LatticeTT.pol`, `packet_link` gives the signed, smeared creation coefficient
\[
 b_p\frac{\sqrt\hbar}{2a}\sqrt{k^3/2}\, e^{i(k\eta-p\cdot y)}
 \begin{cases}A_{ij} & \mathcal E_{ij},\\ (J_pA)_{ij}/k & \mathcal B_{ij}.\end{cases}
\]
`radiative_eq` identifies the whole function on signed momenta and polarizations with \(\sqrt\hbar/(2a)\) times `Tidal.packet` at \(\eta(t)\), including the omitted radiative zero slot. `packet_local` gives the tetrad factor \(\sqrt\hbar/(2a^3)\). These results identify free-field coefficients. They do not assert a nonlinear causal algebra or a quantum reduction of the full ADM theory.
