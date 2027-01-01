# What the quantum propagation proof needs from classical gravity

The result concerns the full countable system of clipped tensor modes and five homogeneous shear pairs in the local torus chart. It uses the physical subspace annihilated by all three translation charges. The spatial limit is taken at fixed positive Planck constant. The statements below use `ADM.Quantum.Osgood` and the `TorusOsgood*.lean` files.

**Two results have different inputs.** The full Einstein generator satisfies the commutator theorem `clock_commutator` with no classical orbit assumptions. The propagation theorems `Comparison.readout` and `Comparison.localized` also require a classical comparison function and its ordinary transport estimates. They work for any such function.

## The clock and the tests

Write \(h=\hbar>0\). Fix `TorusAtlas.Atlas s c`, a `Clip.Window` of size \(a>0\), the shear width \(\rho\) and the wave widths of a fixed frame \(\beta\). Vary the Planck constant with those widths fixed. Time \(t\) is relative to the chart center \(s\). The prescribed energy is evaluated at \(s+t\) clamped to \([s-a,s+a]\). In particular \(T\le a\) gives the unmodified chart interval. The modewise phase-space clip \(C\) remains in force.

A `Detector` is a bounded measurable real function of the complex labels, invariant under the three translation actions. Put
\[
 T_h(B)=T\big(z\mapsto B(\sqrt h\,z)\big)\big|_{\rm neutral}.
\]
Here \(T\) is the existing anti-Wick compression in the standard Gaussian law. In the formulas for physical symbols the decoding of the fixed frame widths is included in \(B\). The variable \(\sqrt h\,z\) has unit-frame scaling. For instance \(K_t=(-4/c)H_{\rm atlas}(s+t,C\,\cdot)\) in those coordinates, with the time convention above. `clockK` includes the dilation already. `clock_flow` identifies the evolution for \(T_h(K_t)\) with
\[
 U_h(t)=\texttt{Clip.continuum.evolve}\big((-4/c)/h,s,s+t\big)
\]
on the physical Hilbert space. `clockU` names this same unitary.

## A bound for the full Hamiltonian

Fix any finite set of wave sites \(R\), with all shears retained. For a bounded invariant real test \(B\) depending only on these modes, suppose its unit-frame cylinder profile is \(C^2\) with bounded first and second real derivatives. There is a finite constant for which
\[
 \left\|\frac{i}{h}[T_h(K_t),T_h(B)]-T_h(\{B,K_t\})\right\|
 \le C_R(B)\,h .
\]
The constant is uniform in time and \(h\). It can grow with \(R\). `clock_commutator` gives \(C_R=j_R k\), where `generator_cost` constructs \(j_R\) and the sum of squared low second Wirtinger derivatives of the dilated test is at most \(h^2 k^2\). `profile_cost` obtains such a bound from the unit-frame derivatives. Neither a high-frequency bound on the fixed widths nor an outer dimension factor occurs.

The sign here matters. At fixed \(h\), use \(z=(Q+iP)/\sqrt{2h}\), so the coherent transform has antiholomorphic range. The paper's holomorphic variable is \(Z=\sqrt h\,\bar z\). A derivative `grad` is \(\partial_z\). `canonical_bracket` and `fullBracket_formula` give
\[
 \frac{2}{h}\operatorname{Im}\sum_i\overline{\partial_{z_i}K}\,\partial_{z_i}B
 = \sum_{i\in R}\left(B_{Q_i}K_{P_i}-B_{P_i}K_{Q_i}\right)
\]
in frame quadratures, including the shears in the indexing set. `clock_interior_grad` takes the derivative of the actual infinite symbol by freezing the exterior coordinates. `bracket_units` cancels both factors of \(\sqrt h\) with \(1/h\) exactly.

The following steps prove the estimate.

* `gaussian_line` and `gaussian_adjoint` integrate by parts in the finite complex Gaussian measure. The normalized ladder built with \(\partial_z\) and \(z-\partial_{\bar z}\) is a complete orthonormal basis by `gaussian_orthonormal`, `gauss_total` and `gauss_sum`. Completeness uses `TorusGaussianDensity` via `TorusGaussianSums`. `BddTwo.symbol` produces all required coefficient identities from real \(C^2\) bounds. There is no assumption about a domain of closed unbounded creation operators.
* For a low set \(S\) the raw cost in `cost` is
\[
 d_S(B)=\sum_{j\notin S}|\partial_{z_j}B|^2
       +\tfrac12\sum_{j,k\in S}|\partial_{z_j}\partial_{z_k}B|^2 .
\]
  The defect in the compressed product counts positive ladder levels once. The derivative counts a level by its total occupation \(n=n_L+n_H\). The difference satisfies \((n-1)_+\le n_H+n_L(n_L-1)/2\). Parseval and Cauchy–Schwarz give `antiWick_bound`, with right side \(2bd\) if \(d_S(K)\le h b^2\) and \(d_S(B)\le h d^2\). When \(B\) depends only on \(S\), its positive high levels vanish and one can discard the high sums for both symbols. `fixed_test` uses exactly this cancellation. This is the estimate in Correspondence §4 (12), using a single pointwise sum bound.
* `packet_commutator`, `mixed_commutator` and `tower_mixed` give the weighted version in Review (D). For a normalized positive operator expectation \(\sigma\), the absolute expected commutator error is bounded by
\[
 2\sqrt{\sigma(T(d_S(K)/h))}\sqrt{\sigma(T(d_S(B)/h))}.
\]
  This applies to finite symbols with arbitrary correlated exterior modes. `slice_sum` and `spectator_extend` prove the operator identities on every exterior occupation sector. The mixed estimate uses positivity of quadratic forms, without a density matrix decomposition.
* `point_slice`, `generator_cost` and `clock_sections` use the real chart and the actual smooth clip. At fixed \(R\), varying retained coordinates changes the clipped point by a finite smooth map plus a fixed exterior contribution. Its first two derivative bounds follow from `TorusClipProfiles`. The chart Hamiltonian has bounded first and second derivatives on the common compact image in the weaker norm. This proves the required low Hessian estimate for every larger section.
* `clock_limit`, `bracket_converges` and `bracket_limit` pass to the Hamiltonian and its tested Poisson bracket at fixed \(h\). The bracket proof evaluates a continuous derivative contraction on the converging data in the weaker chart. The symbols converge pointwise with a common bound. `BoundedLimit.strong` and `Sections.error` pass the uniform operator estimate by strong convergence on every vector. The argument needs no operator-norm convergence of derivatives of the infinite symbol.

## The classical input

A `Comparison T D C β ρ w F G` contains only classical hypotheses on \(h\)-independent invariant real functions, with \(D>0\) and \(C\ge0\).

1. On \(|t|\le T\), \(F_t\ge0\) and \(|G_t|\le C\Phi(F_t)\) on all labels, where \(\Phi(x)=x\log(D/x)\), \(\Phi(0)=0\).
2. For every \(\eta>0\), `ClassicalTest` supplies a fixed finite invariant cylinder \(B_t\), its time derivative \(V_t\), and a common finite bound on the first and second real phase derivatives of the profile. At each time in the interval
\[
 \sup|F_t-B_t|\le\eta,\qquad
 \sup|V_t+\{B_t,K_t\}-G_t|\le\eta .
\]
   \(G,B,V\) are continuous in time in the uniform norm on labels, with functions defined on the real line. The pointwise time derivative of \(B\) is \(V\) on the interval, with the difference quotients locally bounded uniformly in the label near each such time. The cylinder and bounds may depend on \(\eta\). The target \(F\) itself needs no differentiability.

A `Reading T F U α` requires \(|U_t-\alpha(t)|\) uniformly bounded on the interval and uniformly small where \(F_t\) is small. This permits a whole orbit of zeros. `Reading.of_compact` derives the two requirements using `compact_modulus` on a compact continuous image on which the error vanishes when the energy does.

## How the comparison propagates

`ClassicalTest.realize` supplies a constant \(\gamma_\eta\) valid at all \(h\) for this one test. For any physical input \(v\) of norm at most one, write \(Y(t)=\operatorname{Re}\langle U_h(t)v,T_h(F_t)U_h(t)v\rangle\), and define \(J(t)\) with \(G_t\) in place of \(F_t\). `ClockTest.balance` proves
\[
 \left|Y(t)-Y(0)-\int_0^t J(r)\,dr\right|
 \le 2\eta + T(\eta+\gamma_\eta h)=r_{\eta,h}.
\]
This realizes Correspondence §5 (13). The cylinder replacement occurs **after integrating** the Heisenberg identity. The term \(2\eta\) is never divided by \(h\).

`husimi_mass` and `Probe.mean` identify the expectations with positive integrals of mass \(\|v\|^2\). `Law.jensen` proves \(|J|\le C\Phi(Y)\) even for missing mass or \(Y=0\). The supporting affine functions of \(\Phi\) have nonnegative intercept. For a nonnegative \(Y\) satisfying this transport estimate and the integrated balance, `uniform_min` proves in either direction
\[
 \min(Y(t),D/e)\le D\left(\frac{Y(0)+r_{\eta,h}}D\right)^{\exp(-CT)}.
\]
`uniform` removes the minimum when the right side is below \(D/e\), giving (16). `uniform_cap` also removes it under the explicit energy cap. This step uses integrability of \(J\) and the balance alone, without a differentiability premise on \(Y\).

`Comparison.readout` applies to arbitrary families with \(h\to0\), fixed widths, \(\|v_h\|\le1\), and \(Y_h(0)\to0\). First fix the inner approximation at the desired tolerance, then take \(h\) small. `Probe.centered_bound` and compression give
\[
 \sup_{|t|\le T}\left\|
 \left(U_h(t)^*T_h(U_t)U_h(t)-\alpha(t)I\right)v_h\right\|\longrightarrow0 .
\]
Here \(U_t\) denotes the real readout and \(U_h(t)\) denotes the unitary.

## Localization in operator norm

`Comparison.localized` strengthens the iterated limit in Correspondence §7 (21) to a joint limit as in Review. Allow any real invariant measurable detector \(X_h\) of Gaussian labels with \(|X_h|\le1\) and \(|F_0(\sqrt h\,z)X_h(z)|\le\epsilon_h\to0\). Then
\[
 \sup_{|t|\le T}\left\|
 \left(U_h(t)^*T_h(U_t)U_h(t)-\alpha(t)I\right)T(X_h)\right\|_{\rm op}
 \longrightarrow0 .
\]
No packet assumption is required here. `residual_first` and `tower_residual` control leakage from the coherent subspace for a *smooth approximation of \(F_0\) alone*. `Comparison.initial_bound` bounds the initial energy of \(T(X_h)v\) for each \(\|v\|\le1\) by \(2\eta+\epsilon_h+\sqrt{h k_\eta}\). The selector can have discontinuous edges.

`sharp_window` realizes the sharp sublevel selector \(\mathbf1_{\{|F_0(\sqrt h\,z)|\le\epsilon_h\}}\). It is quantized by compression, which need not give a projection. For a norm-one physical vector `Detector.sharp_error` gives
\[
 \|(T(X_h)-I)v\|^2\le Y_h(0)/\epsilon_h .
\]
Thus `sharp_full` guarantees norm tending to one if a normalized family has \(Y_h(0)=o(\epsilon_h)\). `Comparison.attain` constructs a jointly shrinking norm-one limit from any one normalized family with \(Y_h(0)\to0\). It chooses \(\epsilon_h=\sqrt{|Y_h(0)|+h}\). The entire physical space then satisfies the localized operator bound with this same selector. The result gives no lower bound for the norm of an arbitrarily thinner window.

## Scope of this proof

The modules prove the operator estimate for the existing fixed clip and the classical-to-quantum implication. To instantiate the specific orbit comparison of Correspondence §§2–3, one must still prove the classical logarithmic transport estimate and the stated cylinder approximations of the tested observable. The propagation modules do not construct those classical functions, prove the initial packet estimates of §6, derive a Haar law for noninvariant tests, or prove the growing-block criteria in §8. The Hamiltonian part of the approximation, the commutator, its sign, the spatial limit, physical time evolution, the Osgood estimate and localization are verified here. Review (D) is available as an operator expectation estimate. The weighted symbol bounds needed for its improved rates and Correspondence (14)–(15) are outside this proof. The results concern the specified reduced local chart and its fixed clip, with one-time bounds uniform over the interval. They give no path-measure, first-exit or unrestricted quantum-gravity theorem.
