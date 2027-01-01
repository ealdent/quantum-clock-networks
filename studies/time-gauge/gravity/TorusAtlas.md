# Full torus tensor data and the cutoff limit of Hamiltonian rates

Import `TorusAtlas`. The namespace is `ADM.Quantum.TorusAtlas`. This is a result about **classical vacuum ADM initial data** on \(T^3\), a Hamiltonian obtained by the canonical pullback, and the infinitesimal rates of its finite restrictions. Scalar field and scalar momentum vanish, \(c\ne0\) and \(\Lambda=3c^2/16\).

## Domain and exact equations

`atlas_exists s hc` constructs one chart with positive radius \(t\) about any reference log scale \(s\). Write \(d=(r,(a,x),(b,y))\) for `State`. The shear coordinates \(a,b\in\mathbb R^5\) are the coordinates of arbitrary constant trace-free tensors in the orthonormal basis of `TorusModuli`. Both \(x,y\) are bounded sequences. The index \(i=(p,\lambda,\beta)\) ranges over all nonzero forward lattice vectors, both polarizations and both standing quadratures. The physical comoving wave coefficients are \(\omega_i x_i,\omega_i y_i\), where
\[
 K_i=|p|_2,\qquad \omega_i=\exp[-(|p|_1+K_i)].
\]
The common domain `Ball` requires
\[
 |e^{-r}-e^{-s}|,\quad \|a\|_\infty,\quad \|b\|_\infty,\quad
 \|x\|_\infty,\quad\|y\|_\infty <t .
\]
All bounds and derivative limits below allow nonzero shear on **both** sides of the canonical pairing. `frame` adds the uniform tensor to the oscillatory Fourier series. For \(X=\mathrm{frame}(a,x)\), \(K=\mathrm{frame}(b,y)\),
\[
 q=e^{2r}(\delta+X),\quad P=e^{-2r}K+Z,\quad \pi=c\,dV(q)+P.
\]
`Atlas.decoded_metric`, `Atlas.decoded_momentum` and `Atlas.W` give the actual fields. The correction \(Z\) pairs to zero with every smooth flat TT test, including constants. `Atlas.q_hom`, `Atlas.readHom`, `Atlas.q_amplitude` and `Atlas.readP` recover every coordinate from \(q,P\) at fixed scale.

`Atlas.normal` proves the constraint for every lapse, and `Atlas.shift` gives \(D[U]=\sum_j\operatorname{avg}(U^j)Q_j\). The complete vacuum equations hold iff \(Q=0\) by `Atlas.vacuum_series`. In this formula \(\xi_i=\omega_i x_i\) and \(\eta_i=\omega_i y_i\),
\[
 Q_j=\sum_{(p,\lambda)} p_j(\xi_{p\lambda 0}\eta_{p\lambda 1}
                           -\xi_{p\lambda 1}\eta_{p\lambda 0}).
\]
`frame_flux` removes the homogeneous terms by periodicity. `Atlas.charge_sum` treats the unordered sum, `Atlas.cutoff_charge` identifies finite partial sums, and `Atlas.charge_limit` proves convergence. A cancellation between different sites may fail at a finite cutoff. `Atlas.diagonal` gives a neutral subfamily with completely independent shears.

`Atlas.agree` identifies solutions from overlapping charts with the same \(c\). `Atlas.unique_projected` and `Atlas.unique_vacuum` are local uniqueness results for individual complementary corrections with spatial Fourier certificate `Mcost (fun _ : ℝ => A) (2*u.M)`. They do not compare all smooth vacuum data modulo diffeomorphisms.

## Canonical normalization and finite sections

The clock variable \(r\) is log scale. Set \(h=-c/4\). `Atlas.has_tangent`, `Atlas.scale_law` and `Atlas.canonical` give
\[
 H=-h\,2\operatorname{avg}(P:q),\qquad
 \langle\pi,dq[v]\rangle
 = c\,dV(q)[dq[v]] + b\cdot v_a +
    \sum_i \eta_i\,\omega_i v_{x,i} - \frac{v_r}{h}H.
\]
Thus the finite log-scale Hamilton equations use \(\kappa=1/h=-4/c\). `cutoff S` keeps the scale and both entire shear sectors. Its finite site set \(S\) retains both quadratures of each selected \((p,\lambda)\). The directed limit uses all finite sets ordered by inclusion. `cutoff_eq` factors it through `project S` in physical amplitudes and `includeFinite S` for zero extension. `Atlas.uniform_ball` gives the common finite bounds \(|\xi_i|,|\eta_i|<t\omega_i\). The nonlinear field \(Z\) may keep infinite support under any cutoff.

`Atlas.finiteH S` restricts the common Hamiltonian along this inclusion. `Atlas.restriction`, `Atlas.finite_derivative` and `Atlas.flow_agrees` identify its data, Hamiltonian, differential and canonical field with the separately constructed `TorusModuli.Chart` wherever both are defined. No lower bound on radii chosen independently by other solvers is assumed. `Atlas.finite_vacuum` holds throughout the common finite domain.

## What converges

The main technical device is one simultaneous solve on a larger internal space with wave envelope \(K_i^4\omega_i\). Its Fourier costs are summable by `LatticeAtlas.reserve`. The physical chart composes it with a linear map \(W=\)`weaken`, leaving scale and shears fixed and dividing the two normalized wave inputs by \(K_i^4\). For \(C_S=\)`cutoff S`, `cutoff_bound` and `operator_limit` give
\[
 \|W C_S-W\|\ \leq\ \sup_{(p,\lambda)\notin S} K_i^{-4}\ \longrightarrow 0.
\]
This works even for normalized input tails that stay a fixed distance from every finite section. `Ball.analytic` decodes the angular variables throughout the open ball.

* `Atlas.H_jets` proves real analyticity, uniform convergence of values and operator-norm convergence of the first and **every fixed order** of Fréchet derivatives of \(H\circ C_S\) to those of \(H\), uniformly on each compact subset of the common domain.
* `Atlas.q_jets`, `Atlas.P_jets`, `Atlas.W_jets` and `Atlas.Z_jets` prove the same for each component of \(q,P,\pi,Z\), jointly in the Banach input and spatial position. The cutoff is \(C_S\times\mathrm{id}\). This includes mixed spatial and input derivatives uniformly on any compact input set times a compact spatial fundamental cell. An infinite-dimensional closed ball of positive radius is generally noncompact.
* `Atlas.fields_test`, `Atlas.H_test` and `Atlas.finite_test` are direct directional versions. In particular \(dH_S(\mathrm{project}_S\,d)[\mathrm{project}_S\,v]\to dH(d)[v]\) for arbitrary fixed normalized directions, including directions with infinite support.
* `Atlas.wave_limit`, `Atlas.shear_limit` and `Atlas.retained` apply to the actual finite canonical fields. Each fixed physical amplitude uses a direction of normalized size \(1/\omega_i\). The two limits are \(V_i=\kappa\,dH(d)[\partial_{\eta_i}]\) and \(F_i=-\kappa\,dH(d)[\partial_{\xi_i}]\). `Atlas.symplectic_limit` tests arbitrary directions at once.
* `Atlas.velocity_strong` and `Atlas.force_strong` give a stronger conclusion. The zero-extended physical rate spectra converge **in weighted \(\ell^1\)**, uniformly on compact input sets,
\[
 \sum_i\omega_i |V_{S,i}-V_i|\to0,\qquad
 \sum_i\omega_i |F_{S,i}-F_i|\to0 .
\]
  `dual_bound` uses finite sign tests. An arbitrary bounded functional on \(\ell^\infty\) can have a singular part invisible to coordinates. `weak_sum` uses \(W\) to justify genuine sequence reconstruction. `Atlas.velocity_series` and `Atlas.force_series` prove the action on every bounded normalized wave test \(z\) is precisely the unconditional sum \(\sum_i\omega_i z_i V_i\) or \(\sum_i\omega_i z_i F_i\).

`infinite_example` activates all five shear pairs and every wave quadrature. Both the full datum and **every** finite section solve all vacuum constraints. The discarded sup norm is always at least \(t/2\), while the two weighted \(\ell^1\) errors tend to zero.

## Why the input norm cannot support the usual ODE argument

The physical test direction `wave i b` has unit comoving amplitude at that site. `Atlas.force_slope` differentiates the actual Hamiltonian force on the one-mode position line at the reference state via equality of germs with `LatticeChart`. The slope is
\[
 -\kappa\, e^s |p|^2/2.
\]
This line has zero TT momentum, so nearby points are exact neutral vacuum data by `Atlas.at_rest`. The same factor \(\omega_i\) used to measure input amplitude and output momentum cancels in the operator estimate. `Atlas.force_unbounded` violates every putative local bound from the background. `Atlas.no_bounded_rate` and `Atlas.no_lipschitz` exclude a momentum-rate map with even a one-point Lipschitz bound there in the same weighted sup norm. Matching just one quadrature per site on the neutral constraint set already suffices. The weighted dual estimates above involve multiplication by \(\omega_i\), whereas representability in the input space requires boundedness after division by \(\omega_i\).

This excludes a direct locally Lipschitz Banach ODE in this norm. It leaves open evolution on a scale of spaces, weaker solution concepts, and evolution constructed from spacetime geometry. No convergence of trajectories, preservation of the proposed slice by a spacetime evolution, or quantization is asserted.

## A possible route to local spacetime dynamics, outside the Lean results

For the free equations, assigning momentum one fewer spatial derivative than position leaves one derivative of loss on each Hamilton equation. An estimate of that order for the nonlinear equations needs a separate argument. In this gauge the trace reconstruction already involves the scalar curvature. Around flat TT data its linearization vanishes, but for a perturbed metric the linearization can contain second derivatives of the TT variation. Differentiating the transpose in the Hamiltonian gradient could bring another two derivatives. The flat spectrum alone cannot establish an order-one bound after reweighting.

A different route would start from an analytic Einstein development in a spacetime gauge with a known local existence argument. Solve for nearby torus embeddings \(I\) into that spacetime and recover the time-dependent spatial data from these embeddings. Let \(\Pi\) be the flat orthogonal projection onto the complement of TT tensors, including the constant trace. At each desired log scale solve
\[
 \mathcal F_s(I)=\Pi(I^*g-e^{2s}\delta)=0.
\]
In normal and tangential variables \(\delta I=N n+dI\cdot Y\), the linearization is \(\Pi(2N B+\mathcal L_Y q)\), choosing the second fundamental form \(B\) by the normal-variation convention. No derivative of \(N\) occurs. At de Sitter, \(q=a^2\delta,\ B=h q\), \(h\ne0\). For target \(a^2 T\) in the complement, the trace fixes \(6hN+2\operatorname{div}Y=\operatorname{tr}T\). Taking divergence of the trace-free part gives
\[
 (\Delta+\tfrac13\nabla\operatorname{div})Y
   = \operatorname{div}\big(T-\tfrac13\operatorname{tr}(T)\delta\big).
\]
At nonzero frequencies the eigenvalues are \(-|p|^2\) and \(-4|p|^2/3\). Fix the translation freedom by zero mean for \(Y\). Trace and divergence determine the projected tensor, and the homogeneous trace fixes the mean lapse.

On the analytic Wiener space \(A_\rho\) with \(\ell^1\) weight \(e^{\rho |p|_1}\), this inverse gives \(N\in A_\rho\) and \(Y\in A_\rho^1\) from \(T\in A_\rho\). Smallness of \(q-a^2\delta\) in \(A_\rho^1\) and of \(B-hq\) in \(A_\rho\) would give the same estimate by a Neumann series. An embedding update costs spatial regularity when \(B\) and \(q\) are recomputed. A Newton scheme could spend a geometric sequence of strip widths. For example, a bound \(\|\Delta I\|_{\rho-\eta,2}\le C\eta^{-2}\|\mathcal F_s\|_\rho\) and a uniform quadratic Taylor bound in the \(A_{\rho-\eta}^2\) norm would give \(e_{j+1}\le C' \eta_j^{-4} e_j^2\), which converges for sufficiently small \(e_0\) with \(\eta_j\) proportional to \(2^{-j}\).

The remaining work includes an analytic development with radius to spare, uniform composition and embedding estimates through the Newton iteration, analytic dependence on the scale with the initial embedding fixed, matching the new TT coefficients and complementary ball on every slice, fixing the time-dependent residual translation, and proving that pulling back the ADM action yields the limiting test equations. The output may require a smaller analytic radius than the initial data. The present fixed-envelope theorem does not supply that radius margin.
