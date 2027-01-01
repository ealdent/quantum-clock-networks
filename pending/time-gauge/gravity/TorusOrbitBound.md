# Semiclassical propagation from a single point estimate

Namespace `ADM.Quantum.Osgood`. Import `TorusOrbitBoundTail` for everything. This builds on `TorusOrbitFlowCanonical`, `TorusMetricProjection`, `TorusRateData`, `TorusSmoothRaw` and `TorusSmoothDominated`. All operators use the existing clipped, spatially infinite Einstein chart. Let \(s\) be the central log scale, \(t\) the elapsed log scale, \(a>0\) the chart window radius, \(0\le T\le a\), \(c\ne0\) and
\[
  \mathcal H(d)=(-4/c) H_{\rm atlas}(d),\qquad
  d=(s+t,q,p),\qquad \Phi_D(f)=f\log(D/f),\quad\Phi_D(0)=0 .
\]
The quantum limit takes \(\hbar\downarrow0\) at arbitrary fixed positive frame widths. The same width is used for both standing quadratures at each site.

**Result.** On the charge-zero Hilbert space a single classical point comparison suffices to propagate the normalized Haar law of the translation orbit. The proof uses auxiliary operators on the full Fock space. It does not select an angle, differentiate any minimum, assume fixed stabilizers, or posit a limiting transport function. All assertions below are conditional on the indicated classical estimates. The operators, preparable initial states, coefficient formulas, removal of the spatial cutoff and passage from these estimates to the quantum limit are constructed.

## Entry points

* `einstein_orbit` takes `StrongPath`, `RegularError`, `BoundNine` and the initial vacuum constraint. The comparison function may use any weak-chart formula satisfying these hypotheses. No reference equation of motion or time derivative of the path is assumed at this level.
* `StrongPath.prepare` also returns the actual orbit minimum, `Barrier`, `ChartTrack` and `Propagates`. `StrongPath.fixed` uses the projected full coherent packet if the initial displacement is square summable. `StrongPath.canonical_equation` proves the canonical equation for **every** translation-invariant smooth finite cylinder on \(|t|<T\). `StrongPath.shears` gives all five pairs of homogeneous rates. The derivatives are conclusions from uniform convergence of values and of quantum commutator expectations. A particular gauge choice for noninvariant coordinates is outside this conclusion.
* `GraphBound.nine` and `WeightedPath.nine` derive `BoundNine` from ordinary physical estimates with no clipping derivatives in the hypotheses. `WeightedPath.prepare` and `WeightedPath.shears` carry these inputs to the output.
* `PhysicalEstimates.prepare` is the specialization to the actual Hamiltonian Hessian plus the physical position square. This route takes a strong reference solution and the remaining graph estimates below. `Center.regular` proves the required frequency and smoothness bounds directly for this energy.
* `Barrier.propagate`, `.readout`, `.localized` also handle general subnormalized input vectors at fixed widths with vanishing initial comparison mean, and the existing localization and reading tests. `PointTests.barrier` turns point estimates into a true orbit comparison when one has finite approximations directly.

For a normalized packet \(\psi_h\) and the reference labels \(\alpha_t\), the conclusion is
\[
 \sup_{|t|\le T}
 \left|\operatorname{Husimi}_{h}(\psi_h(t))[f]
   -\int_{\mathbb T^3} f(\theta\cdot\alpha_t)\,d\theta_{\rm Haar}\right|
 \longrightarrow0
\]
for every bounded continuous real function of the countable raw labels. For an invariant detector the corresponding vector error converges uniformly to zero in Hilbert norm. The preparation is independent of subsequent tests. `Propagates` also gives initial energy decay and the earlier vector localization and energy readouts. The exact translation projection and the limiting orbit average are essential when the orbit contains distinct points.

## The point comparison

`StrongPath` requires coefficient continuity, \(\|x(t)\|,\|p(t)\|\le a/4\) in the input norm and a single initial zero. The error \(E(d)=e(\mathrm{weaken}\ d)\) must be nonnegative and control each squared coordinate difference separately on the full physical box at these times. The loss factors may differ by coordinate. The normalization divides each physical wave entry by its envelope \(b_i/a=\exp(-\nu_i)\), \(\nu_i=|k_i|_1+|k_i|_2\). The weak chart divides those normalized entries by a further \(|k_i|_2^4\).

`RegularError` asks for \(C^2\) regularity of \(e\) at each point in the compact closure of the weakened box, including the time variable, and a common polynomial upper bound on physical single-wave derivatives. The latter can have any fixed polynomial degree. For the concrete quadratic below the proved degree is zero.

`BoundNine` is precisely the following estimate, with both clip Jacobians included. For every raw pair \(X,P\), put \(d=(s+t,\mathcal C X,\mathcal C P)\), let \(L=\nabla E(d)\), \(M=\nabla\mathcal H(d)\), and \(J_{\mathcal C}=\operatorname{diag}(D\mathcal C_X,D\mathcal C_P)\,J\,\operatorname{diag}(D\mathcal C_X,D\mathcal C_P)^*\). Require
\[
 \big|\partial_t E(d)+\langle L,J_{\mathcal C}M\rangle\big|
       \le C\Phi_D(E(d)).
\]
The derivatives here are ordinary derivatives on the time, shear and wave blocks. In Lean the left side is `|flowError ...|`. `physical_cylinder` proves the exact finite bracket starting from the circular quantum frame. The width factors cancel between the two chiralities. `clock_rapid` proves uniform rapid decay for the true Hamiltonian gradient, using the actual gauge, its analytic dependence on the weakened compact box and the spatial torus, and the TT readouts. `RegularError.summable` proves convergence of the infinite pairing. `exact_section`, `uniform_transport` and `RegularError.trials` show that evaluating \(e\) on finite projections gives all necessary finite tests with uniformly approximating transports. Only the test is projected. The Hamiltonian still sees the whole clipped input. The construction uses a time collar so two-sided derivative statements also hold at the endpoints.

## A minimum without regularity of a minimizing angle

Compactness of the weakened chart and finite coordinate approximation give uniform angular continuity (`angular_read`). The minimum over a compact angle cube defines an invariant bounded detector. Translation covariance of the full clipped Hamiltonian gives the translated trial and its exact transport. For each accuracy a single finite angular net and a common mode set suffice. To combine tests use
\[
 m_\delta(x,y)=\tfrac12(x+y+\delta-\sqrt{(x-y)^2+\delta^2}).
\]
It lies between \(\min(x,y)\) and \(\min(x,y)+\delta/2\). The two derivative shares are nonnegative and sum to one. Their weighted average of the input **values** is at most \(m_\delta\). Thus affine supporting-line bounds on transport with nonnegative slope survive each combination without loss. `Trial.smaller_total`, `Trial.Safe.smaller` and `finite_minimum` verify this and the finite derivative bounds. `Barrier.of_grid` and `PointTests.barrier` complete the construction. A finite grid usually breaks invariance. These auxiliary operators act on the full Hilbert space and occur only between neutral vectors. They need not preserve the physical subspace.

## Quantitative quantum comparison

For each \(\varepsilon>0\) a `Trial` is a bounded finite time-dependent cylinder \(B\), with spatial \(C^2\) bounds on the interval and pointwise time derivative with locally uniform difference-quotient bound. Its values may be signed. `Dominates` requires \(|B-F|\le\varepsilon\) and for \(0<r\le D/e\)
\[
 |\partial_t B+\{B,K\}|
 \ \le\ C(\log(D/r)-1)(F+\varepsilon)+Cr+\varepsilon.
\]
Either \(|\partial_t B+\{B,K\}|\le C\Phi_D(B)+\varepsilon\) for nonnegative \(B\) or the same inequality with \(F\) suffices (`Dominates.of_approx`, `.of_target`). `unrestricted_commutator` applies the finite-block estimate with spectator modes and passes to the full operator. `Dominates.witness` differentiates the auxiliary expectation on the neutral trajectory. Positivity allows averaging each affine bound, even for mass at most one.

Write \(Y\) for the target mean and \(W\) for this auxiliary expectation. Put \(\eta=\varepsilon+M_B\hbar\), with \(M_B\) independent of the outer spatial cutoff. On a time ray of length \(t\), \(W+2\varepsilon+\eta(T-t)\) dominates \(Y+\varepsilon\). `Witness.control` in both time directions gives
\[
  Y(t)\le D(A/D)^{\exp(-CT)}
\]
if \(A>0\), \(Y(0)+3\varepsilon+\eta T\le A\), and the right side is at most \(D/e\). This argument requires no convergence of the signed derivatives as the inner approximations improve. The qualitative limit fixes an inner trial before sending \(\hbar\) to zero. It provides no universal power rate for the resulting quantization.

## Concrete Hessian energy and active-site estimates

The stronger physical route replaces `BoundNine` by inequalities on the ordinary chart. Let \(Z(\tau)\) denote data at absolute log scale \(\tau\), with first component \(\tau\). Write \(z=Z(d_1)\), \(b=d-z\), \(M_0=D\mathcal H(z)\), \(A=D^2\mathcal H(z)b\), and \(R=M-M_0-A\). Derivatives of \(\mathcal H\) have the exact atlas factor \(-4/c\). For the normalization of the correspondence argument take the real parameter \(r=2H=-c/2\), \(H=-c/4\). `Center.reference_value` gives the actual formula
\[
 E(d)=\frac r2 A(b)+\sum_{g=1}^5 b_{q,g}^2+\sum_{\rm waves} b_{q,i}^2.
\]
The entries in the last sum are **physical**, including both polarizations and both standing quadratures. `massForm` defines the infinite term by a summable series of continuous bilinear forms, with the loss of four powers exactly undone. `mass_wave` gives the corresponding derivative \(2b_{q,i}\). The Hessian is the genuine Fréchet Hessian of \(\mathcal H\). `linearTerm_eq_weak` identifies it with the pullback from the weak chart. `Center.test_position` proves \((L-rA)_p=0\).

A `Center` is \(C^2\) after weakening on the entire closed window and remains in the input box on that window. `linearTerm_control` proves a uniform bound for the Hessian on physical single-mode tests. The proof uses the gauge's analytic spatial tensor fields on a compact time-space chart to get one Lipschitz estimate for **every** Fourier coefficient, via the bounded TT test tensors. Taking the one-sided derivative on the segment between two chart points gives the claimed bound. Consequently the entire `RegularError` condition, including spatial frame behavior, holds for `referenceCost` without an additional Sobolev hypothesis.

An `Advected` center is a stronger classical input. It has the canonical chart rates for each mode and shear pair, with velocities in the original chart space, differentiating the curve after weakening. `TangentChart.action` proves that the ordinary infinite canonical bracket with \(M_0\) is exactly the differential on this tangent. Its proof uses the summable expansion of weakened directions, since finite sections are generally not norm dense in the original weighted supremum space. `Advected.frozen_deriv` proves
\[
 \partial_t E(d)+\langle L,J M_0\rangle
   = \left.\frac{d}{d\tau}\right|_{\tau=d_1}
       \frac r2 D^2\mathcal H(Z(\tau))[b,b] ,
\]
with \(b\) held fixed. Thus the moving-energy assumption concerns the change of a known quadratic form.

The skew term \(\langle A,J_{\mathcal C} A\rangle\) vanishes exactly, block by block. `split_band` gives the remaining terms
\[
 \langle L-rA,J_{\mathcal C}A\rangle+
 \langle L,J_{\mathcal C}R\rangle+
 \langle L,(J_{\mathcal C}-J)M_0\rangle .
\]
No inverse of the clip Jacobian is taken. For a real standing pair or one homogeneous component let \(g_i\) be the sum of absolute normalized entry errors at this site, over position and momentum. If \(g_i<a/16\), the actual radial clip is strictly inside its identity region in both blocks (`waveVector_near`, `clipSingle_near`). This uses its verified lower bound on output length outside that region and the quarter-window reference bound. Else \(1\le16g_i/a\). `ClipBound.activation` bounds the absolute value of the last term on the site by
\[
 (128/a)J_*^2 |L_i|_1 |(M_0)_i|_1 g_i ,
\]
where \(J_*\) bounds the clip derivatives. This estimate is specific to the given clip. A general profile that folds back to zero need not satisfy it. No separate raw-label penalty enters this construction.

`PhysicalEstimates` displays the remaining **classical inputs** on the whole unprojected chart box at comparison times. The norm for one band in the following formulas is the sum of absolute component values. Every sum is required to be bounded uniformly over finite sections, including all five homogeneous pairs.

1. \(0\le E\le D/\exp(1)\), the quarter-window condition on the reference, and coordinate coercivity giving \(g_i^2\le m_i E\). The precise \(m_i\) is `margin` from the coordinate weights.
2. The absolute derivative of the frozen quadratic form above is at most \(C\Phi_D(E)\).
3. For positive weights \(W_i\), the ordinary graph bound
\[
 \sum_i\big(|(L-rA)_{q,i}|_1^2+|A_{p,i}|_1^2+
       W_i^{-2}|L_i|_1^2+W_i^2|R_i|_1^2\big)\le C E.
\]
4. The center alone satisfies \(\sum_i W_i^2|(M_0)_i|_1^2m_i\le C\).

The last estimate follows from an analytic margin by `surplus_envelope`. Set \(\kappa_i=|k_i|_2\) on waves and \(1\) on shears, and \(\gamma_i=b_i/a\). It suffices that \(W_i\le\kappa_i^n\), \(m_i\gamma_i^2\le B\kappa_i^2\), and \(|(M_0)_i|_1\le B\gamma_i\exp(-\delta\kappa_i)\) with fixed positive \(\delta\). The proof majorizes by a constant times \(\kappa_i^{-4}\), summable on this lattice.

`WeightedAt.graph` combines the squares by Young's inequality. `ClipBound.infinite` passes to the full bracket, and `PhysicalEstimates.nine` yields the desired point inequality with, for example, coefficient \((1+J_*^2)(2+64/a)\,2C\). `PhysicalEstimates.prepare` then proves the packet conclusion. This last route assumes a classical solution. The more general `StrongPath` route requires a point comparison and derives Hamilton equations for invariant readouts without assuming that solution.

## Scope

This verifies the comparison and propagation implication for the existing clipped Einstein Hamiltonian with the spatial cutoff removed first. The graph estimates are sufficient hypotheses. A nonlinear PDE proof of those estimates and the construction of a regular reference solution remain separate. In particular, the uniform weighted remainder and moving-form estimates remain substantive inputs. The results give qualitative uniform-in-time convergence for one interval of the chart. They do not control growing raw-coordinate windows at a fixed rate, unbounded readouts, or an unregularized Hamiltonian outside the chart. The auxiliary angular approximation uses the full Hilbert space only in the proof. The initial and evolved states and the physical measurements are in the neutral sector.

## Verification

The 75 `TorusOrbitBound*.lean` modules have a single entry point in `TorusOrbitBoundTail`. The source count is 8,131 lines. Each module passed Lean 4.24.0 with `--trust=0 -DwarningAsError=true -j2` and private local outputs. An import audit with `#print axioms` covered all 401 public declarations, including 281 theorems. It found only `propext`, `Classical.choice` and `Quot.sound`. The existing anti-Wick, packet and chart dependencies were reused. No new Mathlib overlay was needed beyond those in the earlier Osgood and orbit modules.
