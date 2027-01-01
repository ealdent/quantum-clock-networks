# One analytic vacuum chart for infinitely many tensor modes

Import `LatticeAtlasConvergence`. All results here are in `ADM.Quantum.LatticeAtlas`. The chart solves the **classical initial constraints** on the three-torus, with scalar field and scalar momentum zero and \(\Lambda=3c^2/16\), \(c\ne0\). The independent tensor modes have nonzero momentum vectors. The trace-free homogeneous moduli are held fixed in this construction.

## Inputs and radius

For a forward lattice vector \(p\ne0\), both transverse trace-free polarizations and both real quadratures are retained. Write \(i=(p,\lambda,b)\) using `TensorForm.Index`, \(K_i=|p|_2\), and

\[
 \omega_i=\exp[-(|p|_1+K_i)].
\]

`State` is \(\mathbb R\times\ell^\infty(\mathrm{Index},\mathbb R)^2\). The bounded continuous functions in `Sequence` are bounded sequences since this index set is discrete. For \(d=(r,x,y)\), the physical comoving Fourier coefficients are \(X_i=\omega_i x_i\), \(K^{\rm TT}_i=\omega_i y_i\). The variable \(r=\log a\) is log scale. `atlas_exists s hc` gives one positive radius \(t\) for the open domain

\[
 |e^{-r}-e^{-s}|<t,\qquad
 \|x\|_\infty<t,\qquad \|y\|_\infty<t.
\]

The radius is existential and common to every truncation. `Atlas.uniform_ball` proves the equivalent finite-dimensional inequalities \(|X_i|,|K^{\rm TT}_i|<t\omega_i\) after `includeFinite`. `Atlas.readX`, `Atlas.readP` and `Atlas.q_amplitude` identify the actual spatial Fourier coefficients, including factors of \(a^{\pm2}\). `synthesize_injective` gives faithfulness of the linear synthesis map.

The construction uses one simultaneous real-analytic family. The angles of the two infinite sequences are \(\arcsin(x_i/t)\) and \(\arcsin(y_i/t)\). `beam_budget` bounds each component and its first two spatial derivatives by \(2K_i^2 e^{1-K_i}\) in the joint Fourier cost, which includes the exponential price for both space and parameter dependence. `budget_sum` follows from the three-dimensional fourth-power lattice sum. `FamilyBudget.realize` justifies superposition, including the differentiated series. `Profile` and `Patch` replace the finite trigonometric input condition by exact TT identities and joint costs. The contraction, inverse estimates, and torus geometry come from `LatticeChart`. `Profile.add` and `Profile.of_shape` also allow additional finite TT profiles in the general existence lemma `solve_profile`.

`Ball.analytic` proves real analyticity of the inverse angle map in the sup norm throughout the open domain. A scalar series at a constant sequence lifts to a series in the sequence Banach algebra. A finite cover of the compact interval of scalar values and bounded coordinate projections combine these local expansions even for a sequence ranging over many different values. `Atlas.analytic_q`, `Atlas.analytic_Z`, `Atlas.analytic_W` prove joint analyticity in the Banach input and the spatial point. `Atlas.analytic_H` treats the actual integrated Hamiltonian.

## Exact equations and uniqueness

With \(X,K^{\rm TT}\) now denoting the synthesized tensor fields,

\[
 q=e^{2r}(\delta+X),\qquad
 P=e^{-2r}K^{\rm TT}+Z,\qquad
 \pi=c\,dV(q)+P.
\]

`Atlas.W` is the full state with momentum \(\pi\). The correction \(Z\) is symmetric and orthogonal in the flat torus mean to **every** smooth TT field, including constants. `Atlas.normal` proves the Hamiltonian constraint for every lapse. For every spatial shift \(U\), `Atlas.shift` gives
\[
 D[U]=\sum_j\operatorname{avg}(U^j)Q_j,\qquad
 Q_j=\sum_{(p,\lambda)}p_j\left(
 X_{p,\lambda,\sin}K^{\rm TT}_{p,\lambda,\cos}
 -X_{p,\lambda,\cos}K^{\rm TT}_{p,\lambda,\sin}\right).
\]
`Atlas.charge_sum` proves an unconditional real sum. `Atlas.vacuum_series` identifies \(Q=0\) as necessary and sufficient for the physical vacuum constraints in this chart.

`Atlas.unique_projected` and `Atlas.unique_vacuum` compare the chosen correction with any individual smooth complementary tensor admitting the spatial Fourier cost certificate `Mcost (fun _ : ℝ => A) (2*u.M)`. The latter equivalence gives both \(A=Z\) and charge neutrality when that competitor solves the vacuum constraints. No smooth family of competitors is assumed. These are local uniqueness statements in the displayed gauge, complementary space and Fourier ball. `Patch.compare` uses the larger admissible ball after freezing each input. `Atlas.agree` and `Atlas.restriction` establish equality on overlaps, including the original finite charts. `Atlas.finite_vacuum` requires only the common radius.

For any tangent \(v\) in the full weighted space, `Atlas.has_tangent` differentiates the actual metric and `Atlas.canonical` proves
\[
 \langle\pi,dq[v]\rangle
 =c\,dV(q)[dq[v]]+\sum_i K^{\rm TT}_i\,\omega_i v_{x,i}
   -\frac{v_r}{-c/4} H,\qquad
 H=\frac c2\left(\langle K^{\rm TT},X\rangle+e^{2r}\operatorname{avg}\operatorname{tr}Z\right).
\]
`mode_sum` gives the unconditional canonical series. The induced pairing is weak. This identity alone gives no bounded inverse of the symplectic form on this Banach space.

## Removing cutoffs

`convergence s hc` chooses a single chart with the following property for **every** input in its open ball. For `cutoff S d`, the finite set \(S\) runs through all finite collections of sites ordered by inclusion. Both quadratures are retained at each site. The scale stays fixed. `cutoff_finite` identifies zero extension from the finite coordinates. The nonlinear correction itself may have infinitely many harmonics even at a finite cutoff.

* For every component of \(q,\pi,Z\), every finite list of spatial coordinate derivatives (including the empty list), and every \(\varepsilon>0\), all sufficiently large finite supersets give error \(<\varepsilon\) uniformly over the **entire torus**. This is `SmoothLimit` in `Converges.metric`, `.momentum` and `.correction`.
* `Converges.energy` and `.charges` give ordinary convergence of \(H\) and the three residual charges. `Atlas.cutoff_charge` gives the exact finite partial sum. A vanishing total charge can involve cancellations across sites, so a general finite cutoff need not be neutral.

The input argument uses the weaker normalized norm \(\sup_i |x_i|/K_i^4\) and its momentum counterpart. Equivalently, the weaker chart uses envelope \(K_i^4\omega_i\). `reserve` shows its derivative costs still sum. `cutoff_limit` proves convergence of the normalized sequences in this weaker norm. `nested_exists` chooses compatible radii and `Soft.correction` uses uniqueness to identify both corrections at every common point. `smooth_limit` passes the weaker-parameter convergence through the joint field family, differentiating in space and using compactness of a fundamental cell. The quantifiers fix the input and derivative order before taking the cutoff limit.

`exact_tail_limit` takes \(r=s,\ x_i=y_i=t/2\) at every index. All the tensor amplitudes are strictly positive, `Atlas.tail_infinite` proves infinite support, and the infinite configuration and **every** cutoff satisfy the exact vacuum constraints. Yet `Atlas.tail_gap` bounds the discarded normalized position norm below by \(t/2\) at every finite cutoff. This example explains why the weaker resolution is useful.

## Scope

The result supplies an analytic class of initial data and convergence of the indicated spatial fields. It does not prove a local chart on every smooth or Sobolev datum, uniqueness among unrestricted Einstein developments, preservation of the gauge under Einstein evolution, a Banach-space Hamiltonian flow, or quantization. All claims concern the fixed nonzero-mode TT slice and the stated classical branch.
