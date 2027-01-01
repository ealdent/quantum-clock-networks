# Estimates for the reduced Einstein Hamiltonian

Read with [the result and its assumptions](TorusMoving.md). Notation is local to each section.

## Weighted curvature at a moving reference

Import `TorusMovingCurv` and use `ADM.Quantum.Motion.Moving.Curv`.
For a strong torus atlas \(u\) and its gauge \(b\), let
\(q_d\) denote the normalized core metric, \(m_z=(-c/4)N(z)\), and
\(X=\mathrm{frame}(d_q-z_q)\) the full position displacement, including the constant shears. Define
\[
 A(d,z)=\langle m_z\,\rho(q_d)\rangle,\qquad
 R(d,z)=A(d,z)-A(z,z)-D_1 A(z,z)[d-z].
\]
The average is normalized and \(\rho=\sqrt{\det q}\,R_{\rm scalar}\).
`gap` uses the actual Fréchet derivative. `A_smooth` and `A_fderiv_rho`
justify the derivative on the atlas ball. The weight is fixed in that
derivative. `m_joint` and `m_center` derive its regularity and normalization
from the gauge.

### Local estimates

Write \(o=\mathrm{center}(s)\), \(x=H^1(X)=M(X)+G(X)\). For every
\(\varepsilon>0\), `bounds b hε` gives, near \((o,o)\),
\[
 G(X)^2/8-\varepsilon x^2\ \le -R(d,z)\le
 G(X)^2/2+\varepsilon x^2 .
\]
`gap_error b` bounds the difference between \(R(d,z)\) and
`TorusStaticCurv.coeff (u.core d) X` by \(C\|z-o\|x^2\).
For two nearby pairs with the same \(X\), `gap_lip_ref b` gives
\[
 |R(d,z)-R(d',z')|\le C\|z-z'\|x^2 .
\]
`gap_lip b` also permits \(\|d-d'\|+\|z-z'\|\) in place of \(\|z-z'\|\).
No common scale, neutrality, finite support or spatial homogeneity is required.

### Why the estimate only needs first derivatives

`avg_smeared` integrates by parts before taking the Taylor gap. The
resulting smooth integrand uses \((q,\partial q,m,\partial m)\), including
the connection current paired with \(-\partial m\). `eval_remainder` and
`eval_leading` identify two pointwise Taylor gaps with the same displacement
\((X,\partial X,0,0)\). The comparison base \((q_z,0,1,0)\) has vanishing
value and slope. At its endpoint the coefficient is evaluated at \(q_d\).
`Motion.Taylor.gap_lip` controls the difference of the two gaps, and
`avg_step` bounds the integrated squared displacement by \(x^2\).
`TorusStaticCurv.bounds_of_metric` then supplies the signed principal
bounds. The same argument compares two actual bases directly.

## Curvature differences at a moving reference

Import `TorusMovingRho` in `ADM.Quantum.Motion.Moving`. For a strong atlas \(u\),
write \(q_d=g(u.\mathrm{core}\,d).q\), \(J_z=q_z^{-1}\), \(v_z=\sqrt{\det q_z}\),
\(X=\mathrm{frame}(d.2.1-z.2.1)=q_d-q_z\) and
\(D=\rho(u.\mathrm{core}\,d)-\rho(u.\mathrm{core}\,z)\).

`rho_bounds u` gives a single \(C>0\). For each \(\varepsilon>0\) it
gives a neighbourhood of the centre on which `RhoPair` supplies
\[
 L(D)\le C H_2(X),\qquad
 |\mathrm{avg}(fD)|\le C(L(f)+W(\nabla f))H_1(X),\qquad
 |\mathrm{avg}(D)|\le\varepsilon H_1(X),
\]
\[
 L(D-v_z\,\mathrm{LinearRic}(J_z,X))\le C H_1(X),
 \qquad
 \mathrm{LinearRic}(J,X)=
 \sum_{i,j,k,l}(J^{ik}J^{jl}-J^{ij}J^{kl})\,\partial_i\partial_j X_{kl}.
\]
The fields are `strong`, `weak f`, `mean` and `principal`. For two pairs in the
same neighbourhood with \(X=X'\), the second conclusion gives
\[
 L(D-D')\le C(\|d-d'\|+\|z-z'\|)\,H_2(X).
\]
Constant shears are included. No neutrality, finite support, matching
momenta or mean condition on \(f\) is required.

### Why the remainder loses no derivatives

`Rho.rho_split` differentiates the raised connection in the coordinate
Ricci formula. Symmetry of \(J\) and commuting partials give the displayed
symbol. The remaining products each contain two factors that vanish at
the centre. With \(A=v(J^{ik}J^{jl}-J^{ij}J^{kl})\), the other error in
`Rho.err_eq` is \((A_d-A_z)\partial_i\partial_j(q_d)_{kl}\), summed over
indices. The full chart Hessian is uniformly small. The inverse identity
\(J_d-J_z=-J_dXJ_z\) and the determinant difference divided by \(v_d+v_z\)
control the coefficient increment, including at \(X=0\).

`Rho.err_est` also gives the four-point bound for the remainder with
\(H_1\) in place of \(H_2\). Integrating the frozen term by parts once,
`Rho.tested` gives the stronger bounds
\[
 L(D-v_z\,\mathrm{LinearRic}(J_z,X))\le\varepsilon H_1(X),\qquad
 |\mathrm{avg}(fD)|\le(\varepsilon L(f)+648 W(\nabla f))H_1(X).
\]
The gradient constant counts \(3^4\) coefficients bounded by \(8\).
Use \(f=1\) for the mean estimate.

## Kinetic comparison with a moving reference

Import `TorusMovingBend` in namespace `ADM.Quantum.Motion.Moving`. Both inputs \(d,z\) belong to the same reduced analytic atlas near its central point. Write \(Q_d=(g\,(u.\mathrm{core}\,d)).q\) for the metric in the chart and put
\[
 X=\operatorname{frame}(d_{\rm position}-z_{\rm position}),\quad
 P=u.P(z),\quad B=u.P(d)-P,\quad
 \kappa_d(A,C)=v_d^{-1}\operatorname{kin}_{Q_d}(A,C).
\]
`displacement_metric` proves \(Q_d=Q_z+X\) in the chart ball. In these estimates the endpoints can vary independently. They include the five homogeneous shear directions and the nonzero Fourier modes. The equal-scale restriction needed in a same-slice comparison can be imposed afterwards.

### Gauge factors and the mixed term

For the actual `Gauge` \(b\) take
\[
 m=(-c/4)N_z,\qquad \sigma=2e^{z_1}(-c/4)(1-m),\qquad
 \mathrm{wind}=e^{z_1}(-c/4)\,\mathrm{shift}_z .
\]
`gauge_center` uses mean-zero uniqueness of the shift to give \(N=-4/c\) and vanishing shift at the center. Thus \(m=1,\ \sigma=0,\ \mathrm{wind}=0\) there. `joint_mass`, `joint_sigma` and `joint_wind` give analytic dependence on input and spatial point. `mass_near` proves \(1/2\le m\le2\) uniformly in space near the center.

Write \(F=\) `mixed b d z` and \(\Delta\kappa=\kappa_d-\kappa_z\). The exact pointwise identity `mixed_pair` is
\[
 F:B=m\big(\Delta\kappa(B,B)+2\Delta\kappa(P,B)\big)-\sigma\, X:B .
\]
`Factor.mixed_factored` expresses each entry of \(F\) as \(C_{ij}(d,z):X\) with jointly analytic coefficients vanishing at the central pair. The inverse volume uses
\[
 w_d-w_z=-\frac{w_dw_z}{v_d+v_z}(\det Q_d-\det Q_z),\qquad w=v^{-1}.
\]
The denominator stays positive even when the metrics coincide. The vanishing factors are the average of the two momenta and \(\sigma\). Uniform control of the coefficients and their first spatial derivatives gives `mixed_small`. Uniform Lipschitz control of the coefficients gives `mixed_diff` when the two pairs have the same \(X\).

### Quadratic metric remainder

`movingRest b d z` is the average
\[
 R(d,z)=\left\langle m\left(\Delta\kappa(P,P)-D_Q\kappa_z(P,P)[X]\right)\right\rangle .
\]
`Rest.chart_gap` identifies this with the ordinary finite-dimensional Taylor remainder in the metric entries, evaluated pointwise before averaging. At the same reference metric with zero matrix momentum that remainder vanishes exactly (`Rest.vacuum_zero`). This is an algebraic comparison and does not assert that the auxiliary datum solves any constraint. `Taylor.gap_lip` then gives `rest_momentum`,
\[
 |R(d,z)|\le K r M(X)^2\quad\text{if all } |P_{ij}(x)|\le r,\quad r\ge0 .
\]

### Quantifiers and norms

Here \(M\) is the normalized spatial tensor \(L^2\) norm and \(H^1=M+G\) includes the gradient norm. For each \(\epsilon>0\) on a sufficiently small neighborhood of the central pair, `mixed_small` and `rest_small` give
\[
 H^1(F)\le\epsilon H^1(X),\qquad |R(d,z)|\le\epsilon M(X)^2.
\]
There are finite positive constants on a fixed neighborhood such that for two pairs with the same displacement, `mixed_diff` and `rest_diff` give
\[
 M(F-F')\le K_1\max(\|d-d'\|,\|z-z'\|)M(X),\qquad
 |R(d,z)-R(d',z')|\le K_2\|z-z'\|M(X)^2 .
\]
In the last bound only the reference moves once \(X\) is fixed. The input norms are the analytic chart norms. These results estimate the kinetic contributions to a relative Hamiltonian. The curvature, shift, and evolution estimates are separate.

## The moving Einstein shift estimate

In `ADM.Quantum.Motion.Moving`, write \(B=U+D\) with the trace corrector
\(D^{ij}=\tfrac12 P^{ijkl}f_{kl}\),
\(P^{ijkl}=J^{ij}J^{kl}-J^{ik}J^{jl}\),
\(J=Q^{-1}\). Set \(g=\|df\|_2\), \(v=\|U\|_2\),
\(x=\|X\|_2+\|\partial X\|_2\). All norms use the fixed normalized torus
measure. The tensor need not be transverse and the estimate requires no
momentum constraint.

Assume the first jets of \(J,A\) are bounded entrywise by \(K\ge1\), those
of \(Y\) by \(\epsilon\), and
\[
 \|\operatorname{LinearRic}_J X-A:B\|_2\le K(g+v+x).
\]
Then `shift_bound` in `TorusMovingShift` gives
\[
 |\langle B:\mathcal L_Y X\rangle|\le 32768 K^3\epsilon(g+v+x)^2.
\]
The constant was chosen for convenient uniformity. `shift_reduce` uses
the actual reduced momentum and a scalar error bounded by \(Kx\).

Three points prevent derivative losses.

* `Shift.skew_parts` integrates the terms differentiating the shift once.
  The apparent second derivative of \(Y\) cancels against antisymmetry in
  \(i,l\). The second strain term follows by transposition.
* `Shift.flip` integrates the transport term three times. For one component
  \(h\) of the displacement the exact identity is
  \[
   \langle a f_{ij}h_k+a f_k h_{ij}\rangle =
   \langle-a_i f_j h_k+a_k f_j h_i-a_j f_k h_i\rangle .
  \]
  The symmetry under exchanging index pairs converts the main term
  into **plus** one half of
  \(\langle(Y\cdot df)\operatorname{LinearRic}_J X\rangle\).
* The scalar relation replaces the principal curvature variation by a
  momentum contraction and an error. The contribution from \(D\) now has
  the form \(\langle a f_{ij} f_k\rangle\) handled by `triple_test`.
  There is no estimate of the second derivative of \(f\) by its gradient.

Separately, `shift_secant` bounds the difference at fixed \(X\) by
\(81(m\|B'-B\|_2+\delta\|B\|_2)x\), where \(m\) bounds the first jet of
\(Y'\) and \(\delta\) that of \(Y'-Y\). This stronger norm estimate still
uses the full momentum norm. These results are spatial estimates, with
the scalar input treated explicitly by the moving scalar equations.

## The polarized scalar equation and the physical shift

Work in `ADM.Quantum.Motion.Moving`. Let \(d,z\) be two inputs near the central
flat datum at scale \(s\). Use \(Q=q_z\), \(X=q_d-Q\) and \(B=P_d-P_z\).
The displacement includes all five constant shears. Set
\(\alpha=(2/c)e^{-d_1}\), and let \(R_\rho=\rho_d-\rho_z\) denote the change
in the scalar curvature density.

### Exact equation

For equal scale \(d_1=z_1\), `scalar_split` gives
\[
 Q:B=A:B+D,\qquad
 A=Q-q_d+\alpha\,\mathrm{bend}_{q_d}((P_d+P_z)/2),
\]
\[
 D=D_0-\alpha R_\rho,\qquad
 D_0=\alpha(\kappa_{q_d}-\kappa_Q)(P_z,P_z)-X:P_z .
\]
These are identities of the actual smooth fields. The momentum coefficient
\(A\) vanishes at the central pair. The lower part \(D_0\) is exactly a
contraction with \(X\) whose jointly analytic coefficient also vanishes
there. The argument uses polarization of the true quadratic kinetic term,
including its inverse density, before taking any norm.

### Uniform control

`scalar_near` and `scalar_secant` in `TorusMovingScalar` give a constant
independent of the small tolerance \(\epsilon\). The neighborhood may
shrink as the tolerance decreases.

The combined import `TorusMovingScalarBounds` provides `scalar_bounds` with
one neighborhood for both the two-point and four-point estimates.
The first jet of \(A\) is at most
\(\epsilon\) and is Lipschitz in the two inputs. For all smooth tests \(h\),
\[
 \|D\|_2\le K\|X\|_{H^2},\quad
 |\langle D\rangle|\le\epsilon\|X\|_{H^1},\quad
 |\langle hD\rangle|\le K(\|h\|_2+\|dh\|_2)\|X\|_{H^1}.
\]
At a common tensor displacement,
\[
 \|D(d,z)-D(d',z')\|_2
 \le K(\|d-d'\|+\|z-z'\|)\|X\|_{H^2}.
\]
The bounds themselves allow independent scales and momentum increments.
The trace equation uses equal scales. The norms use the existing sum
conventions for `H1` and `H2`. The curvature estimates are supplied by
the verified `rho_bounds` theorem.

### Substitution in the shift term

The coefficient \(F=w_z\alpha^{-1}(A-Q)\) has a uniformly bounded first
jet, as the atlas branch has \(c\ne0\). At equal scale the exact identity
`Scalar.principal_eq` reads
\[
 \mathrm{LinearRic}_{Q^{-1}}X-F:B
 = w_z\left(\alpha^{-1}D_0-
        (R_\rho-v_z\mathrm{LinearRic}_{Q^{-1}}X)\right).
\]
The right-hand side is bounded in \(L^2\) by a constant times
\(\|X\|_{H^1}\). Substitution into `shift_reduce` yields
`ScalarPair.shift` for any supplied smooth vector field.
For the actual atlas wind \(Y=\mathrm{wind}(b,z)\) the central first jet
vanishes. Thus `wind_remainder` proves that for every \(\epsilon>0\), a
single neighborhood works for all smooth correcting scalars \(f\) in
\[
 |\langle B:\mathcal L_Y X\rangle|
 \le \epsilon(\|df\|_2+\|\mathrm{reduce}(Q^{-1},B,f)\|_2+\|X\|_{H^1})^2.
\]
Separately, `wind_secant` in `TorusMovingScalarWind` bounds the change at
fixed displacement by
\(K(\|B'-B\|_2+\|z'-z\|\,\|B\|_2)\|X\|_{H^1}\), where \(z\) is the
base reference. This estimate still uses strong momentum norms.

The result does not require translation neutrality. It supplies a local
inequality for the moving comparison. It does not itself propagate a
packet or assert existence of an inhomogeneous spacetime trajectory.

## Variable metric and weighted kinetic comparison

All results are in `ADM.Quantum.Motion.Moving`. Import `TorusMovingGauge` for a single point and `TorusMovingGaugeSecant` for finite changes as well. Fields are smooth periodic torus functions. Write \(Q=(g\,z).q,\ J=Q^{-1}\), and allow any tensor \(B\), scalar \(f\) and weight \(w\). The norms \(L,W,M,G,H^1\) and average are those of `TorusMotionNorm`. Let
\[
 t=Q:B,\quad\Delta_J f=J:\nabla^2f,\quad
 D=\tfrac12[(\Delta_J f)J-J\nabla^2 fJ],\qquad U=B-D.
\]
In Lean, \(D\) is `gaugePart z f` and \(U\) is `TorusStaticKin.reduce (g z).b B f`.

### Centered inversion

Assume each entry of \(Q-I\) is at most \(1/256000\) in absolute value, pointwise. Denote removal of the normalized mean by \(C\). With just this assumption `finite_inverse` gives a smooth mean-zero \(f_n\) for any source \(t\), with
\[
 L(C(t-\Delta_J f_n))\le 2^{-n}(1+L(t)).
\]
One step approximates the centered residual by a flat Laplacian to a quarter of the current error budget. The exact identity \(M(\nabla^2 h)=L(\Delta_I h)\) and the inverse metric entry estimate \(1/64000\) bound the new coefficient error by \((9/64000)M(\nabla^2 h)\). This proves geometric improvement without assuming an elliptic right inverse. There is no choice of a smooth path of correctors in the proof.

For \(\eta>0\), `choose hb B hη` therefore gives \(\langle f\rangle=0\) and \(L(C(Q:U))\le\eta\). `hessian hb hc` bounds \(M(\nabla^2 f)\le2(L(t)+\eta)\) from this last condition, written `hc`. `recover hb B f` gives \(M(B)\le37M(U)+2L(t)\) for every \(f\), by comparing \(D\) with its flat counterpart.

### Energy and mean

Suppose also \( |\partial_k J^{ij}|\le\epsilon\le1/64000\) everywhere. Write \(g_f=W(\nabla f)\). For the selected corrector,
\[
 L(Q:U)\le|\langle t\rangle|+9\epsilon g_f+\eta,\quad
 g_f^2\le-2\langle f\Delta_J f\rangle\le2(g_f\eta-\langle ft\rangle).
\]
These are `trace`, `gradient` and `gradient_test`. The lost mean costs \(9\epsilon g_f\) by one integration by parts. `gradient_bound` gives \(g_f\le 2(r+\eta)\) if \(|\langle ft\rangle|\le r g_f,\ r\ge0\). `weak` works for every test \(F\) and every \(f\) and differentiates both factors of \(J\),
\[
 |\langle F:B\rangle|\le324H^1(F)(M(U)+g_f).
\]

### Weighted identity and change of base point

`weighted_kin` is exact for every \(Q,w,B,f\), with no smallness or divergence constraint. For \(K(B)=\langle w\,\mathrm{kin}_Q(B,B)\rangle\) it reads
\[
 K(B)=K(U)+\langle \operatorname{div}(wB)\cdot\nabla f\rangle
                 -\tfrac12\langle\operatorname{div}(wD)\cdot\nabla f\rangle.
\]
With the metric bound and \(1/2\le w\le2\), `weighted_metric` gives \(M(U)^2/8-L(Q:U)^2\le K(U)\le8M(U)^2\). For the reduced Einstein functional the weight includes both the lapse factor and the inverse volume.

At two nearby metrics as above, use the same \(f\), recompute \(D'\), and bound both \(|w'-w|\) and the entries of \(Q'-Q\) by \(n\), with \(|w'|\le 2\). Put \(d=M(B'-B)+11664nM(\nabla^2 f)\) and \(\delta_A=\operatorname{div}(w'A')-\operatorname{div}(wA)\). `weighted_secant` gives
\[
 |K'(B')-K(B)|\le2430nM(U)^2+1620d(2M(U)+d)
   +(W(\delta_B)+\tfrac12 W(\delta_D))g_f .
\]
Only the initial \(U\) uses the sharper energy scale. Controlling the divergences via the constraints and cancelling the terms with third derivatives of \(f\) is separate. None of these estimates assumes a homogeneous or helical background.

## A variable-metric correction in the torus comparison

Import `TorusMovingCancel` and open `ADM.Quantum.Motion.Moving`.
All integrals below are normalized torus averages. For the smooth ADM
configuration `z`, write \(Q=(g z).q\), \(J=(g z).b=Q^{-1}\),
\(g_f=\|df\|_2\) and
\[
 D^{ij}=\tfrac12\left((J^{kl} f_{kl})J^{ij}
                       -J^{ik}J^{jl}f_{kl}\right).
\]
This is the existing `gaugePart z f`. The proof uses neither a spatially
constant inverse nor a vanishing momentum constraint.

### Exact cancellation

For a scalar weight \(a\), set
\(P^{ijkl}=a(J^{ij}J^{kl}-J^{ik}J^{jl})\).
The exchange \(i\leftrightarrow l\) reverses the sign of \(P\) by symmetry
of \(J\), while \(f_{ikl}\) is unchanged. Consequently
\[
 \partial_i(aD^{ij})=\tfrac12(\partial_iP^{ijkl}) f_{kl}.
\]
`principal_cancel` and `div_weight_D_eq` verify this before integration.
`top_weight_D_eq` writes the connection contraction with the same Hessian.
The torus identity in `triple_parts` is
\[
 2\langle b f_{ij} f_k\rangle =
 \langle -b_i f_j f_k-b_j f_i f_k+b_k f_i f_j\rangle .
\]
For \(\|\partial b\|_\infty\le\delta\), `triple_test` bounds the absolute
average on the left without the factor 2 by \(2\delta g_f^2\).
`hitHess_test` sums the estimate for a general coefficient tensor. Spatial
derivatives of the coefficient are the only input to this last bound.

### Estimates and their range

All jet caps are entrywise uniform bounds. Constants are convenient
dimension-three upper bounds and were not optimized.

* `div_weight_D` gives
  \(\|\operatorname{div}(aD)\|_2\le4096\epsilon\|\partial^2 f\|_2\)
  for \(|a|,|J|\le2\) and \(|\partial a|,|\partial J|\le\epsilon\).
  `div_D` sets \(a=1\).
* `div_weight_D_diff` bounds the divergence of the **difference**
  \(a'D(J',f)-aD(J,f)\) by the same expression with \(\delta\)
  replacing \(\epsilon\). Here each inverse and the moved weight have
  first jets bounded by 2, and the first-jet gaps of the inverses and
  weights are at most \(\delta\). `div_D_diff` is the unweighted version.
  The scalar corrector is held fixed across the difference.
* With \(\epsilon\le1\) and both first and second spatial derivatives of
  \(J\) bounded by \(\epsilon\), `div_weight_D_test` gives
  \( |\langle\operatorname{div}(aD)\cdot df\rangle|
     \le32768\epsilon g_f^2\)
  for \(|a|\le2\) and both derivative orders of \(a\) bounded by
  \(\epsilon\). For \(a\) outside the divergence, `div_D_weight_test`
  only needs \(|a|,|\partial a|\le2\).
* `top_weight_D_test` treats the connection term separately with
  \(\Gamma,\partial\Gamma\) bounded by \(\epsilon\). Alternatively,
  `levi_D_jet` derives a \(36\epsilon\) bound on those two orders directly
  from \(|J|,|\partial J|\le2\) and the first two derivative caps
  \(\epsilon\) on \(Q\). Hence `divP_weight_D_test` and
  `divP_D_weight_test` bound the corresponding full ADM density
  divergences by \(37\cdot32768\epsilon g_f^2\). The connection is
  \((g z).G\) for the very same metric.

The weak estimates do not compare the Hessian norm with the gradient
norm. The strong secant still costs a Hessian norm. These are spatial
estimates at given data. They leave selection of the correcting scalar,
energy absorption, and propagation along a moving reference to the
other steps of the comparison.

## Divergence estimates for two moving torus data

Import `TorusMovingDiv`. The public theorems live in `ADM.Quantum.Motion.Moving`.
For a fixed atlas `u : Atlas s c`, both inputs vary in a neighborhood of
`center s`. No zero-charge or equal-clock condition enters any of the three results.

Write \(P=u.P(d)\), \(B=P-u.P(z)\), \(Q=g(u.core(z)).q\), \(J=Q^{-1}\)
and \(X=\mathrm{displacement}(d,z)\). In the atlas ball \(X=q_d-Q\).
The norms \(M,W\) are the torus \(L^2\) norms for tensors and vectors.
\(H1(X)=M(X)+G(X)\) includes the norm of the first spatial derivatives.

* `div_weak u he` gives, uniformly for every smooth scalar \(f\),
  \[
   W(\operatorname{div}_Q B)\le \varepsilon
   \big(H1(X)+M(\mathrm{reduce}(J,B,f))+W(\nabla f)\big).
  \]
* `div_strong u he` gives
  \(W(\operatorname{div}_0 B)\le\varepsilon(H1(X)+M(B))\).
* `div_secant u` gives one \(C>0\) independent of \(\varepsilon>0\).
  For \(((d,z),(d',z'))\) sufficiently close to the double center and
  \(X'=X\),
  \[
   W(\operatorname{div}_0(B'-B))\le\varepsilon M(B'-B)
      + C(\|d'-d\|+\|z'-z\|)(H1(X)+M(B)).
  \]
  The neighborhood can depend on \(\varepsilon\). This finite estimate needs
  no division by the distance between the two input pairs.

### Why the charge matters

Let \(S(A,Y)=\mathrm{vectorSource}(A,Y)\), with component
\[
 S_a(A,Y)=A:\partial_aY-\langle A:\partial_aY\rangle
           -2\sum_{ij} A^{ij}\partial_iY_{aj}.
\]
Only the first contraction is centered. Define
\(F(P,X)=S(P,X)-2X\operatorname{div}_0P\).
Subtracting the projected vector equations gives `Div.balance`,
\[
 2Q\operatorname{div}_0B=F(P,X)+S(B,Q).
\]
The Christoffel contraction `Div.connection_vec` cancels the nonconstant
terms in the last source. Hence `Div.metric_eq` is exactly
\[
 \operatorname{div}_Q B=\tfrac12 J\big(F(P,X)-
          (\langle B:\partial_aQ\rangle)_a\big).
\]
Dropping the constant vector would lose the effect of the projected equation.
`Div.mean_bound` controls it by `Moving.weak` with each \(\partial_a Q\) as
the test tensor. The small \(H1\) norm of these tests follows from spatial
derivatives through order two near the constant center metric.

For the strong bound the first identity suffices. The finite difference of
its right side at fixed \(X\) is exactly
\(F(P'-P,X)+S(B,Q'-Q)+S(B'-B,Q')\). Only the last term costs
\(M(B'-B)\), and its coefficient is small because \(\partial Q'\) is small.
The other coefficients and \(J'-J\) are locally Lipschitz by joint analyticity.
No spatial derivative of \(B\) is estimated on the right.

These estimates address the divergence term of a moving comparison energy.
Trace control and the subsequent absorption of the small term are separate steps.

## Leading kinetic energy at a moving reference

Import `TorusMovingKinetic` in `ADM.Quantum.Motion.Moving`. All neighborhoods are in the analytic atlas input norm at `center s`. The tensors and vector fields in the estimates use normalized spatial \(L^2\) norms \(M,W\), and scalar fields use \(L\).

Take two independent nearby states \(d,z\) and a gauge \(b\). Write \(Q=Q_z\), \(J=Q^{-1}\), \(a=(-c/4)N_z/v_z\) and \(B=P_d-P_z\). The quantity `Kinetic b d z` is exactly the average of the leading kinetic term in `pressure_diff`,
\[
 K(d,z)=\langle a\,\operatorname{kin}_{Q}(B,B)\rangle.
\]
The weight `coefficient b z` uses the true normalized lapse and inverse volume. `coefficient_center` and `coefficient_near` give \(a=1\) at the center and \(1/2\le a\le2\) near it.

### Local jets

`metric_jets u he` in `TorusMovingKineticBase` gives pointwise entry bounds \(|Q-I|\le1/256000\) and \(|\partial J|\le\epsilon\), uniformly in space for each \(\epsilon>0\) after shrinking the neighborhood. `Kinetic.near b he` gives `Kinetic.Jets`, which also bounds \(|J|\le 2\) and all first and second spatial derivatives of \(Q,J,a\) by \(\epsilon\). These facts use joint analyticity and constancy of the central fields. `Kinetic.Jets.connection` bounds the actual Levi-Civita coefficients and their first derivatives by \(36\epsilon\) for \(\epsilon\le2\).

### Lower bound

For arbitrary smooth periodic \(f\), put \(h=\nabla f,\ w=W(h)\),
\[
 D=\tfrac12\big((J:\nabla^2 f)J-J\nabla^2 f J\big),\qquad U=B-D.
\]
Let \(\operatorname{div}_P\) be the momentum divergence at \(z\), which includes the connection contraction for a tensor density. Write \(\operatorname{div}\) for coordinate divergence and \(R(A)=\operatorname{div}(a A)-a\operatorname{div}_P A\). `Kinetic.decompose` proves
\[
 \begin{split}
 K-\langle a\,\operatorname{kin}_{Q}(U,U)\rangle
 &= \langle (a\operatorname{div}_P B+R(U))\cdot h\rangle\\
 &\quad +\tfrac12\langle\operatorname{div}(aD)\cdot h\rangle-
           \langle a\operatorname{div}_P D\cdot h\rangle.
 \end{split}
\]
The product and connection terms in \(R(U)\) cost at most \(1953\eta M(U)\) in \(W\) for jets bounded by \(0\le\eta\le1\). The last two terms use the periodic integrations by parts from `TorusMovingCancel`. Thus `Kinetic.Jets.error` bounds the absolute discrepancy by
\[
 2W(\operatorname{div}_P B)w+1953\eta M(U)w+1228800\eta w^2.
\]
This bound involves no Hessian norm of the chosen corrector.

`kinetic_lower b he` takes any \(\epsilon>0\), chooses \(\eta=\min(1,\epsilon/1230755)\), and works on a common neighborhood for every \(f\). Write \(r=H^1(\mathrm{displacement}(d,z))+M(U)+w\). If \(W(\operatorname{div}_P B)\le\eta r\), then
\[
 \tfrac18 M(U)^2-L(Q:U)^2-\epsilon r^2\le K(d,z).
\]
The covariant divergence hypothesis and the separate trace estimate are essential for applications of this bound.

### Finite changes

`kinetic_diff b hK` compares two nearby pairs \((d,z),(d',z')\) with the same \(f\), using \(\delta=\|d'-d\|+\|z'-z\|\). Fix \(K_0\ge1\). For nonnegative \(Y,y\) assume
\[
 \begin{aligned}
 M(B),\ M(\nabla^2 f),\ W(\operatorname{div} B)&\le K_0Y,\\
 M(B'-B),\ W(\operatorname{div}(B'-B))&\le K_0\delta Y,\\
 M(U),\ w&\le K_0y .
 \end{aligned}
\]
Then one constant \(C>0\) on a common neighborhood suffices for
\[
 |K(d',z')-K(d,z)|\le C\delta Y(y+\delta Y).
\]
`kinetic_step` also permits any \(\delta\ge\|z'-z\|\) that satisfies the increment hypotheses and any \(K_0>0\). The proof uses first spatial jet Lipschitz estimates at the two references, `weighted_secant`, and the weighted corrector divergence estimate `div_weight_D_diff`. Only the initial \(U\) needs the sharper bound. There is no derivative of \(f\) with respect to either state and no equal-scale or fixed-displacement hypothesis. This is a component of the relative-energy comparison, with the momentum, curvature and shift estimates to be supplied separately.

## Strong momentum estimates with a moving reference

Fix an atlas \(u\) at scale \(s\). Take two arbitrary inputs \(d,z\) near
\(\operatorname{center}(s)\) with \(d_1=z_1\). Write
\[
 X=\operatorname{displacement}(d,z),\quad V=\operatorname{free}(d,z),
 \quad B=P_u(d)-P_u(z),\quad Y=H^2(X)+M(V).
\]
Both \(X\) and \(V\) include the constant shear modes. The norms \(L,W,M\)
are the normalized scalar, vector and tensor \(L^2\) norms on the torus.
Here \(H^1=M+G\), \(H^2=H^1+J\), with \(G,J\) the first and second
derivative norms. All divergences below are flat.

The three results in [TorusMovingStrong.lean](TorusMovingStrong.lean)
belong to `ADM.Quantum.Motion.Moving`.

* `strong_bounds` gives a uniform \(K_B\ge1\) with
  \[
    M(B)\le K_B Y,\qquad W(\operatorname{div}B)\le K_B Y.
  \]
* `strong_free` gives, for each \(C\ge1\), a uniform \(K_F\ge1\) such that
  whenever `Control u d z C` holds,
  \[
    M(V)\le K_F\big(\sqrt{\mathcal E_u(d,z)}+H^2(X)\big).
  \]
  Here \(\mathcal E_u\) is the relative energy `energy`.
* `strong_secant` concerns a second nearby pair \(d',z'\) with
  \(d'_1=z'_1\), \(X'=X\) and \(V'=V\). Its scale may differ from that
  of \(d,z\). For \(t=\|d'-d\|+\|z'-z\|\), there is a uniform \(K_\Delta\ge1\)
  such that
  \[
    M(B'-B)+W(\operatorname{div}(B'-B))\le K_\Delta tY .
  \]

All three conclusions hold on neighborhoods of the central pair or
quadruple. The first and third require neither relative energy control
nor a condition on the translation charge.

### The common estimate

Put \(q=q_z\) for the metric at the reference input and
\(\sigma=\exp(-2z_1)\). The scalar equation `scalar_split` reads
\(q:B=A:B+D\), where \(A,D\) are `scalarA` and `scalarD`.
Choose the neighborhood so that every entry of \(A\) is bounded in
absolute value by \(1/144\) and every entry of \(q-I\) by \(1/256000\).
Then the entries of \(A-(q-I)\) are bounded by \(1/72\). The nine
terms of the contraction give
\[
 L(I:B)\le \tfrac18 M(B)+L(D).
\]
The same estimate holds for any tensor satisfying a trace equation
with these coefficient bounds.

Suppose \(W(\operatorname{div}B)\le M(B)/8+e\) and the flat splitting
gives \(M(B)\le2(L(I:B)+W(\operatorname{div}B)+r)\) with \(r\ge0\).
Moving the two small multiples of \(M(B)\) to the left gives
\[
 M(B)\le4(L(D)+e+r),\qquad
 M(B)+W(\operatorname{div}B)\le6(L(D)+e+r).
\]
[TorusMovingStrongBase.lean](TorusMovingStrongBase.lean) proves this
estimate and chooses \(E\ge1\) bounding \(\sigma\), its reciprocal and
the local Lipschitz constant of \(\sigma\) as a function of \(z\).

### The two estimates for one pair

The complement identity gives \(B-\sigma V\) in the flat complement,
with \(V\) free. Apply `M_shifted` with \(r=\sigma M(V)\).
By `div_strong` one may take \(e=H^1(X)/8\), bounded by \(Y\).
The scalar source satisfies \(L(D)\le D_0 H^2(X)\) locally.
Thus \(K_B=6(D_0+1+E)\) works even for the sum of the two norms.

For recovery from energy, use the trace at \(q\) itself. For each
\(\eta>0\), the control hypothesis supplies a corrected momentum \(U\)
with \(M(U)\le C(\sqrt{\mathcal E_u}+\eta)\). By `Moving.recover`,
\[
 M(B)\le37M(U)+2L(q:B)
 \le37C(\sqrt{\mathcal E_u}+\eta)+\tfrac14M(B)+2D_0H^2(X).
\]
Take \(\eta=\varepsilon/(50C)\) and remove the arbitrary positive error.
This yields \(M(B)\le50C\sqrt{\mathcal E_u}+3D_0H^2(X)\).
The projection estimate \(\sigma M(V)\le M(B)\) then gives
\(K_F=E(50C+3D_0)\). [TorusMovingStrongPoint.lean](TorusMovingStrongPoint.lean)
proves both estimates without division by the energy or either increment.

### Moving both endpoints

Set \(\Delta B=B'-B\). Subtracting the two trace equations gives
\[
 q':\Delta B=A':\Delta B+\widetilde D,\qquad
 \widetilde D=D'-D+\big((A'-A)-(q'-q)\big):B .
\]
Thus the coefficient differences multiply the original momentum.
Let \(S\) bound the scalar secant constants, \(Q_0\) the metric
Lipschitz constant, and \(C_W\) the divergence secant constant.
The equality \(X'=X\) gives
\[
 \begin{aligned}
 L(\widetilde D)&\le S t H^2(X)+9(S+Q_0)t M(B),\\
 W(\operatorname{div}\Delta B)&\le \tfrac18 M(\Delta B)
       +C_W t\big(H^1(X)+M(B)\big).
 \end{aligned}
\]
The equality \(V'=V\) permits `M_shifted_sub` with
\(r=|\sigma'-\sigma|M(V)\le EtY\).
Applying the common estimate to \(\Delta B\) at \(q'\) proves the result
with
\[
 K_\Delta=6\big(S+9(S+Q_0)K_B+C_W(1+K_B)+E\big).
\]
[TorusMovingStrongSecant.lean](TorusMovingStrongSecant.lean) uses
only the first pair's bound on momentum. The estimate includes \(t=0\)
and \(Y=0\).

## Quadratic upper bound in the moving chart

Use `ADM.Quantum.Motion.Moving` and import `TorusMovingUpperChange`, which includes `TorusMovingUpper` and `TorusMovingUpperBase`. Let \(X=\mathrm{displacement}(d,z)\), \(B=\mathrm{momentum}(u,d,z)\), \(h=H^1(X)\), \(m=M(B)\). Here \(M\) is the spatial tensor \(L^2\) norm. The symbol \(S=\mathrm{strength}(d,z)\) is \(H^2(X)+M(\mathrm{free}(d,z))\). The distinction between the full momentum difference and the free momentum difference matters in this comparison.

Write \(R=\mathrm{remainder}(b,d,z)\), \(K=\mathrm{Kinetic}(b,d,z)\), \(A=\mathrm{Curv.gap}(b,d,z)\). For any \(\epsilon>0\), `remainder_error` gives a common neighborhood of the central pair with
\[
 |R-(K-A)|\le\epsilon h(h+2m).
\]
This uses the actual gauge shift, its first spatial derivatives, the mixed test and the metric Taylor estimate. `Upper.principalK` and `Upper.principalR` bound \(|K|\le 1620m^2,\ |A|\le h^2\). Thus `remainder_point` yields \(|R|\le 1620(m+h)^2\) for independent endpoints.

On a common scale slice `strong_bounds` gives \(m\le K_0S\) near the center. The Fourier pairing includes the five homogeneous components, so `shear_strength` gives \(\mathrm{shearGap}(d,z)\le S^2\). Consequently `remainder_upper` and `corrected_upper` give
\[
 |R|\le 1620(K_0+1)^2S^2,\qquad
 |\mathrm{corrected}(b,d,z)|\le (1620(K_0+1)^2+1) S^2.
\]
Neither bound assumes the sign of the corrected energy, neutrality, or its identification with a Hamiltonian remainder.

For a second nearby pair \((d',z')\) with the same \(X\), set \(\delta=\|d'-d\|+\|z'-z\|\). `nonkinetic_diff` proves
\[
 |(R'-K')-(R-K)|\le C\big(M(B'-B)+\delta(m+h)\big)h.
\]
This last estimate requires no equality of scales. It separates the kinetic secant, where a scalar corrector is useful, from the other terms, where only one spatial derivative of the position difference is used.

## Moving comparisons on one scale slice

Import `TorusMovingTail` in `ADM.Quantum.Motion.Moving`. Fix a closed
window of radius \(a\) about log scale \(s\) and \(K\ge1\). Assume
`Control u d z K` for every pair in the window with \(d.1=z.1=r\).
Write \(R=\mathrm{energy}\ u\ d\ z\), \(X=\mathrm{displacement}\ d\ z\).

### Reading the coordinates

[The slot proof](TorusMovingTailSlots.lean) bounds each squared shear gap by
\(KR\). For each nonzero standing TT label \(i\), let \(k_i\ge1\) be its
frequency and let \(\Delta q_i,\Delta p_i\) be the position and momentum
differences multiplied by the positive atlas envelope \(b_i\).
Parseval for \(G(X)\) and the weak momentum estimate tested on one mode give
\[
 |k_i\Delta q_i|\le K\sqrt R,\qquad
 |e^{-2r}\Delta p_i|\le K(1+k_i)\sqrt R .
\]
The two actual momentum readings have the same scale factor. Dividing out
\(b_i\) and using \(r\le s+a\) gives `slot_bounds` for the stored chart
coordinates with a constant depending on \(i\). If \(R=0\), every coordinate
agrees. The scale hypothesis then gives \(d=z\) by extensionality.

[The series proof](TorusMovingTailSeries.lean) tests the momentum against
the mean-free field with coefficients \(\Delta p_i/k_i^2\). Its pairing is
\(e^{-2r}\) times its squared gradient norm. Poincaré bounds its first-order
norm by twice the gradient norm. `Control.series` gives convergent sums
\[
 \sum_i (k_i\Delta q_i)^2\le K^2R,\qquad
 e^{-4r}\sum_i(\Delta p_i/k_i)^2\le (2K)^2R .
\]
Thus `series_bounds` and `weighted_slot_bounds` use the same constant
\(K^2+(2K e^{2(s+a)})^2\) for the combined sum and for each summand.

### One logarithm

[The tail proof](TorusMovingTail.lean) additionally assumes
\(M(\mathrm{free}\ d\ z)\le K(\sqrt R+H_2(X))\) on these pairs.
For \(D\ge1\) and \(E>0\) with \(R\le E\), put \(L=\max(1,\log(D/E))\).
Both inputs contribute to \(|\Delta q_i|\le 2a e^{-k_i}\).
Splitting at \(k_i=L\) and summing the high-frequency majorant gives
\[
 J(X)^2\le L^2G(X)^2+\mathrm{tailTotal}(2a) E .
\]
Since \(H_1(X)\le K\sqrt R\), take
\(B=K+\sqrt{K^2+\mathrm{tailTotal}(2a)}\).
Then `strength_le_log` gives
\[
 \mathrm{strength}\ d\ z \le [B+K(1+B)]\sqrt E\,L .
\]
For \(E=0\), \(0\le R\le E\) forces \(d=z\), so the left side is zero
directly. These estimates are conditional on the supplied controls.
