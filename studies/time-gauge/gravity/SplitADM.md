# Classical limits of the split ADM stencils

Import `SplitADM`. The results below are in `ADM.SplitADM` and use `SplitLimit` on the smooth real three-torus, with normalized spatial mean \(\langle\cdot\rangle\). They concern the vacuum classical Poisson brackets at fixed smooth fields and smearings, off shell.

## Main results

Write \(q,P\) for symmetric fields, \(\Delta=\det q\), \(A=\operatorname{cof}q\), \(v=\sqrt\Delta\) where defined and \(M:N=\sum_{ij}M_{ij}N_{ij}\). Let

\[
 C_f=\langle f(K+U)\rangle,\quad
 D_X=\langle P:\mathcal L_X q\rangle,\quad
 W=f\,dm-m\,df,\quad \beta=\Delta^4 A W.
\]

The kinetic density is \(K=\Delta^2(P:(qPq)-(q:P)^2/2)\). The polynomial \(U\) below agrees with \(-\Delta^3 R(q)\) at admissible metrics. Thus \(K+U=v^5\mathcal H_{\rm ADM}\) using the existing vacuum conventions. The smearing \(f\) has density weight \(-5\).

Theorems `CC_limit`, `DC_limit` and `DD_limit` take the actual Poisson brackets of the finite lattice functionals restricted to samples of the smooth data. As \(N=n+1\to\infty\), they prove

\[
 \{C_{f,N},C_{m,N}\}_N\to D_{\beta(q)},\qquad
 \{D_{X,N},C_{f,N}\}_N\to C_{X\cdot df-5f\operatorname{div}X},\qquad
 \{D_{X,N},D_{Y,N}\}_N\to D_{[X,Y]}.
\]

`adm_limit` packages all three on symmetric \(q,P\) with `Torus.PositiveDet q` using the original `Torus.geometry`, `Metric.H`, `Metric.D` and `Metric.metricShift`. In its first component the two ADM lapses are \(fv^5,mv^5\).

The three separate limits apply to **all smooth input fields**, including singular and indefinite projected tensors. `CC`, `DC` and `DD` identify entire continuum functionals of these fields. The proof first works at admissible metrics, then restricts to an affine line from the identity metric toward any input. Positivity holds near its starting point by `admissible_rays`. The functionals on both sides are polynomials in the line parameter, so `Tree.continuum_of_rays` extends equality to its endpoint. This extends the polynomial algebra. There is no geometric inverse metric or scalar curvature assigned at degeneracy.

## Canonical variables and regulator

`SplitADMBase` contains the concrete expressions `normal f`, `shift X` and `betaShift f m`. Their tree leaves are `C f`, `D X` and `B f m`. At each site the labels are `((i,j),b)` for the nine ordered pairs of spatial indices, with `false` for coordinates and `true` for momenta. Both raw tensors are projected by \(S(M)=(M+M^T)/2\). Since \(S(M):B=M:B\) for symmetric \(B\) (`project_pair`), this implements the full symmetric contraction, including both off-diagonal entries.

The grid is periodic with spacing \(h=2\pi/N\). The mean carries \(N^{-3}\) and the bracket carries \(N^3\) times the sum of ordinary canonical site brackets. In `shift` the momentum, the smearing and its exact smooth derivatives are read at the original center. The metric and its radius-one centered derivative use the center shifted by \(8e_0\) lattice sites. In `betaShift` the radius-one difference acts on the **whole** polynomial shift. The physical displacement of every fixed site offset tends to zero.

For the potential define the Christoffel symbols of the first kind \(F_{lij}=(\partial_i q_{lj}+\partial_j q_{li}-\partial_l q_{ij})/2\). Summation over repeated indices is understood. Set

\[
 G^k_{ij}=A_{kl} F_{lij},\qquad
 E^k_{aij}=A_{kl}\big(\Delta\,\partial_a F_{lij}-(\partial_a q_{lu})G^u_{ij}\big),
\]
\[
 R^\#_{ij}=E^k_{kij}+G^l_{kl}G^k_{ij}-G^k_{il}G^l_{kj}-E^k_{ijk},
 \qquad U=-A:R^\#.
\]

`gamma_metric` and `gammaD_metric` use \(F=q\Gamma\) and its derivative to obtain \(G=\Delta\Gamma\), \(E=\Delta^2\partial\Gamma\). `ricciNum_metric` and `potentialNum_metric` then give the claimed curvature formula. In the lattice expressions each product of two first derivatives uses centered radii one and two respectively. The second derivatives use two successive radius-one differences. `val_normal`, `val_shift` and `val_betaShift` identify the continuum evaluations of this syntax.

## First variation and closure

`Tracks` records the actual value and smooth jet variation of a one-parameter family, and `Tracks.average` gives an ordinary real derivative of its spatial mean. For a symmetric tangent \(H=qTq\), `path_line` supplies an admissible path agreeing locally with \(q+tH\). On this path `path_ricci` computes the curvature variation using the checked inverse, connection and Ricci prolongations. `potential_track` gives the resulting variation of the polynomial \(-\Delta^3R\) on the affine line. For simultaneous momentum increment \(Y\), `density_derivative` proves

\[
 \left.\frac{d}{dt}C_f(q+tH,P+tY)\right|_{t=0}
 = \left\langle f\big(v^5\,\delta\mathcal H_{\rm ADM}
     +5v^4(\delta v)\mathcal H_{\rm ADM}\big)\right\rangle .
\]

`gen_derivative` obtains the same real derivative directly from the Euler expressions in all nine canonical pairs. Uniqueness of the derivative identifies the pairing of these gradients with the ADM variation (`normal_change`). The extra volume term is symmetric in the two smearings, so it cancels in `normal_canonical`. The identity for two ordinary ADM lapses then applies. In their wedge, derivatives of the common \(v^5\) cancel and \(v^{10}q^{-1}=\Delta^4 A\), yielding `beta_metric`. For the mixed bracket, `weighted_rate` retains the volume variation and gives the factor \(-5\) after integration of a total divergence. `shift_q` and `shift_p` recover the cotangent action used for `shift_shift`.

## Testing metric dependence at the next bracket

`CC_inside_limit` compares a nested lattice bracket to the independently discretized `betaShift` bracket against any fixed finite tree. Their difference tends to zero. This follows from equality of the continuum functionals and the variation theorem in `SplitLimit`. Pointwise convergence of values alone would not justify differentiating a limit.

Let \(\dot A[H]=\operatorname{cof}(q+H)-\operatorname{cof}(q)-\operatorname{cof}(H)\). The cofactor is quadratic in three dimensions, so `beta_track` and `normal_velocity` give the polynomial formulas

\[
 \dot\beta[H]=4\Delta^3(A:H) A W + \Delta^4 \dot A[H] W,
 \qquad \dot q_u=2u\Delta^2\big(qPq-(q:P)q/2\big).
\]

`beta_bracket` varies the full shift inside the Lie derivative. `CCC`, `CCC_limit` and `CCD` yield

\[
 \{\{C_f,C_m\},C_u\}
  = C_{\beta\cdot du-5u\operatorname{div}\beta} + D_{\dot\beta[\dot q_u]},
 \qquad
 \{\{C_f,C_m\},D_X\}
  = D_{[\beta,X]} + D_{\dot\beta[\mathcal L_Xq]} .
\]

`lapse_cycle` and `betaAlong_cycle` prove the two cyclic sums in the first identity vanish separately, pointwise. `jacobi` gives the three-normal identity, and `cyclic_limit` takes the corresponding limit using three independently discretized field-dependent shifts.

`Probe.test_limits` uses \(q=cI\), \(P^{11}=\sin x_1\) as the only nonzero momentum component, \(f=1\), \(m=\sin x_1\), and \(Z=\langle\operatorname{tr}P\rangle\). Then \(D_{\beta(q)}=-c^{15}\), while \(D_{\beta(I)}=-c\). At \(c=1\) the two-normal lattice bracket tends to \(-1\). Its further bracket with \(Z\) and the independently discretized varying-shift bracket with \(Z\) both tend to \(-15\). Holding the shift fixed gives \(-1\). `Probe.correction` identifies the missing \(-14\) with the shift variation.

These are classical results. They make no claim of exact finite-grid ADM closure, control of quantum contractions at triple depth, a common operator domain or removal of the volume weight.
