# From the full torus atlas to a vacuum Einstein spacetime

Import `TorusSpacetime`. In `ADM.Quantum.TorusAtlas.Spacetime.Geometry`,
`of_rate` proves for any normalized chart gauge, event \((\tau,x)\) and
two spacetime tangents \(V,W\) that
\[
  \operatorname{Ric}_{(\tau,x)}(V,W)
     =\frac{3c^2}{16}\,g_{(\tau,x)}(V,W).
\]
The metric is `Homogeneous.line`. Its name comes from the module that
introduced it. Its definition allows arbitrary spatial dependence,
\[
  g=-N^2dt^2+q_{ij}(dx^i+X^i dt)(dx^j+X^j dt).
\]
The proof uses ordinary real derivatives on the torus cover. The coefficients
are periodic. Neither a diagonal metric, a constant lapse nor a vanishing
shift is required.

## Inputs

On a neighborhood of \(\tau\), a smooth curve stays in the atlas ball,
satisfies the vacuum constraints and obeys `Homogeneous.Rate`. These are
the reduced Hamilton equations for the scale, five shears and every
standing wave. `of_charge` allows the three residual translation charges
to replace the vacuum constraints. `einstein` starts from the full
`Homogeneous.ADMAt` equations. `homogeneous` applies to the existing local
solutions with shear. This implication does not construct nonhomogeneous
solutions, fix a time coordinate independently of the atlas, or quantize
the equations.

## Canonical calculation

`Homogeneous.adm_of_rate` uses `Gauge.full_iff`. The resulting momentum
is first restored to the physical density \(P^{ij}\). Set \(v=\sqrt{\det q}\),
\(L=Pq\), \(A=v^{-1}(L-\tfrac12\operatorname{tr}(L)I)\),
\(K=qA\), \(S=\operatorname{tr}(A)\), and \(\Lambda=3c^2/16\).
The unit normal is signed, \(n=N^{-1}(\partial_t-X)\).
Write \(a_i=\partial_iN/N\), \(J_i{}^k=\partial_i X^k/N\),
\(D=N^{-1}\operatorname{Hess}_qN-\operatorname{Ric}_q\)
and \(d=\operatorname{tr}_qD\).

`Leaf.Vacuum.balance` integrates the smeared metric variation by parts.
`force_eq` tests the difference between the actual and proposed symmetric
rates against itself. Positivity of the spatial integral of the square
gives the full pointwise force
\[
  -2AP+v\bigl(q^{-1}Dq^{-1}-(d+2\Lambda)q^{-1}\bigr)
\]
before multiplication by the lapse and addition of shift transport.
This step keeps the lapse Hessian. `evolution`, `Evolution.extrinsic` and
`Evolution.expansion` give, with \(n\) differentiating entries,
\[
 nq=2K+Jq+qJ^\top,\qquad
 nK=D+\Lambda q-SK+2KA+JK+KJ^\top,\qquad
 nS=d+3\Lambda-S^2.
\]
The constraints give \(\operatorname{tr}(A^2)=S^2+R_q-2\Lambda\)
and \(\nabla_iA^i{}_j=\partial_j S\).

## Geometry and derivative checks

`Geometry.ricci` is defined directly by the real Levi-Civita formula and
contraction of \(R(e_k,e_l)e_j=\nabla_k\nabla_l e_j-
\nabla_l\nabla_k e_j-\nabla_{[e_k,e_l]}e_j\) in the basis
\(e_0=n,\ e_i=\partial_i\). `resolve`, `coframe_frame` and
`Geometry.inverse_metric` check the basis and inverse. The Lie bracket
is obtained by differentiating the actual frame vectors. In particular
\([n,e_i]=a_i n+J_i{}^k e_k\).

`Geometry.directional_frame`, `directional_metric` and
`directional_connection` verify existence of every real derivative used
in this formula. The periodic-field calculation is an intermediate
representation. `lc_eq` and `Geometry.connection_eq` identify the result
of the Koszul formula with the canonical coefficients. For example,
\(\nabla_i e_j=K_{ij}n+\Gamma^k_{ij}e_k\),
\(\nabla_i n=A^k{}_i e_k\) and \(\nabla_n n=q^{-1}a\).
Equality holds on a time neighborhood before the connection is
differentiated. Equality at an isolated time would not justify this step.

The two spatial contractions in `gauss` and `radial` cancel the intrinsic
Ricci, \(SK\) and \(KA\) terms. `mixed_left` and `mixed_right` use the
momentum constraint, the derivative of \(\Gamma^i_{ji}=\partial_jv/v\)
and commutation of spatial derivatives of the shift. `normal` uses
\(\operatorname{div}_q a^\sharp+|a|_q^2=d+R_q\) to give
\(\operatorname{Ric}(n,n)=-\Lambda\). `Geometry.riemann_eq`
joins these calculations to the real tensor on arbitrary tangents.
