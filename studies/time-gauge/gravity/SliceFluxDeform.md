# Infinitesimal graph transport

All statements are in `ADM.Slice.GraphFlux`. Import `SliceFluxDeform` for the full result, or `SliceFluxDeformVelocity` for the derivative of a fixed datum. Write A(T) for the graph gate, C for the spatial curl on electric and magnetic pairs, K(v) for its principal symbol, and X(T) = −A(T)⁻¹ C. The lapse N below is the change of **conformal graph height at fixed spatial coordinate**.

For every smooth periodic graph with |dT| < 1, every smooth real N and every smooth pair F, the checked derivative is

    δ_N coefficient_i(T,F) = −coefficient_i(T,N X(T)F).

`curl_mul` supplies C(NF) = K(dN)F + N C(F). In the derivative of the graph integral the K(dN) term of the moving gate cancels the gradient term from integration by parts. The graph coefficient includes its original factor 1/2. For moving data with velocity G, `Velocity.coefficient` gives the coefficient of G − N X(T)F. `velocity_iff` tests all eighteen tensor entries via first variations with jointly continuous secants. Joint C¹ data with the indicated component derivatives suffice by `Velocity.of_joint`.

`evolve_secant` is the exact affine perturbation of the inverse gate, on an open spacelike neighborhood. It gives the mixed parallel derivative in `parallel_variation`,

    d/ds [N X(T+sM)(F+s M X(T)F)] at zero = N M X(T)²F.

Hence `flatness`, `flat_point` and `flat_mean` apply before passing to the radiative quotient. `Velocity.stationary_iff` characterizes an invisible infinitesimal departure from parallel motion as a vector in the coefficient kernel at T. `Velocity.kernel` applies to any curve in the moving kernel. The kernel need not be the same subspace on different graphs.

`evolve_build` identifies X(T) on the entire rapid series by duality against arbitrary smooth pairs and strict graph flux positivity. The coefficient generator is (cos,sin) ↦ (ω sin,−ω cos). `series_variation` differentiates the series using a summable first-frequency majorant and joint smoothness of the spacetime expansion. `build_velocity`, `move_velocity` and `response_velocity` give actual parallel sections, including infinite rapid sums.

`ParallelOn.pair` conserves the positive flux of arbitrary classical solutions on a straight graph segment, and `ParallelOn.unique` proves uniqueness for any initial pair. `ParallelOn.read` and `ParallelOn.silent` transport the radiative coefficients and their common kernel. `radiative_transport` proves existence and uniqueness on the segment for every initial radiative trace, with values given by the existing move operator. For general data the move operator starts at the radiative projection. No general existence theorem for arbitrary nonradiative initial data is asserted here.

The equations concern the linear tidal model on a fixed conformal background. The flatness statement concerns graph-height directions. A physical unit-normal deformation additionally moves the spatial labels. There is no claim here of nonlinear ADM constraint closure or a domain theorem for quantum generators.
