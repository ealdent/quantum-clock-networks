# Proper-normal curvature of the marked graph coordinates

Import `SliceFluxNormal`, namespace `ADM.Slice.GraphFlux.ProperNormal`. A conformal graph has event (T(x),x), ambient metric A²(−dη²+dx²), reciprocal scale W=1/A, slope n=dT, and σ=√(1−|n|²). All fields are smooth and periodic. Spacelike means |n|<1. For proper lapse M the graph height at fixed spatial coordinate moves by b_M=WσM. The mark has coordinate velocity v_M=WMn/σ. Its conformal time velocity is b_M+v_M·n=WM/σ. The theorems `marked_future`, `marked_unit`, `marked_orthogonal` and `Tangent.embedding` verify this motion against the metric and the derivative of the event itself. The induced metric and inverse are checked by `induced` and `inverse`,

    g_ij = A²(δ_ij−n_i n_j),    g^ij = W²(δ_ij+n_i n_j/σ²).

For M acting first on the N-motion, the second lapse is held fixed at moving marks. The theorem `fixed_iff` proves this first-order condition is equivalent to δ_M N=−v_M·dN for jointly smooth lapse curves. The inverse-square-root variation and product rules in `Tangent.vertical_jet` and `Tangent.spatial_jet` differentiate b and v at all finite spatial orders. In particular the derivative of W is included. Theorems `vertical` and `spatial` give

    δ_M b_N − δ_N b_M = 0,
    δ_M v_N − δ_N v_M + [v_M,v_N] = S,
    S^i = g^ij(N∂_j M − M∂_j N).

The order is explicit. In `commutator` the difference of the two second normal vectors, evaluated at the corresponding moving marks, has derivative (S·dT,S). The theorem applies to arbitrary mark curves with the prescribed first jet. The affine witnesses `bracket` and `physical_bracket` suffice for this differential conclusion. These results concern derivatives at the identity, with no finite flow assumed.

The physical specialization uses the existing flat-slicing de Sitter convention W=−Hη for H≠0 and W=1 at H=0. `scale_match`, `scale_jet`, `scale_near`, and `physical_inverse` identify the positive reciprocal scale, its graph derivative, and the inverse induced metric. These are kinematic identities on that background. They give no operator domain assertion or nonlinear ADM quantization.
