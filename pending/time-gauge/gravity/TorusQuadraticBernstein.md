# A bounded clock-controlled operation

Import `TorusQuadraticBernstein` and open `ADM.Quantum.Osgood.Quadratic.Bernstein`.

For a self-adjoint contraction T on the full neutral Hilbert space, `W T n k` is the physical binomial effect of degree n for S = (1+T)/2. Its factors are S and 1−S. The operators are positive, self-adjoint and sum to the identity. For n ≥ 1 the scalar nodes are 2k/n−1. At signal y in [−1,1] the scalar weights are probabilities with exact mean y and variance (1−y²)/n.

`blend T n P` is the single operation ∑ Wₖ Pₖ. The theorem `blend_norm` bounds its norm by one when each Pₖ is a contraction commuting with T. The Pₖ may be noncommuting and need not be self-adjoint. If they are self-adjoint, `blend_sa` applies. To prove the norm bound, evaluate a positive effect on x, P x, P† P x, and continue alternating. The increments of the resulting real sequence are nondecreasing by positivity and commutation. Contractivity bounds the sequence, so the first increment is nonpositive. Applying the weighted quadratic inequality `weighted_norm_sq` and summing now gives the claim without functional calculus.

`blend_estimate` compares the output on x to a target vector z. Suppose each Pₖ x is within C of z and is within ε when the node is less than δ from y. Then

    ‖blend T n P x − z‖ ≤ cost n · ‖T x − y x‖ + ε + C/(n δ²).

The degree is fixed before taking the small-residual limit. The explicit cost is the sum of n times the binomial coefficients. This bound does not justify arbitrary simultaneous growth of degree and inverse Planck scale. The scalar modulus estimate is `modulus_error`.

`W_supported` and `blend_supported` preserve a common finite support. On the algebra of finite wave instruments, `instW` and `instBlend` implement the same polynomials. The exact identities `dynamics_W` and `dynamics_blend` transport all factors through the quadratic dynamics. No projective measurement or time-dependent external selection of one outcome is assumed.
