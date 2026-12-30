# Conditional gravitational evolution and its limits

Import `GravConditional` and open `ADM.Quantum.GravJoint.Conditional`.
The starting Hilbert space is the completed joint quotient of
`GravJoint`. The exponential probability law on each positive
coordinate is a choice. Write T for the variance, θ for the Chern
coordinate, c = 3/2 and τ = log(T)/c.

## Prepared correlations

For every real k, the joint vector

    ψₖ(T)(θ) = exp(−i k τ θ)

has unit norm and unit fibre norm almost everywhere. The continuous
representative in τ solves i∂τψ = kθψ in the gravitational Hilbert
norm. The maximal real multiplication graph is self-adjoint and equals
the full strong generator in the convention U(τ) = exp(−iτH).
See `state_eval`, `conditional`, `ray_schrodinger`, `energy_selfadjoint`
and `energy_generator`. Different k give different joint rays. The state
is a simple tensor exactly at k = 0, when it equals J 1.

Every pair of diagonal T and θ events has product law. Even the expectation
of any bounded diagonal gravitational operator ignores the phase. Use two
separate binary measurements instead, each projecting onto a coherent
reference exp(−irθ). These require an observable beyond the diagonal
algebra. For a = kτ the exact amplitude and Born probability are

    ⟨ray r, ray a⟩ = 1/(1+i(a−r))
    Pᵣ(a) = 1/(1+(a−r)²).

Offsets 0 and 1 recover the signed a as (1/P₀ − 1/P₁ + 1)/2.
Determining τ this way requires a calibrated nonzero k.

## Finite conditioning

For a measurable variance window S of positive mass the two normalized
outcomes sum to one. The yes probability is

    (∫_S Pᵣ(k clock(T)) dμ(T)) / μ(S).

No conditioning on a positive-probability singleton is assumed. Every
open clock band of radius δ > 0 has positive mass. Its conditional
probability differs from Pᵣ(kτ) by at most |k|δ. Two distinct signed
phases are separated by one of the two offsets at every sufficiently
small common radius. If both ideal probabilities are at least m > 0,
and each measured probability has error at most η from the band law,
the reconstruction error is at most 2(η+|k|δ)/m² whenever η+|k|δ ≤ m/2.
This bound assumes the measurement precision. It makes no assertion
about sample counts. See `selected_probability`, `normalized_outcomes`,
`frequency_bound`, `finite_separation` and `calibrated`.

## A further constraint is a separate physical choice

Let A be the closed corrected metric rate, with Rate.evolve(s) = exp(isA).
The joint vector lies in the common operator domain. Actual ADM packets
approximate both ψₖ and Aψₖ in norm. The clock envelope determines the
exact discrepancy

    (A + kθ) ψₖ = −i(3/4)(1−T) ψₖ,
    ‖(A + kθ) ψₖ‖ = 3/4.

See `test_approximation` and `domain_and_defect`. The preceding
conditional evolution is therefore compatible with preparation on the
existing quotient, which allows forward, reverse and static choices.

The obstruction extends to any output d = Av + w for which the expectation
of w in v is real at almost every T. This includes symmetric gravitational
operators acting separately on fibres. For the closure of this set of
pairs (v,d), every real energy b and clock interval of length L,

    ‖1_interval v‖² ≤ L ‖v‖ ‖d − bv‖.

Differentiate the expectation of a translated clock event. Local reality
cancels w. The event reflection 2P−I is an isometry and bounds the derivative
by ‖v‖ ‖d−bv‖. The resulting finite-difference estimate passes to joint
limits of (v,d), even if the two summands separately diverge. Consequently
no nonzero normalizable eigenvector exists. Every normalized sequence
with vanishing residual escapes bounded clock windows and converges weakly
to zero, even with varying real energies. See `current_estimate`,
`tail_bound`, `interval_bound`, `no_normalizable_eigenvector` and `weak_zero`.

This leaves open a different inner product from group averaging, as well
as theories that mix clock fibres. Neither the extra stationary constraint
nor its coupling k has been obtained from the original ADM constraints.
