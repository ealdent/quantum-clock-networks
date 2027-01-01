# Zero areal time in the paired polarized Gowdy model

All results below use the chosen scaled canonical coordinates, Gaussian
reference representation, and nonzero Fourier modes of polarized T³
Gowdy. The limit is from positive areal times. In Lean this is
`atBot : Filter Weyl.Time`, where `Weyl.Time` is the open positive real
half-line. The initial area s is fixed and positive.

## Classical squeezing

For a fixed k > 0, the exact mode satisfies q′ = p/t and p′ = −k²tq.
Thus E = p² + k²t²q² has derivative 2k²tq². On 0 < t ≤ 1,

    |p(t)| ≤ √E(1),
    |q(t) − q(1)| ≤ √E(1) |log t|.

The second bound follows in logarithmic time. Both entries of the scaled
position row tend to zero because √t q(t) tends to zero. Determinant one
forces the squared length of the conjugate row to diverge. Consequently
‖β‖ and ‖α‖ diverge, and the paired vacuum overlap 1/‖α‖ tends to zero.
These are fixed-frequency limits. They do not require any interchange of
the zero-area and high-frequency limits.

## The quantum boundary

`GowdySingular` proves the result for the completed physical Hilbert
space. For two finite tensor words, choose a fixed frequency beyond both
supports. Covariance of a reflection at that site bounds the matrix
coefficient by the two norms times its vacuum overlap. Equicontinuity
and density extend this to arbitrary vectors. The ambient result
`weak_covariant` assumes only the stated paired Weyl covariance.

On the residual circle-invariant space, every rephased orbit converges
weakly to zero. The norm stays constant. Along any net tᵢ → 0⁺ and for
any unit complex scalars cᵢ, `distance_sq` gives

    limᵢ ‖cᵢ U(s,tᵢ)x − y‖² = ‖x‖² + ‖y‖².

Every nonzero x therefore excludes a strong limit along any such net.
Even a weak operator limit cannot be unitary. This is a boundary result
for the specified propagator and representation. It leaves changes of
canonical variables or of representation and other singularity
resolution proposals open.

## What a measurement records

`GowdySingularEvents` concerns evolution from the paired vacuum. At each
positive area the two dimensionless position quadratures per frequency
are centered Gaussians, each with variance half the squared length of the
position row. A common Gaussian coupling proves convergence of the joint
law of the invariant squared amplitudes to the point mass at the zero
sequence in the product topology. The coupling is a proof about
single-time distributions. It does not describe a joint quantum
measurement at different times.

For a preselected frequency, every strictly positive threshold has
vanishing limiting exceedance probability. The exact zero-amplitude
projection is zero in this representation, so no vector has the limiting
point-mass law. The weak limit of the probability laws and the weak
limit of the state vectors are different mathematical statements.

The countable panel 1/(n+1) already detects the obstruction.
For any candidate unit vector, `threshold_detects` finds a panel
threshold with positive exceedance probability at the chosen frequency.
Thus `no_threshold_limit` rules out matching all these limiting physical
measurements, even without probing an exactly zero outcome.
