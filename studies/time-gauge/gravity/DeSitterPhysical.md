# The tensor clock after residual spatial translations

Import `DeSitterPhysical` and open `ADM.Quantum.HJ.Flow.DeSitter.Torus`.
Here the Hilbert space belongs to the linear tensor model on a specified
background. The imposed residual group is the group of translations of
the flat three-torus. The proof makes no assumption of gauge invariance
under nonlinear refoliations.

## Representation and momentum

* `Index` counts two real phases per forward nonzero lattice vector and
  polarization, exactly preserving all frequencies of the earlier signed
  lattice. Each paired site stores the sine oscillator first.
* `field_mix` proves the
  pullback of the actual tensor fields at x + u. With angle p·u the
  coefficients become (cos θ q − sin θ r, sin θ q + cos θ r). Both canonical
  components obey this rule. This uses the negative angle in the paired
  Weyl library. The action descends faithfully to the three circles of period
  2π and is jointly continuous in the translation and the vector.
* `basis_apply` gives a Hilbert basis of the complete translation-fixed space.
  Its labels are finite occupation patterns satisfying
  ∑ᵢ (nᵢ,₁ − nᵢ,₂) pᵢ = 0 in ℤ³. The vacuum survives. For every ray the
  opposite circular excitations on its two tensor polarizations yield an
  orthonormal family in this space. A rotation acting on just one site
  flips the sign of one of these vectors. Imposing all site rotations
  independently would discard physical superpositions.
* `Grouping.regroup` extends grouping of neighboring factors to a unitary on
  the completed infinite products. For any enumeration of sites,
  `interleaved` assigns slots 2i and 2i+1. `regroup_local`,
  `regroup_prepare` and `restricted_model` intertwine the Weyl displacements,
  actual prepared vectors and full propagator, with phases preserved
  by passing to the limit through the even partial products.
* The restricted dynamics is jointly strongly continuous, unitary, and
  composes exactly. The uniqueness up to phase and the obstruction for
  uncorrected momentum concern implementations of the ambient Weyl action
  that descend. They place no restriction on unrelated abstract unitaries
  on the fixed space.

## What an observer can measure

Write T = H a, where H = −c/4 and a = exp(Ht). At any fixed site of
frequency k, the compressed interference effect has probability P(q,p).
`detector_invariant` proves equality of the effects for every translated
choice of spatial origin. Their zero extensions commute with translations
on the entire ambient space. The local displacement alone may leave the
fixed space. If S = 2P − 1, then

    k³ (log S(1,1) − log S(1,−1)) = T³.

The probes have no unknown time or expansion rate in their definition.
`two_tests`, `equivalent` and `phase_iff` show that the ambiguity is exact.
Two backgrounds and times give the same two probabilities precisely when
their signed T agrees, in which case their state rays agree and all binary
probabilities agree. Using a third setting (0,1), `signed_rate` gives a
direct inversion by a log ratio, with value zero at T=0. For calibrated
H ≠ 0 this recovers t and agrees with the background volume reading.
`clock_covariance` also checks the time-dependent conversion of a raw
quadrature against the earlier Gaussian covariance.

The overlap modulus F = exp(−2 ∑ᵢ lossᵢ) is strictly positive. The factor
two counts the real harmonics. `unchanged` proves equality to the original
unpaired value in every enumeration. The minimum equal-prior one-copy
error for two specified hypotheses is (1 − √(1 − F²))/2. `sharp_invariant`
supplies an invariant ambient projector attaining the bound. The error
is always positive and is less than 1/2 precisely for distinct T. A clock
recovered from exact probabilities does not give a single-shot time label.
