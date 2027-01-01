# Characteristic uniqueness on the translation quotient

The proof concerns the finite nonlinear TT chart with its actual ADM
pullback after the exact volume term is removed. Import
`LatticeQuotientUnique` for the comparison theorem alone, or
`LatticeQuotientStabilizer` for the physical consequences as well.
The namespace is `ADM.Quantum.LatticeChart`.

## Result

`Chart.orbit_unique` applies on any connected set of real times, including
closed intervals when the stated ordinary derivatives exist at the ends.
For both curves it requires the interior chart condition, pointwise
differentiability, unit log-scale speed, and `IsCharacteristic` on the
linearized charge level. If one translation matches the two curves at
any one time, some translation matches them at every time in that set.
The witness may vary with time. The theorem assumes no regularity of a
translation lift or of the coefficients of the infinitesimal translations.

`Chart.translated_iff` shows that the same translation matches both
reconstructed spatial metric and full physical momentum precisely when
it matches the input data. For the reverse implication, the trace reads
the scale, Fourier projection reads the TT metric field, and subtracting
the translated volume covector leaves a momentum whose TT pairing ignores
the nonlinear complement. Hence `Chart.physical_orbit_unique` takes and
returns matching tests directly on physical fields.

`History.orbit_read` transfers the canonical charge, vacuum criterion and
pointwise log-scale reading to every competing characteristic on their
common interval. `Chart.stabilizer_constant` proves that the entire
subgroup of translations fixing a characteristic is constant throughout
its connected interval. This includes discrete stabilizers and the
translation-fixed origin.

## How the proof handles singularities

Let \(T_a\) denote the translation and let \(D_a(t)\) be the Euclidean
squared distance between \(x(t)\) and \(T_a y(t)\), including log scale
and both quadratures of every coordinate. A period cell covers all
translations. At any minimizing angle, stationarity with respect to
translations of either point kills the vertical terms in the derivative
of \(D_a\) with the angle held fixed. This only needs pointwise membership
in the characteristic span.

The Hamiltonian agrees on each translation overlap. Differentiating
that identity and using the invariant pairing proves equivariance of
the canonical field on the overlap. Near a matching time, compactness
ensures all closest translates stay in one local Lipschitz neighborhood
of the first curve. The box itself may be noninvariant. There,
\(|D'_a|\le C D_a\) for every minimizing angle, with
\(C=2\|B\|K\), where \(B\) is the Euclidean bilinear form in the chart
product norm and \(K\) is a local Lipschitz constant of the canonical field.

`minimum_comparison` avoids differentiating a selected minimizer.
Parametrize the segment from \(p\) to \(q\) by \(t=p+r(q-p)\). Minimize
\[
 e^{-C|q-p|r} D_a(t) - \varepsilon r
\]
jointly in \(r\in[0,1]\) and the compact angle box. At every time before
the endpoint the right derivative at a minimizing angle would be strictly
negative. Thus the minimum occurs at the endpoint. An arbitrarily small
positive tilt gives `orbit_comparison`, the exponential upper bound on
the nearest squared gap in either time direction. A zero gap propagates
locally. Compactness also makes separation open, so connectedness gives
the global conclusion.

For stabilizers, `Chart.local_representative` compares any admissible
curve locally with a canonical solution. A translation fixing that
solution at an instant fixes it nearby by ordinary ODE uniqueness on
the overlap. The torus action is abelian, so the stabilizer is unchanged
by changing orbit representative. Connectedness propagates the result.

## Scope

This establishes uniqueness of the translation orbit of the stated
characteristics, including singular data. It leaves the integrability
of arbitrary vectors in the linearized level as a separate question.
It supplies no global angle lift, no continuum limit as the TT set
grows, and no equivalence to evolution under every spacetime
diffeomorphism. The geometric clock here is log scale in the chosen
chart. The proof does not identify it with proper time for general
inhomogeneous data.
