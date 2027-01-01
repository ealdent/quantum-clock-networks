# Simultaneous narrowing of a gravitational clock display

The module `TorusCanonicalShrinking` extends the existing history quotient in
`ADM.Quantum.Osgood.Quadratic.Canonical.Quotient`. It uses the same averaged
POVM and the same `flag_given` as the fixed-bin theorem. Both its numerator and
denominator are Born weights of outcome selections, after forgetting the
unobserved true scale. The prior is uniform on the relative log-scale interval
[−a,a]. No independence of the flag and clock is assumed.

## Finite estimate

For every true scale t and every positive tolerance u, `TailAt` assumes

    Pr(|display − t| ≥ u | t) ≤ C/(N u²) + D/N.

The positive statistical size N need not equal the number of outcomes.
Define the cost b in scale units by

    b = (C+1)π/√N + a D/N.

Crossing a bin boundary e requires a displacement at least |t−e|.
The probability is at most one. Combining that fact with the tail bound at
the distance to the nearer endpoint gives a pointwise majorant for crossing
either endpoint. It is D/N plus the sum over the two endpoints e of

    (C+1)/(1+N(t−e)²).

The arctangent primitive gives an integral at most π/√N per unscaled kernel.
Thus `crossing_bound` bounds the mismatch probability by b/a. The estimate
includes the endpoints themselves, where the tail hypothesis does not apply
at tolerance zero.

For a closed bin of width w inside [−a,a], `mass_bound` bounds the absolute
error in its displayed probability from w/(2a) by b/a. If w ≥ 4b and w > 0,
the probability is at least w/(4a). Assume the marginal flag differs from
g(t) by at most A and |g(t)−g(x)| ≤ ω throughout the bin, with |g(x)| ≤ 1.
Then `flag_modulus` gives

    |Pr(flag | displayed bin) − g(x)| ≤ 2(A+ω) + 8b/w.

This applies to one-sided bins at either edge. For a symmetric bin of radius
r the last term is 4b/r.

## Simultaneous limit

Assume N(h) tends to infinity, w(h) tends to zero and √N(h) w(h) tends to
infinity. The displayed mass divided by w(h)/(2a) tends to one by
`mass_relative`. Under the existing uniform marginal assumption `TracksFlag`,
the limit signal is automatically continuous and probability valued on the
chart. Theorem `flag_resolution` proves uniform convergence over all bins of
this width and every point in each bin. Theorem `flag_moving` specializes to
arbitrary moving bins containing a fixed point, even an endpoint.
Theorem `flag_simultaneous` gives eventual positive mass and convergence to
g(x) for a symmetric display of radius r(h) at an interior point x.

The result permits a vanishing selected probability. It gives neither an
h-dependent implementation cost nor accuracy for bins at or below the
statistical width N⁻¹ᐟ². The experiment-specific tail and marginal bounds
are inputs. All public theorems passed serial Lean checks with trust level
zero, warnings as errors, and axiom reports containing only propext,
Classical.choice and Quot.sound.
