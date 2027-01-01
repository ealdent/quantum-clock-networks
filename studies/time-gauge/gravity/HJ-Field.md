# An infinite tensor sample can encode time too well

Use one real sine tensor coefficient \(x_k\) for each positive integer
frequency along one direction, with a fixed unit polarization. We assume
independent equal-time positions. [HJObservation.lean](HJObservation.lean)
proves that each coordinate law equals the density of the corresponding
[normalized oscillator](HJ-Clock.md). Independence is additional input.

For \(c\ne0\) and admissible data tending to \(i\,\mathrm{sign}(c)\),
[HJSampledTime.lean](HJSampledTime.lean) proves
\[
 \lim_{N\to\infty}\frac1N\sum_{k=1}^N k x_k^2 = a^{-2}
 \quad\text{almost surely},\qquad
 t=-\frac{\log(a^{-2})}{2H}.
\]
The signed \(H=-c/4\) and reference \(a(0)=1\) calibrate the second step.
One complete ideal sample suffices. Distinct times give mutually singular
position laws. No fixed finite set of modes suffices for exact decoding
at two times. See [the probability proof](HJ-SAMPLE.md).

Two obstructions follow.

* The sequence fails to be square summable almost surely. The polarization
  test against every smooth metric perturbation obeys a Bessel bound in
  [HJSupport.lean](HJSupport.lean). Thus the product law cannot be the
  pushforward of an ensemble of such perturbations. This is a statement
  about the specified linear coefficients.
* Suppose each time is represented by a unit vector in one complex Hilbert
  space and the same measurement reproduces these laws. The event that
  the decoder returns \(t\) has probability one there and zero at all
  other times. Its effect fixes the first vector and annihilates each of
  the others. [HJObservationSpace.lean](HJObservationSpace.lean) proves
  orthonormality, failure of separability, and failure of norm continuity
  at every time. Only self-adjoint effects with both the effect and its
  complement contractive are used. Time-dependent observables escape this
  argument.

For the constant reference data, changing to \(y_k=a x_k\) gives
[mutual absolute continuity](HJ-squeeze.md) for the entire position law
at all times. Every event of probability zero stays null. No statistic
of one such sample is an exact two-time decoder. This transformation
itself uses the scale, so it cannot be used to extract a new reading
from the original positions without supplying that information.

The change of field variable has a precedent in work on unitary dynamics
of fields on expanding tori, for example
[Cortez et al., §§IV–V](https://arxiv.org/pdf/1212.5677#page=16).
Their Fock implementability question includes phase space and the spatial
mode multiplicities. Our calculation tests only the position probabilities
of the specified single frequency sequence. Equivalence of those laws
alone does not establish unitary dynamics of a field.
