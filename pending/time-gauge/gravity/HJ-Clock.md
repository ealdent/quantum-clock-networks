# Two tensor moments as a clock on the exponential orbit

[HJ-Orbit](HJ-Orbit.md) derives the expanding or contracting background
\(a(t)=e^{Ht}\) with \(H=-c/4\ne0\) and a quadratic Hamiltonian for one
real tensor amplitude. Here \(a(0)=1\). A change of reference slice changes
the origin of the reading.

## A choice of initial state matters

[HJModeMatch.lean](HJModeMatch.lean) relates the actual second variation of
the formal solution to a complex width. At \(z=4k/(|c|a)<1\), the
positive-order response sums to \(iK_0\). The width \(K_0\) is real.
For every normalizable Gaussian width \(K_d\), the response cannot sum
to \(iK_d\), even where it converges. A damped profile requires new data
at cubic order in \(z\). Continuing the old series by itself cannot supply
those data.

[HJModeTime.lean](HJModeTime.lean) shows how each admissible width gives
a solution of the ordinary Schrödinger equation on this orbit. The
Hamiltonian is \(a^{-3}p^2+ak^2x^2/4\). It uses the usual second
derivative in \(x\). We make that quantization choice after restriction
to the tensor degree of freedom. The functional operator with same-factor
contact terms removed has no automatic intertwiner to this problem. See
[the Gaussian proof](HJ-Gaussian.md) for normalization, evolution and
moments. For comparison with ordinary cosmological wave functions see
[Céspedes, Davis and Melville, §5.2](https://arxiv.org/pdf/2009.07874#page=57).
Their scalar calculation motivates a check of the Riccati equation.
The tensor normalization here comes from the ADM calculation.

## Readings

Choose the frequency-independent damped datum \(d=i\,\mathrm{sign}(c)\).
The finite high-frequency limit criterion in [HJReference.lean](HJReference.lean)
and its imports selects this datum among admissible constants. Define
\(P=k^3\langle x^2\rangle\) and \(C=\mathrm{Re}\langle xp\rangle\),
where \(p=-i\,d/dx\). For \(k>0\), [HJClock.lean](HJClock.lean) proves
\[
 P=H^2+k^2/a^2,\qquad 2kC=-Ha,\qquad
 a=\sqrt{(k^2+(2kC)^2)/P},\qquad H=-2kC/a.
\]
The inferred time \(\log(a)/H\) agrees with the geometric reading from
volume. The two inputs are expectation values and may require separate
preparations. Two powers at \(k=1,2\) suffice for \(a,H^2\) but lose the
sign. Neither estimator removes the assumed calibration and the choice
of state.

Allowing an independent datum at each frequency reopens this ambiguity
even with complete complex widths. [The inverse map](HJ-inverse.md)
constructs exact imitations at a different expansion rate.
[The reconstruction proof](HJ-reconstruction.md) gives a stronger
large-frequency condition that rules them out. Neither the constraint
algebra nor normalizability selects this condition.
