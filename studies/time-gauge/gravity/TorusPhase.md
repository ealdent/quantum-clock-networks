# Why setting the Hamiltonian to zero outside the chart loses the signal

Use `TorusPhaseLimit`, namespace `ADM.Quantum.TorusPhase`. Consider the
[positive coherent-state quantization](TorusAntiWick.md) of real bounded
symbols in the [scale-clock coordinates](SCALE-CLOCK.md). There are five
real homogeneous pairs, and two standing pairs per polarized site in
\(S\). The widths may change freely with the cutoff. Fix \(d>0\) and
\(\hbar=d^2\).

For chart radius \(t>0\), write \(\omega_i=e^{-|k_i|_1-|k_i|_2}\).
The finite data must lie in the *common* [infinite chart](TorusAtlas.md)
after zero extension. Thus each homogeneous position and momentum has
magnitude less than \(t\). The corresponding wave bounds are \(t\omega_i\).
In each standing phase plane the product of the real and imaginary
conversion factors is \(2d^2\). In the circular labels the two waves mix.
`mix` changes to sum and difference with factors \(1/\sqrt2\). This is a
real linear involution, so its determinant has absolute value one. In the
difference plane real and imaginary widths are interchanged and one sign
is reversed. Neither change affects area.

`supported` and `area_formula` prove inclusion in a closed box with
**exact normalized phase volume**
\[
 V_S=\left(\frac{2t^2}{\pi\hbar}\right)^5
 \prod_{i\in S}\left(\frac{2t^2\omega_i^2}{\pi\hbar}\right)^2.
\]
`chart_estimate` uses the norm-one coherent vectors to show
\(\|T_S(f_S)\|\le\|f_S\|_\infty V_S\) with the supplied pointwise bound.
This inequality holds on the full Fock space, hence also on every
compression including the charge-zero subspace.

Theorem `amount_zero` gives \(B^{|S|}V_S\to0\) for every fixed \(B\ge0\),
with the net directed by inclusion. The factor for one site tends to
zero off finite sets. Beyond some finite set even \(B\) times the factor
is at most \(1/2\). The number of remaining sites tends to infinity.
Thus `collapse` gives operator norm going to zero for *any* measurable
symbol supported there with \(|f_S|\le C B^{|S|}\), even with changing
widths and changing clock values. The bound is uniform in time whenever
the symbol bound is uniform. On a fixed time interval, with a fixed
Schrödinger multiplier, integration of the evolution equation then gives
a propagator converging to the identity.

This is a support obstruction. It does not preclude bounded extensions
that assign nonzero values to inputs outside the chart. It also gives
no such limit for a simultaneous \(\hbar\to0\). See
[TorusUncertainty](TorusUncertainty.md) for a related obstruction using
separate sharp measurements.
