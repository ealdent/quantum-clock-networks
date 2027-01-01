# Normalized transverse tests on the flat background

`HJTensorNorm.lean` uses the real packed field pairing that integrates
over a normalized torus cell. At positive integer frequency \(k\),
translation by \(\pi/(2k)\) in the first spatial direction exchanges
sine and cosine up to sign. Translation invariance gives
\(\operatorname{avg}(\sin^2(kx^0))=1/2\). At distinct frequencies
the scalar gradient identity and symmetry of the gradient pairing
give zero overlap.

For the earlier metric modes \(v_k(a,b)\), the diagonal polarization
has two entries of opposite sign and the off-diagonal polarization
has two equal entries. Thus for positive frequencies
\[
 \langle v_k(a,b),v_l(x,y)\rangle=\delta_{kl}(ax+by).
\]
In particular, the plus and cross modes have unit pairing with
themselves. A nonzero pair of amplitudes gives strictly positive
self-pairing. The zero-frequency sine is excluded from this assertion.

The symmetric second variation at the flat zero-scalar origin
annihilates each infinitesimal spatial shift and multiplies a transverse
mode by \(k^2/2\). Symmetry forces the mode to pair to zero with
every such shift. Its trace and scalar component vanish, so its
pairing also ignores pure metric trace and arbitrary scalar tests.

`tensorReadout` descends the pairing with a fixed transverse mode
to the real quotient by the span of infinitesimal spatial shifts.
The quotient removes only shifts. Trace perturbations are invisible
to these tests without being declared gauge. On any finite frequency
sum the two unit tests recover both amplitudes at their own positive
frequency. This is a linearized field measurement, with no assertion
of a physical Hilbert product or a nonlinear gauge-invariant observable.
