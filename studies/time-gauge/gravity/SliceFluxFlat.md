# Horizontal gravitational impulse

In `ADM.Slice.GraphFlux`, `flat_response s F` identifies the exact equal-time response on the horizontal torus. For an arbitrary pair of smooth periodic tensors (E,B),

\[
\operatorname{response}_{s\to s}(E,B)=(D B,-D E),\qquad
(D A)_{ij}=\sum_{mnabc} C_{ijmnabc}\,\partial_a\partial_b\partial_c A_{mn}.
\]

Here \(C\) is `Tidal.Projector.cubicCoeff` and \(D\) is `Flat.third`. The result requires no transverse or trace conditions on the input.

The real oscillations have phase \(\omega s-p\cdot x\). Pairing their two quadratures against a sine test kills the time dependence. The two signed momenta give opposite half-cosines. Their electric polarization agrees and the magnetic polarization changes sign, so only the mixed terms survive. The polarization sum and the cubic frequency weight then give the polynomial curl symbol, including zero response to a constant test. Three integrations by parts and Fourier separation identify each output component as an actual smooth field. Rapid summability justifies the initial weak expansion.

`flat_congr` transfers equality on a neighborhood to equality at its center, even between two equal-time experiments at different horizontal levels. `flat_local s F x h` gives the zero-input case. This proves locality for the equal-time impulse. Finite propagation and passage to a tilted graph require separate arguments.

The six modules from `SliceFluxFlatPhase` through `SliceFluxFlat` compile serially with strict checks. Their 23 public theorem audits use only `propext`, `Classical.choice` and `Quot.sound`.
