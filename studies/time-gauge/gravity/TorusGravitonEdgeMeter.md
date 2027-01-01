# One measurement of the 24 physical phase channels

Import `TorusGravitonEdgeMeter` and open `ADM.Quantum.Osgood.Pair.Edge`.
The dependencies are `TorusGravitonArray`, `TorusGravitonEdge`,
`TorusGravitonEdgeDevice` and `TorusGravitonQuadrature`.

For each of the four tones \(1,2,\sqrt 2,2\sqrt 2\) there are three
directions and two distinct polarizations. `sensor_injective` ensures
that different channels use different sites. With \(S_j\) the tapered
pair shift at site \(j\), and \(\tau_j=1\) or \(-i\) according to the
polarization, `meter L j` is
\[
     K_j=\tfrac12(\tau_j S_j+\overline{\tau_j}S_j^*).
\]
`meter_sa`, `meter_norm` and `meter_commute` verify selfadjointness,
contractivity and pairwise compatibility. `meter_distinct` permits
different taper lengths at distinct sites. This construction uses two
polarizations to measure the real and imaginary targets. It requires
no compatibility assumption about the two quadratures of a single site.

For a unit physical state \(y\) and unit complex phase \(z\),
`meter_error hy j L hz` gives
\[
  \|(K_j-\operatorname{Re}(\tau_j z))y\|^2
    \le 2(1-\operatorname{Re}(\bar z\langle y,S_j y\rangle)).
\]
The proof bounds the quadrature error by the mean of the shift and
adjoint residual squares. Both have the same phase bound since
\(|\tau_j|=|z|=1\).

`meter_povm L m` realizes a single POVM with \((m+1)^{24}\) possible
outcomes on the neutral Hilbert space. If every squared residual against
the real target `signature p j` is at most \(r\), then
`meter_bound hy hm hη hr hs` bounds the Born probability of any outcome
set excluded by simultaneous accuracy \(\eta>0\) by
\[
                  \frac{24r+24/m}{\eta^2},\qquad m>0 .
\]
No independence assumption is used. The result leaves the preparation,
dynamical phase errors and accuracy of the chosen decoder to their
respective proofs.
