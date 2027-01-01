# A gravitational reference made of unit-axis waves

The map `physical` embeds the closed off-axis sector `Payload` isometrically into
the existing translation-neutral Hilbert space. It uses the same two graviton
polarizations and no auxiliary species. The input has no excitations with
momentum on a coordinate axis, including the zero mode. On each occupation
with total momentum \(P\), the encoder adds \(|P_i|\) copies of polarization 0
at momentum \(-\operatorname{sgn}(P_i)e_i\), for each coordinate with nonzero
charge. The new occupation has zero total momentum. Deleting all axis quanta
recovers the original occupation, so extension by zero is an isometry.
The empty occupation remains empty.

`payloadField` is the given radiation field restricted to packets vanishing
on all axes. Its domain allows infinite mode support and a finite upper
bound on the number of payload quanta. `image_dense` proves that the
transported domain is dense in the closed encoded sector.
`transferred_sym`, `transferred_comm` and `transferred_two_point` give the
symmetric operators, exact CCR and the original equal-time vacuum correlator
there. The operators coherently change the reference as well as the payload.
A single payload quantum can require arbitrarily many reference quanta.
This is why the transported domain is specified independently of the original
finite-particle domain.

`compensate_flow` uses the actual free graviton evolution, and `priced_law`
and `priced_energy_sum` certify a strongly continuous, nonnegative-energy
group on payload coordinates. The energy of each occupation increases by
\(\sum_i |P_i|\), charged on the **total** momentum. On a single insertion,
`priced_two_point_sum` gives the absolutely summable series

\[
 \langle v(a), U(t)v(b)\rangle
  =\sum_{k,\lambda}\overline{a(k,\lambda)}
      e^{-it(\omega_k+\sum_i|k_i|)} b(k,\lambda).
\]

This additional dispersion is a dynamical cost of this choice of reference.
Equal-time CCR transfer alone gives no claim of spacetime locality, and the
subspace is not asserted to exhaust the full neutral Hilbert space.
