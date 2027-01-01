# An instantaneous witness on the neutral Hilbert space

`Reduction.Response.velocity` uses only the lower response bound with the
two spatial arguments equal to the same site \(y\). For \(r\) inside the
response interval and a norm derivative \(V\) at that time, it yields
\[
 c\le \|[G_r(y),V]\|.
\]
Indeed, \([G_r(y),G_t(y)]\) vanishes at \(t=r\), and its difference
quotient has norm at least \(c\) throughout a punctured neighborhood.

In `Reduction.vacuum_velocity` the velocity is the compression of the
actual full-space derivative of the 01 component, including its explicit
scale derivative. Both compression and adjoint are continuous real-linear
maps on operators, giving `evolved_deriv` and `siteVelocity_selfAdjoint`.
The conclusion uses a product of two compressed operators. It leaves open
the relation between that product and compression of the corresponding
full-space product.

For the existing `Reduction.response` theorem, substitute \(c=Ch\)
and take \(|r|<\min(D,a)\). This gives a fixed-time witness at each site,
with the same coefficient as in the finite-time estimate.
