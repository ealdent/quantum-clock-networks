# Chern–Simons response to a spatial shift

[ChernShift.lean](ChernShift.lean) uses the trace and cyclic sum from
[ChernBase.lean](ChernBase.lean). Let $A_i$ be the connection matrices,
$F_{ij}$ their curvature, and $D_i P=\partial_i P+[A_i,P]$. The matrix
$P^a{}_b=\partial_b U^a+U^i(A_i)^a{}_b$ includes the shift Jacobian.

For every connection, the transport rule in
[ADMTransport.lean](ADMTransport.lean) gives
$\delta_U A_i=D_iP+U^a F_{ai}$. The second term contributes zero to
the cyclic response pointwise. Its six off-diagonal products cancel in
pairs by trace symmetry. The first term obeys
\[
 \sum_{\mathrm{cyc}}\operatorname{tr}((D_iP)F_{jk})
 =\sum_{\mathrm{cyc}}\partial_i\operatorname{tr}(P F_{jk})
\]
by the trace product rule and the differential Bianchi identity.
`ADM.Chern.Shift.response_exact` proves this total derivative formula
before integration. `ADM.Chern.response_shift` applies the linearized
Levi-Civita transport identity and periodic Stokes. It needs no field
equation. This is an infinitesimal shift statement for the response in
the specified periodic frame. It does not address large changes of frame.
