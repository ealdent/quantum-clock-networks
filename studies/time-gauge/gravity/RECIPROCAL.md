# A finite test of the order on positive geometries

Write \(I\) for normalized integration on the periodic three-torus and \(v=\sqrt{\det q}\). The shift convention on waves is \(D_X=-i\delta_X\), where \(\delta_X\) varies the fields by their Lie derivatives. A field \(A\) has external smearing weight \(r\) here if
\[
\delta_X A=X\cdot\partial A-r(\operatorname{div}X)A .
\]
The [Lean hypotheses](HalfLapseWeight.lean) also include ultralocality. The proof of the next identity uses the transport law. Put \(s=\sin x^0,\ c=\cos x^0,\ D_h=D_{h\partial_0}\).

## Two first derivatives suffice

For a fixed density \(A\), the advective terms cancel pointwise and \(s^2+c^2=1\). Thus on the actual waves
\[
D_c I[sA]-D_s I[cA]=-ir I[A].
\]
See [ReciprocalShift](ReciprocalShift.lean). Take \(A>0\) and \(B=1/A\) of opposite weight and subtract the identity for \(B\). For \(p_f=I[f(A-B)]\) this gives
\[
D_c p_s-D_s p_c=-ir(I[A]+I[B]),\qquad I[A]+I[B]\ge 2 .
\]
The [lower bound](ReciprocalBound.lean) holds on every smooth positive geometry by \((A-1)^2/A\ge0\). On a linear functional normalized on the unit, require just the real inequality \(\mathrm{Re}\,\ell(I[A]+I[B]-2)\ge0\). Then
\[
\max(|\ell(D_c p_s)|,|\ell(D_s p_c)|)\ \ge\ |r|.
\]
[ReciprocalFloor](ReciprocalFloor.lean) uses no normal equation, closure under products, continuity or symmetry assumption. Its functional is written on waves for convenience. A linear functional on the indicated span extends algebraically. The inequality concerns these specific tests in these units, without dividing by the norms of their representatives.

For \(A=v^{-1/2},B=v^{1/2}\) one has \(r=1/2\). In the algebra with separately smeared geometric and matter half-densities the probes belong to the domain. Even on a space of vector-valued solutions the gap maps to minus twice the unit image. Thus the joint quotient may be large while every spatially invariant scalar functional positive on the metric order is zero. See [TwoOrder](TwoOrder.lean). The positive norm of a physical pairing is a separate condition.

## What if the direct volume is omitted?

Take only \(A=w=1/v\), of external weight one. For a probability law on smooth geometries write
\[
\delta=|\ell(D_c I[sw])|+|\ell(D_s I[cw])|,\qquad V=I[v].
\]
The first identity implies \(\ell(I[w])\le\delta\). Since \(V I[w]\ge1\),
\[
\Pr(V\le R)\le R\,\delta \qquad (R\ge0).
\]
The [measure proof](ReciprocalEscape.lean) needs the law to represent the inverse integral and assumes no integrability of \(V\). Even the outer measure of the event obeys the bound. The residuals cannot both vanish for a probability on smooth metrics. Along any sequence of representing laws with these errors tending to zero, the volume tends to infinity in probability. The sample spaces and allowed tests may vary.

These arguments encounter the same spatial issue before any choice of gravitational Hamiltonian. They do not apply to a gauge-fixed law, or to a transformation with an extra density term acting on the wavefunction. A complex distribution solving constraints need not be a probability on unreduced geometries.
