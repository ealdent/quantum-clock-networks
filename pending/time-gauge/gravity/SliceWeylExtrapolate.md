# Integer extrapolation of transverse energy coefficients

In `ADM.Slice.Tidal.Fock.Reserve`, take \(q=2(m+1)!\) and
\(c_i=\texttt{weights}\;m\;q\;i\). Theorem `spacing_dvd` gives
\(2i\mid q\) for each \(1\le i\le m\). Theorem `spacing_normalized` gives

\[
 2\sum_{i=1}^m c_i(i/q)^n=1 \quad (1\le n\le m).
\]

The transpose of the Pascal matrix has unit diagonal, so backwards
substitution produces integer weights with binomial moments
\(\lfloor\binom{q}{k}/2\rfloor\). For positive \(k\le m\), the identity
\(k\binom{q}{k}=q\binom{q-1}{k-1}\) makes the division exact.
Multiplication by the sample index takes \(\binom{i}{k}\) to
\(k\binom{i}{k}+(k+1)\binom{i}{k+1}\). Induction therefore gives every
positive power through order \(m\). The unused zeroth sample sets the total
weight to zero. A constant term cannot be reproduced by doubling integers.

The order is chosen before the energy limit. The weights are signed and may
grow with the order. The identity alone gives no uniform cost bound in
\(m\) and no estimate of the analytic remainder.
