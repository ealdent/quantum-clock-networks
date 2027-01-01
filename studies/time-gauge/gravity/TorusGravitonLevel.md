# A fixed detector calibration

Import `TorusGravitonLevel` in `ADM.Quantum.Osgood.Pair`.
For \(0<h\le1\), choose the lattice level and binomial resolution

\[
 n(h)=\left\lfloor\left(\frac{\log(1/h)}{256}\right)^{1/5}\right\rfloor,
 \qquad M(h)=\lfloor h^{-1}\rfloor+1.
\]

This choice uses no state, background, Hubble rate, scale interval, or desired accuracy.
`level_range` gives the two logarithmic bounds.
`level_eq_iff` gives the exact half-open intervals

\[
 n(h)=n\ \Longleftrightarrow\
 e^{-256(n+1)^5}< h \le e^{-256n^5}.
\]

Thus every level is attained, including \(n=0\), and `level_limit` gives
\(n(h)\to\infty\) as \(h\downarrow0\). Results requiring \(n\ge1\) apply
for \(h\le e^{-256}\).

For a fixed level \(n\) and any \(0<h\le e^{-256n^5}\),
`level_price_exp_of` and `level_price_of` give

\[
 e^{8n^5} h^{1/16}\le e^{-8n^5}\le 2^{-n}.
\]

`level_price_uniform` bounds the price at every \(k\le n(h)\) by
\(2^{-n(h)}\). `level_price` and `level_price_limit` specialize this
to the selected level and its limit. For any fixed natural \(m\),
`level_polynomial` and `level_polynomial_price` show

\[
 n(h)^m / M(h)\to0,\qquad n(h)^m e^{8n(h)^5}h^{1/16}\to0.
\]

In particular `level_resolution` controls the detector noise
\((1+(4n(h)^5)^2)/M(h)\) in the joint concentration bound.
The constants give a sufficient asymptotic schedule. They are very
conservative, and these results alone imply no sensitivity at a particular
experimental value of \(h\).
