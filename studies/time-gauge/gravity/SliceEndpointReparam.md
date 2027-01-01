# Moving the characteristic roots

In `ADM.Slice.Endpoint.Band`, `shift L` sends \((a,b)\) to
\((a+L,b+L)\), and `reflect` sends it to \((-b,-a)\). Both leave
the rate unchanged. The local parameter becomes \(t/(1-Lt)\) or
\(-t\), respectively. On the neighborhood where \(1-Lt>0\), the
shift multiplies the three rows by \(1-Lt,(1-Lt)^{-3},(1-Lt)^{-2}\).
In particular `shift_root_near` is an equality of continuous
functions of the label.

The product order in the readout law stays fixed.
`shift_law_iff` works for a continuous real-linear readout into any
normed real algebra, and `reflect_law_iff` needs only the original
normed ring and real normed space structure. The scalar instances
are `shift_law` and `reflect_law`. None requires `Band.Positive`.
For compact labels `positive_shift` takes \(L=\|b\|_\infty+1\).
The assumed positivity of the signed rate is still part of `Band`.
