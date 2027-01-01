# Vanishing at fixed indices under a trace bound

Import `SplitTrace` and open `ADM.Split.Clock`. The theorem `trace_zero`
uses scalar arrays \(d_k(j)\ge0\) and \(c_k(j)\) with \(c_0(j)=0\).
Assume a single \(C\) bounds every finite prefix of \(d\) eventually.
The starting value of \(j\) can depend on the prefix length. Assume also

\[
 |c_{k+1}|\le(k+2)(d_k+d_{k+2}),\qquad
 (k+1)(d_{k+1}-d_k)+c_k-c_{k+1}\longrightarrow0
\]

at every fixed \(k\). Then \(d_0(j)\to0\). The stronger theorem
`trace_index_zero` proves \(d_q(j)\to0\) for any fixed \(q\).

## Proof

The finite sum of the recurrences up to \(m\) gives

\[
 (m+1)d_{m+1}-c_{m+1}-\sum_{k=0}^{m}d_k\longrightarrow0.
\]

Fix \(q\) and \(\epsilon>0\). Put \(a_m=d_m+d_{m+1}+d_{m+2}\).
For each \(m\ge q+1\), the boundary bound implies
\(d_q-\epsilon/2\le(m+2)a_m\) eventually. Adding over a block
\(r\le m<2r\) uses \(m+2\le3r\), so

\[
 d_q-\epsilon/2\le3\sum_{m=r}^{2r-1}a_m.
\]

Use \(t\) successive doublings starting at \(r=q+1\).
Every finite prefix of \(a\) is eventually bounded by \(3C\).
Consequently \(t(d_q-\epsilon/2)\le9C\) eventually for each fixed \(t\).
Choose \(t\epsilon/2>9C\) to get \(d_q<\epsilon\). All intersections
of eventual estimates are finite.

The conclusion concerns fixed coordinates. It allows mass to move to
increasing indices and does not imply that the total trace tends to zero.
