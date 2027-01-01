# Factorial tails for two normalized lapses

Import `SplitPathTail` and open `ADM.Split.Finite`. Write \(F_j,G_j\) for
the normalized compressed operators of two fixed real lapse functions
\(f,g\), and \(u\) for the embedded polynomial state. For every
\(\epsilon>0\), `mixed_tail` proves that for all sufficiently large
\(n\), and then for all sufficiently large \(j\),

\[
  \sum_{k=0}^n \frac{\|F_j^{n-k} G_j^k u\|}{(n-k)!\, k!} < \epsilon.
\]

The cutoff threshold can depend on \(n\). This order of limits requires
only fixed-order moment convergence.

For a word \(l\), `ordered_norm` computes the limiting norm as
\(\sqrt{|\operatorname{joint}(l^{\mathrm{rev}}l)|}\,\|u\|\).
The pairing recursion bounds the absolute joint moment by the Gaussian
moment of the same order with scalar covariance \(M\) whenever \(M\)
dominates the absolute covariance of every pair in the word. The proof
counts each possible partner of the first entry, including repeated
entries. For a word in two letters one may take

\[
 M=|\operatorname{cov}(f,f)|+|\operatorname{cov}(f,g)|
     +|\operatorname{cov}(g,g)|.
\]

All words in the displayed sum have length \(n\). The squared norms
therefore use Gaussian moments of order \(2n\). Summing the reciprocal
factorials gives \(2^n/n!\), so the limiting sum is bounded by

\[
 \frac{2^n}{n!}\sqrt{|G_{2n}(M)|}\,\|u\|,
\]

which tends to zero by `Recovery.tail_limit`. The argument preserves the
operator order on every finite grid and assumes no finite-grid
commutativity.
