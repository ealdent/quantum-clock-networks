# Positive measures and escape to large volume

[ForcedMeasureBase.lean](ForcedMeasureBase.lean) uses a measurable sample space \(\Omega\), a probability measure \(\mu\), and a map \(\sigma:\Omega\to Q\) into the smooth ADM configurations. A law represents the functional on a chosen complex wave subspace \(W\) by
\[
 \ell(p)=\int_\Omega p(\sigma(x))\,d\mu(x),\qquad p\in W.
\]
Only the sampled waves in \(W\) must be integrable. There is no condition on an extension of \(\ell\) outside \(W\). The record separates the integral representation from probability normalization.

* `Law.ordered` proves pointwise positivity on \(W\).
* `Law.normalized` gives \(\ell(1)=1\) when the constant wave belongs to \(W\).
* `Law.strict_pos` gives \(0<\operatorname{Re}\ell(p)\) for a member with strictly positive real part at every smooth configuration. This uses countable additivity and the nonzero total mass. The integrand need not have a uniform lower bound.

## The volume estimate

Write \(I\) for the normalized spatial average, \(v=\sqrt{\det q}\), \(V=I[v]\), and \(A=\sum_i I[q_{ii}^2/v^3]\). The real-valued wave \(A\) is `inverseMoment`. Assume \(A\in W\). The geometric bound in [ForcedBound.lean](ForcedBound.lean) gives \(27\le V^5 A^3\) at each configuration. The event \(V\le R\) therefore implies \(3\le dA\) whenever \(d\ge0\) and \(R^5\le d^3\). Markov's inequality in [ForcedMeasure.lean](ForcedMeasure.lean) yields
\[
 \mu^*\{x: V(\sigma(x))\le R\}
 \le \frac{d}{3}\operatorname{Re}\ell(A).
\]
The bound uses outer measure, so it holds even when measurability of \(V\circ\sigma\) is unspecified. No integrability or test-domain membership of \(V\) is required.

`Law.mass_le` takes \(d=\max(1,R^2)\) for any \(R>0\). The sharper `Law.mass_le_cube` takes \(R=r^3\) and \(d=r^5\) for \(r>0\). Thus `Law.escape` shows that if \(\operatorname{Re}\ell_i(A)\to0\), every fixed positive volume cutoff has mass tending to zero. `Law.escape_moving` permits changing cutoffs \(r_i^3\) whenever \(r_i^5\operatorname{Re}\ell_i(A)\to0\). The sample spaces, laws and test domains may vary.

This is a conditional statement about approximate states. Existence of such a sequence and control of its moment from the eigen-equation require separate arguments.
