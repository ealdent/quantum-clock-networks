# What exact quantum neutrality leaves undetermined

The residual translations annihilate every vector in the neutral subspace. Is this sufficient to recover only the exact Einstein constraint surface as \(h=\hbar\downarrow0\)? **No, for the full neutral space and the product topology of the mode labels.** The obstruction is already visible with arbitrarily small data, a bounded invariant observable and preparations with finite support. There is also an exact criterion for recovering the constraint.

## Where the missing momentum goes

In the circular mode coordinates write a classical label as \(\alpha\), the signed integer wavevector as \(k_i\) and the occupation as \(n_i\). On every occupied configuration of a neutral vector,
\[
 h\sum_i k_i n_i=0.
\]
For a [localized family](TorusPacket.md), on every fixed set of modes \(h n_i\) converges in probability to \(|\alpha_i|^2\). This does not justify passing the limit through the infinite sum. For an individual wavevector of size \(K\), power of order \(1/K\) can carry momentum of order one.

* [Tightness](TorusChargeTight.md) gives a necessary and sufficient condition on the **signed** charge outside finite sections. With a uniform bound on an occupation moment of strictly higher than first order in frequency, no charge is lost. In chart coordinates the recovered equation is exactly the residual Einstein vacuum constraint.
* [Escape](TorusChargeEscape.md) gives exactly neutral packets localized at **every** label, even one with nonzero charge. For the scaled particle count, `Cost.count_iff` in `TorusParticleCap` identifies the sharp budget \(C\). A hard cap \(h\sum_i n_i\le C\) is possible exactly when \(\alpha\in\ell^2\) and \(\sum_i|\alpha_i|^2\le C\). For any smaller cap even the probability of lying under it tends to zero (`count_necessary`).
* [Frequency cost](TorusChargeCost.md) identifies the minimum at the critical weight \(\omega_i=|k_i|\) as \(M+|Q|\), with \(M=\sum_i\omega_i|\alpha_i|^2\), \(Q=\sum_i k_i|\alpha_i|^2\). Both hard caps can hold at equality in the budget, even when \(Q\ne0\). The extra \(|Q|\) is forced into high frequencies. At that price the escaping kinetic stress has a unique null direction. At instantaneous oscillator widths, \(M\) is the free quadratic tensor energy times the scale factor. The absence of an extra charge cost is equivalent to the exact nonlinear vacuum constraint. This is a preparation criterion.

## A bounded observable detecting the discrepancy

Import `TorusSymbol` and open `ADM.Quantum.AntiWick.Infinite.Packet.SymbolTest`. For any bounded real product-continuous translation-invariant symbol \(f\), `norm_limit` gives
\[
 \lim_{h\downarrow0}\|T_h(f)|_{\rm neutral}\|=\sup_\alpha |f(\alpha)|.
\]
Here \(T_h\) is the anti-Wick compression with symbols evaluated at \(\sqrt h\,z\). The norm upper bound holds at every \(h\). To see the lower bound, choose any label and take its exactly neutral localized family. It consists of approximate eigenvectors with eigenvalue \(f(\alpha)\). The supremum ranges over **all** raw labels. In fact finite balanced raw labels are dense, and `raw_zero` proves that a continuous test vanishing on all balanced labels must vanish everywhere.

The atlas has the extra information of a common envelope. For each site \(i\), let \(E_i\) be the atlas envelope, \(t\) the chart radius, and clip the signed pair contribution
\[
 q_{ij}=(|\alpha_{i,+}|^2-|\alpha_{i,-}|^2)k_{ij}
 \quad\text{to}\quad [-b_i,b_i],\qquad b_i=2t^2 |k_i|^2 E_i^2 .
\]
The sum of these clipped contributions is `test t j`. Its absolute convergence is uniform by `cutoff_sum`. Its value on every canonical label in the **entire** atlas ball is the negative residual charge in direction \(j\), independently of all widths. Indeed `controlled` shows that no summand changes there. Thus it vanishes on all vacuum points in the chart.

Take a single unit-axis site, one sine position and its cosine momentum, each of physical amplitude \(r>0\), at the reference scale. `point_near` puts this datum in every neighborhood of the origin for all sufficiently small \(r\). `charge_at` gives charge \(r^2\). `wrong_limit` constructs finite-support neutral states orthogonal to the vacuum, with both sharp budgets, on which the observable approaches the nonzero eigenvalue \(-r^2\) in residual norm. These are off-constraint data. The packet construction places no requirement that all the high modes also stay inside the classical atlas.

Consequently `no_factorization` rules out the following requirement on this quantization. Every bounded invariant product-continuous symbol vanishing on the vacuum chart should have operator norm tending to zero on the full neutral space. The test and the zero symbol agree on the vacuum chart and violate that requirement. This does not exclude a different observable algebra, a restricted class of states, or a quantization performed directly after classical reduction. Nor is the clipped test the exact quantum momentum operator, which vanishes on this sector.

## Related work

The broader problem of losing information in infinitely many field modes is established in semiclassical analysis. See [Ammari and Nier on the dimensional defect of compactness, section 7.4](https://arxiv.org/pdf/0711.4128#page=47), [their particle-moment condition](https://arxiv.org/pdf/1003.2054#page=3) and [Ammari, Breteaux and Nier on multiscale measures](https://arxiv.org/abs/1701.06423). The proofs here address the signed lattice constraint, the chart envelope and the cost of enforcing exact neutrality. They use occupation probabilities and the existing anti-Wick integral directly. No priority claim is made.
