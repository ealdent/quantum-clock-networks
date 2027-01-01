# When does the first-order graviton response exist?

Let \(f\colon\mathbb R\to\mathbb C\) be smooth, \(c\ne0\), \(s\ne t\). Keep the three-torus, expanding or contracting background, and the Einstein vertex of [the switched calculation](SWITCHED.md). The state is tested in the translation-invariant tensor Fock space at any fixed reference time \(u\). Let \(K\) increase through finite sets of sites and write
\[
 J_r f=(f(r),f'(r),f''(r)).
\]
Import `TensorCubicEdgeClassification` and open `ADM.Quantum.HJ.TensorCubic.Window.Edge`.

* `physical_iff` and `physical_escape` give a dichotomy. The uncorrected finite responses converge in norm exactly when \(J_s f=J_t f=0\). Otherwise their norms tend to infinity. The test works along any cofinal exhaustion eventually containing each finite set.
* Thus a smooth pulse supported away from the ends can have a finite **total** response and no corresponding history of bare partial responses. Split it at any interior point \(r\) with \(J_r f\ne0\). Both parts diverge (`no_split`). In particular a nonzero pulse in the interior fails the history test (`no_bare_history`).
* A subtraction determined by the two jets gives a finite, additive response on every interval. No prescription using only the endpoint values and first derivatives works universally. The result concerns the vacuum tangent at first order in the coupling.

## Explicit subtraction

Use \(H=-c/4,\ a=e^{Hr},\ \eta=-1/(Ha),\ z=-i\eta\). For each triad \(g\) with frequencies \(k_1,k_2,k_3\), let \(S=\sum k_i,\ B=\sum_{i<j}k_ik_j,\ C=k_1k_2k_3\), and \(b=(1,S,B,C)\). Put \(w_j=afz^j,\ D w=i(aw)'\), and \(\mathcal I_X w=\int_s^t w(r)e^{iX\eta(r)}\,dr\). The recursion (`recursion`) uses \(\eta'=1/a\),
\[
 X\mathcal I_X w=[-iaw e^{iX\eta}]_s^t+\mathcal I_X(Dw).
\]
Write \(G_g=iV_g M_g\) for the Einstein vertex times the vacuum normalization and \(B_g=G_g\sum_{j=0}^3 b_j\mathcal I_S w_j\). At each end \(r\) use
\[
 L_{g,n}(r) =G_g e^{iS\eta(r)}
 \sum_{\ell=0}^{n-1}\frac{\sum_{j=0}^3 b_j(-iaD^\ell w_j)(r)}{S^{\ell+1}} .
\]
`expand` and `correct` give the identity
\[
 B_g-L_{g,n}(t)+L_{g,n}(s)
 = G_g S^{-n}\sum_{j=0}^3 b_j\mathcal I_S(D^n w_j).
\]
For \(n=3\), one further integration by parts bounds the squared modulus of the right-hand side by \(K_f/(S^4 C)\) uniformly in \(g\) (`corrected_bound`). The [lattice estimate](EinsteinCone.md) makes this summable, including unbalanced triangles.


Combine the terms **at finite cutoff**. `limit` proves strong convergence of the corrected vector to `result`, written \(\Xi_{s,t;u}\). By `agrees` it coincides with the original pulse if both jets vanish. `cocycle` proves, with the free physical transport \(U\),
\[
 U_{t\gets r}\Xi_{s,r;r}+\Xi_{r,t;t}=\Xi_{s,t;t}.
\]
This supplies a compatible assignment of first-order increments. It leaves finite boundary conventions open. For instance an additional finite vector at each time can change the increments by transported differences.

## Necessity and distinct endpoint data

Suppose the first nonzero derivative at either end has order \(n\le2\). Every lower boundary term vanishes. At order \(n\), each nonzero derivative contributes a nonzero coefficient \(A_r=(-iaD^n w_3)(r)\). On comparable triangles with all \(k_i\ge S/10\), `approximation` bounds the residual uniformly by
\[
 \frac{G_g C}{S^{n+1}}\left(A_t e^{iS\eta(t)}-A_s e^{iS\eta(s)}+O(S^{-1})\right).
\]
In the large-vertex cone, \(|G_g|C\ge\sqrt{2H^6}/200\). The [paired lattice test](EinsteinPhase.md) gives at least a constant times \(N^6\) distinct channels per selected band \(S\asymp N\) where the leading difference stays away from zero. Even at \(n=2\) each band then contributes a fixed positive amount to the squared norm. This handles cancellations between the ends without an assumption about random phases.

On \([0,1]\) the explicit polynomial \(x^2(x-1)^2\) and the zero pulse have identical values and slopes at both ends. The former has second derivative 2 at zero. `two_terms_fail` and `no_first_jet_rule` show that even arbitrary cutoff-dependent Hilbert vectors based only on those four inputs cannot make both converge.

Finally, compare the three-term endpoint vectors for \(f,s\) and \(p,t\) in the same reference space. `bounded_iff`, `coincide` and `escape` give a complete test. The difference stays bounded exactly if both jets vanish, or \(s=t\) and the jets agree. In those cases the two cutoff vectors are identical. Otherwise the norm of the difference tends to infinity. This classifies regulator-dependent sequences. It does not turn a divergent endpoint into a measurable Fock state.
