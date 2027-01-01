# What a larger Hilbert space must pay for a moving reading

Import `SliceNoiseExact` for all results or `SliceNoise` for the countability theorem. The namespace is `ADM.Slice`. All observables here are bounded, all derivatives are in operator norm, and the embedding is a fixed complex linear isometry \(J:E\to F\). The spaces may have different dimensions. No separability or finite-rank hypothesis is used.

## Compression

Write \(C_A=J^*AJ\), \(V_A=AJ-JC_A\), and \(D_A=C_{A^2}-C_A^2\). The Lean names are `compress J A`, `leak J A`, and `intrinsic J A`. From \(J^*J=1\) we obtain
\[
 J^*V_A=0,\qquad V_A^*V_B=C_{A^*B}-C_{A^*}C_B.
\]
For self-adjoint \(A\), \(D_A=V_A^*V_A\). Thus \(\|D_A\|=\|V_A\|^2\) and \(\langle x,D_Ax\rangle=\|V_Ax\|^2\). For unit \(x\) this is the excess second moment of the dilation over the compressed observable. It also equals the difference of their variances because their means agree.

For commuting self-adjoint \(A,B\), the exact identity
\[
 [C_A,C_B]=V_B^*V_A-V_A^*V_B
\]
gives \(\|[C_A,C_B]\|\le 2\|V_A\|\|V_B\|\). Squaring gives \(4\|D_A\|\|D_B\|\) as an upper bound. The state version bounds \(|\langle x,[C_A,C_B]x\rangle|^2\) by \(4\langle x,D_Ax\rangle\langle x,D_Bx\rangle\) on the same vector. For arbitrary bounded targets \(X,W\), `compress_error` gives
\[
 \|[X,W]\|\le 2\|V_A\|\|V_B\|+
 2\|X-C_A\|\|W\|+2\|C_A\|\|W-C_B\|.
\]

## A common witness time

`Fits.countable_noise` gives one countable exceptional set for a fixed large-space family \(Y,v\) and fixed event fields. Everywhere else, at a fit time with derivative \(v\) and both operators self-adjoint, all embeddings and all targets obey these bounds. The derivative of \(C_{Y(t)}\) is \(C_{v(t)}\). The result uses the actual graph and spatial-integrability hypotheses packaged in `Fits`.

With a continuous derivative and fits almost everywhere inside a nondegenerate closed interval, `Fits.closedNoise` gives the bounds throughout, including endpoints. This uses `Fits.closedRate`. Let \(X(t)\) be the Heisenberg evolution of one bounded self-adjoint target, with \(h>0\) and Hamiltonian norm at most \(C>0\). Suppose \(\|X(t)-X(r)\|\ge L|t-r|\) for \(r<t\) and \(L\ge0\). Then `travel_noise` chooses a time \(s\in[r,t]\) from the target alone. At that time every such dilation pays at least \(L^2h/(2C)\) on the right of the error inequality with \(W=X'(s)\).

For exact matching \(C_{Y(y)}=X(y)\) on the interval, `travel_variance` proves
\[
 \|D_{Y(s)}\|\,\|D_{v(s)}\|\ \ge\ \frac{L^4 h^2}{16 C^2}.
\]
Only \(Y\) must be self-adjoint on the interval. Equality of rates and self-adjointness of the rate both follow by uniqueness of derivatives on that closed interval. The witness is independent of the larger space, the metric realization, and the embedding. If \(L>0\), neither excess second moment can vanish there.

This leaves room for noisy dilations. An embedding varying with time contributes additional derivative terms. Unbounded observables and weaker derivative topologies require separate arguments. The result restricts a particular class of metric realizations and provides no selection of a physical clock or direction of time by itself.
