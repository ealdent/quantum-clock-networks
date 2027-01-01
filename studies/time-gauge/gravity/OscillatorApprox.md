# Which clock histories are limits of the admissible test sections?

The entry point is `OscillatorApprox.lean`. The namespace is `ADM.Quantum.HalfFock.Oscillator.Approx`. It uses the existing `OscillatorProfile`, `HJWeakModes` and Mathlib's `Topology.ContinuousMap.Weierstrass`. No extra Mathlib overlay is needed.

**The answer depends on how lapse directions are tested.** Uniform convergence on each compact finite-dimensional patch, with every fixed smooth transverse lapse also tested, gives all weak Hilbert solutions. Requiring the residual to vanish uniformly over the entire pointwise unit ball of lapses at even one positive profile leaves precisely the vacuum line when the oscillator frequency is nonzero. Even one particular countable family of rapidly oscillating lapses suffices for the second conclusion when its errors must be uniformly small.

## What is being completed

Write \(R\) for smooth real three-torus fields, \(P\) for the complex HalfFock polynomial algebra, \(j\) for its Gaussian Hilbert embedding, \(N(L)\) for `number L` and \(G_m(L)=mN(L)\). Take a smooth positive profile \(\sigma\), signed clock speed \(c\ne0\), and lapse direction \(r\in R\). The intended physics parameters are \(m=\omega\) and \(c=\lambda\). In this notation the residual is
\[
 \mathcal R_F(\sigma,r)=-ic\,\partial_r jF(\sigma)
       +jG_m(r/\sigma)F(\sigma).
\]
`Section` is exactly the additive closure of \(F(\sigma)=p(\sigma)q\), \(p,q\in P\). Every derivative is taken in the ambient space along the line \(\sigma+t r\), including at patch boundaries. `derivative_atom` identifies it with \(j((d_r p)(\sigma)q)\) on each generator. In particular the generator always uses the true profile.

For a fixed polynomial datum \(p\) and positive reference \(\sigma_0\), the target is the existing `Profile.state`
\[
 \Psi_p(\sigma)=U_{\sigma_0,\sigma}jp,\qquad
 U_{\sigma_0,\sigma}=\operatorname{evolve}_m
 \left(-\frac{\log(\sigma/\sigma_0)}{c}\right).
\]

## Norm convergence on the core

`graph` gives one net of finite sections indexed by a finite subset of smooth labels ordered by inclusion and a natural number ordered by size. Fix any finite-dimensional real span \(W\subset R\), any band \(0<a\le b\), and any \(M<\infty\). Uniformly over all \(\sigma,r\in W\) satisfying \(a\le\sigma(x)\le b\), \(|r(x)|\le M\) everywhere, the following four Hilbert norms tend to zero.
\[
\begin{aligned}
 &\|jF(\sigma)-\Psi_p(\sigma)\|,\\
 &\|\partial_r jF(\sigma)-\partial_r\Psi_p(\sigma)\|,\\
 &\|jG_m(r/\sigma)F(\sigma)
          -jG_m(r/\sigma)\operatorname{onCore}_{m,c,\sigma_0,\sigma}p\|,\\
 &\|\mathcal R_F(\sigma,r)\|.
\end{aligned}
\]

`sequence` gives a single ordinary sequence when \(W\) is fixed. `compact_patch` obtains a uniform band by joint continuity on a compact parameter set and a compact periodic cell. `compact_direction` allows each fixed smooth lapse outside the span of the patch by adjoining it to \(W\). The net is independent of which direction is later tested. `affine_patch` covers arbitrary finite affine coordinates and compact parameter sets in the positive cone. `segments` gives one sequence for any finite collection of positive segments and selected directions.

The construction in `Projection` uses the pairing \(\operatorname{avg}(fg)\) to build finite-rank projections from the allowed linear smearings, fixing any prescribed finite span. `first_order` approximates the derivative of a real function on the band, integrates the approximating polynomial and anchors its value at the lower endpoint. Applied to the cosine and sine of \(-(m/c)\log s\), this gives uniform first-order control. `onCore_spin` absorbs the fixed reference into the initial polynomial. After projection and polynomial substitution every creation word produces a genuine finite section. `Tracks.pairing` and `Tracks.strong` propagate the bounds through the Gaussian inner product. `Tracks.apply_generator` retains control after the unbounded local operation on these finite words.

For the vacuum plus one-particle packet \(p=1+\operatorname{field}(\sigma_0)\), `packet_patch` also proves eventual nonvanishing and uniform convergence of the bounded binary readout probabilities, simultaneously for all smooth probe smearings and all complex probe phases. `born_bound` bounds the probability error by four times the norm error whenever the target norm is at least one. This controls the probabilities themselves, without assuming that an inverse estimation procedure is uniformly conditioned.

## The exact converse and the completed space

`stability` transports an approximate solution back along \(\alpha(t)=\sigma+t(\tau-\sigma)\). If its residual norm in direction \(\tau-\sigma\) is bounded by \(\delta\) over \(0\le t\le1\), then
\[
 \|jF(\tau)-U_{\sigma,\tau}jF(\sigma)\|\le \delta/|c|.
\]
The proof differentiates the moving-frame vector and uses a norm mean-value bound. Thus endpoint fits and a small residual along each segment already force exact propagation. The approximants may be chosen separately for each segment and accuracy.

`closure_iff`, `segment_iff` and `net_iff` show the equivalence, for any \(\Psi:R\to\mathcal H\) and \(c\ne0\), of the following conditions.

* `Profile.Solution` holds, with weak derivatives tested on the polynomial core and local norm bounds along lines.
* `SegmentClosure` holds with the two endpoint fits and uniform residual described above.
* `GraphClosure` holds on every finite-dimensional band and lapse bound, with both value and residual errors in norm.
* There is a single directed family of admissible finite sections with that convergence on every such band.

The converse assumes no prior differentiability or continuity of \(\Psi\). In the forward direction, density of the initial core and unitarity approximate any Hilbert datum. `Hilbert.seq` gives a sequence at fixed span. `graph_weak` and `Converges.weak` give simultaneous uniform convergence of tested first derivatives and generator matrix elements for every fixed core test \(q\). The target generator pairing is \(\langle jG_m(r/\sigma)q,\Psi(\sigma)\rangle\). For a general Hilbert datum, only the value and combined residual are claimed in norm. Values outside the positive cone remain unconstrained.

## Why uniformity over every unit lapse is stronger

For each \(n\) use \(L_n(x)=\sin(n x_1)\) and \(r_n=\sigma L_n\). Integration by parts from `HJWeakModes` gives \(L_n\rightharpoonup0\) and \(L_n^2\rightharpoonup1/2\) against smooth labels. Thus `Section.high_derivative` gives \(\partial_{r_n}jF(\sigma)\to0\) for every fixed finite section. At the same time, `number_square` proves the form limit on all polynomial vectors \(p,q\)
\[
 \langle jN(L_n)^2p,jq\rangle\longrightarrow
          \tfrac12\langle jN(1)p,jq\rangle.
\]
Here the square is the composition of operators. Commuting it through a creation operator produces a squared label and two mixed terms. `mixed_zero` controls those terms with a uniform number bound and a strongly vanishing annihilation operator on the fixed test.

The exact limit in `residual_energy` is
\[
 \lim_{n\to\infty}\|\mathcal R_F(\sigma,r_n)\|^2
 =\frac{m^2}{2}\operatorname{Re}\langle jF(\sigma),jN(1)F(\sigma)\rangle.
\]
`total_gap` bounds this number expectation below by the squared norm outside the vacuum line, using the finite orthogonal excitation decomposition. Consequently a common bound \(\epsilon\) on the sine-family residual norms implies
\[
 m^2\|(1-P_{\rm vac})jF(\sigma)\|^2\le 2\epsilon^2.
\]
`modes_iff`, `uniform_iff` and `absolute_iff` prove the resulting exact vacuum-line classification for a fit to a single Hilbert value. They respectively use all these sine directions simultaneously, all pointwise unit relative lapses \(L\) with \(r=\sigma L\), and all pointwise unit absolute lapses \(r\). The classification requires \(m\ne0\). The reverse implication uses the constant vacuum section. `uniform_solution` propagates this to the entire positive cone for a solution. `fixed_reference` relates the conclusion to the previously proved spatial equation with every reference degree held fixed. A co-transforming reference uses a different spatial derivative.

`residual_gap`, `derivative_gap` and `packet_separation` give explicit packet obstructions even at a single clock. For example, the uniform first-derivative error over all unit relative lapses is bounded below by \(|m/c|\sqrt{\operatorname{avg}(\sigma_0^2)/2}\).

These results concern the supplied limiting oscillator and the geometric profile parameter. They do not assert a lift to finite-volume ADM solutions, control of omitted terms in the scaling limit, extension through \(\sigma=0\), or simultaneous approximation of derivatives in independent gravitational degrees of freedom.
