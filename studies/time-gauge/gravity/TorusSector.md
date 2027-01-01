# Recovering the vacuum constraint for states with many possible centers

[Neutrality alone fails](TorusSymbol.md). The [missing charge](TorusDefect.md) supplies a way to select precisely the vacuum data, even when there is no single limiting packet. The result is an equivalence over the entire closed chart window. It requires no moment bound, no finite-mode support and no choice of limiting measure.

Import `TorusSector`. The namespace is `ADM.Quantum.AntiWick.Infinite.Packet.Sector`.

## The selection criterion

Let \(K\) be the set of canonical labels of data in a window of radius \(a\), at a fixed scale \(r\) in the interval. This is `carrier`. It is compact in the product topology. Indeed the entire closed coefficient box is the continuous image in label space of a product of compact intervals (`carrier_compact`). The statement allows arbitrary fixed positive widths. No norm compactness of the original Banach ball is claimed.

Use a family of unit vectors \(\psi_h\) in the exact translation-neutral Hilbert space. For any bounded real continuous translation-invariant function \(f\), write
\[
 \mathbb E_h f=\langle\psi_h,T_h(f)\psi_h\rangle
 =\int f(\sqrt h\,z)\,|\mathcal A\psi_h(z)|^2\,d\gamma(z).
\]
Here \(T_h\) is the anti-Wick compression, \(\mathcal A\) the coherent isometry, and \(\gamma\) the product Gaussian. Say the family is supported on \(K\) if for every such test with \(f|_K\le M\), every \(\varepsilon>0\) gives \(\mathbb E_h f<M+\varepsilon\) for all sufficiently small \(h>0\). This is a statement about limiting readings modulo translations. A sample at fixed \(h\) need not lie in \(K\).

Write \(K_0\) for the labels of those data that satisfy **all** the chart vacuum constraints. By `vacuum_iff`,
\[
 \boxed{\quad \mathrm{Supported}(K_0)
 \iff \mathrm{Supported}(K)\ \land\
 D_{S,j}\longrightarrow 0\text{ in probability for every }j.\quad}
\]
The limit on the right uses `Escaped`. For each error in charge and each error in probability, first take a sufficiently large retained set \(S\), then take \(h\) sufficiently small for that set. Here \(D_{S,j}\) measures the signed occupation charge outside \(S\). The more general `support_iff` selects any specified residual vector \(q\).


## Why the equivalence works

1. A test of radii only is diagonal in the occupation basis. On each occupation \(\mu\), compare \(\sqrt h\,|z_i|\) with \(\sqrt{h(n_i(\mu)+1)}\). The conditional mean squared error is at most \(h\) for each mode, uniformly in \(\mu\). For any fixed list of \(m\) modes, the probability of a maximum error above \(d>0\) is bounded by \(mh/d^2\). The proof uses `near_root` and `total_integral`. `conditional_error` and `compare` integrate against the full state. Continuity on a compact range suffices thanks to an excess-radius test whose expectation vanishes (`radial_limit`).
2. For each polarization the two propagation signs enter with opposite weights. The two added units cancel exactly (`note_root`). Exact neutrality identifies the retained signed sum with \(-D_{S,j}\). `finite_iff` tests concentration by the expectation of the bounded error \(\min(1,|D_{S,j}-q_j|)\).
3. On the chart the retained classical sum converges uniformly to the bounded continuous test of [TorusSymbol](TorusSymbol.md), which equals \(-\mathrm{charge}_j\) throughout \(K\). Agreement is only needed on \(K\). `Supported.matching` uses the two signed differences there to transfer the limit of expectations. `meter_iff` now detects concentration with a **single fixed test** per direction.
4. A nonnegative continuous test \(g\) with vanishing expectation restricts the support to \(K\cap\{g=0\}\). If a readout \(f\) is bounded by \(M\) there, on the compact part with \(f\ge M+\varepsilon\) the function \(g\) has a positive minimum. Thus \(f-Ag\le M+\varepsilon\) on all of \(K\) for some finite \(A\) (`compact_penalty`). Apply this argument three times, then use the exact classical constraint equivalence (`vacuum_fiber`).


## What the restriction recovers

`Restricted` is the condition on the right of the boxed equation. `vacuum_bound` proves, for \(C\ge0\),
\[
 |f|_{K_0}\le C\quad\Longleftrightarrow\quad
 \text{for every restricted family }\psi_h,\quad
 \limsup_{h\downarrow0}\|T_h(f)\psi_h\|\le C .
\]
Compression of the squared symbol bounds the squared vector norm. Conversely, every point of \(K_0\) admits a localized family, and the expectation there converges to the point value. In particular `vacuum_agreement` proves that two tests agree on the vacuum chart exactly when their operator difference tends to zero on every restricted family.

This is a family-by-family statement. It does not give a projection on a proper Hilbert subspace at fixed \(h\), nor a uniform rate over all families. `propagate` transfers the selection criterion under clock evolution **if the two endpoints remain supported on the relevant chart windows**. The missing momentum is conserved without that proviso. Existence and propagation of such support are separate questions.
