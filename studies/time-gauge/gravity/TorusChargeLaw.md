# Transport of the joint chart momentum law

Import `TorusChargeLaw` and open `ADM.Quantum.AntiWick.Infinite.Packet.ChargeLaw`.

Write \(Q_t(z)_j=-\mathrm{SymbolTest.test}(t,j,z)\). For canonical data \(d\) in the atlas ball, `on_chart` gives \(Q_{u.t}(\mathrm{canonical}(d))=u.\mathrm{charge}(d)\). Write \(E_h^\psi\) for the Husimi expectation, equivalently the expectation of the anti-Wick compression by `reading_expectation`.

## Result

Suppose the neutral families \(\psi_h,\phi_h\) are `Supported` on compact label sets \(K,K'\) with `Controlled K t` and `Controlled K' t'`. This includes normalization for positive \(h\). Suppose also that `Defect.Moves` holds for every sufficiently small positive \(h\) in one fixed evolution window, with \(|\kappa_h|\,|v_h-r_h|\le T\). Frames, widths and the regulator may vary with \(h\).

For every continuous \(g:\mathbb R^3\to\mathbb R\), `transport` proves
\[
  E_h^\psi[g(Q_t)]-E_h^\phi[g(Q_{t'})]\longrightarrow 0
  \qquad(h\downarrow0).
\]
The clipped vector has bounded range in finite dimension (`charge_bound`), so even \(g(q)=q_0q_1\) gives a bounded chart test. This controls correlations without a single center, a limiting measure or occupation moment assumptions. The result compares the two laws even if neither converges. It assumes support at both endpoints and gives no support propagation or uniform rate.

Use `operator_transport` for the same statement in Hilbert space and `at_time` for the physical clock with any section function, including the continuum choice. For whole chart windows, `Sector.carrier_compact` and `Sector.carrier_bound` supply the compactness and control hypotheses. The more general `Carries.law` works for any isometry family regular in all three directions.

## Proof

1. For bounded continuous \(g\), `recovery` matches each chart expectation to the occupation average of \(g(D_S)\) for the entire omitted vector. The finite radial reading uses the negative retained sum. The two signs cancel the radial offsets, and neutrality identifies this sum with \(D_S\) exactly (`sampled_tail`). The error vanishes for all sufficiently large finite \(S\), then sufficiently small \(h\) depending on \(S\). This auxiliary section is independent of the evolution regulator.
2. The diagonal phases \(e^{-i\theta D_{S,j}}\) have vanishing commutators with the evolution in this ordered limit. `Realized.mul` retains this property for products, including across directions. The commutator norm bounds the expectation difference (`expectation_bound`).
3. Real parts of complex multiples of these phases separate vectors. Stone–Weierstrass gives a single bounded approximant on \(Q_t(K)\cup Q_{t'}(K')\). Applying `Supported.upper` to both signs of the error at each endpoint completes the comparison. The conclusion involves only \(h\).
