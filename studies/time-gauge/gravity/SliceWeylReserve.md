# Six radiative reserve modes for arbitrary signed occupations

Import `SliceWeylReserve`. All names below are in `ADM.Slice.Tidal.Fock.Reserve`.
The construction uses the two-polarization signed free-graviton labels and massless frequency `Scalar.omega`. Operations on physical wave vectors use `code.symm`, since the integer triple serving as a Fock enumeration index has no physical momentum meaning.

## Encoding and exact recovery

Given occupation \(\mu\), let \(P=\mathrm{charge}(\mu)\). Let \(m\) be the largest absolute component of \(P\) or any momentum in \(\mu\), with empty maximum zero. Set \(L=\max(R,m+1)\). For the three cyclic axes \(i\), append the two quanta
\[
 (L e_{i+1},0), \qquad (-L e_{i+1}-P_i e_i,0)
\]
where the final coordinate denotes polarization. Each appended mode has maximum absolute component \(L>0\), since the two axes differ and \(|P_i|<L\). The new momentum is exactly zero. Every original mode has smaller maximum component. Filtering out the largest shell therefore recovers the original multiset, including its multiplicities and both polarizations. No restriction on input directions is needed.

`decode_encode R μ` gives a common left inverse independent of \(R\). Theorems `encode_injective R`, `encode_charge R μ`, `encode_card R μ` and `encode_hasZero R μ` give injectivity, neutrality, cardinality \(\#\mu+6\), and the equivalence of zero-mode presence. In particular the radiative subspace stays free of zero modes. Arbitrary input occupations containing a zero slot retain that slot.

## Energy

At any \(R\), `encode_total` gives
\[
 E(\mathrm{encode}_R\mu)=E(\mu)+6L+
 \mathrm{bill}(L,P),\qquad
 \mathrm{bill}(L,P)=\sum_{i=0}^2(\sqrt{L^2+P_i^2}-L).
\]
For \(R>m\), `encode_total_of_lt` uses \(L=R\), and `cost_bound` gives
\[
 0\le E(\mathrm{encode}_R\mu)-E(\mu)-6R\le |P|_2^2/(2R).
\]
Theorem `total_zero R hr` holds for \(R>0\). Theorem `total_single k hr` only needs `width k.1 < R` and gives \(\omega(k)+6R+\mathrm{bill}(R,k)\). The identity \(2R\Delta_i+\Delta_i^2=P_i^2\) for each summand proves the upper bound and the sharp fixed-occupation limit `cost_scaled`,
\[
 R\big(E(\mathrm{encode}_R\mu)-E(\mu)-6R\big)\longrightarrow |P|_2^2/2.
\]

The unshifted reserve energy diverges even on the encoded vacuum. The remainder vanishes pointwise after subtracting that common vacuum cost. The threshold \(m\) depends on the input occupation. These are statements on Fock basis labels and their free energies, with no assertion of uniform convergence over unbounded occupations or dynamical stability under gravitational interactions.
