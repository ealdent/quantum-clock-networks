# Neutral transitions on finitely many wave sites

Fix a finite set A of sites, taking both traveling signs at each site. An occupation splits uniquely into its restriction to these slots and its spectator occupation. The latter includes all five shear modes. For neutral occupations μ and ν supported inside A, `letter ha hb hμ hν` acts on physical occupation vectors by

$$
L_{μν}|κ⟩ =
\begin{cases}
  |μ+κ_{\rm out}⟩ & κ_{\rm in}=ν,\\
  0 & κ_{\rm in}\ne ν.
\end{cases}
$$

Theorem `insideOcc_agree` tests the condition by comparing occupation counts on each signed slot. Theorem `letter_basis` gives the full formula and `letter_ket` gives the transition with empty spectators.

For the construction, inserting μ into the spectator basis gives an isometry $J_μ$ into ambient Fock space. The operator $J_μ J_ν^*$ commutes with every single-slot matrix unit on the complement of A. Equality of μ and ν momentum suffices to preserve the neutral subspace. Restriction thus gives a bounded physical operator satisfying `Supported`. The norm is one, the adjoint interchanges μ and ν, and the products obey the matrix-unit relations. In particular the diagonal letters are orthogonal projections.

The rank-one description applies to the active factor. The operator retains arbitrary spectator occupations, including entanglement by linear extension. These letters test the neutral active sector and annihilate states with nonzero active momentum even when spectator momentum compensates it. There is no cutoff on the spectator space or on the total occupation number.
