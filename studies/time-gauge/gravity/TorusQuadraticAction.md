# Exact ladder dynamics on the number domain

Import `TorusQuadraticAction`, namespace `ADM.Quantum.Osgood.Quadratic`.

The Hilbert space includes all shear and traveling wave labels. For a finite
set of active wave sites A the unitary U(r,t) is `propagate s c A r t`.
The common domain `regular x` means
\(\sum_\mu (1+|\mu|)^2 |x_\mu|^2 < \infty\), equivalently a uniform
bound on all truncated number norms \(\|W_Nx\|\). It includes every
particle-capped state, even with infinitely many occupied labels across
the superposition. The two-endpoint flow preserves this domain in both
directions by `propagate_regular_iff`.

Fix an active site i, sign b, and nonzero c. Write k for `Pair.gain s c i`,
\(\alpha_t=\overline{\mathrm{waveDen}(k,t)}/2\) and
\(\beta_t=\mathrm{waveNum}(k,t)/2\). Set
\[
 A_{rt}=\alpha_t\bar\alpha_r-\beta_t\bar\beta_r,\qquad
 B_{rt}=\beta_t\alpha_r-\alpha_t\beta_r .
\]
For every regular vector the two exact identities are
\[
 a_b U(r,t)x=U(r,t)(A_{rt}a_bx+B_{rt}a^\dagger_{-b}x),\qquad
 a^\dagger_b U(r,t)x=U(r,t)(\bar A_{rt}a^\dagger_bx+\bar B_{rt}a_{-b}x).
\]
These are `propagate_annihilate_between` and `propagate_create_between`.
The versions `propagate_annihilate` and `propagate_create` start at zero
and use the original coefficients directly. `Action.preserves` and
`Action.composition` give the unit symplectic gap and the composition law.
For any unused mode j, including every shear, both ladders intertwine
U(r,t) exactly by `propagate_annihilate_outside` and
`propagate_create_outside`, even without the hypothesis on c.

The proof first controls the truncated number norms of the evolving state.
Strong convergence of ladders on those sequences follows from the moment
limit estimates. The active Heisenberg error is bounded in matrix elements
by a constant times \(\|W_N x\|\|W_N y\|/\sqrt{N+1}\). For a spectator,
both the cutoff commutator and its adjoint vanish four sectors below the
cutoff. Each argument therefore contributes a number-tail factor, reducing
an operator bound of order \((N+1)^{3/2}\) to the same decaying matrix bound.
Integrating the derivative on a compact time window removes the commutator.
Testing against the propagated occupation basis gives vector identities.
The symplectic gap then yields the arbitrary-start matrix.

The estimates are for each fixed finite A. They do not give a uniform limit
as A exhausts the lattice. U preserves the neutral subspace. Individual
traveling ladders generally change charge, so these identities live in the
ambient Fock space even for neutral input. A single application requires
the stated number domain. No invariance of that domain under the ladders
themselves is asserted.
