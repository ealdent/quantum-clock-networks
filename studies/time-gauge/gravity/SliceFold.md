# Positive energy on the full translation space

`ADM.Slice.Fold` acts on `Shift.H`, the entire complex \(L^2(\mathbb R)\). All operators already defined on this space keep their original multiplication and composition laws. The change is the time evolution.

## Dynamics

`SliceFold` defines \(P_+\) by `project` using the Hardy embedding and its adjoint. Its complement has only negative Fourier frequencies. With \(U_t\psi(x)=\psi(x-t)\), the group is
\[
 V_t=U_t P_+ + U_{-t}(1-P_+),\qquad
 \widehat{V_t\psi}(r)=e^{-it|r|}\widehat\psi(r).
\]
`group` proves joint strong continuity, the identity, composition, and preservation of inner products. `fourier_flow` gives the formula almost everywhere. `right` and `left` give exact directional propagation. In particular every single-time Born expectation on an initial Hardy vector is unchanged for any fixed bounded effect. A measurement can generate negative frequencies. The proof supplies no general identification of multi-time protocols with the original translation dynamics.

## Generator

`SliceFoldEnergy` takes strong differentiability at zero as the domain. `generator_iff` identifies the complete self-adjoint graph by the condition \(\widehat y(r)=|r|\widehat x(r)\) almost everywhere. The forward direction passes to an almost-everywhere convergent subsequence of strong difference quotients. The converse uses maximality of the group generator. `domain_iff` is exactly \(|r|\widehat x \in L^2\). Thus `energy_formula` gives
\[
 \operatorname{Re}\langle x,Hx\rangle=\int_{\mathbb R}|r|\,|\widehat x(r)|^2\,dr.
\]
`energy_pos` proves strict positivity for every nonzero domain vector. `floor` and `miss` give `GroupLaw.Lower flow 0` and `¬ Attains flow 0 (-1)`.

`SliceFoldEnergyRange` proves that normalized energy expectations at every time are exactly \((0,\infty)\) by lifting the right-moving sector. The approximate point spectrum is \([0,\infty)\) by `near_iff`. No energy is a normalizable eigenvalue by `no_eigen`, since any eigenvector would be supported on at most two frequencies. This concerns the auxiliary translation generator. It supplies no derivation of the dispersion relation from the gravitational constraints.
