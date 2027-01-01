# Exact splitting of the clipped quadratic Hamiltonian

In `ADM.Quantum.Osgood.Quadratic`, take any finite set \(A\) of polarized wave sites. Each site includes both traveling signs. At arbitrary mass parameter \(l\), the active generator is the difference between the drivers on \(A\) and on the empty wave set. This leaves all five homogeneous shears in the complementary generator.

For a finite cutoff \(S\supseteq A\), `driver_split` and `driver_split_act` give
\[
 H_{S,l}(t)= H_{S\setminus A,l}(t)+H^{\mathrm{active}}_{A,l}(t).
\]
The exact symbol of the second term is \(-e^{s+t}/c\) times the sum over \(i\in A\) of
\[
 (K_i^2+l)|q_i|^2+4e^{-4(s+t)}|p_i|^2 .
\]
These are the physical coordinates after clipping. The formula follows by grouping the two real Fourier components at each site. It holds at arbitrary label values and does not require matched widths.

For the infinite comparator at \(l=0\), `oscillator_split` and `oscillator_split_act` give
\[
 H(t)=H^{\mathrm{bystander}}_A(t)+H^{\mathrm{active}}_{A,0}(t).
\]
The bystander symbol is the pointwise limit of the finite drivers on \(S\setminus A\). It has no dependence on coordinates in \(A\). Both terms are bounded, translation invariant and time continuous. Their commutator vanishes at every pair of times, on the full Fock space and on the physical neutral subspace.

The operator argument uses the occupation matrix units. Independence from a slot implies commutation with all its matrix units. For two bounded operators fixing complementary sets of slots, the diagonal units force a unique possible intermediate occupation in every matrix element of their product. The other matrix units allow common occupations to be removed. Reversing the order then just interchanges the two scalar factors. This proves `SlotAlgebra.commute` even for infinite partitions. Single charged matrix units generally do not preserve neutrality, so the statements about individual units concern ambient Fock space.

The results split generators for the clipped quadratic comparison, without using a time expansion or imposing particle cutoffs. They do not assert a corresponding decomposition of the nonlinear Hamiltonian.
