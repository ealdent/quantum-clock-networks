# Clock commutants and interference

Import `SliceInterferenceCorrection`, which also uses `SliceOrthogonalBands`.
Names are in `ADM.Slice.Interference`.

For a homogeneous vacuum launch, choose \(d>0\) with \(3d/2\le T/8\).
Let \(\xi\) be supported in \([0,d/2]\), and set \(\zeta=U(d)\xi\).
The choice \(d=T/16\) in `experiment` meets these hypotheses.

`shear_orthogonal q hd hT hξ hB` proves
\[
\langle\xi,B\zeta\rangle=\langle\zeta,B\xi\rangle=0
\]
for every bounded \(B\) commuting with `Family.shear q 0`. No normalization,
self-adjointness or diagonal representation of \(B\) is needed. `shear_mean`
and `shear_equal` give the exact mixture formula and equality for opposite
phases. `shear_orthogonal_at` and `clock_orthogonal_at` cover the translated
normalized and unnormalized readings for \(|t|\le T/4\).
`site_orthogonal_at` needs commutation with the nine spatial metric entries
at just one spatial point and time. The argument uses strict monotonicity
only on the small central interval. `blind_mono` and `blind_view` apply
to other such symbols even when remote parts of their spectra coincide.

`shear_list_mean` permits finite products of operators commuting with the
same shear, without mutual commutation. `shear_protocol_mean` and
`shear_protocol_weight` allow intervening translations. Each selected
operator must preserve the reference transported to that step. In the view
convention \(Y_t=U(-t)Y_0U(t)\), a step \(U(\delta)\) carries \(Y_t\) to
\(Y_{t-\delta}\). The branch weights before conditioning agree with the
equal incoherent mixture, including zero-weight branches. The theorem does
not assume that a sequence of operations commuting with unrelated meters
would preserve this separation.

For a normalized arm, `perfect_cost` proves that any bounded self-adjoint
\(B\) fixing the plus state and killing the minus state satisfies
\[
\|[B,Y_0]\|\ge \tfrac12\,d\,\mathrm{Readout.speed}.
\]
The commutator between the two phase states contains half the difference
of the two arm readings. `fuse_cost` applies this strictly positive lower
bound to the explicit interference projector. The result constrains
phase-sensitive measurements in the history representation. It supplies
no gravitational implementation of those extra measurements.
