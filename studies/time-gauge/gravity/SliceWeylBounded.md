# Bounded occupation cutoffs for radiative tidal probes

`SliceWeylBounded` works in `ADM.Slice.Tidal.Fock.Bounded` on the
existing complex radiative Hilbert space. Both zero-momentum slots have
already been removed. The occupation bound is on total particle number,
with no momentum cutoff or restriction to finitely many modes.

`project N` discards occupations of card greater than `N`. The output
belongs to the invariant finite-particle core. For a square-summable
coefficient `a` with zero entries at both removed slots, `B N a ha h0`
is the symmetric number compression of `radiation a ha h0`. On the full
space it is a bounded self-adjoint operator with

\[
  \|B_N(a)\|\leq\sqrt{(4N+2)\sum_k |a_k|^2}.
\]

`project_sym` is the adjoint identity proved in the occupation expansion.
`B_sa` follows from it and the exact symmetry of the uncompressed field.
`radiation_below` raises the support bound by at most one. Hence
`B_exact`, `B_pair` and `B_comm` give the precise uncompressed action on
inputs through sector `n` for `N ≥ n+1` and `N ≥ n+2` respectively.
`B_ccr` supplies the scalar commutator with the existing sign convention.

The cutoff commutes with time evolution and spatial translations.
`B_cov` and `B_shift` hold on the entire Hilbert space, with
\(U(-t)B_N(a)U(t)=B_N(\mathrm{shift}(t,0,a))\).
`shifted_word_exact` proves exact ordered products on sector `n` when
`N ≥ n + length`, uniformly in all elapsed times. `all_short_words`
quantifies one cutoff per core vector and length bound.

`meter N p u r y` applies this construction to the unscaled conformal
packet used in `Tidal.read`. Its bound `meterBound N p u` is independent
of location and time. `meter_shift` sends the launch reading `r` to
`r+t`. `meter_shift_comm` computes the shifted pair commutator with
the full smearing kernel. `meter_spacelike` gives exact equality of
the product orders on the lower sectors. For each slot, `meter_near`
shows a nonzero same-site commutator for sufficiently close distinct
readings on every nonzero lower-sector vector. The vacuum suffices to
prove global noncommutation for these readings and every `N ≥ 2`.

The exact lower-sector identities do not imply global locality of the
bounded operators. The top sector can encounter the particle cutoff.
No convergence in operator norm to an unbounded field is claimed.
The physical tetrad prefactor and the transfer to nonlinear gravitational
evolution are separate from this conformal radiative calculation.
