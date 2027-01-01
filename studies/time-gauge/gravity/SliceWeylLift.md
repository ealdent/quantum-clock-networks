# Neutral encodings and their strong limit

All statements are in `ADM.Slice.Tidal.Fock.Lift`. The hypothesis
`h : Reserve E` specifies a family of injective occupation maps. The map
preserves the occurrence of zero-frequency quanta in both directions,
has zero output momentum, adds a fixed number \(N_R\) of particles at scale \(R\), and satisfies
\[
 \omega_R(\mu) = \operatorname{total}(E_R\mu)-F_R
       \longrightarrow \operatorname{total}(\mu)
\]
at each fixed occupation. The [scheme](SliceWeylLiftBase.lean) supplies the common energy offset \(F_R\) and count \(N_R\). In the [six-wave construction](SliceWeylCarrier.md) these are \(6R\) and 6. The [higher-order construction](SliceWeylCorrect.md) allows both to vary.

* `h.seat R` embeds the full two-polarization radiative space by extension
  of amplitudes by zero. `h.physical R` lands in the existing translation-neutral
  graviton space. No axis or momentum cutoff is imposed on the input.
* `h.seat_below` transports a bound of N particles exactly to \(N+N_R\).
  `h.live_dense` identifies the closure of the transported domain with the
  encoded sector. `h.observe` acts there by conjugating the original radiation
  field. Symmetry, its exact equal-time CCR and the vacuum two-point function
  hold at every R. The reference is changed coherently as the field acts.
* `h.intertwine` identifies `dynamics E R t` with the actual state evolution
  times the phase \(\exp(iF_R t)\). `dynamics_energy` proves the formula for the
  generator on its strong derivative domain. `dynamics_lower` and
  `dynamics_above` use the separate pointwise bounds on the encoded
  energy stated in those theorems. If the encoded vacuum has energy exactly
  \(F_R\), `ground_fixed` applies. `h.free_physical` restores the full phase.
* `h.uniform_compact` gives convergence uniformly on compact sets of time and
  vector pairs. The diagonal groups depend jointly continuously on the
  frequency list in its product topology, time and input vector. Restriction
  to a compact parameter set and currying then give uniform convergence.
* `h.sequence_uniform` applies to any fixed finite ordered product of actual
  Heisenberg fields on a fixed core vector. The times can be arbitrary
  continuous functions of a common parameter on a compact set. At each
  step the field increases the count bound by at most one and is bounded
  on the previous count sector. This is what permits repeated unbounded
  operators in the comparison. `h.ccr_limit` and `h.commute_limit` give the
  corresponding strong commutator estimates when the original field pair
  has a specified scalar commutator or commutes.

The comparison uses the same encoding on both sides at a given R. No
convergence of the encoded states themselves as R changes is assumed.
The result is a strong limit on fixed inputs. It does not assert norm
convergence on a whole particle sector, exact spacelike commutation at
finite R, or a bound on the full energy of the reference as R increases.
