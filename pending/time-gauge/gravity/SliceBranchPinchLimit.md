# The initial projection and the late clock report

`ADM.Slice.Branch.Pinch` uses the physical neutral Hilbert space. Let \(P_h\)
be `Sharp.projection` for the two fixed launch momenta, \(K_h\) the
corresponding meter, and \(U_h(t)\) the actual `clockU (atPlanck β h) ρ w t`.
Use the same normalized input
\(v_h=\mathrm{normalize}(\alpha\psi_h+\zeta\chi_h)\)
in the two protocols.

* The direct protocol evolves the preparation by \(U_h(t)\) and measures
  the finite binomial POVM for \(K_h\).
* The recorded protocol measures \(P_h\) at launch, evolves the selected
  component by the same \(U_h(t)\), then measures the same bins.
  Its joint effects are `recorded`. Forgetting the initial bit gives
  `pinched`, a POVM commuting with \(P_h\).

`initial` uses only `Split` at zero. For any tolerance, all sufficiently
small \(h>0\) give a unit preparation and a pinched law close in ℓ¹ to
the mixture with weights \(|\alpha|^2,|\zeta|^2\) of the two *unprojected*
evolved arms. This holds both with and without the initial bit, with one
threshold for every later unitary, contractive Hermitian meter and bin
count. This intermediate comparison does not involve the direct law of
the superposition.

`joint` adds `Reads` and `Tendsto n (𝓝[>] 0) atTop`. For any fixed
localized families and window, one threshold works simultaneously
for all \(|t|\le D\) and all complex amplitudes with
\(|\alpha|^2+|\zeta|^2=1\). The threshold can depend on the families,
the resolution schedule and the requested error.

* `synchronous` bounds the sum of absolute bin probability differences
  between direct and pinched experiments by any positive tolerance.
* `synchronous_recorded` appends the bit `first (Sample.raw (n h) k)`
  to the direct readout. The resulting joint law approaches the recorded
  joint law, and the probability of disagreement between the early bit
  and late sign in the recorded experiment tends to zero. Ties at zero
  use the first branch.

The pure instances of `Resolved` ensure that each arm has the correct
sign apart from probability at most ε. Appending a sign to the ideal
mixture therefore changes the ideal tagged law by at most \(2ε\)
in ℓ¹. The direct law contributes another ε, and the recorded law
another ε. The proof takes ε equal to a quarter of the target tolerance.

The interval and the localized preparations exist by `Branch.common`
and `Branch.examples` for the calibrated pair. These estimates do not
assert equality of the output states, agreement for every measurement
on a coherent input, or a single time-independent initial-space bin
operator. The initial-space pullback involves the evolution duration.
