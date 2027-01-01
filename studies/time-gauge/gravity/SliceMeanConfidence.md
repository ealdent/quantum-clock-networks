# Clock confidence at finite mean energy

Let U be a strongly continuous unitary group with generator K in frequency units and lower bound c. For an arbitrary Hilbert vector v, average U(t)v over [0, τ] to form vτ. This vector belongs to the generator domain. Write

    eτ(v) = Re ⟨vτ, K vτ⟩ − c ‖vτ‖².

`ADM.Slice.Confidence.MeanBound U c v B` means eτ(v) ≤ B at every τ > 0. The proofs in `SliceMeanConfidenceBase` establish three descriptions of this sublevel set.

* On the generator domain it is exactly the usual shifted quadratic-form bound. For unit vectors this is mean energy minus c at most B.
* It is the norm closure of the same sublevel set in the generator domain. Both sets here allow unnormalized vectors. Each fixed-width form is continuous, and vτ tends to v in norm.
* It is equivalent to existence of a finite right limit of eτ(v) at zero of value at most B. This limit equals the supremum over all positive widths. The key inequality eδ(vτ) ≤ eτ(v) holds for each fixed δ > 0. Passing to the limit on the left gives the lower estimate without requiring monotonicity in τ.

For unit v and sufficiently small τ the normalized vτ has shifted energy eτ(v) / ‖vτ‖². Its overlap with its own translate differs from the corresponding overlap for v by at most twice the norm distance, uniformly in time. Passing to the limit in the generator-domain return bound gives `unavoidable_mean`.

Consequently `confidence_floor_mean` gives ε ≥ exp(−56 δ B)/4 for any fixed finite detector with success at least 1−ε within tolerance δ > 0 at every |t| ≤ T/4, provided T ≥ 144 δ and ε ≥ 0. The input need not have a strong time derivative or finite energy variance. This result uses the given time evolution, energy floor and detector calibration. It does not supply those inputs or assert optimal constants.
