# Many outcomes and pairwise clock tests

The four Lean modules under `ADM.Slice.Confidence.Event` extend the mean-energy confidence bound to real-valued reports, including continuous outcomes. For a unit input v, a strongly continuous unitary group U with energy floor c, and shifted mean at most B in the sense of `Confidence.MeanBound`, suppose the report lies within δ of t with probability at least 1−ε for every |t| ≤ T/4 on input U(t)v. For δ > 0, ε ≥ 0 and 144δ ≤ T, the checked result is

    exp(−56δB) + max(0, 1−2ε)² ≤ 1.

Thus ε ≥ (1−√(1−exp(−56δB)))/2, which implies the earlier floor exp(−56δB)/4. At B = 0 the stronger expression gives 1/2. These constants need not be optimal for the entire clock experiment.

## What the measurement assumes

`Measurement Ω E` assigns bounded self-adjoint positive effects to measurable events in Ω. The whole space has identity effect. Only finite additivity of diagonal expectation values on disjoint events is used. This covers countably additive POVMs and requires no density of the report distribution. A fixed measurable decoder gives a real-valued measurement by `Measurement.decode`. Its successful event is the closed interval |report − t| ≤ δ. `discrete_success` and `discrete_reads` recover the exact finite-detector convention, allowing repeated reported values.

## Why the stronger bound survives

* `Test.distinguish` centers the binary effect A by using the contraction R = I−2A. Contractivity follows from the finite detector estimate for the POVM (A, I−A). In the difference of the two diagonal R expectations, subtracting each state's component along the other cancels the cross terms. Each perpendicular residual has norm √(1−|⟨x,y⟩|²). This gives the pure-state binary discrimination inequality without a spectral theorem.
* `Pairs.tradeoff` even lets the experimenter choose a separate binary effect for every pair of proposed times more than 2δ apart. Only their equally weighted average error has to be at most ε. Applying the inequality at −t/2 and t/2 and then `Confidence.unavoidable_mean` gives the displayed bound.
* For a common measurement, the first successful window and its complement give this binary test. The two successful windows are disjoint. `tradeoff`, `binary_floor` and `confidence_floor_mean` follow, with `finite_tradeoff` for the original finite detectors.

The pair test may depend on the proposed pair but must use the same effect on both candidate inputs. The theorem applies to an adaptive readout whenever its final decision induces such an effect on the one input. It supplies no model of additional time-dependent resources, repeated external queries or postselected success. The unitary time parameter and energy budget remain inputs.
