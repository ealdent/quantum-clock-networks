# Exact confidence threshold in normal proper time

Import `SliceProperExact` and use `ADM.Slice.Proper`. For the existing homogeneous Einstein launch take coordinate times |t| ≤ T/4, with physical target τ(t) given by the signed integral of the lapse. Define

    L = τ(T/4) − τ(−T/4).

`spanTime_independent` and `spanTime_duration` show that L is gauge independent and is the greatest duration of the formalized causal tracks between those slices. `event_records_iff` identifies uniform accuracy with accuracy at every y in the proper interval, on the state U(decode(y))v.

## Zero failure

`perfect_iff` and `finite_perfect_iff` prove that a detector can always report within d ≥ 0 precisely when L ≤ 2d. This holds for every fixed unit input of a strongly continuous unitary group bounded below in energy, without a finite-mean or generator-domain hypothesis. General real event measurements need only the finite additivity and positivity used by `Confidence.Event.Measurement`. The conclusion includes continuous POVMs.

When L ≤ 2d the one-outcome `midpointDetector` always returns the proper midpoint from the two calibrated slice stamps. The closed tolerance interval includes equality. This perfect score requires no information about the unknown time. When 2d < L, `binary_gap` gives a strictly positive state-dependent error floor even for a different binary experiment on each proposed pair of proper readings with equal prior weights. `event_gap` specializes it to any one common measurement.

## Endpoint estimate and energy

Write m = slow(c), M = fast(c). Comparing the omitted portions of the two endpoints gives

    |τ(t)−τ(r)| ≥ L − M(T/2 − |t−r|).

Combining this with |τ(t)−τ(r)| ≥ m|t−r| permits the coordinate tolerance

    R = min(d/m, T/4 − (L−2d)/(2M)).

Thus |t−r| > 2R implies a proper separation greater than 2d. The endpoint expression uses the entire available margin. For 2d < L one has 0 ≤ R < T/4, with R > 0 when d > 0. The binary test accepting the first successful event and rejecting its complement transfers the error budget without changing the input orbit.

For 0 < 2d < L and shifted mean at most B, `binary_tradeoff` proves

    exp(−2π R T B/(T−4R)) + max(0,1−2e)² ≤ 1.

For 0 < e ≤ 1/2, `event_logarithmic` and `records_logarithmic` give the resulting logarithmic lower bound on B. For finite detectors `logarithmic` also gives the simple bound

    B ≥ (m T − 4d) log(1/(4e(1−e))) / (2π d T)

when 4d < m T. At e = 0 the strictly positive failure bound applies directly. Energy here is conjugate to the original unitary group parameter. The launch and its geometric calibration are supplied. The proofs impose no group law in proper time and assert no optimum error constant for noisy readings.
