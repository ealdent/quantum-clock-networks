# How a finite clock measurement constrains quantum states

A detector in `ADM.Slice.Resolve` assigns a real reading and a bounded positive
self-adjoint effect to each outcome. The effects sum to the identity. The
success probability at t on a unit vector is the weight of readings within
the closed interval [t−δ,t+δ]. All times use the same detector and decoding.

`Detector.overlap_errors` bounds the absolute inner product of unit vectors
at s and t by √ε + √η when |t−s| > 2δ and the two success probabilities
are at least 1−ε and 1−η. `overlap` gives 2√ε for equal errors. To see why,
take A to be the sum of effects for the first window. Every event satisfies
0 ≤ A ≤ I in quadratic forms. Testing on x−Ax and Ax gives
‖Ax‖² ≤ Re⟨x,Ax⟩ and hence ‖A‖ ≤ 1. Thus ‖x−Ax‖ ≤ √ε, while disjointness
of the windows gives ‖Ay‖ ≤ √η. Split the overlap into ⟨x−Ax,y⟩ + ⟨x,Ay⟩.
This works for nonprojective effects with no commutativity assumption.

`outcome_count` bounds the number of pairwise separated times with positive
success by the number of outcomes. More generally, `coverage` bounds the
Lebesgue outer measure of the times admitting any successful vector by
2δ times the outcome count. The finite covering makes the set bounded even
without measurability assumptions on the state assignment. `interval_count`
gives this bound for the length of a whole observation interval.

These are necessary conditions for one measurement. An energy cost or a
particular dynamical clock law requires a separate estimate of state overlap.
