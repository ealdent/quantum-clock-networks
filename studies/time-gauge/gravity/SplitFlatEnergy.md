# A uniform vacuum bound for local Wick blocks

All results are in `ADM.Split.FlatPair`. Write M = count n, the number of grid sites.

Import `SplitFlatEnergy` for the homogeneous estimate. The Wick recursion pairs each letter of one word with a letter of the other. This gives orthogonality for unequal lengths and a squared vacuum norm bound k! (M/2)^k for any length-k word, including mixed Q and P letters. The Hilbert space estimate `sparse_hilbert_sq` bounds the squared norm of a sum over the grid by D M b² whenever each vector has norm at most b and each Gram row has at most D possible nonzero entries.

For positive degree k and support within radius r of each center, each row meets at most (4r+1)³ other centers including itself. With coefficient mass at most b per site, `block_sum_norm` bounds the norm of the sum on the vacuum by C(r,k) √M (√M)^k b, where C(r,k)² = (4r+1)³ k!. The estimate holds even when the grid is small enough for periodic neighborhoods to wrap around. `block_sum_local` uses radius two.

Import `SplitFlatEnergyTail` for the factorization of well-separated blocks into vacuum means, the centered estimate, and an exact Pythagorean identity for sums across degrees. If S contains only degrees k ≥ 2 and d² M ≤ 1, `block_average_tail` bounds the norm of the grid average of the degree sums weighted by d^k by T(r,S) √M d² b, where T(r,S)² = ∑_{k∈S} C(r,k)².

Import `SplitFlatEnergyAffine` with `SplitFlatDegree` available for the displaced operator itself. The scalar and first variation of the total classical symbol must vanish at z. Sitewise cancellation is unnecessary. For radius two, degree ≤ K, |z a| ≤ 1, mass ≤ b at every site, b ≥ 0, and d² M ≤ 1, `average_displaced_bound` gives T(2,{2,…,K}) √M d² 2^K b. This leaves evaluation of the cancellation hypotheses and the mesh dependence of b for each concrete stencil to the application.
