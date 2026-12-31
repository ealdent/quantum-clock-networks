# A negative control for weak Lie bracket tests

The namespace is `ADM.Quantum.LieCompress`. Import `LieCompressRate` for all 35 modules. The results concern bounded self-adjoint matrices at each cutoff. They establish a failure of a proposed test for quantization. They make no gravitational dynamics, locality or continuum domain claim.

## Exactly what the finite tests constrain

Use ordinary commutators AB − BA. Expand each binary bracket tree into a signed sum of words. Include its formal adjoint by reversing words. `Compatible` means that every finite complex linear relation among these expansions also holds among the requested matrices and their adjoints. This includes antisymmetry, Jacobi and the required adjoint signs. `Compatible.extend` factors the target through the linear span of the expansions, extends linearly, and averages with the reversed adjoint. The resulting table F satisfies F(empty) = 0 and F(reverse w) = F(w)*. The empty word is handled by the identity separately.

For finitely many generators, a finite test space E, degree d, Hermitian baseline matrices B and 0 < ε < 1, `finite_control` proves that compatibility through degree d is necessary and sufficient. One Hermitian family R has exactly the prescribed compressions of every bracket of degree at most d on the standard first block. For the inclusion J of E it satisfies

    ‖drive(R,a) J − J drive(B,a)‖ ≤ 2ε

for every finite list a of real-time pulses, with no restriction on its length or times. The norm includes leakage out of E. The dimension is (1 + N²) dim E where N counts words through degree d.

The construction uses Hermitian adjacency matrices Aᵢ for prepending and deleting a letter on the truncated word tree. The longest component of A_w applied to the empty word is exactly w. These vacuum columns give an invertible triangular system. Its inverse supplies a matrix of linear functionals supported in the vacuum column. Hermitian symmetrization preserves interpolation by the word reversal law. Scaling the target on nonempty words by λ^(−length) makes the perturbation tend to zero. Adding the normalized trace Gram matrix I/N then gives a positive matrix for all sufficiently large λ. Factoring it gives an isometry V for the amplified matrices Hᵢ = λ Aᵢ ⊗ I. In `hidden_moments` the exact formula is

    V* H_w V = tr((λ A)_w) I_E / N + F(w).

The scalar term vanishes on generators and commutators. It generally survives on ordered products, especially squares. To include B one interpolates the residual after subtracting (1 − ε²) times the baseline moments and dividing by ε². A common reflection maps J to the stacked isometry (√(1 − ε²) I, ε V). Every pulse list hence has a single block decomposition and the high part contributes at most 2ε to the difference.

## One sequence and arbitrarily chosen dynamics

`diagonal` uses the first n basis elements, an increasing finite generator set, degree n and ε = 1/(n+2). For a countable alphabet and any compatible full table of complex entries, one sequence on a fixed Hilbert space with basis indexed by ℕ gives eventual equality for each bracket and each fixed test pair. `Matches.tests` includes all superpositions on fixed finite supports. Every stage annihilates a common tail. The comparison to any sequence of Hermitian n-dimensional baseline matrices holds strongly and uniformly over all pulse lists, including varying lists.

`arbitrary_groups` allows an independently chosen strongly continuous one-parameter unitary group per generator, including groups without bounded generators. The convergence is strong, locally uniform in time for each group, and strong for each fixed finite pulse list. Short moving averages give dense differentiable vectors. Central differences −i(U(s) − U(−s))/(2s) approximate their generators. Finite sections approximate a fixed difference uniformly on compact orbit segments. Differentiating the product of the inverse matrix evolution and the desired orbit bounds the error on each segment. A slowly increasing cutoff makes these estimates simultaneous on growing finite sets. The uniform estimate over arbitrary lists compares with the finite baselines. It need not hold against these final groups.

## Even bounded quadratic tests can be misleading

`Oscillator.bounded_second_moments` realizes two zero first moments, [X,Y] = iI on fixed test pairs and zero higher brackets eventually. All pulses converge strongly to the identity, uniformly over all finite lists. Yet `Oscillator.VacuumGram.tests` gives exactly the ordered second moments on each fixed finite support eventually. The Gram matrix multiplying the input inner product is

    ( 1/2   i/2 )
    (−i/2   1/2 ).

The construction uses a truncated oscillator with lowering weights √j. Below the boundary its basic commutator is scalar. Each additional letter moves at most one level, so the boundary cannot affect a vacuum test through the chosen degree. Scaling by 1/ε and mixing the vacuum with weight ε preserves every quadratic product. The images of fixed test vectors go weakly to zero against arbitrary vectors, while each squared norm tends to half the input squared norm.

Thus the sum of the two positive forms equals ‖x‖² eventually on every fixed finite test. Nevertheless `Oscillator.energy_recovery` gives, for every x, vectors yₙ → x with both generators annihilating yₙ at each stage. The fixed-vector proof takes the minimum norm point in the closed convex hull of the pulse orbit. `Matches.divergent` forces the norm of any bracket image with a nonzero limiting entry to diverge in this uniformly trivial regime. In particular the commutator has unbounded norm even on each basis vector.

## Checks that detect the gap

* `forced_derivative` shows that a bounded generator image along even a subsequence forces a converging entry to agree with the derivative of the limiting pulse matrix element, with the factor i. `Matches.mismatch` forces the positive second moment to diverge when that derivative fails.
* `no_loss_iff` shows that if all basis entries converge to those of a candidate vector, the sharp upper bound by its squared norm with vanishing slack is equivalent to strong vector convergence. `Matches.forced_bracket` then forces the corresponding commutator form from the two lower-degree images and their adjoints.

These statements distinguish fixed test convergence from weak operator convergence on the entire Hilbert space. There is no common norm bound, graph convergence, locality, invariant limit domain or control of arbitrary products in the interpolation theorem. The general countable result proves sufficiency. The necessity equivalence is stated in Lean at finite degree and dimension.

All modules were checked serially with Lean 4.24, two jobs, trust level zero and warnings as errors. They include 275 axiom reports. No full project build was run.
