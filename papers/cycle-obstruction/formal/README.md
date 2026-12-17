# Scope of the Lean proofs

The two Lean modules formalize finite steps in Sections 1–5. The [historical log](historical-lean-log.txt) is an extract from an earlier run with Lean 4.24.0. All 58 names match the two source files. The reported dependencies are limited to propositional extensionality, classical choice and the quotient construction. A [fresh audit during the AI review](https://github.com/ealdent/quantum-clock-networks/blob/8835d39678aa6f305659e7547bcb3ed81bc3a68c/review/logs/shipped-checks.txt#L25-L32) reproduced all 64 lines before the final pass summary.

The review also [instantiated the tree theorem](https://github.com/ealdent/quantum-clock-networks/blob/8835d39678aa6f305659e7547bcb3ed81bc3a68c/review/NonVacuity.lean) on two stations sharing a balanced link. It found a summed moment of 1/2. This example remains on the review branch, separate from the 58 declarations counted here.

The two-pair inequality in Theorem 5 and the angular estimate in Section 11 are written proofs. Neither is formalized here. The Lean results for the original obstruction start from scalar hypotheses. The derivation from the quantum model requires further work.

## Reproduce the audit

Install Lean through elan, enter this directory and run the following commands. The toolchain file specifies Lean 4.24.0. The [manifest](lake-manifest.json) pins Mathlib v4.24.0 and its dependencies to the revisions used by the review. Running `lake update` can change these pins.

```sh
lake exe cache get
python3 audit.py
```

The audit compiles each source with appended `#print axioms` commands and checks the output for every named theorem and lemma. It fails on Lean errors, warnings, missing declarations or unexpected axioms.

## Network conversion

**Tree.lean • 49 statements.** The graph assumption includes a genuine finite simple tree and its oriented edge labels. Removing each edge gives a cut. Relational.Tree.grad_lift, path_unique and matrix_path_product establish the inverse gradient, forced signed flow and product of absolute mode weights. Relational.Relay.normalized_completeness proves the finite Fourier comparison is complete. Relational.Tree.tree_synchronization sums the actual wired and phase-corrected finite relay terms and gives the path product for every pair and harmonic on the same input. Ports are padded with fixed zeros. Relational.Tree.averaged_converse accepts scalar response coefficients, their rotational covariance, normalized per-input branch probabilities and a positive two-by-two minor bound. It proves the finite-branch converse for arbitrary complex edge entries satisfying the stated magnitude hypotheses.

**Next formal bridge.** Define finite complex matrices for each outcome's Kraus family and use the canonical charge-shift partial permutation as the readout. Expand the response between basis labels i and j as an inner product of the corresponding outcome columns. Column Cauchy–Schwarz plus readout contraction proves the minor inequality. Kraus completeness gives normalization. Intertwining local rotations gives covariance. Specialize averaged_converse. Then equate the canonical phase integral with the shift by orthogonality of circle characters. For general outcomes replace finite sums by integrals of a measurable family or use finite-dimensional convex reduction. These steps are absent from the file.

**Cycle.lean • 9 statements.** ClockCycle.deficit_identity and saturation_eq express the loss as a sum of squares and force equality for positive weights. product_identities, branch_bound and cycle_obstruction give the scalar three-arc contradiction. tangent and flux_average prove the supporting line for the equal-share Fourier relay score with zero mean cosine of the loop flux. The unrestricted triangle optimum is open.

**Next formal bridge.** Build joint charge as a function on edge tuples. Prove maximizing a linear functional constant on a chordless cycle freezes all other occupations. Prove the kernel on the face consists exactly of constant circulation. Package the branch relations as a connectivity induction on the occupation box, producing a common calibrated amplitude. Partition the cycle into three nonempty arcs, form the two synthetic probe inputs and obtain unit norms and orthogonality by evaluating completeness on basis vectors. Invoke cycle_obstruction. For the robust version replace exact transport by the triangle inequality along at most D times the cycle length steps. Prove the good-set mass estimate and three-factor Hölder inequality in Section 4. The analytic constants in Section 5 and the physical reduction have not been machine-checked.

**Repeated copies.** Formalize a finite capped probability vector as a convex combination of uniform K-subsets using induction on the number of fractional entries. Equivalently use the translated intervals in Section 7 with a common finite refinement across charges. Verify sector Kraus completeness and factorization of the pure retained link. Formalize the identity channel on a neutral register by teleportation, then use a finite spanning-tree routing count. Prove the discarded mass estimate by summing over at most mD+1 sectors and apply the Hellinger overlap Lipschitz bound. These are paper proofs only.
