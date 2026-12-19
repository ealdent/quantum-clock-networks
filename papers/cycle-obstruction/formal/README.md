# Scope of the Lean proofs

The [audit log](historical-lean-log.txt) covers 82 named theorems and lemmas in three modules. The only axioms reported are propositional extensionality, classical choice and the quotient construction. The earlier [AI review](https://github.com/ealdent/quantum-clock-networks/blob/8835d39678aa6f305659e7547bcb3ed81bc3a68c/review/logs/shipped-checks.txt#L25-L32) covered the original 58 results in Tree and Cycle. Its [two-station example](https://github.com/ealdent/quantum-clock-networks/blob/8835d39678aa6f305659e7547bcb3ed81bc3a68c/review/NonVacuity.lean) remains on the review branch.

## Two pairs and the balanced triangle

[Readout.lean](Readout.lean) adds 24 statements for Sections 9–11 in the namespace `ClockReadout`. A `Frame` is a positive semidefinite complex matrix with diagonal one. Its indices are product labels, including mismatched ends, and one extra index for the normalized central sector. Only product indices enter partial transposes. The proof constructs real unit vectors from the complex matrix and proves the triangle inequalities for chord distance and the angle truncated at $\pi/2$.

- `two_pair_obstruction` assumes $p,D>0$, nonnegative total deficit and one of `Shared`, `Alternating` or `Nonalternating`. Each case specifies orthogonal constant corners, positivity for the required digit swaps and bounds on individual calibrated flips. Lean checks the paths, derives the respective costs $8b,6b,8b$ and proves $\delta_g+\delta_h\ge p/(64D^2)$.
- `balanced_triangle` takes the six central and six outer real overlaps. `Overlaps.Calibrated` requires a compatible three-arc matrix for each ordering, allowing a different matrix for each pair of corrections. Lean proves both routes, sums all six permutations, checks the effect of truncation and proves the six-term Jensen and supporting-line estimates. The conclusion is `meanScore` at most $(1+\sqrt{2})\cos(\pi/16)/4$.

The manuscript still supplies the measurement model, simultaneous calibration for two contrasts, face isolation, equation (3), the individual flip estimates and the identification of the balanced score with `meanScore`. The Lean results do not establish these physical reductions or the exact optimum.

## Reproduce the audit

Install Lean through elan, enter this directory and run the following commands. The toolchain file specifies Lean 4.24.0. The [manifest](lake-manifest.json) pins Mathlib v4.24.0 and its dependencies to the revisions used by the review. Running `lake update` can change these pins.

```sh
lake exe cache get
python3 audit.py
```

Run `python3 -m unittest` here to test the scanner and report checks without invoking Lean. The scanner masks line comments, nested block comments and ordinary strings before checking for inline placeholders and axiom declarations. It follows the namespace and declaration style in these files.

The audit compiles each source with appended `#print axioms` commands and checks the output for every named theorem and lemma. It fails on Lean errors, warnings, missing declarations or unexpected axioms.

## Network conversion

**Tree.lean • 49 statements.** The graph assumption includes a genuine finite simple tree and its oriented edge labels. Removing each edge gives a cut. Relational.Tree.grad_lift, path_unique and matrix_path_product establish the inverse gradient, forced signed flow and product of absolute mode weights. Relational.Relay.normalized_completeness proves the finite Fourier comparison is complete. Relational.Tree.tree_synchronization sums the actual wired and phase-corrected finite relay terms and gives the path product for every pair and harmonic on the same input. Ports are padded with fixed zeros. Relational.Tree.averaged_converse accepts scalar response coefficients, their rotational covariance, normalized per-input branch probabilities and a positive two-by-two minor bound. It proves the finite-branch converse for arbitrary complex edge entries satisfying the stated magnitude hypotheses.

**Next formal bridge.** Define finite complex matrices for each outcome's Kraus family and use the canonical charge-shift partial permutation as the readout. Expand the response between basis labels i and j as an inner product of the corresponding outcome columns. Column Cauchy–Schwarz plus readout contraction proves the minor inequality. Kraus completeness gives normalization. Intertwining local rotations gives covariance. Specialize averaged_converse. Then equate the canonical phase integral with the shift by orthogonality of circle characters. For general outcomes replace finite sums by integrals of a measurable family or use finite-dimensional convex reduction. These steps are absent from the file.

**Cycle.lean • 9 statements.** ClockCycle.deficit_identity and saturation_eq express the loss as a sum of squares and force equality for positive weights. product_identities, branch_bound and cycle_obstruction give the scalar three-arc contradiction. tangent and flux_average prove the supporting line for the equal-share Fourier relay score with zero mean cosine of the loop flux. The unrestricted triangle optimum is open.

**Next formal bridge.** Build joint charge as a function on edge tuples. Prove maximizing a linear functional constant on a chordless cycle freezes all other occupations. Prove the kernel on the face consists exactly of constant circulation. Package the branch relations as a connectivity induction on the occupation box, producing a common calibrated amplitude. Partition the cycle into three nonempty arcs, form the two synthetic probe inputs and obtain unit norms and orthogonality by evaluating completeness on basis vectors. Invoke cycle_obstruction. For the robust version replace exact transport by the triangle inequality along at most D times the cycle length steps. Prove the good-set mass estimate and three-factor Hölder inequality in Section 4. The analytic constants in Section 5 and the physical reduction have not been machine-checked.

**Repeated copies.** Formalize a finite capped probability vector as a convex combination of uniform K-subsets using induction on the number of fractional entries. Equivalently use the translated intervals in Section 7 with a common finite refinement across charges. Verify sector Kraus completeness and factorization of the pure retained link. Formalize the identity channel on a neutral register by teleportation, then use a finite spanning-tree routing count. Prove the discarded mass estimate by summing over at most mD+1 sectors and apply the Hellinger overlap Lipschitz bound. These are paper proofs only.
