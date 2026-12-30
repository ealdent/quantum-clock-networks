# Weak closure of the prescribed ADM commutator

Work on the full complex polynomial space `Wave` with the existing
field-dependent shift `S N M` and its specified ordering. For a pairing
F, write

    T_F(N,M,p,q) = i F(p,S(N,M)q).
    d_F(N,M,p)   = Re T_F(N,M,p,p).

All results are in `ADM.Quantum.Algebraic.Weak`. Import
`AlgebraicWeakHilbert` for the whole chain.

## One fixed pairing

For any nonzero F, **one strictly positive ordered lapse pair and one
diagonal wave** have d_F > 0. In particular, for these fixed tests
every complex z satisfies

    d_F ≤ |z − T_F| + Re z.

Thus a skew matrix element has a strictly positive error floor. Even
real-part convergence on the diagonal with a vanishing real defect
forces F = 0. The weak-limit statements allow arbitrary nontrivial
filters and require no convergence of the individual normal operators.
No positivity or Hermiticity of F is assumed. Lean permits any
semilinearity in the first slot and complex linearity in the second.

The proof in `AlgebraicWeakDiagonal` first swaps the lapses and takes
differences of positive lapses to recover vanishing real diagonals for
all lapses. Only the target needs that bilinearity. If S p = 0, the test
p + q minus the test q recovers Re(i F(p,S q)). Replacing q by i q
recovers the other component. `Algebraic.annihilates_form` then applies.

## Moving cutoffs

The theorem `certificate` in `AlgebraicWeakCertificate` proves an exact
reconstruction. For any fixed p,q there are finitely many
strictly forward tests t and complex coefficients aₜ independent of F
such that

    F(p,q) = ∑ₜ aₜ d_F(t).

If either real coordinate of F(p,q) lay outside the real span of these
test functions, an algebraic separating functional would annihilate all
tests while distinguishing that coordinate. Its complex-linear extension
combines all pairings into one pairing with zero real diagonals, a
contradiction. The finite set and constants are existential. No numerical
cutoff size is inferred.

Consequently even when F changes with the cutoff, convergence of the
real diagonal defects to zero forces every F(p,q) to tend to zero.
`uniform_obstruction` bounds one of a fixed finite set of approximation
and symmetry errors from below by ε |F(p,q)| with ε > 0.

For linear pullbacks j into possibly different inner-product spaces, take
F(p,q) = ⟨j p,j q⟩. `normalized_obstruction` supplies the same finite
test set and positive floor for all cutoffs keeping a chosen ‖j p‖ = 1.
`form_collapse` works directly with the weak commutator of first images

    ⟨B_N p, B_M q⟩ − ⟨B_M p, B_N q⟩.

This requires no domain for operator products. For actual symmetric
products `operator_zero` allows lapse-dependent domains, and
`symmetric_collapse` uses only the tested transfers of one normal across
the pairing. If the weak bracket errors against the moving pullbacks
vanish, every ‖j p‖ tends to zero. No prior limit of these pullbacks is
assumed.

The argument depends on retaining the specified shift action on the
entire polynomial test space. It leaves open other domains, different
operator orderings or extra terms in the commutator, and reduced
quantizations.
