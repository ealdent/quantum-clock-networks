# Evaluation on the restricted complex wave domain

Let $G$ select a family of integrated real labels. A wave belongs to
`Weight.domain G` if it has at least one expression
$P+iQ$ in the chosen labels, with real coefficients. Its equality to
another wave is still tested as equality of functions on the full smooth
configuration space. No condition is put on alternative expressions.

[WeightDomainBase.lean](WeightDomainBase.lean) defines this submodule
and the predicate `Consistent G r`. It requires the assignment
$r:L\to\mathbb R$ to respect every polynomial identity among the
selected real labels. The assignment need not come from an admissible
metric and scalar field.

[WeightDomainEval.lean](WeightDomainEval.lean) descends the assignment
to a complex-linear functional. Equal function presentations have equal
real and imaginary parts at every configuration. Applying consistency to
the two identities gives a single value
\[
 \chi_r(P+iQ)=P(r)+iQ(r).
\]
On any smaller family of labels the construction agrees with restriction.
The constant seed evaluates to one and multiplication by an allowed
integrated atom acts by its assigned scalar.

[WeightDomain.lean](WeightDomain.lean) proves closure under pointwise
multiplication and conjugation and compatibility with the existing
`HJ.mult`. The operators `waveMul` and `waveConj` act on ambient
functions. No global algebra instances are added. For every allowed wave,
\[
 \chi_r(\overline p\,p)=|\chi_r(p)|^2 .
\]
Thus the functional is positive on algebraic squares. This does not
assert strict positivity, faithfulness, or continuity in any completion.

[WeightDomainCharacter.lean](WeightDomainCharacter.lean) proves the
converse. A complex-linear map preserving the unit, products and
conjugation assigns real values to the allowed atoms because they are
fixed by conjugation. Multiplicativity and linearity then determine every
real polynomial and hence both parts of a complex wave. Those atom values
respect every relation. Two consistent assignments give the same map
exactly when they agree on all allowed labels. This classifies the
normalized multiplicative functionals preserving conjugation. It leaves
the separate question of which maps annihilate the constraints.
