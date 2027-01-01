# Joint measurement of a finite array

Import `TorusGravitonArray`, then open `ADM.Quantum.Osgood.Pair.ArrayMeter`.
The first module imports `TorusGravitonJointEffects`.
For any finite index type `ι` with decidable equality, take physical
operators `K : ι → End` with
\[
  K_i^*=K_i,\qquad \|K_i\|\le1,\qquad K_iK_j=K_jK_i\quad(i\ne j).
\]
The corresponding Lean hypotheses are `hK : ∀ i, IsSelfAdjoint (K i)`,
`nK : ∀ i, ‖K i‖ ≤ 1` and
`cK : Pairwise (fun i j => Commute (K i) (K j))`.

## Operator construction

At resolution \(m\), an `Outcome ι m` is a function `ι → Fin (m+1)`.
The joint effect `measurement K m p` is the ordered product over
`Finset.univ.toList` of the one-coordinate binomial effects
`Sample.measurement (K i) m (p i)`. Each factor is a polynomial in its
own operator. The joint effect acts on a **single** input vector.
The construction has \((m+1)^{|\iota|}\) outcomes, even for the empty
array, which has one outcome and the identity effect.

`ArrayMeter.expand` proves finite distributivity for an ordered product
of operators. Its proof swaps the assigned outcome at one position with
an extra summation index and uses induction on the list of distinct
positions. This gives `total K m` and the operator marginal
`marginal K m i k`
\[
  \sum_{p:p(i)=k} E_p=\mathrm{Sample.measurement}(K_i,m,k).
\]
These are algebraic identities for the fixed order. The separate proofs
`selfadjoint` and `positive` use compatibility, with
`Joint.positive_effect` preserving positivity when a commuting binomial
effect is appended to a positive operator. `povm hK nK cK m` packages
the effects after reindexing by `Fintype.equivFin`.

`complex_born`, `prob_marginal` and `prob_sum` give the probabilities
and marginal laws. For any vector \(x\), `event_range hK nK cK m x S`
bounds the Born weight of any event \(S\) between zero and \(\|x\|^2\).
The outcomes at different positions can be correlated.

## Calibration and error events

Write \(r_i(p)=2p(i)/m-1\), using `Sample.raw`, and let \(y_i\in\mathbb R\)
be arbitrary targets. For \(m>0\), `loss_eq` gives the total error on a
selected set \(J\),
\[
 \sum_p \langle x,E_p x\rangle \sum_{i\in J}(r_i(p)-y_i)^2
 = \sum_{i\in J}
 \left(\|K_i x-y_i x\|^2+\frac{\|x\|^2-\|K_i x\|^2}{m}\right).
\]
Each summand comes from the existing single-meter second moment by
`marginal_average`. If every outcome in \(S\) misses at least one
selected coordinate by \(\eta>0\) or more, `event_bound` proves
\[
   \langle x,E(S)x\rangle \le
   \frac{\sum_{i\in J}\|K_i x-y_i x\|^2+|J|\|x\|^2/m}{\eta^2}.
\]
`subset_bound` specializes to a unit vector. `failure_bound hK nK cK hm hx y hη`
uses all indices and the event `bad m y η` defined by an error in at least
one coordinate. `decoded_bound hK nK cK hm hx y hη hs` gives the same bound
for any outcome set excluded by simultaneous coordinate accuracy,
`hs : ∀ p, (∀ i, |Sample.raw m (p i) - y i| < η) → p ∉ S`.

For quadratures measured on distinct sites, it remains to establish the
commutation, contraction and residual bounds for those specific operators
and justify the decoder. This argument does not allow incompatible
quadratures on the same site to be inserted as if they commuted.
