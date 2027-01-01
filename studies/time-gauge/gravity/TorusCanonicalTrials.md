# Independent trials of a finite clock detector

Import `TorusCanonicalTrials` in `ADM.Quantum.Osgood.Quadratic.Canonical.Trials`. The generic finite results through `TorusCanonicalTrialsTables` are independent of the gravity modules.

## Finite law and risk

For nonnegative \(p_i\) summing to one, a record \(a:\operatorname{Fin}(n)\to\iota\) has weight \(\prod_j p_{a(j)}\). This models independent repetitions on fresh preparations. The calculation uses neither sequential state updates nor independence of the outcome counts. `weight_nonneg`, `weight_sum`, `factor`, `marginal` and `pair` prove normalization and factorization directly by finite summation.

For \(n>0\), `empirical a i` is the occurrence count divided by \(n\). `variance` and `total_variance` prove
\[
 \mathbb E[(\hat p_i-p_i)^2]=p_i(1-p_i)/n,\qquad
 \mathbb E\sum_i(\hat p_i-p_i)^2=(1-\sum_i p_i^2)/n.
\]
For \(\varepsilon>0\), `precise hp h1 hn he hs` bounds the mass of a finite event \(S\) avoiding the open coordinate box by \((1-\sum_i p_i^2)/(n\varepsilon^2)\). `bound` replaces its numerator by one. `concentration` treats the closed event \(\|\hat p-p\|_\infty\ge\varepsilon\), including ties. For a predicate \(bad\) on the ordered records, use

```lean
decoder hp h1 hn he hs
-- hs : ∀ a, (∀ i, |empirical a i - p i| < ε) → ¬ bad a
-- conclusion : risk p bad ≤ 1 / ((n:ℝ) * ε^2)
```

`decoder_near hp h1 hn he hq hs` allows a reference law \(q\) with \(|p_i-q_i|\le\delta\) and requires success inside the open box of radius \(\varepsilon+\delta\) about \(q\).

## Application and finite-resolution limitation

`sample_decoder` uses the Born probabilities of any physical `Pair.Sample.IsPOVM` on a unit state. `apparatus P hG hK hδ` uses the actual stationary device and its ideal radiative target, including the failure cell. For a fixed \(\delta>0\), one sufficiently small Planck scale works uniformly over compact prepared inputs, matched frames, allowed times and every sample size. The sampling term remains \(1/(n\varepsilon^2)\). The calibration argument still has to show that the proposed decoder succeeds inside its specified box.

For \(M\) alternative laws on \(l\) outcomes, `successes` and `capacity` give
\[
  M q \le {l+n-1\choose n}
\]
whenever every alternative has success probability at least \(q\) and the conditional success scores sum to at most one on each record. This covers randomized decisions with disjoint correct answers. All permutations of a histogram have identical weight under each i.i.d. law. Within that histogram each ordered record has probability at most the reciprocal of its class size. Summing first over alternatives and then over records gives at most one per histogram, even for a decoder that reads trial order. For eight outcomes this yields \(M q\le{n+7\choose 7}\). This counting bound is necessary and need not be tight.
