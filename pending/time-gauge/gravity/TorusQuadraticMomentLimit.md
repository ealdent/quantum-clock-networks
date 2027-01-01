# Strong limit of the occupation ladders

Import `TorusQuadraticMomentLimit` in `ADM.Quantum.Osgood.Quadratic`.
Assume \(y_N\to y\) in the ambient Fock norm and
\(\sup_N\|W_N y_N\|\le C\). The limit obeys the same weight bound by
monotonicity at every fixed truncation (`W_bound_of_tendsto`).
`W_domain` identifies boundedness of the truncated norms with summability of
\((1+|\mu|)^2 |y_\mu|^2\), a sufficient common domain for all the individual
ladders.

`annihilation_strong` and `creation_strong` prove norm convergence on this
varying input. The key inequality for either truncated ladder is
\(\|L_N v\|^2\le\|v\|\|W_Nv\|\). For a fixed limiting vector, truncating
the input to at most n particles leaves a remainder of norm at most
\(C/(n+1)\) with weighted norm at most C. All later ladder cutoffs act
identically on the retained part. This gives a Cauchy sequence of outputs.
For the moving input, apply the same inequality to \(y_N-y\), whose
weighted norm is at most \(2C\).

`fullAnnihilate_sum` and `fullCreate_sum` prove the actual norm-convergent
occupation expansions of the two limits. The definitions use `limUnder`,
with their asserted properties confined to the proved domain. For arbitrary
\(x_N\to x\) the corresponding matrix elements converge by continuity of
the inner product. `annihilation_limit` gives the sum

\[
   \mathrm{lowerEntry}_i(x,y)=
   \sum_{\mu}\overline{x_\mu}\sqrt{\#_i\mu+1}\ y_{i::\mu}.
\]

`creation_limit` gives \(\overline{\mathrm{lowerEntry}_i(y,x)}\).
`lower_sum` and `raise_sum` establish summability. No occupation bound is
needed on the bra sequence. The assumption of strong convergence of the
propagated input vectors is separate from this ladder argument.
