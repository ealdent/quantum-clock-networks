# A fixed-grid classical symbol for displaced Wick fields

`SplitSemiWick.lean` imports `SplitSemiBase`. All results are in `ADM.Split.Semi`.

For a fixed grid and any filter, `regular_word` proves the `Regular` relation between a Wick word and its classical monomial if each covariance entry tends to zero. In the Wick recursion, the leading term prefixes a field. Each term in the finite contraction sum is a shorter Wick word times a scalar covariance entry. Its symbol vanishes by `Regular.smul`. The proof indexes occurrences by cuts, retaining multiplicities when labels repeat. Summing over the chart gives `regular_wick` with symbol `P.eval`.

For a base family G, a real configuration x and a real amplitude d, `displaced` sets

\[
  \phi_d(a)=x(a)1+d\phi_G(a),\qquad C_d(a,b)=d^2 C_G(a,b).
\]

The scalar shifts commute with all fields. Thus the commutator is multiplied by d². If G satisfies the grid canonical commutation relations and every amplitude is nonzero, `displaced_rule` proves the exact relation

\[
  \frac{[\phi_d(a),\phi_d(b)]}{i d^2}=\operatorname{symp}_n(a,b)1.
\]

Independently, whenever d tends to zero, `displaced_limit` gives entrywise covariance decay and `regular_displaced` specializes the chart theorem. These two results allow zero amplitudes.

The relation retains the field variables and takes limits of scalar coefficients. It imposes no topology on the operator algebra. Convergence of matrix elements, operator convergence, and estimates uniform in the grid size would require separate arguments.
