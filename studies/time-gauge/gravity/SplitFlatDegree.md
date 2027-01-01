# Homogeneous expansion around a lattice configuration

Import `SplitFlatDegree`. In `ADM.Split.FlatPair`, `degree z k P`
replaces each letter by either its scalar value at z or a field letter,
then keeps terms with exactly k retained letters. Each occurrence is
treated separately. The resulting block is independent of the amplitude
and the operator family.

`degree_eval` gives the polynomial expansion at z + t x. `degree_wick`
gives the exact operator expansion in powers of d for `Semi.displaced`.
For the operator identity, selecting a contracted slot forces that
letter to be retained. This supplies one amplitude factor in addition
to the one from the leading field, as required by the displaced covariance.

For words of length at most K and coordinates of z bounded in absolute
value by one, `degree_mass_sum` bounds the total mass across all degrees
by 2^K times the original mass. `degree_length` and `degree_local`
certify the word length and preserve site locality. Use `on_degree`
to convert a syntactic degree bound to the support bound.

The constant symbol is P evaluated at z. The linear symbol is the
directional derivative there. `degree_wick_tail` drops both terms when
they vanish, leaving the sum over 2 ≤ k ≤ K, including an empty sum for
K below two.
