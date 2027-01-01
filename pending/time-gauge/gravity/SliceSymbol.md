# The mixed symbol of two embedding constraints

Import `SliceSymbol` and open `ADM.Slice.Symbol`. This proves the two-point test of equation (3) in *Operator-valued metrics in first-order embedding constraints*.

Let a common linear space of sections admit multiplication by two evaluation coordinates, centered at a marked embedding $X_0$. Write those scalar multipliers as $P=X^\mu(x)-X_0^\mu(x)$ and $Q=X^\nu(y)-X_0^\nu(y)$. Suppose the two commutators of $H[N]$ with $P,Q$ act fiberwise as $-ihN(x)A$ and $-ihN(y)B$. Both $A$ and $B$ can depend on the full embedding. Use the same two normal coefficients for $H[M]$.

For $F=PQv$ with $v$ constant the exact result is

\[
 ([H[N],H[M]]F)(X_0)=
 -h^2 (N(x)M(y)-M(x)N(y))\,[A(X_0),B(X_0)]v.
\]

* `mixed` first computes the general mixed commutator symbol as $[A,D]+[B,C]$ for symbols $(A,B)$ and $(C,D)$. It uses just one vanishing second commutator per operator and two evaluation identities. Evaluation need only be linear. `forces_dense` allows bounded normal coefficients on a normed space with dense evaluation range.
* `testSection`, `section_apply`, `test_flat` and `section_test` realize the centered product on a submodule of sections, prove the zero first jet on differentiable evaluation charts and evaluate the bracket. The algebraic argument uses no topology on the family of embeddings.
* `section_seven` tests only the unit lapse paired with each of $2+\sin x^i$ and $2+\cos x^i$ for the three axes. These six brackets suffice for every pair of points distinct modulo $2\pi$. The right side can be any first-order operator for each pair. The equality is needed only at the selected surface on these products times constants. For $h\ne0$ this forces commutation there. `extend` includes coincident points if the second family is strongly continuous at the target and the first operator is bounded.
* `first_iff` gives necessity and sufficiency for the mixed second-order term alone when the lapse determinant and $h$ are nonzero. `first_iff_perturb` leaves this criterion unchanged under independent additions acting fiberwise, even when their coefficients are nonlocal in the embedding or fail to commute. `first_of_det_zero` shows exactly why a single lapse direction misses the obstruction.

This is an off-shell obstruction on the specified common test domain. It does not derive the hypothesized first-order product rules from a quantum model, determine lower-order closure, or exclude formulations lacking coordinate-stable domains or regular pointwise symbols. The diagonal argument requires continuity and cannot rule out a contact distribution.

The six Lean modules were checked serially with Lean 4.24.0, `-j2 --trust=0 -DwarningAsError=true`. The printed axioms use only `propext`, `Classical.choice` and `Quot.sound`.
