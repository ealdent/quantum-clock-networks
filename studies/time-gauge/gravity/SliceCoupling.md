# Which bounded corrections can preserve the first-order bracket?

Import `SliceCoupling` and open `ADM.Slice.Coupling`. All identities use \([A,B]=AB-BA\).

## The mixed symbol

Take a common linear domain of sections stable under a scalar coordinate multiplier \(P\). The two lapse operators \(K,L\) obey the one-coordinate Leibniz laws with symbols \(k,l\). The corrections \(A,B\) act fiberwise by \(a,b\), which can depend on the entire surface. Set
\[
\Delta=[K+A,L+B]-[K,L].
\]
Theorems `expansion` and `mixed_symbol` prove
\[
[\Delta,P]=[[K,P],B]+[A,[L,P]],\qquad
([\Delta,P]w)(o)=([k(o),b(o)]+[a(o),l(o)])w(o).
\]
The proof commutes the corrections with the scalar multiplier. It never differentiates their coefficients. With onto evaluations at every fiber, `mixed_iff` proves that vanishing of this test is equivalent to vanishing of the displayed fiber coefficient. At one centered coordinate, `mixed_test` needs agreement of the two brackets only on that multiplier times constant sections, evaluated at the chosen center.

The test requires **agreement of the first-order coefficients**. Allowing a fiberwise discrepancy of the brackets satisfies it by `normal_of_acts`. Knowing only that each bracket is first order leaves this coefficient undetermined.

For the unit lapse and a second lapse \(M\), insert the symbols \(-i\hbar n\) and \(-i\hbar M(x)n\) of the same probe at the chosen graph. Theorems `normal_mixed`, `normal` and `normal_test` cancel the nonzero common factor and yield
\[
[b,n]=M(x)[a,n].
\]
This is `Matches a b (M x) n`, equivalent to \([b-M(x)a,n]=0\). It passes to sums, products, real multiples and squares at the same point. In particular `matches_beta` handles \(\beta=n^0-\sum_i p_i n^i\), and `Matches.of_beta` or `matches_tilt` uses \(\beta^2=-G((1,-p),(1,-p))\). The sign is retained through squaring and negation.

## Single-graph obstruction

Fix bounded corrections \(A,B_k\) at a graph and a field \(Q_x\). Suppose the six pulse tests give \([B_k,Q_x]=m_k(x)[A,Q_x]\), where \(m_k\) are the three sine and three cosine lapses shifted by 2. These are common operators across the spatial points on this graph. Assume \(Q_x,Q_y\) commute when separated modulo the periods.

For any separated pair, choose a channel with \(m_k(x)\ne m_k(y)\). Both \(B_k-m_k(y)A\) and \(Q_x\) commute with \(Q_y\). Their commutator is exactly \((m_k(x)-m_k(y))[A,Q_x]\). Thus \([[A,Q_x],Q_y]=0\) by `two_values` and `off_diagonal`. Strong convergence of these neighboring readings to a self-adjoint \(Q_x\) brings the equation to the diagonal. The bounded-operator theorem `landau_zero` then gives
\[
[A,Q_x]=0,\qquad [B_k,Q_x]=0.
\]

Use `rigid` for the whole field, `rigid_at` at a single point, or `rigid_limit` for one separated approach along any nontrivial filter. The same conclusion holds for every extra correction satisfying its local matching equation by `rigid_extra` or `Matches.commute`. The corrections need no self-adjointness or spatial derivatives.

This conclusion concerns the tested field in a common bounded fiber representation. It does not rule out a nontrivial commutant, prove equality of the zero-order brackets, control unbounded corrections, or establish any evolution law on its own.
