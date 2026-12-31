# How much mixing can a small bracket error hide?

There is a finite test with a sharp rate. Fix the candidate geometries and their common open set of spacelike immersion jets. A **geometry label** is the oriented normal field restricted to that patch. Two equal labels have equal ambient metrics at every covered event. Several outcomes of a detector can carry the same label.

Let \(m\) be the number of distinct labels, \(P_i\) the positive self-adjoint effects of a normalized finite measurement on any complex Hilbert space and \(A_u=\sum_{i:\,s(i)=u}P_i\) the total for label \(u\).

* At most \(m(m-1)\) affine settings suffice. At nonzero \(\hbar\), zero residual in those settings is equivalent to the full [off-shell bracket](SliceLaunch.md) on the common test domain.
* For normalized residual at most \(\delta\), the distinct products satisfy \(\|A_u A_v\|\le C\delta\) for \(u\ne v\). There is a projection-valued measurement \(Q\) on the same Hilbert space with \(\|A_u-Q_u\|\le C\delta\).
* The same \(Q\) has an exact refinement \(R\) on the original outcome set satisfying
  \[
  \sum_{i:\,s(i)=u} R_i=Q_u,\qquad
  \|R_i-P_i\|\le 2\sqrt{C\delta}+C\delta .
  \]
  Each of the corrected generators, and the inverse metric in its bracket, uses this same refinement.
* Individual outcomes have a linear repair bound **if and only if** the labels are all distinct or all equal. In every other case the square-root order is necessary for some devices. The [lower bound](SliceLinearSharp.md) uses just two Hilbert dimensions.

The constant and settings can depend on the geometry, choice of coordinates and normalization of the readings. Neither depends on the Hilbert dimension or on the measurement. The statements are existence theorems. They do not provide an algorithm for choosing the best settings, or a uniform estimate as different geometries approach one another.

## What is actually measured

A setting \(T=(z,k,\mu)\) specifies one common jet \(z=(y,J)\), a spatial coordinate \(k\), and a real linear reading \(\mu\) of the event. Test the commutator of the unit lapse and \(2+\sin x_k\) at the affine surface \(x\mapsto y+Jx\), using the section \(\mu(A(0)-y)v\). Subtract the predicted raised action. For every input vector \(v\), `residual_eq` computes the difference exactly as
\[
  \hbar^2 \mathcal A_P(b_T)v,\qquad
  \mathcal A_P(b)=\sum_{ij}b_{ij}P_iP_j,\qquad
  (b_T)_{ij}=\big[-g_j(n_j,n_i)-1\big]\mu(Jq_j^{-1}dx_k).
\]
Here \(q_j\) is the metric induced by \(g_j\) on the surface. Both orders of a pair matter. A tolerance of \(\delta\) means an error at most \(\hbar^2\delta\|v\|\) **for all vectors**. This is operator-norm information. Finite geometric settings can require infinitely many state tests. No finite-shot inference is claimed.

The diagonal of \(b_T\) vanishes. All rows therefore span a space of dimension at most \(n(n-1)\) for \(n\) outcomes. Equal normal fields have equal derivatives on the open patch. This identifies the corresponding rows and columns even for mixed terms. Grouping leaves at most \(m(m-1)\) coordinates. Representatives are restricted to the original common patch before any choices are made. Deleting duplicate frames without that restriction could allow additional jets.

Take a basis from the tested rows. Linear combinations of these readings control every row in their span. Each fixed combination has a finite coefficient cost that can be very large. Analytic continuation applies to exact relations among these geometric rows. Measured data enter only through norms of finite linear combinations.

## Why the estimate becomes linear

First work with distinct labels, with \(n=m\). The [characteristic argument](SliceLaunch.md) extracts a variance from the endpoint of the tilted equation. This step survives approximate measurements because every class of rows with a fixed power bound and arbitrary constant is a real submodule. Analytic continuation of linear functionals annihilating that submodule preserves membership. The [operator variance inequality](SliceAccuracyVariance.md) costs a square root each time we separate two outcomes. Restricting to the remaining outcomes requires controlling the terms through the discarded outcomes. `compression` estimates these terms directly. At most \(n-1\) losses give a first bound of order \(\delta^{1/2^{n-1}}\).

To recover the lost powers, fix one outcome \(i\). `Spans.return_row` produces a row \(b\) in the span with
\[
 b_{jj}=0,\qquad b_{ij}+b_{ji}\ge 1\quad(j\ne i).
\]
The proof keeps just the symmetric entries through \(i\) on the current set. For a reading \(p\), the negative variance row contributes \((p_i-p_j)^2\) there. If every nonnegative row vanishes on those entries, all maximal characteristic readings agree with the one at \(i\). Reflecting the tilts identifies the other end of the cone. Recovering the normal then forces equality of the labels. Otherwise a nonnegative witness detects at least one other label. Recurse on its zeros and add enough of the first witness to preserve the inequalities already obtained. Different anchors \(i\) may need different rows.

Write \(\rho\) for a bound on distinct product norms and \(D_{ij}=P_iP_j-\mathbf1_{i=j}P_i\). Normalization gives \(\|D_{ij}\|\le(n+1)\rho\). `sandwich` proves
\[
 P_i\mathcal A_P(b)P_i
 =\sum_j(b_{ij}+b_{ji})P_iP_jP_i
   +\sum_{jk} b_{jk}D_{ij}D_{ki}.
\]

Every return \(P_iP_jP_i\) is positive. The first sum therefore bounds the norm of each return through a different outcome. The remainder has norm at most \((n+1)^2\rho^2\sum_{jk}|b_{jk}|\). Positivity and normalization also give, for \(i\ne j\),
\[
 \|P_iP_j\|\le (3n-4)\max_{u\ne v}\|P_uP_vP_u\|.
\]
For this last inequality use Cauchy–Schwarz with the positive middle effect on triple products. Insert the identity on either side of the pair, and subtract the sum of \(P_iP_kP_j\) over \(k\notin\{i,j\}\). The other two sums have \(n-1\) terms each. The scalar equal-weight example requires a factor at least \(n\).

It follows that any current bound \(\rho\) can be replaced by \(C_1\delta+C_2\rho^2\). Repeating this improvement finitely many times reaches a linear estimate. No smallness assumption is needed for this bound. The sharper explicit [projection repair](SliceAccuracyRound.md) works at \(4n^2\rho<1\). At larger tolerances the general existence estimate allows a constant measurement assigning all mass to one label. Finally, sandwich the original effects by the new geometry projections and distribute the positive remainder within each group. This last split is where the square-root loss can be necessary.

## Scope and controls

The conformal family \((g,c^2g)\) gives an exact [conditioning calculation](SliceLinearLimit.md). With an original raised response of one, the optimal inverse constant is \((1-c^{-1})^{-2}\) for \(c>0,\ c\ne1\). Holding the response budget fixed while \(c\to1\) defeats any uniform vanishing modulus, even with arbitrarily many such settings.

If the weights depend on the marked event, fix that event and test different slopes there. The tested operators are actual endomorphisms of the same smooth domain. They may include an arbitrary zeroth-order correction multiplied by the lapse there. On the centered coordinate the extra term vanishes. The unit generator twice minus the pulse generator moves the surface in a direction fixing the event. Thus the commutator on the probe exactly equals the frozen-weight response. `LocalWeight.linear_at` gives the same grouped estimate at that event. The repaired measurement is pointwise. There is no assertion here that these repairs fit together smoothly or solve the full variable-coefficient algebra. For slope dependence, see the [binary first-jet theorem](SliceLocalSlope.md).

The relevant comparator is de la Salle’s [orthogonalization theorem](https://arxiv.org/pdf/2103.14126#page=1), Theorem 1.1. Its hypothesis and conclusion use squared errors on a state. Here the input consists of geometric commutator tests in operator norm, and the output includes one exact repair for the entire fiber. Neither the comparison nor the formal verification establishes priority.

## Lean guide

All results are under `ADM.Slice`. Inside `Accuracy` use `Spans.exact_iff` for the finite test, `stable` for the initial bound, `Isolates.improve` for the upgrade, `linear_repair` for distinct labels, `stable_groups` for the grouped measurement and `Duplicate.linear_iff` for individual outcomes. `LocalWeight.Observation.exact_iff` and `LocalWeight.linear_at` concern event-dependent coefficients. The proofs concern the embedding representation defined in this study. They do not derive this representation from a quantization of the dynamical Einstein field.

AI-assisted research, derivations, formalization and exposition. Local work awaiting independent review.
