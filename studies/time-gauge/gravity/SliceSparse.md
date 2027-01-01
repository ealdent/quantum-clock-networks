# Countably many exceptional times for arbitrary local tests

Import `SliceSparse` in `ADM.Slice.Sparse`. Let \(U\subseteq\mathbb R\) be any set of times, \(K:\mathbb R\to\mathbb R\) any finite real function and \(Y\) a curve in a normed real algebra. With \(Y'(t)=v(t)\) on \(U\), `countable_cross K hy` proves that at most countably many \(t\in U\) admit **any** test \(X\) such that
\[
 [X,Y(t)]=0,\qquad
 \|[X,Y(s)]\|^2\le C\,|s-t|^3 K(s)\quad(s\in U\text{ near }t),\qquad
 [X,v(t)]\ne0 .
\]
The test, prefactor and neighborhood can depend on the time. Only the single function \(K\) must be shared. There are no sign, measurability, local boundedness or integrability hypotheses on \(K\). `countable_cross_at` only asks for the derivative at candidate failures.

Along any punctured approach within \(|K|\le n\), the squared norm of the commutator difference quotient is at most \(|C|n|s-t|\), hence vanishes in the limit. A failure is therefore isolated in every such sublevel containing it. The right-isolated points of each sublevel are countable. The union over integer \(n\) covers all finite costs, independently of how the tests are chosen.

Taking \(X=Y(t)\) gives `countable_v` and `countable`. For this choice, `SliceSparseInterval` proves commutation everywhere for continuous derivatives on open intervals or nondegenerate closed intervals, even when the estimate is available only within a conull subset of the interior (`on_conull` and `on_countable_compl`). These everywhere conclusions do not assert continuity of an arbitrary choice of \(X\).
