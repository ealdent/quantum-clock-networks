# A sharp lower bound using only diagonal inverse-metric squares

On a smooth positive metric \(q\) in the fixed torus chart, let \(v=\sqrt{\det q}\), \(b=q^{-1}\), and \((a,b',c)=(b^{00},b^{11},b^{22})\). The normalized torus average has mass one. The result in `ADM.Quantum.Forced.gap` is
\[
  4\le \operatorname{avg}(v)+\sum_{i=0}^2\operatorname{avg}\big(v(b^{ii})^2\big).
\]
The three inverse components are squared before integration. No independent inverse-volume label is needed.

## Proof

Write \(D=\det q\), \(C_i=\operatorname{cof}_{ii}(q)\), and \(m=C_2\). The configuration assumptions give \(q_{00},m,D>0\), so \(q_{11}>0\) by \(m\le q_{00}q_{11}\). The exact identities
\[
\begin{aligned}
m C_0-q_{11}D&=(q_{11}q_{02}-q_{01}q_{12})^2,\\
m C_1-q_{00}D&=(q_{00}q_{12}-q_{01}q_{02})^2
\end{aligned}
\]
give \(D^2\le C_0C_1C_2\) after multiplication and cancellation of \(m\). Substituting \(C_i=v^2b^{ii}\) and \(D=v^2\) yields \(1\le v^2 a b' c\). This derivation includes every off-diagonal metric component.

To avoid choosing eigenvectors, use
\[
(1+a^2+b'^2+c^2)^2-16ab'c
=\big((1-a)^2+(b'-c)^2\big)\big((1+a)^2+(b'+c)^2\big)+4(a-b'c)^2.
\]
Thus \(v(1+a^2+b'^2+c^2)\ge4\) pointwise. Integration preserves the inequality. The flat metric gives equality for every smooth scalar field, as proved by `gap_flat`.

## Scope

The bound is a geometric identity in the chosen chart. To obtain an obstruction for a test algebra, a separate argument must establish the presence of these waves and the required values of the candidate functional. This lemma alone imposes no quantum constraints.
