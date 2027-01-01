# A smooth detector for the conformal response

Import `SplitConfLimit` and open `ADM.Split.FlatPair.Conformal`. Set \(g=f w^6\). The two intermediate sites in `conformal_mixed_eval` contribute one sample of \(g\) each. The normalized grid pairing with a smooth test field \(\psi\) satisfies

\[
 \operatorname{crossMean}(w,f,\psi;n)\longrightarrow
 2\operatorname{avg}(\psi g), \qquad
 \operatorname{normMean}(\psi;n)\longrightarrow
 \operatorname{avg}(\psi^2).
\]

The proof uses the periodic sample identity and joint convergence of translated fields. Every fixed number of axial steps gives vanishing displacement in physical coordinates. The first limit holds for arbitrary signs.

Choose \(\psi=g\). If \(w\) is strictly positive and \(f\ne0\), some point has \(g^2>0\). Positivity of the torus mean on nonnegative smooth functions then gives \(a=\operatorname{avg}(g^2)>0\). Thus the response tends to \(2a\) even when the mean of \(g\) vanishes. The theorem `detector_bounds` gives the simultaneous eventual bounds \(\operatorname{crossMean}>a\) and \(0<\operatorname{normMean}<2a\).

The limits hold for all refinements and hence along `W.index` by composition with `W.index_top`. The grid means exclude the overall factor in the finite mixed response and any quantum packet normalization.
