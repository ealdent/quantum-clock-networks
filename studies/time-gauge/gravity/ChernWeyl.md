# Local Weyl cancellation of the Chern–Simons response

[ChernWeyl.lean](ChernWeyl.lean) proves `ADM.Chern.response_weyl_chart` over any chart in the ADM model and `ADM.Chern.response_weyl` for the smooth three-torus. The statement is an equality of local fields before integration, with any smooth real smearing \(f\). It concerns the curvature response in [ChernBase.lean](ChernBase.lean).

Let \(b=q^{-1}\), \(F_{jk}\) be the curvature matrix and \(X_i\) the connection change for \(\delta q=fq\). In the model's raised convention this change is `m.change (f • m.b)`. Commuting the two derivatives of the parallel inverse metric yields
\(F_{jk}b+(F_{jk}b)^{\mathsf T}=0\).
The lowered change obeys

\[
(q X_i)_{a\ell}=\tfrac12(f_i q_{a\ell}+f_\ell q_{ai}-f_a q_{i\ell}),\qquad
f_i=\partial_i f.
\]

After subtracting \(f_\ell q_{ai}\), the remainder is symmetric in \(a,\ell\). Its trace pairing with \(F_{jk}b\) vanishes. Since \(bq=1\), this gives
\(\operatorname{tr}(X_i F_{jk})=\sum_a f_a (F_{jk})^a{}_i\).
The cyclic sum vanishes by the first Bianchi identity, proved directly from the torsion equation in [ADMFields.lean](ADMFields.lean) and the curvature definition in [ADMCurvature.lean](ADMCurvature.lean).

The local density variation can also contain a spatial divergence. This proof isolates the response term and makes no assertion about pointwise invariance of the density or a finite change of framing.
