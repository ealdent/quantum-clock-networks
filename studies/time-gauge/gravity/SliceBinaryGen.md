# Binary compression of the sampled constraints

Import `SliceBinaryGen`, namespace `ADM.Slice.Sample.Binary`. All identities concern the existing section test domain on the common admissible immersion patch. The generators use the convention \(G=-i\hbar\,\delta\).

## Factorization and geometry

For binary weights \(Q,1-Q\) and samples \(j=0,1\), put \(\Delta G=G_0-G_1\) for each lapse and shift. `factor` computes the full operator defect
\[
 [G_{\rm sample},G'_{\rm sample}]-{\rm raised}_{\rm sample}
 =-{\rm post}(Q-Q^2)[\Delta G,\Delta G'] .
\]
`ordered` gives the corresponding product rule. `projective` proves exact closure for \(Q^2=Q\).

Take lapses \(1,M\), zero shifts, and a centered coordinate test \(R\mapsto m(R(x)-A(x))\psi\). At event \(A(x)\) let \(J=dA_x\), \(n_j\) denote the two normals, \(q_j\) the induced metrics, and \(r=-g_0(n_0,n_1)\). `ratio_mul` gives \(-g_1(n_1,n_0)=r^{-1}\). `anomaly_probe` evaluates the defect at \(A\) as
\[
 -\hbar^2 m\!\left(J\big[(1-r)q_0^{-1}+(1-r^{-1})q_1^{-1}\big]dM_x\right)(Q-Q^2)\psi .
\]
The terms proportional to \(M(x)\) cancel by antisymmetry. Equal normal speeds can hide a metric difference at one slope. If the response vanishes for every nearby slope at the same event, `ratio_one` forces \(r=1\). Indeed for \(r\ne1\) the induced metrics must be proportional. Tilting two columns along the respective normals while keeping the third fixed preserves that ratio, and the quadratic term forces \(r=1\). Differentiating through the tilts recovers the normals and then the ambient metrics (`metric_of_response`).

## Witnesses and scope

For \(\hbar\ne0\), a non-idempotent \(Q\), and unequal ambient metrics at one common admissible event, `metric_failure` gives a failed operator equality for at least one of the three positive lapses \(2+\sin x_i\) against \(1\) on the singleton site \(\{0\}\). `metric_witness` realizes the test with affine immersion germs arbitrarily close in slope, at the same event, for any \(\psi\) with \((Q-Q^2)\psi\ne0\).

`compressed_failure` treats every measurable binary position partition with both cells of positive measure after Hardy compression. `finite_vector` supplies a unit fiber vector in the strong generator domain. `hardy_failure` uses the actual two half-line effects. `hardy_flat` requires only \(\hbar\ne0\) and uses the explicit constant rescalings of Minkowski space \(g,g/4\). In that example `demo_signal` is exactly \(-\hbar^2(Q-Q^2)\psi\) at the horizontal launch.

The result is a finite-sample, off-shell obstruction. It gives neither a uniform lower bound as the sampled metrics approach each other nor a claim that the defect persists in a continuum limit. The witnesses use local immersion germs, with no global embedding or periodicity requirement on those immersions.
