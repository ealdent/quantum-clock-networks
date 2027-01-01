# A sharp cost for locality tested on physical states

Suppose we know a family \(G_t\) of readings on the physical Hilbert space \(E\). Can one build bounded operators at marked sites on a larger space whose **full commutator has zero matrix elements between all physical inputs** at sufficient separation? How much must such a construction change the state?

[Theorem `Mesh.sharp`](SliceTileSharp.lean) answers both questions for the evolved 01 metric of the clipped vacuum chart. Under the window and wave bounds of [the restart theorem](SliceRestart.md), there are \(k,D>0\) such that for every sufficiently small \(h>0\) there is a family \(A_{\delta,t}(x)\), with a constant \(M_h\). Write \(J\) for the embedding of the physical subspace, \(s(x,y)=\max_i|\sin((x_i-y_i)/2)|\), and \(0<\delta\le1\). Then
\[
 \begin{split}
 J^* A_{\delta,t}(x) J &= G_t \qquad (|t|\le D),\\
 J^*[A_{\delta,r}(x),A_{\delta,t}(y)]J &= 0
   \quad\text{if }s(x,y)>\max(\delta,|r-t|),\\
 \|A_{\delta,t}(x)\|&\le M_h/\delta .
 \end{split}
\]
[`Realizes`](SliceTileRealizes.lean) includes self-adjointness, operator-norm continuity in time, a strongly continuous translation action with fixed space exactly \(JE\), and covariance on the entire enlarged space. The space, action and embedding are fixed for the whole family, including across \(h\). The cone test compares operators at a common resolution.


For \(|t|\le D\), the excess amplitude
\[
 e_{\delta,t}(v)=\|A_{\delta,t}(0)Jv-JG_t v\|
\]
satisfies \(\delta e_{\delta,t}(v)\le M_h\|v\|\). Given **any** dense test set \(U\subset E\), outside a countable subset of \((-D,D)\) one can choose a single nonzero \(v\in U\) such that
\[
 \delta e_{\delta,t}(v)>k\sqrt h\,\|v\|
 \quad\text{at arbitrarily small positive }\delta .
\]
The lower bound follows by applying [`vacuum_excess`](SliceLocalFormPrice.lean) to this same family with both errors zero and cone coefficient one. It also applies to every other realization satisfying that theorem's hypotheses. For normalized inputs the squared excess is exactly the variance added by the lift. The construction attains the exponent in \(\delta\) for fixed \(h\). We have no matching small-\(h\) dependence of \(M_h\).

## Why the upper bound holds so generally

[`Mesh.realize`](SliceTileUniversal.lean) works for **any** self-adjoint history with a continuous operator-norm derivative. On \([-1/2,1/2]\) it gives the same calibration and cost as above. Outside this interval the construction clamps the time argument to the nearer endpoint. The field in [`regular_extension`](SliceTileVacuum.lean) coincides with the gravitational one within its window because the raw covariant metric scales as \(e^{2t}\), and the path generating its Heisenberg evolution is continuous in its Hamiltonian.


The [block formula](SliceBlock.md) uses \(A=\left(\begin{smallmatrix}G&B^*\\B&0\end{smallmatrix}\right)\). The auxiliary column \(B\) must supply exactly \(-[G_r,G_t]\) in the skew product outside the cone. We use the following decomposition.

1. At level \(n\ge0\) use \(R=2^{-n}\) and the hats \(\phi_i(s)=(1-|s-i|)_+\). Let \(P\) be the bilinear interpolant of \(\mathbf1_{|i-j|\le2}\) on the integer grid. The difference \(P(r/R,t/R)-P(2r/R,2t/R)\) is a sum over ordered pairs of integers. Put \(c_{ij}=P(i/2,j/2)-\mathbf1_{|i-j|\le2}\). The weights are
   \[
    \theta_{nij}(r,t)=\tfrac12c_{ij}
    \big(\phi_i(2r/R)\phi_j(2t/R)+\phi_j(2r/R)\phi_i(2t/R)\big).
   \]
   They are nonnegative and sum to one over all indices if \(0<|r-t|\le1\), by [telescoping](SliceTileUnity.lean). A nonzero term requires \(3\le|i-j|\le6\) and \(|r-t|>R/2\).
2. On the [time interval](SliceTimeTile.md) starting at \(a=(\min(i,j)-1)R/2\), the two factors \(L_t,B_t\) of that note give a column
   \(\phi_i(2t/R)L_t+\tfrac12 c_{ij}\phi_j(2t/R)B_t\)
   on active cells. The term for a vanishing detail is set to zero. The two-time skew product is exactly \(\theta_{nij}(r,t)[G_r,G_t]\).

3. Attach the [spatial packet](SlicePacket.md) of radius \(\rho=\max(\delta,R/2)\) to each column. Its overlap multiplier is \(-1\) whenever \(s(x,y)>\rho\). Every active skew term therefore has the required minus sign outside the tested cone. Equal times give zero skew term by term. [Summing the products](SliceTileCancel.lean) proves cancellation.
4. At a given time and level, at most 196 pairs contribute. The squared norm of each row is bounded by \(4\pi^3 D_0 R/\rho^3\) for a constant \(D_0\) from the time factors. The [cost estimate](SliceTileCost.lean) uses successive differences of \(12/(\delta(\delta+R))\) to get \(\sum_n R/\rho^3\le12/\delta^2\). Hence the [column](SliceTileColumn.lean) into the [Hilbert sum](SliceDirectSum.md) has squared norm at most \(9408\pi^3D_0/\delta^2\). Summability also controls continuity.

The auxiliary modes were introduced solely to fit products. The construction specifies no enlarged Hamiltonian or positive-energy condition and imposes no joint smearing law across resolutions. Its success for arbitrary histories limits what can be inferred from the compressed commutator test alone. The [free-field example](SliceWaveSharp.md) treats separate questions about energy and commutation on an invariant domain.
