# Sharp volume bounds for the three complementary minors

Fix a smooth positive spatial metric \(q\) on the torus and use the normalized average \(I\) of the chosen chart. Let \(v=\sqrt{\det q}\), \(w=1/v\), and
\[
 V=I[v],\qquad L_i=I[wq_{ii}],\qquad S_i=I[w^3q_{ii}^2].
\]
The labels are `metric.v`, `lower i` and `lowerSq i`. The last quantity averages a weighted square, with the square taken before integration.

## Geometry and the kinetic map

For cyclic spatial axes \((i,j,k)\), the complementary minor gives
\[
  b^{jj}b^{kk}-(b^{jk})^2=w^2 q_{ii},\qquad b=q^{-1}.
\]
Consequently the two paired lapse symbols from `ForcedMinor`, with smooth multipliers \(f,h\) and lapse \(N\), contract to \(-4Nfhwq_{ii}\). The identity `axis_lower` covers all three cyclic choices. It requires no spatial diagonality or dynamical constraint.

## Integrated inequalities

The determinant satisfies \(v^2\le q_{00}q_{11}q_{22}\). The proof uses the first two positive leading principal minors and the identity
\[
 q_{00}\big(mq_{22}-\det q\big)
  =(q_{00}q_{12}-q_{01}q_{02})^2 + m q_{02}^2,
 \qquad m=q_{00}q_{11}-q_{01}^2.
\]
Hence the two pointwise products \(v\prod_i (w q_{ii})\) and \(v^5\prod_i(w^3q_{ii}^2)\) are at least one. The second is the square of the first.

For either product, divide each individual field by its positive average. If the product of these averages were less than one, the product of the normalized fields would exceed one everywhere. By the arithmetic–geometric mean inequality their sum would exceed the number of factors everywhere, contradicting its exact average. The volume is counted once or five times. Lean proves the four- and eight-factor inequalities by iterating the two-factor case.

The resulting product bounds and their corollaries are
\[
 V L_0 L_1 L_2\ge 1,\qquad V^5 S_0 S_1 S_2\ge 1,
\]
\[
 V\left(\sum_i L_i\right)^3\ge27,\qquad
 V^5\left(\sum_i S_i\right)^3\ge27.
\]
The scalar field is arbitrary. For \(q=a^2\mathbf 1\) and every \(a>0\), one has \(V=a^3\), \(L_i=a^{-1}\), \(S_i=a^{-5}\). Both constants are attained for every scale. In particular either sum tending to zero forces the volume to tend to infinity. These estimates concern actual configurations and nets of configurations. They do not assume the volume itself belongs to a particular constraint-invariant test space.

## Lean entry points

All theorem names lie in `ADM.Quantum.Forced`.

* `ForcedBoundAxes` proves `axis_lower`, `axis_density_12`, and `axis_density_20` using `ForcedMinor` and `ForcedLowerBase`.
* `ForcedBoundMean` proves `mean_product` and `sum_bound`.
* `ForcedBound` proves `lower_product`, `lowerSq_product`, `lower_bound`, and `lowerSq_bound`.
* `ForcedBoundSharp` proves `isotropic_values`, `sharp`, `lower_escape`, and `lowerSq_escape`.
