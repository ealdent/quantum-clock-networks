# What spatial covariance requires of the clock limit

The [Gaussian limit](SplitGNS.md) represents a smooth lapse \(f\) by a unitary \(T(f)\). Its covariance is \(V\,\mathrm{avg}(f^2)\), with \(V>0\). Consider a smooth change of spatial coordinates, written as a pullback \(\sigma\) on scalar functions with positive volume factor \(J\). The integration rule is \(\mathrm{avg}(J\sigma f)=\mathrm{avg}(f)\). The ADM lapse in this branch has density weight \(-5\), so its pullback is \(A f=J^{-5}\sigma f\).

**Fixed geometry.** [Coordinates.adm_iff](SplitCovarianceADM.lean) establishes the following equivalence on the minimal Gaussian space \(K\).
\[
  \exists U\ {\rm unitary},\quad U T(f)=T(A f)U\quad\text{for all } f
      \quad\Longleftrightarrow\quad J=1 .
\]
The existence statement for volume-preserving maps fixes the original test copy pointwise. Necessity holds even for a bounded map, one test vector with nonzero image, and an arbitrary scalar phase for each lapse. There is no vacuum-preservation assumption in this direction.

**Why the necessity is strong.** Modulate an arbitrary real smooth envelope \(a\) by \(\sin(nx_0)\). Against fixed vectors, the [weak limit](SplitWeakWave.md) of these translations is the scalar \(\exp[-V\,\mathrm{avg}(a^2)/4]\). The [weak-limit criterion](SplitWeakGNS.md) computes this on the dense span of translates and then extends to the entire Hilbert space. Multiplying by an intertwiner and testing against its nonzero output makes the magnitudes of the two scalar limits equal.

For source lapses \(pf\) and target lapses \(q\sigma f\), varying \(a\) then forces \(q^2=J\sigma(p^2)\) pointwise. [The proof](SplitCovarianceTest.lean) uses the smooth envelopes with pulled-back values \(D+1,D-1\) for the difference \(D\) of the two sides. Subtraction gives \(\mathrm{avg}(D^2)=0\). When \(p\) has a smooth inverse, [this is also sufficient](SplitCovarianceLift.lean) by the [unitary lift of a variance isometry](SplitRelabel.md). For the original lapse \(p=1,q=J^{-5}\) the condition is \(J^{11}=1\).

## Geometry as a label

For a smooth positive volume density \(\rho\), consider the modified family
\[
 T_\rho(f)=T(\rho^{11/2} f),\qquad
 V_\rho(f)=V\,\mathrm{avg}(\rho^{11}f^2).
\]
This is an explicit reweighting of the limiting clock. The fixed-grid analysis that produced the original Gaussian did not determine a quantum volume operator.

* [Coordinates.transport](SplitCovarianceVolume.lean) gives a unitary from \(T_\rho(f)\) to \(T_{\rho'}(A f)\) **if and only if** \(\rho'=J\sigma\rho\). The factor from the new volume cancels the lapse density weight up to \(J^{1/2}\), the half-density factor that preserves the integral of the square.
* [Coordinates.carry_all](SplitCovarianceMetric.lean) supplies the same unitary for every starting volume. It is unique if it fixes the initial copy \(\eta(0)\) pointwise.
* The [sine stretch](SplitStretch.md) sends \(x_0\) to \(x_0+a\sin x_0\), \(|a|<1\), and leaves the other two coordinates fixed. The [metric calculation](SplitVolume.md) pulls back a positive-definite tensor, gives determinant \(J^2\sigma(\det q)\), and [transports its clocks](SplitCovarianceMetric.lean). At the fixed point zero, \(J=1+a\), so no strictly positive volume can be fixed when \(a\ne0\).

## Why putting all sharp volumes side by side fails

Suppose a larger Hilbert space represents every lapse and an isometric embedding \(E\) realizes \(T_\rho\) there, with the **same** lapse labels. [Two distinct volumes have orthogonal images](SplitCovarianceSector.lean). More strongly, any unitary implementing a change that moves \(\rho\) sends \(E K\) into its orthogonal complement. Indeed the compression \(E^\ast U E\) would otherwise be a forbidden nonzero intertwiner, even allowing phases.

For the sine stretch this gives [discontinuity at the identity](SplitCovarianceDiscontinuity.lean) on every nonzero embedded vector. This argument needs only one sharp volume sector. It does not assume a countable basis or a vacuum fixed by the spatial action. It leaves open continuous distributions of geometry with no normalizable state supported at one exact volume.

Spatial covariance alone does not supply the missing commutator of two normal deformations. All \(T_\rho(f)\) at fixed \(\rho\) still commute.
