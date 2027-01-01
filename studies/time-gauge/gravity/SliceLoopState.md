# A fixed-state test for loop transport

Import `SliceLoopState`. The namespace is `ADM.Slice.Holonomy.State`. The terminal theorem is `vacuum`.

## What the theorem tests

Write \(A=H_r\), \(G=H_t\) for horizontal slices, \(u=J\xi\) and \(\Delta=|t-r|\). All comparisons use the anchor \(A\). Write \(X_z=P_r(z)\), \(Y_y=P_t(y)\) for the anchored spatial metric readings and \(R>0\) for a common local operator bound. For any joint admissible surface \(B\) define
\[
 U=T(G,A),\qquad U_B=T(G,B)T(B,A),\qquad
 e_B(a)=\|(U-U_B)a\|=\|(1-U_B^*U)a\|.
\]
The last equality is `error_loop`. Its orientation is \(A\to G\to B\to A\).

At the sites covered by the joint-surface commutation theorem, `form` gives
\[
 |\langle X_z u,Y_y u\rangle-\langle Y_y u,X_z u\rangle|
 \le 2R\|u\|\big(e_B(X_z u)+R e_B(u)\big).
\]
Indeed the comparison through \(B\) has zero skew form. Carrying the two vectors forward puts the **same** second-time operator on both sides. No transport regularity is imposed on \(Y_yu\), and no second-time operator is differentiated.

## Vacuum consequence

The assumptions of `vacuum` include the nonlinear clipped vacuum window and wave bounds, a smooth periodic frame family with an admissible horizontal slice, coherent transport at coincident events, and the paired, central and exact mark tests of the holonomy construction. The physical isometry \(J\) has image exactly the vectors fixed by the prescribed family of spatial isometries. Only the first-time orbit needs covariance, on the tested input alone.

For each sufficiently small positive \(h\), each reference time in the stated open band and each dense complex linear domain in the physical neutral space, `vacuum_test` supplies a unit vector \(\xi\) in it. This choice can precede the transport, instrument and isometry. It may depend on \(h,r\) and the domain. It detects a scalar response \(>Ch\Delta\) of the actual evolved reduced spatial \(01\) metric \(G_t^{01}\). Assume the starting compression agrees with \(G_r^{01}\) on \(\xi\) at one site.

* For every sufficiently close distinct \(t\) and every site \(y\) with exact second calibration on this same vector, `Witness` supplies a \(z\) with torus chord \(>\alpha\Delta^{1/3}\). Every admissible \(B\) realizing the two events has
  \[
  \max\{e_B(u),e_B(X_z u)\}>
  \frac{Ch}{4R(1+R)}\,\Delta .
  \]
  At least one such \(B\) realizes the two horizontal jets exactly and satisfies \(\sup_p\|jB(p)-jA(p)\|\le L\Delta^{2/3}\). The proof uses the cubic estimate for the excluded sites. The selected \(z,B\) can vary with \(t,y\).
* If \(e_B(a)=o(\Delta)\) uniformly for \(a\) in \(\{u\}\cup\{X_z u:z\in X\}\) as \(B\to A\) in uniform first jet and \(t\to r\), then for every \(2R\eta<Ch\), all sufficiently close distinct \(t\) satisfy, for **every** \(y\),
  \[
   \|J^*Y_yJ\xi-G_t^{01}\xi\|>\eta\Delta .
  \]
  No second calibration is assumed for this inequality. `Small.skew_bound` first proves uniform little-o of the compressed skew form without calibration. `Small.price` then charges the full response to the second vector error. Time neighborhoods need not be uniform in the lift or test vector.

## Strong derivatives and unbounded generators

`StrongTime.small` uses strong time derivatives of \(s\mapsto T(H_s,B)T(B,A)a\), jointly approaching the collapsed-leg derivative as \(s\to r,\ B\to A\), uniformly on the specified test set. The mean value theorem cancels the two derivatives and the exact common value at \(r\). No derivative in \(B\) occurs.

`Small.compact` and `StrongTime.compact` allow separate neighborhoods for every vector of a Banach domain continuously mapped into the physical comparison space. A graph domain of a closed unbounded operator is one choice. Pointwise cancellation there implies uniform cancellation on graph-compact sets by uniform boundedness applied to any sequence of divided differences. `Orbit.strong` only needs a domain lift of \(u\) and a continuous lift on the compact fundamental box of the periodic orbit \(z\mapsto\tau_z X_0u\). It imposes no invariance of the entire domain under all readings.

Mere strong continuity, or pointwise differentiability with no control as the intermediate surface changes, does not supply these hypotheses. The theorem bounds loop action on states. It does not identify a curvature tensor, assert that the loops are differentiable in surface shape, or rule out more singular transport.

## Verification

Compile in order `Base → Form → Scan → Near → Regular → Compact → Orbit → Test → SliceLoopState`, with the prefix `SliceLoopState` on each suffix. Strict checks use `lean --trust=0 -DwarningAsError=true -j2`. The files include axiom reports.

See also the [transport hypotheses](SliceHolonomy.md), [operator norm test](SliceHolonomyCost.md) and [spatial compression argument](SliceReduction.md).
