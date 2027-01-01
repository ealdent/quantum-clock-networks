# What a duplicate geometry hides

The Lean results are in `ADM.Slice.Accuracy.Duplicate`. The label of a frame is its oriented unit normal on the original common open jet domain. Distinct labels need only differ somewhere on that domain.

## Criterion

`Duplicate.linear_iff` in `SliceLinearSharp.lean` characterizes uniform linear recovery of **individual** effects. One fixed finite set of physical probes and a finite constant suffice precisely when the labels are injective or all agree. The repair is a normalized positive measurement on the same Hilbert space and has the exact generator bracket for every starting branch and every scale. If all labels agree, the input already has that property.

Otherwise choose three distinct outcomes a, b, c with different labels at a and b and equal labels at b and c. On a complex two-dimensional Hilbert space use, for \(0<u\le 1/2\),
\[
 A=\begin{pmatrix}1-u^2&0\\0&0\end{pmatrix},\qquad
 B_\pm=\tfrac12\begin{pmatrix}u^2&\pm u\\\pm u&1\end{pmatrix}.
\]
Assign A to a, B₊ to b and B₋ to c. Give all other outcomes zero effect. These positive rank-one operators sum to the identity. The opposite off-diagonal terms cancel in the grouped test. In particular
\[
 A(B_++B_-)=(B_++B_-)A=u^2 A,\qquad
 \|AB_+\|\ge (1-u^2)u/2\ge u/4.
\]
The lower bound follows by testing the second basis vector. If corrections R and S are contractions with RS = 0, the decomposition \(AB_+=(A-R)B_++R(B_+-S)\) forces at least one error to be at least \(u/8\).

For every physical probe T, `test_eq` gives the exact ordered response
\[
  \operatorname{action}(P,\operatorname{raw}T)=
  [\operatorname{raw}T(a,b)+\operatorname{raw}T(b,a)]u^2A .
\]
Equality of normal labels on the common open patch implies equality of their local derivatives. That is why the mixed ordered coefficients can be grouped, without assuming that the original effects commute.

For any fixed finite probe list d, take C equal to 4 plus the sum of absolute prefactors in this display. Set \(u=\sqrt{\delta/C}\). For every \(0<\delta\le1\), `square_root` gives a device passing the actual `Accurate` tests on every input vector, branch and scale. Every compatible contractive repair moves an individual effect by at least \(\sqrt\delta/(8\sqrt C)\). By the exact bracket classification at nonzero scale, `no_better` rules out any uniform \(o(\sqrt\delta)\) fine repair, including Lipschitz recovery. `three_no_linear` specializes the result to two distinct frames with the second repeated.

## Scope

`Accuracy.stable_groups` in `SliceLinearGroups.lean` gives a linear bound for the grouped geometry effects. `Accuracy.restore_exact` refines a grouped projective repair within ε to a legal measurement within \(2\sqrt\varepsilon+\varepsilon\) on each original outcome. The lower example explains this exponent. Direct bounds on individual cross-group products are stronger data and do give linear recovery by `Accuracy.block_repair_global`.

The probes, including their linear readout normalization, are fixed before taking the tolerance to zero. The result imposes no such lower bound on the grouped geometry alone, on protocols adding independent fine-outcome measurements, or on an experiment changing its test normalization with tolerance.
