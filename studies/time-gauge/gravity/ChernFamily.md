# The gravitational Chern–Simons label reaches every real value

The [label](ChernBase.lean) uses the fixed periodic frame and the real tangent representation. In that normalization `ADM.Quantum.Chern.realize_constant` in [ChernFamily.lean](ChernFamily.lean) realizes **every prescribed constant local density** \(v\in\mathbb R\) on a smooth admissible configuration with volume density identically one and an arbitrarily prescribed smooth scalar field. The spatial average is normalized, so `realize_value` gives the same value for the integrated label. Theorems `surjective` and `infinite_range` follow.

## Metric and orientation

Use the first periodic coordinate \(x\) in radians and put \(X=b\cos x\), \(Y=e b\sin x\), where \(e=\pm1,\ a>0,\ a^2-b^2=1\). The metric is

\[
q=\begin{pmatrix}1&0&0\\0&a+X&Y\\0&Y&a-X\end{pmatrix}.
\]

Its determinant is one, \(a>|X|\), and the inverse replaces \(X,Y\) by \(-X,-Y\). [ChernFamilyMetric.lean](ChernFamilyMetric.lean) verifies the principal minors and computes the actual Levi–Civita connection used by the configuration space.

## Density

[ChernFamilyAlgebra.lean](ChernFamilyAlgebra.lean) sets \(s=eY/2,\ t=eX/2,\ p=as,\ q_*=at,\ r=e(X^2+Y^2)/2\). In the Levi–Civita expression the cubic trace cancels. The derivative part is

\[
2(t p'-s q_*'+q_* s'-p t')=e a b^2 .
\]

For a target \(v\), choose \(a\ge1\) solving \(a(a^2-1)=|v|\) by the intermediate value theorem on \([1,1+|v|]\), put \(b=\sqrt{a^2-1}\), and choose \(e\) from the sign of \(v\). A single spatial frequency therefore suffices.

This is a range theorem on the kinematic configuration space. It uses neither a classical field equation nor a quotient by changes of framing. The fixed volume and fixed scalar make the label independent of those data in the sense of separation of configurations.
