# Real transverse metric modes

The setup is the smooth three-torus of period \(2\pi\), unit lapse,
zero scalar interaction and zero cosmological constant. The base point
is the flat metric and zero scalar. For real \(a,b\) take
\[
 h_{k,a,b}(x)=\sin(kx^0)
 \begin{pmatrix}0&0&0\\0&a&b\\0&b&-a\end{pmatrix},\qquad
 v_{k,a,b}=(h_{k,a,b},0).
\]
Here \(x^0\) is the first **spatial** coordinate. The two amplitudes
specify the plus and cross polarizations. For positive integer \(k\),
both are independently recoverable. The tensor is symmetric,
trace-free and divergence-free. Its componentwise Laplacian is
\(-k^2h\). The unit-lapse kinetic map acts as the identity on it.

## From Ricci to the potential Hessian

`HJTensorGeometry.lean` reduces the metric connection variation
at the origin to the first-kind Christoffel expression. Its trace
vanishes by trace freeness. The two mixed derivatives disappear
because the perturbation is transverse. Thus the exact linearized
Ricci tensor there is \(-\tfrac12\Delta h\).

`HJTensorHessian.lean` uses the given integrated first variation along
the actual metric path with scalar zero. For a fixed arbitrary test
\((w,s)\), with the metric part symmetrized, the first variation is
\[
 \int v\left(W^{ij}-\tfrac12(q_{mn}W^{mn})q^{ij}\right)R_{ij},
 \qquad W^{ij}=q^{im}q^{jn}w_{mn}.
\]
The derivative of the prefactor drops out at zero Ricci curvature.
The remaining test trace term drops out since the Ricci variation
is proportional to the trace-free perturbation. The scalar test
is unrestricted. Separation of the full packed pairing gives
\[
 D^2U_1(v_{k,a,b})=\tfrac{k^2}{2}v_{k,a,b}.
\]
`HJTensor.lean` instantiates the general result for every pair of
amplitudes. The requested `tensorMode k` is the choice \((a,b)=(1,0)\).

## Infinitesimal spatial shifts

`HJTensorShift.lean` shows that the same Hessian annihilates all
infinitesimal spatial shifts at the base point, since the Lie derivative
of its Ricci tensor vanishes there. Two fixed-frequency perturbations
differing by a shift have identical amplitudes whenever \(k>0\).
This establishes a distinction at the level of linearized spatial
gauge directions. It does not construct a nonlinear gauge quotient
or a spectrum of quantum states.
