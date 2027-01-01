# Flat scalar modes of the potential Hessian

`HJModes.lean` uses the smooth torus of period \(2\pi\), the unit lapse,
zero scalar interaction and zero cosmological constant. The configuration
is the flat metric with scalar zero. For each \(k\in\mathbb N\), the field
\(f_k(x)=\sin(kx^0)\) is periodic and smooth. Its derivative at the
origin is \(k\) along the first spatial coordinate, so \((0,f_k)\) is
nonzero when \(k>0\).

At the flat metric, along the exact scalar path \(\phi=tf\), the first
variation of the integrated potential against an arbitrary packed test
\((h,a)\) is
\[
 \frac{t^2}{2}\int\left(\tfrac12\operatorname{tr}(h)|\nabla f|^2
             -h^{ij}\partial_i f\,\partial_j f\right)
 +t\int\nabla a\cdot\nabla f .
\]
The tensor test is symmetrized by the existing configuration calculus.
The integrals use the normalized torus measure. At zero the whole
momentum vanishes. Differentiating at zero leaves precisely the scalar
gradient pairing. Periodic integration by parts gives
\[
 (D^2 U_1)_{(\delta,0)}(0,f_k)=k^2(0,f_k).
\]
Here the momentum and Hessian are represented by the packed field
pairing. The full vector equality follows by testing every packed field,
so it also excludes a hidden metric component. These are modes of
the classical potential Hessian. The result alone establishes neither
convergence of a phase series nor a quantum energy spectrum.
