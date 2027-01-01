# A test that separates a formal wave from a convergent one

The [gradient construction](HJ-Phase.md) solves every coefficient equation. Its wave cannot be summed term by term together with all of its second field variations, even for very small nonzero \(\varepsilon\). One can test this failure using the two gravitational wave polarizations alone.

## The actual perturbations

At \(q=I,\ \phi=0\), use a positive integer wave number \(k\) on the \(2\pi\)-periodic torus. Take
\[
 v=\sin(kx^0)\begin{pmatrix}0&0&0\\0&b&d\\0&d&-b\end{pmatrix},
 \qquad \delta\phi=0,\qquad p=v/2 .
\]
These perturbations are transverse and traceless. Their squared norm under the normalized pairing is \(b^2+d^2\). Their pairings with infinitesimal spatial shifts and pure trace modes vanish. The tests distinguish all the coefficients of finite sums at distinct positive frequencies, including both polarizations. This establishes independence in the spatial tangent quotient at this background. See [HJTensorNorm](HJTensorNorm.lean) and [HJTensorShift](HJTensorShift.lean).

The [actual second derivative of the integrated potential](HJTensorHessian.lean) and the kinetic symbol obey \(U''_1 v=k^2p,\ 2A_1p=v\). A massless scalar sine perturbation satisfies the analogous equations with a different \(p\). Every \(s_n\) and every first variation vanish at the background. By [HJLinearResponse](HJLinearResponse.lean),
\[
 s_n''v=\alpha_n p,\qquad
 \alpha_n=\frac{4k^2}{c}\left(-\frac{16k^2}{c^2}\right)^n m_n,\qquad
 m_0=1,\quad (2n+1)m_{n+1}=\sum_{i+j=n}m_im_j .
\]
The proof takes ordinary scalar derivatives in the indicated smooth directions. It does not assume interchange of an infinite sum and a derivative.

## The failure is visible on the wave itself

Set \(F_n=e^{ic(V-V_{\rm ref})}p_n\) using the amplitude \(p_n\) from the formal solution. For \(n\ge0\), all nonlinear products disappear after two tests,
\[
 F_{n+1}''[v,v]=i\alpha_n(b^2+d^2)/2.
\]
Only the positive orders are displayed. The volume phase at order zero is separate.
[HJTensorTest](HJTensorTest.lean) uses \(2^{-n}\le m_n\le1\).
For \(16|\varepsilon| k^2/c^2\ge2\), these weighted terms do not even tend to zero when the polarization is nonzero. The quantifiers matter. For **each** nonzero \(\varepsilon\) one can choose such a \(k\). This result does not preclude pointwise summation, weaker topologies or a different state with different boundary data.

## What survives at low frequency

When \(z^2=16\varepsilon k^2/c^2,\ |z|<1\), [the series proof](HJ-mode-series.md) gives an actual convergent sum for this test,
\[
 \sum_{n\ge0}\varepsilon^{n+1} F''_{n+1}[v,v]
   =i(b^2+d^2)\frac{c}{8}\frac{z^2\cos z}{\cos z+z\sin z}.
\]
This is a sufficient interval. The recurrence leads to \(3Y-zY'=z^2+Y^2\), the same scalar equation for each of the two polarizations. The [boundary classification](HJ-Riccati.md) proves that the even solution has a pole. A global differentiable branch with a finite cubic limit needs **nonreal cubic data**. In particular \(Y=z^2/(1\mp iz)\) agrees at leading order and contributes at order \(\varepsilon^{3/2}\). Choosing it changes the solution.

The [short-wavelength test](HJ-ultraviolet.md) distinguishes a boundary parameter common to every mode from data that vary with frequency. A finite limit of \(Y(z)/z\) on the full positive half-line forces a common parameter to be \(i\) or \(-i\). Along a spectrum of modes with independent data even a fixed limiting sign allows infinitely many choices. These statements concern the reduced Hessian, without selecting a quantum state of the full interacting field.
