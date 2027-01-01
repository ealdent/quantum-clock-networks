# Which metric readings can enter a continuum of deformation generators?

**Six surface tests characterize sharpness of the spatial geometry at a shared normal.** A single tilt per direction suffices. Each test is an operator identity on the whole quantum fiber. The label space can be continuous, and the individual measurements need not commute. In [one family of exact vacuum solutions](SliceContinuousEinstein.md) even one of these tests distinguishes the entire marked family.

This is a restriction on how a clock measurement may enter the dynamics. A detector can have ideal statistics for reading time and still give the wrong commutator when its effects are used as the coefficients of the normal deformations. Even a perfectly sharp measurement may have a broad probability distribution in a particular quantum state.

## What the theorem assumes

Let \(\Omega\) be compact and let the device be a bounded positive unital real-linear map \(D:C(\Omega,\mathbb R)\to\mathcal B(E)_{\rm sa}\), for a complex Hilbert space \(E\). Define
\[
 \Delta(f,g)=D(fg)-D(f)D(g), \qquad V(f)=\Delta(f,f).
\]
Sharpness of \(f\) means \(V(f)=0\). The Lean [multiplication lemma](SliceContinuousMeter.lean) proves
\(\|\Delta(f,g)\|^2\le\|g\|_\infty^2\|V(f)\|\).
Thus a sharp reading multiplies correctly against every continuous reading and commutes with its operator. A second-moment condition of this kind is familiar in the characterization of spectral measures. See [Pietrzycki and Stochel](https://arxiv.org/abs/2103.09964). The input from the deformations below is an ordered *mixed* moment of two different functions.

Each label gives a smooth spacetime frame \(F_\xi\) on its open domain of spacelike first jets \(z=(y,J)\). The common patch is open. The oriented unit normal and its first jet derivative are jointly continuous in label and jet on that patch. At the launch jet, all normals are the same vector \(e\). The proof of [uniform differentiation](SliceContinuousUniform.lean) works in the sup norm on \(C(\Omega,\mathbb R)\). The normal derivative also supplies continuity of the spatial reading, so there is no extra uniformity assumption about raising indices.

The [generator rules](SliceContinuousActsBase.lean) concern actual endomorphisms \(K,L,R\) on one invariant complex linear space of sections of the embeddings. \(K\) is the unit lapse, \(L\) the linear lapse \(\ell(x)\) vanishing at the spatial origin, and \(R\) the raised bracket using each geometry's own inverse metric. Whenever a section's directional derivatives along the specified deformations are \(p(\xi)v\), their average is \(D(p)v\). The factors for \(K,L,R\) are \(-i\hbar,-i\hbar,\hbar^2\). A further term \(B(A)\Psi(A)\) is allowed for \(K\), with arbitrary surface dependence. For \(L\) its lapse at the site is zero. The common domain must include the centered sections
\[
 \Phi_{y,\mu,v}(A)=\mu(A(0)-y)\,v.
\]
No rule is needed for derivatives which do not factor this way. All uses below have genuine two-sided directional derivatives in the norm of \(E\).

## Why one nonzero tilt works

At fixed event \(y\), change \(J\) to \(J_t=J+t\,e\ell\). Choose \(t>0\) small enough to stay in the patch along the segment. Write
\[
 m(\xi)=\ell(q_\xi^{-1}\ell),\quad f=\sqrt{1-t^2m},\quad
 w=m/f^2,\quad u=w/f,\quad g=-t^2u=(f^2-1)/f^3 .
\]
The [geometry proof](SliceContinuousGeometry.md) gives \(a\le f\le1\) for \(a=1/2\) and all sufficiently small tilts. Choose a single ambient covector satisfying \(\mu J_t=\ell\). This choice and the tilt can be made before choosing a meter or input vector.

Evaluate \(T_t(v)=([K,L]-R)\Phi_{y,\mu,v}\) at the affine surface with that jet. The linear lapse keeps the event fixed. Consequently \(L\Phi=0\) in the patch and the zeroth-order correction to \(K\Phi\) vanishes all along the line used to compute \(LK\Phi\). The derivative of the inner normal at label \(\xi\) along the deformation at label \(\eta\), contracted with \(\mu\), is \(f(\eta)u(\xi)\). The uniform derivative justifies applying \(D\) to this variation of the inner reading. The [reverse product](SliceContinuousActsBracket.lean) gives \(-\hbar^2D(f)D(u)v\), while \(R\Phi=\hbar^2D(w)v\). Hence [`Acts.tilt`](SliceContinuousActsTilt.lean) proves
\[
                   t^2 T_t(v)=\hbar^2\Delta(f,g)v .
\]
Swapping the two operators would require separate justification. The same scaled error is the operator-norm limit of the [finite-sample tests](SliceContinuousApprox.md), by `Setting.finite_limit`.

## How much uncertainty can a small error hide?

For \(A=D(f)\) let \(H(k)=D(f^2 k)-A D(fk)-D(fk)A+A D(k) A\). The [weighted form argument](SliceContinuousWeighted.md) proves positivity for \(k\ge0\). With \(p=1/f\) the [exact identity](SliceContinuousCubic.lean) is
\[
 H(p^3-p)A^2+H(p^2)A+H(p)=\Delta(f,g)A^3.
\]
Every weight is nonnegative. The products need not be positive. [Order reflection for the Lyapunov equation](SliceContinuousDominance.md) controls the last term by \(\|\Delta(f,g)\|/a\). Since \(p\ge1\), this also bounds \(\|V(f)\|\). The square estimate \(\|V(f^2)\|\le4\|f\|_\infty^2\|V(f)\|\) and \(f^2=1-t^2m\) give
\[
 a t^4\|V(m)\|\le4\|\Delta(f,g)\|.
\]
For \(\hbar\ne0\), \(a=1/2\), if \(\|T_t(v)\|\le\hbar^2\delta\|v\|\) for every \(v\), [`Setting.bound`](SliceContinuousActsSetting.lean) yields
\[
                 \|V(m)\|\le 8\delta/t^2 .
\]
The constant is independent of Hilbert dimension and label cardinality. Nearly horizontal tilts give a weak test. The bound controls intrinsic measurement noise in this directional reading. It does not round a continuum of effects to projections in operator norm.

## Exact consequences and examples

* [`Acts.exact_iff`](SliceContinuousActsExact.lean) proves \(T_t=0\) exactly when \(m\) is sharp. For the reverse implication, \(f\) is a continuous function of \(m\) and belongs to the same [closed sharp algebra](SliceContinuousAlgebra.md). A separate [one-pair theorem](SliceContinuousMonotone.lean) uses [localization](SliceContinuousPartition.md) to handle a wider class of strongly monotone readings, with a weaker general error estimate.
* Use the six \(\ell=e^i+e^j\) for \(i\le j\). By [`six_tests_geometry`](SliceContinuousActsSix.lean), all six tests vanish exactly when every continuous function of the marked spatial metric is sharp. If the spatial metric separates labels, \(D\) is a unital algebra representation. If it leaves labels indistinguishable, the proof constrains only the functions constant on each such fiber. Several events can together separate the labels.
* [`EinsteinBand.separating`](SliceContinuousEinstein.lean) gives a one-direction example for a continuum of marked de Sitter torus shapes. [The realization proofs](SliceContinuousRealization.md) supply both finite mixtures and genuine multiplication operators on a direct integral, including a shear signal with a spectral interval. A fixed finite sample cannot reproduce every continuous function of that signal. The two constructions serve different purposes.
* Exact closure of a full common-domain constraint algebra with these rules implies the centered tests. Their converse here is about the selected probes. [The finite classification](SliceLaunch.md) uses more hypotheses and obtains a full converse. The continuum construction still starts with specified frame histories. Neither result derives an unrestricted quantum Hamiltonian of the metric.
