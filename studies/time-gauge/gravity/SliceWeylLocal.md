# A causal test for the quantum gravitational wave

We have two different gravitational readings in this branch. The [marked spatial metric](SliceRod.md) uses a preferred slicing, transverse reconstruction and a global reference. The following test uses the **first variation of the Weyl tensor**. In the free radiative sector on a spatially periodic de Sitter background the latter passes a finite-propagation test and has a strictly nonzero unequal-time response.

The assumptions matter. We keep the torus mark, a fixed background and the quadratic gravitational Hamiltonian. There is no additional matter field. The two-polarization radiative Fock space still carries translations. Testing an ordered product on translation-neutral states retains intermediate states carrying momentum.

## Statement

Import [SliceWeylLocal](SliceWeylLocal.lean), namespace `ADM.Slice.Tidal`. Let \(H=-c/4\), \(\Lambda=3H^2\), \(a(t)=e^{Ht}\) and \(\dot\eta=1/a\). The two coordinates \(r,t\) are background proper times. The torus has period \(2\pi\) in each marked direction. Write
\[
 d(x,y)=\max_j|\sin((x_j-y_j)/2)|.
\]
For \(0<\delta,\epsilon\le 1\), take two [nonnegative continuous spatial probes](SliceWeylProbe.md) of normalized integral one, supported at half-chord radii \(\delta,\epsilon\). Any profiles satisfying the stated spectral and support conditions also work. Let \(U,V\) each be any component \(E_{ij}\) or \(B_{ij}\) of the linearized Weyl tensor in a background orthonormal tetrad. The [fields](SliceWeylTetrad.lean) are symmetric operators on the same dense invariant finite-particle domain, including vectors with unbounded spatial frequency.


* `spacelike` proves
\[
 d(x,y)>\delta+\epsilon+\tfrac12|\eta(t)-\eta(r)|
 \ \Longrightarrow\ [U_p(r,x),V_q(t,y)]=0 .
\]
This criterion is sufficient. It uses the maximum of three projected distances and proves no converse, boundary statement or exact characterization of every causally disjoint pair.
* `timelike` proves for every \(r,x\), component \(U\) and \(\hbar>0\),
\[
 [U_p(r,x),U_q(t,x)]\ne 0
 \quad\text{for all sufficiently close }t\ne r.
\]
These are finite-width probes with overlapping spatial support. This does **not** establish a tail of the pointwise massless Green function inside the light cone.

## From Einstein variation to operators

1. The [mode calculation](SliceWeylMode.md) differentiates the spacetime metric, checks the linearized vacuum equations and calculates the gauge-invariant linearized curvature. The transverse-traceless (TT) plane comes from the moving ADM Hamiltonian. Its canonical area determines the normalization. The homogeneous shear has a momentum-only electric part and zero magnetic part. Its bracket vanishes separately. The radiative field excludes the homogeneous slots.
2. For signed \(k\ne0\), set \(\omega=|k|\), \(A=A_{kd}\) for either polarization \(d\) with \(A:A=2\), and \(J_k v=k\times v\). The [creation coefficient](SliceWeylModePacket.lean) used in `tensor` is
\[
 \frac{\sqrt{\hbar}}{2a(t)^3}\,\widehat p(k)
 \sqrt{\omega^3/2}\ e^{i(\omega\eta(t)-k\cdot x)}
 \begin{cases} A_{ij}&E_{ij},\\(J_k A)_{ij}/\omega&B_{ij}.\end{cases}
\]
Here \(\widehat p(k)=\prod_j p.a(k_j)\) is the actual Fourier transform of one spatial probe. The annihilation coefficient is its complex conjugate including the polarization and phase.

3. [`packet_sum`](SliceWeylPacket.lean) proves square summability. [`tidal_ccr`](SliceWeylLocal.lean) gives the operator commutator as a scalar times the identity. Set \(\tau=\eta(t)-\eta(r)\), \(z=x-y\). Strip off the factor \(\hbar/(4a(r)^3a(t)^3)\). Each term of the remaining sum over \(k\) includes \(\widehat p(k)\widehat q(k)e^{ik\cdot z}\). The other factors, with tensor pairs understood, are
\[
 \begin{array}{ll}
 EE,\ BB & 2i\,\omega^4\Pi_k\,\sin(\omega\tau)/\omega,\\
 BE & 2\,\omega^2 J_k\Pi_k\,\cos(\omega\tau).
 \end{array}
\]
For \(EB\) exchange the tensor pairs in \(BE\). The cubic factor is odd, so the mixed sum is imaginary. These are the [opposite-frequency identities](SliceWeylKernel.lean), using the [actual polarization sum](SliceWeylProjector.md). Both expressions vanish at \(k=0\), with \(\sin(\omega\tau)/\omega\) extended by \(\tau\).
4. The TT projector \(\Pi_k\) contains inverse powers of frequency. Every denominator cancels in these curvature combinations, leaving homogeneous polynomials of degrees four and three. The probe convolution has support radius at most \(\delta+\epsilon\). [Absolute summability through four derivatives](SliceWeylSmear.md) lets us apply [finite propagation](SliceWeylScalar.md) to every monomial in the [two scalar kernels](SliceWeylCone.lean). This step uses the full uncut Fourier series.

5. At \(z=0\) and equal components the normalized commutator is \(2i S(\tau)\). [`gradient_pos` and `osc_diff`](SliceWeylResponse.lean) give
\[
 S(0)=0,\quad S'(0)\ge p.a(1)q.a(1)/2>0.
\]
A unit lattice vector perpendicular to both component indices supplies the lower bound in [`witness`](SliceWeylWitness.lean). All other terms in this derivative are nonnegative. The fourth moment controls differentiation. The inequality persists as a lower bound \(S(\tau)/\tau>p.a(1)q.a(1)/4\) on a punctured neighborhood of zero.

## Limits of the result

The [Fock construction](SliceWeylFock.md) has positive free energy and unit gap in conformal coordinates. Its occupation labels agree with those of the wave part of the reduced theory. [`vacuum_leaves`](SliceWeylWitness.lean) and [`neutral_matrix_zero`](SliceWeylFockNeutral.lean) make the missing step precise. Every single radiative reading above takes the vacuum out of the translation-invariant sector. Inserting a neutral projection between the fields erases the signal. The unprojected commutator, being scalar, survives as a matrix element between neutral external vectors. Individual gauge-invariant detectors need a physical spatial reference.

The [TT Green function calculation by Chu and Liu](https://arxiv.org/abs/1902.03294) concerns sourced perturbations and the distinction between projected metric and local curvature. [Higuchi](https://arxiv.org/abs/1204.1684) compares gauge-invariant two-point functions with Weyl correlators in Minkowski space and the de Sitter Poincaré patch. Neither external result is used as a Lean premise. Here we test a periodic vacuum, the operator commutator and its domain. The nonlinear Einstein evolution and the action of arbitrary normal deformations remain separate problems.
