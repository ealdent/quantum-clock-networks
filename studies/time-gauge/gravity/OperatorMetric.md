# Operator-valued metrics in first-order embedding constraints

What has to hold if two nearby choices of a spatial slice are to describe the same physical clock? In this construction an embedding \(A\) assigns a spacetime event to each \(x\in\mathbb R^3\) in the covering coordinates of a marked torus. A lapse \(N\) moves it along its future normal and a shift \(B\) along its tangents. The result proved below is a restriction on **one representation**. The clock and all the metric events being compared act on one identified Hilbert space.

## What an actual solution of the embedding constraints gives

Start with a smooth reference spacetime. For a finite set \(S\) of observed labels, keep germs of smooth surfaces with spacelike first jets near \(S\). The set can be chosen arbitrarily and can contain any proposed pair of probes. We impose no global injectivity requirement on those germs. On the common linear space of tests [`SliceTest`](SliceTest.lean) define
\[
 V_{N,B}(A)=N n(j^1 A)+dA(B),\qquad
 L[N,B]=-ih\,\partial_{V_{N,B}}. \tag{1}
\]
Tests are smooth along smooth families of surfaces, with first derivatives depending only on velocity germs. Their derivatives are tests again. The local [normal variation](SliceNormal.md) and [mixed derivatives](SliceMixed.md) give the following identity on this domain, before imposing constraints on states. With \(Q_A\) the inverse induced spatial metric,
\[
 [L[N,B],L[M,C]]=ih L\big[dM(B)-dN(C),
    dC(B)-dB(C)+Q_A(N\,dM-M\,dN)\big]. \tag{2}
\]
Here the generator on the right uses a field-dependent vector. Its index raising is evaluated at the current surface. [`hypersurface`](SliceHypersurface.lean) includes all smooth lapse and shift germs. It gives the commutator of linear operators on test sections. No kinematic integration measure on surfaces, self-adjoint extension of these constraints or group integration is assumed or obtained.

For \(h\ne0\), lapses and shifts span the regular velocities. The simultaneous kernel consists exactly of sections constant along the connected components defined by chains of smooth regular curves. Evaluation at one good surface factors through a [quotient linearly equivalent to the fiber](SlicePhysical.lean). This supplies the physical inner product on that component by transport.

A unitary transport \(U(0,T(A))\) dresses the domain, generators and solutions. The exact [product rule and constraint equation](SliceDressed.md) hold even when the prescribed bounded Hamiltonian is only norm continuous in the reading. For \(T(A)=A^0(x)\) and a [vacuum segment](SliceEinstein.md), [`Einstein.recover`](SliceRecover.lean) extends **each** neutral input at \(h>0\) to a joint solution. Every such solution with that input restricts on the horizontal slices to the same `packetState` on the whole window. This explains why closure and evaluation alone do not select Einstein dynamics. The reduced propagation was supplied to the dressing. The reference normal is scalar on the quantum fiber.

## Testing a genuinely operator-valued normal

Allow the normal components to be operators. At one surface \(A_0\), take two distinct torus labels and the test
\[
 \Phi(A)=(A^\mu(x)-A_0^\mu(x))(A^\nu(y)-A_0^\nu(y))v.
\]
The only required product rules say that commutation of the lapse generator with each scalar coordinate multiplier acts by the corresponding \(-ih\,N(x)n^\mu_A(x)\), with the same normal for every tested lapse. The exact value of the mixed test is
\[
 ([L[N,0],L[M,0]]\Phi)(A_0)=
 -h^2\big(N(x)M(y)-M(x)N(y)\big)
 [n^\mu_{A_0}(x),n^\nu_{A_0}(y)]v . \tag{3}
\]
The right side of (2) kills this test at its center, as does any comparison operator with vanishing mixed second commutator. Order-zero additions preserve the test. The unit lapse and its six comparisons with \(2+\sin x^i,2+\cos x^i\) separate **every** distinct pair. See [`section_seven`](SliceSymbol.md). The [reference realization](SliceReference.lean) implements the tests with actual generators.

For a graph \(A(z)=(F(z),z)\), write \(p=dF_x\), \(k=(1,-p)\), \(\beta_x=k_\mu n^\mu_A(x)\). Suppose a symmetric inverse metric \(G\) depends on the event and satisfies
\[
                  \beta_x^2=-G_{(F(x),x)}(k,k). \tag{4}
\]
The normals may still depend on the whole graph. The [graph construction](SliceCone.md) varies the two slopes independently while keeping both events fixed. Commutation passes to the squares. [Polarization](SliceTilt.md) gives
\[
  [G^{\mu\nu}_{(t,x)},G^{\rho\sigma}_{(s,y)}]=0 \tag{5}
\]
for every index pair wherever this graph construction applies. The [two-point test](SlicePair.md) also works using just the two conormal multipliers. Two-sided block inversion transfers (5) to the covariant components. No coincident-point limit enters (5).

This chain uses bounded event operators, a common frame of comparison and the stated product rules. A field defined only after spatial smearing may lack (4) as a pointwise identity. Closure on solutions alone gives no test of (3). The conclusions below about energy also require a relation between a **fixed physical observable** and the event fields.

## Relation to prior work

[Bojowald, Duque and Shah](https://arxiv.org/abs/2410.18807) analyze off-shell hypersurface deformations with phase-space dependence. The reference calculation here varies the embedding and retains the induced metric dependence in (2). [Höhn, Russo and Smith](https://arxiv.org/abs/2308.12912) study states conditional on quantum hypersurfaces. Here evaluation takes place on an explicitly specified test domain. [Torre and Varadarajan](https://arxiv.org/abs/hep-th/9811222) show why implementing generic changes of Cauchy surface unitarily in a single free-field Fock representation above two spacetime dimensions is a substantive additional demand. [Varadarajan](https://arxiv.org/abs/gr-qc/0607068) also gives an approach using finite gauge transformations. Neither the test-domain identity nor the one-reading dressing implements generic field evolution in that Fock representation. These results motivate the distinctions made here. They are external context, independent of the Lean proofs.
