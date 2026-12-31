# Unitary transport over reference embeddings

Import `SliceDressed` and open `ADM.Slice.Dressed`. The inputs are a reference frame
`f`, finite marked set `S`, a complex Hilbert space `E`, a norm-continuous path
`A : Quantum.TorusUnitary.Path E` of bounded self-adjoint Hamiltonians, a scalar reading
`T : Surface → ℝ` and a nonzero real `h`. The physical choice is `h > 0`.

## One common domain

Write \(U(r,t)=A.U\,h^{-1}\,r\,t\), advancing from \(r\) to \(t\).
`SliceDressedBase` acts on functions of the embedding by
\[
 (D\Phi)(R)=U(0,T(R))\Phi(R),\qquad (D^{-1}\Psi)(R)=U(T(R),0)\Psi(R).
\]
`space A h T f S` is the image of `domain f S E` under this linear equivalence.
`dress A h T f S` is its restriction and `gen A h T hu` is the conjugate of
`generator E h hu`. This gives endomorphisms on actual functions on surfaces.
The extension vanishes away from `Good`. The proof never differentiates the
Hamiltonian or assumes that \(D\) preserves the original smooth tests.

`hypersurface` transports the full off-shell commutator, including the inverse
induced metric evaluated at the current surface in `Direction.compose`.
`stable` and `mult_dress` transport all stable scalar multipliers.
`exact_symbol`, `first_order` and `rule` prove the original coordinate product
rule and the two-point lapse-normal rules for these same generators. In particular
the normal coefficients are still the reference normal times the identity.

## Local equation

For any dressed test section and any good embedding, let
\(\tau=\frac{d}{dz}T(R+zU(R))|_{z=0}\), whenever this derivative exists.
`SliceDressedDeriv` proves existence of the corresponding strong derivative
of the section, including a version for arbitrary regular plots.
`gen_formula` in `SliceDressedEquation` gives
\[
 (G_U\Psi)(R)=-ih\,\partial_{U(R)}\Psi(R)
                +\tau H(T(R))\Psi(R).
\]
Indeed \(U'(0,t)=(-i/h)H(t)U(0,t)\) for differentiation in the second slot.
The Hamiltonian term cancels the derivative of the propagator. This also
explains why two successive constrained derivatives are defined even if
two ordinary derivatives of \(U\) fail to exist.

For `event x R = (R x).1` the coefficient is exactly \((U(R)(x))_0\).
`gen_event` and `event_iff` identify the joint kernel with the zero differential
equation at every good surface and in every regular direction. When `x ∈ S`,
`Solves.event_derivative` applies to every admitted plot. No monotonicity of
the time reading is needed.

## Finite transport and scope

For any scalar reading, `transport_iff` proves that a section of the transported
domain solves all the dressed constraints exactly when
\[
 \Psi(R)=U(T(R_0),T(R))\Psi(R_0)
\]
for every pair of embeddings connected by the regular steps of `SliceKernel`.
`SliceDressedTransport` supplies `Solves.transport`, `Solves.unique_on` and
`Solves.inner`, so the fiber inner product is independent of the chosen
representative surface on a component. The linear map `initial A h T f S R₀`
realizes every datum at \(R_0\) by that same formula on all surfaces.
`initial_solves`, `initial_apply`, `initial_at` and `onto` verify this directly.
Uniqueness concerns only the chosen component.

The frame, reading and Hamiltonian path are supplied independently. Unitary
conjugation proves compatibility with the reference embedding algebra for any
such path. It does not select the Hamiltonian, turn the scalar reference metric
into a fluctuating observable, or identify it with a dynamical ADM metric.
Constant functions in the original domain give transported solution sections.
Literal constant functions need not be in the transported domain.
