# From strongly continuous unitary orbits to a self-adjoint energy

`SliceStoneBase` defines `ADM.Slice.GroupLaw U` by joint strong continuity, identity at zero, the additive group law and preservation of the complex inner product. No operator-norm continuity or bounded generator is required.

Under the separate hypothesis `hd` that the differentiable vectors at zero are dense, `hu.stone hd` gives a `Hamiltonian E` in the sense of `SliceGraphBase`. The explicit choice `hu.hamiltonian hd` has domain
\[
D=\{x : s\mapsto U_s x\text{ is strongly differentiable at }0\},\qquad
Hx=i\left.\frac{d}{ds}U_sx\right|_{s=0}.
\]
`hu.hamiltonian_deriv hd x t` gives \(\frac{d}{dt}U_t x=-iU_tHx\) at every real time. `GroupLaw.invariant` proves domain invariance and transport of the energy. Differentiating the constant inner product of two orbits proves symmetry.

For maximality, suppose \(\langle Hu,x\rangle=\langle u,y\rangle\) for every \(u\in D\). Here the inner product is linear in its second argument. Differentiate \(\langle U_{-s}u,x\rangle\) at the test vector and use domain invariance. This gives the derivative \(\langle u,-iU_s y\rangle\). The vector \(s\mapsto-iU_sy\) is continuous. Subtracting its integrated primitive gives constant scalar pairings with every \(u\in D\). Density then gives the strong identity
\[
 U_t x=x+\int_0^t -i U_s y\,ds.
\]
The fundamental theorem of calculus now places \(x\) in \(D\) with \(Hx=y\). `SliceStoneWeak` formalizes this argument. `GroupLaw.graph_iff` in `SliceStone` also identifies the graph of any self-adjoint generator satisfying this derivative rule at zero, so there is no choice of a different self-adjoint domain for the same group.

This direction of the unitary group theorem uses density as an explicit premise. Construction of a unitary group from an arbitrary self-adjoint operator would require a different argument.
