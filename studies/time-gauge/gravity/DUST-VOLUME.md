# The obstruction from spatial volume

The uniform dust evolution admits positive Hilbert completions. A
natural geometric test fails on the same initial data. No faithful
positive inner product on the spatial kernel can make both the
unit-lapse Hamiltonian \(H\) and ordinary multiplication by total volume
\(V\) symmetric on that kernel. This conclusion requires no bound on
either operator.

## A calculation entirely on the spatial kernel

Let \(e\) be the constant polynomial wave and \(x_n=V^n e\). Spatial
volume commutes with each prescribed shift, so these vectors all
belong to the kernel. They are nonzero since the volume is positive on
every configuration. The potential commutes with multiplication. The
kinetic commutators in the chosen ordering give
\[
 [H,V]e=0,\qquad [[H,V],V]=\tfrac34 V,\qquad
 [H,V]x_n=\tfrac{3n}{4}x_n .
\]
These identities hold for every interaction and cosmological constant.
See `DustVolumeAlgebra.lean`.

Write \(J\) for any linear realization of the kernel in an inner product
space. If both operators are symmetric, their commutator is skew on
the common domain. Testing with \(e,x_2\) forces
\(\langle Je,Jx_2\rangle=0\). Symmetry of \(V\) then gives
\(\|Jx_1\|^2=0\). This contradicts faithfulness and uses no extension
of \(J\) to the ambient space of waves.

With only \(H\) symmetric, put
\[
 \Delta(x,y)=\langle JVx,Jy\rangle-\langle Jx,JVy\rangle .
\]
`volume_three_tests` bounds the largest absolute error on the pairs
\((e,x_1),(e,Hx_2),(He,x_2)\) from below by
\(3\|Jx_1\|^2/7\). The single-pair test `volume_defect` gives
\[
 \operatorname{Re}\Delta(x_n,Hx_n)=\tfrac{3n}{4}\|Jx_n\|^2 .
\]
If \(J\) is faithful and \(H\) is bounded, this error has no uniform
bound by a constant times the product of the two argument norms.
This is `volume_defect_unbounded` in `DustVolumeSymmetry.lean`.

## The norm test is independent of symmetry

Use any faithful realization in a normed space in which \(H\) is bounded
by \(a\). For any proposed nonnegative volume bound \(b\), take
\(n\) with \(3n/4>2ab\). At least one of \(x_n,Hx_n\) must violate the
bound, since otherwise the triangle inequality would bound the
commutator on \(x_n\) by \(2ab\|Jx_n\|\). This is `volume_large_pair`.

`DustTowerVolume.lean` transports multiplication to the actual dense
polynomial core of every tower representation for the reduced
Hamiltonian. In the namespace `ADM.Quantum.Dust`, apply
`tower_volume_obstruction (decomposition u Λ) B` for the full spatial
representation on the chosen band. The resulting linear operator is
unbounded and fails symmetry already on the core. A symmetric extension agreeing there is
therefore impossible. This tests the specified volume multiplier and
Hamiltonian ordering. It leaves open alternative geometric observables
and changes of the quantization or common domain.
