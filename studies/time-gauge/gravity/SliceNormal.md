# Normal variation on a spacelike immersion patch

Import `SliceNormal`. In `ADM.Slice` let `f : Frame` and `hz : z ∈ f.dom`. Write \(z=(p,E)\), \(n=f.n(z)\), \(g=f.g(p)\), and let \(\sharp\) denote `f.up z` for the induced spatial metric. All assertions are local to this jet patch.

`Frame.split` decomposes every event vector into a multiple of \(n\) and a tangent vector. The map \((r,u)\mapsto rn+Eu\) is injective because pairing against the normal recovers \(-r\) and the spatial block is positive definite. In four dimensions the map is then surjective. `Frame.pair_ext` proves that normal and tangent pairings separate vectors. `Frame.split_formula` gives the coefficients explicitly,
\[
 v=-g(v,n)n+E\big(g(v,E\,\cdot)^\sharp\big).
\]

For any spatial differential variation \(D\), the line \((p,E+tD)\) remains in the patch for small \(t\). The event \(p\) is fixed, so the spacetime metric is constant along this line. Differentiating the unit and orthogonality equations gives `Frame.dn_unit` and `Frame.dn_orth`,
\[
 g(\dot n,n)=0,\qquad g(\dot n,Ex)=-g(n,Dx).
\]
Consequently `Frame.dn_vertical` proves
\[
 d n_z(0,D)=E\big((-g(n,D\,\cdot))^\sharp\big).
\]
`Frame.dn_reparam f hz A` gives zero for \(D=E\circ A\). `Frame.dn_tilt f hz l` gives \(E(l^\sharp)\) for \(Dx=l(x)n\), since \(g(n,n)=-1\).

These identities concern the geometry of the varying tangent space. They require the smooth unit normal and raising map supplied by the frame. They impose no field equation or global slicing, and do not compute derivatives that move the event.
