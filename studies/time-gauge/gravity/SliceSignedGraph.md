# Signed tilted planes from the actual frame family

All theorems are in `ADM.Slice.Signed`. Import `SliceSignedGraph`. The dependencies introduced here are `SliceSignedGraphBase`, `SliceSignedGraphGram`, `SliceSignedGraphValues`, and `SliceSignedGraphRows`, in that order.

Fix a compact parameter space, a `SmoothFamily F`, a common jet \(z\), a reference label \(\xi_0\), and an injective linear choice \(i\) of two spatial covectors. Write \((e,\pi,\alpha)\) for the reference normal, spatial projection, and dual time form at that jet. The reference determines the coordinates. There is **no common time-orientation assumption**. The normal for each frame stays transverse at the initial jet, so its signed coefficient is nonzero.

The construction `graph H hz ξ₀ i hi` has coefficients given by `graph_r`, `graph_c`, `graph_M`,
\[
 r_\xi=\alpha(n_\xi),\qquad
 c_\xi(v)=i(v)(\pi n_\xi)/r_\xi,\qquad
 M_\xi(v,w)=i(v)(\mathrm{up}_\xi i(w))/r_\xi^2.
\]
Joint continuity of the normal and its derivative supplies the continuous spatial inverse metric entries. Positive definiteness follows by injectivity of \(i\) and spatial positivity.

At \(Z_x=(z_1,z_2+e\otimes i(x))\), put \(\beta_x=\alpha-i(x)\circ\pi\). For all sufficiently small \(x\) at once, `graph_rows` gives a common admissible jet, the signed speed \(d_\xi(x)=\beta_x(n_\xi(Z_x))=r_\xi\sqrt{Q_\xi(x)}\), and
\[
 H_\xi(x,v,w)=i(v)(\mathrm{up}_{\xi,Z_x}i(w)).
\]
The sign follows from compactness and strict positivity of \(d_\xi(x)r_\xi\) at the origin. The mixed entries follow by computing the same inverse spacetime pairing in both frames of tangent and normal coordinates at the fixed event. `mixed_speed` and `mixed_pair` allow arbitrary covectors independent of the tilt. `GraphRows.exists_rows` supplies continuous \(Y=H/d\) and \(W=H\).

For the actual centered probe, use lapse covector \(i(w)\) and test covector \(i(v)\circ\pi\). The normal derivative in `GraphRows.mixed` factors as \(d_\eta Y_\xi\). The raised term in `GraphRows.right` is \(d_\xi Y_\xi=W_\xi\). The residual on a vector \(u\) is therefore
\[
 -\hbar^2\big[D(W)-D(d)D(Y)\big]u.
\]
`GraphRows.vanish_iff` proves equivalence at nonzero \(\hbar\), with exactly this operator ordering. No operator commutativity enters that equivalence.

`graph_law H hz ξ₀ i hi α hh m hfac htest` yields the plane law for the scalar mean \(m\). The hypotheses are the continuum generator evaluation rules `Acts`, vanishing centered tests, and transfer of the displayed operator equality to the scalar mean for the first factor in `Endpoint.normalFamily F`. `graph_law_near` uses only tests near the original jet, and `graph_law_on` only the plane probes above. The scalar transfer hypothesis is separate from the geometry. These results supply the hypotheses for the two-direction determinant argument and make no global time-orientation or quantization claim.
