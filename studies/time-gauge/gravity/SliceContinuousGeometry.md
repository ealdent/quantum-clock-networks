# A common tilt for a compact family of geometries

Import `SliceContinuousGeometry`. Results are in ADM.Slice.ContinuousMeter.

## Uniformity and geometry

Fix a common jet \(z\), a shared oriented unit normal \(e\), a covector \(l\), and a compact topological index space \(\Omega\). The proof assumes continuity in the index only of
\[
m(\omega)=l\big((F_\omega).\mathrm{up}(z)l\big).
\]
The frame axioms imply nonnegativity, and strict positivity when \(l\ne0\). The geometric patch must admit a common interval of tilts. The theorem common_patch_open derives this from joint openness of the admissible set in \(\Omega\times\mathrm{Jet}\) by compactness. Separate openness of each fiber alone would allow radii tending to zero. The theorem tilts_of_window accepts the directional window directly.

Every sufficiently small positive \(t\) works with a common lower bound \(1/2\). The theorem exists_tilt selects one. For the tilted jet \(Z=(z_1,z_2+t\,e\otimes l)\), Tilt.Realizes.speed, .ratio, and .raised give
\[
f_\omega=\sqrt{1-t^2m_\omega}\in[1/2,1],\qquad
\mathrm{ratio}(F_\xi,F_\eta,Z)=f_\eta/f_\xi,\qquad
w_\xi=l\big((F_\xi).\mathrm{up}(Z)l\big)=m_\xi/f_\xi^2.
\]
The sign follows from nonvanishing along the entire admissible segment and continuity in tilt for each frame. The second symbol is \(g=-t^2w/f=(f^2-1)/f^3\). All four symbols are continuous.

## Ordered physical test

Given one base index, Tilt.Realizes.reading supplies a single ambient linear covector \(\mu\) with \(\mu\circ Z_2=l\). It reads the actual normal derivative \(\mathrm{d}n_\xi(Z)[0,n_\eta(Z)\otimes l]\) as \(f_\eta w_\xi/f_\xi\), and the raised term as \(w_\xi\). Therefore \(t^2\) times mixed minus raised is precisely
\[
(fg)_\xi-f_\eta g_\xi.
\]
Tilt.Realizes.directed_continuous proves joint continuity of this directional test row even without continuity of the full geometry in the label.

For arbitrary samples \(\sigma:\iota\to\Omega\), arbitrary finite operator weights \(P_i\) summing to the identity and any test vector \(v\), Tilt.Realizes.residual identifies the three actual affine probe residuals \(R_k(v)\) of the sampled hypersurface commutator by
\[
t^2\sum_{k=1}^3 l(e_k)R_k(v)
=h^2\big(D_\sigma(fg)-D_\sigma(f)D_\sigma(g)\big)v,\quad
D_\sigma(u)=\sum_i u(\sigma i)P_i.
\]
The proof preserves the order and needs no pairwise commutation or projectivity. The theorem finiteDefect_zero gives the exact consequence for nonzero \(h\), while readout_residual specializes to a finitely represented Readout. This tests a directional combination at one tilted jet. It does not assert full closure on all surfaces or existence of a continuous family of quantum constraint generators.
