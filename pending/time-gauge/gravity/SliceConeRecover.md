# Reconstructing a spacetime metric from directional readings

The lemmas in `ADM.Slice.Cone` apply at a single spacelike jet \(z\) in the intersection of two frame domains. Let \(J=z.2\) be the spatial differential. A direction \(\ell\) is a spatial covector, and the scalar reading is \(Q(\ell)=\ell(\ell^\sharp)\), computed with the induced inverse metric.

* `SliceConeRecoverBase` proves `up_symm` from the metric symmetry and the frame's raising law. Polarization of \(Q(\ell+m)\) recovers the raised covector map. `mixed` gives \(g(a n + J\ell^\sharp,b n + Ju)=-ab+\ell(u)\). These decompositions span the full tangent space. Thus `recover_normal` proves that equality of the chosen normals and of all nonzero directional readings implies equality of the two ambient metrics at the event. `recover` accepts a common horizontal normal \((r,0)\).
* `SliceConeRecover` supplies `normal q b ht x` and `pos q b t x`. At every horizontal point of a launch with \(|t|\leq T\), the normal equals \((1/|N(t,x)|,0)\). The same formula holds by `normal_pure` whenever the particular slice of a general segment is homogeneous. The lapse stays nonzero by gauge orientation.
* `SliceConeRecoverSix` refines the test family to the six fixed covectors \(e_i+e_j\) with \(i\leq j\). The diagonal directions give twice each coordinate covector. `recover_six` proves sufficiency and `detect_six` gives a nonzero distinguishing direction when the metrics differ and the normal agrees.

The normal is separate data. The directional measurements alone determine only the spatial inverse metric at the jet. The argument asserts equality at the marked event and does not compare unmarked geometries.
