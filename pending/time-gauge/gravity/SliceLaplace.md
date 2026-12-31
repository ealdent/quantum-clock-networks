# The positive-frequency survival amplitude

Import `SliceLaplace`. All theorems are in `ADM.Slice.Hardy`. For \(x\) in the strong generator domain, define
\[
 \rho_x(r)=|\widehat{Jx}(r)|^2,\qquad L_x(z)=\int_{\mathbb R}e^{-zr}\rho_x(r)\,dr.
\]
Here \(J\) is the Hardy embedding. The statements concern \(\mathrm{Re}\,z\ge 0\). No negative-real-part extension is assumed.

* `spectralMass_integral` and `spectralMass_energy` identify the total mass with \(\|x\|^2\) and the first moment with \(E_x=\mathrm{Re}\langle x,Hx\rangle\).
* `laplace_diff x` proves holomorphicity on the open right half-plane and continuity on its closure. Positive-frequency support gives the simultaneous majorants \(\rho_x\) for the integrand and \(r\rho_x\) for its derivative almost everywhere. `laplace_norm x hn hz` gives \(|L_x(z)|\le 1\) for a unit vector.
* `laplace_boundary x t` gives \(L_x(it)=\langle x,U_t x\rangle\), with the time evolution in the second argument. Its sign follows from the Fourier factor \(e^{-itr}\).
* `laplace_lower x hn hr` proves \(\exp(-rE_x)\le |L_x(r)|\) for \(r\ge 0\) and \(\|x\|=1\). The stronger `laplace_lower_re` proves this for the real part by integrating the tangent-line bound \(e^{-rk}\ge e^{-rE_x}(1+rE_x-rk)\).

These estimates concern the amplitude for one state. A high-confidence timing lower bound still requires relating small boundary overlaps over a time interval to detection errors and propagating that smallness into the half-plane.
