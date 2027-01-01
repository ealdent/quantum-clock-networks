# Saturation of unit phases in the product of all modes

`TorusSaturation.lean` works in `ADM.Quantum.TorusAtlas.Clip.Saturation`. At every wave site \(i\), take signs \(Q_i^2=P_i^2=1\) and a real unit vector \(e_i=(e_{i0},e_{i1})\). The explicit label `direction Q P e` puts \((1+\mathrm{i})/\sqrt2\) in each shear slot and
\[
 z_{i,\pm}=\frac{Q_i+\mathrm{i}P_i}{\sqrt2}
             (e_{i0}\pm\mathrm{i}e_{i1})
\]
in the two circular slots. Every complex coordinate has modulus one. The assignment is independent of the frame, shear width and scale. The raw quadratures of each site are strictly positive rescalings of \(Q_i e_i\) and \(P_i e_i\), respectively.

On its outer plateau the radial clipping function sends \(t x\), with total squared length \(t^2 m\), to \(a x/(2\sqrt m)\) for \(m,t>0\). `radial_limit` allows the direction and length to vary while \(t\) tends to positive infinity, provided the limiting length is nonzero. Thus the homogeneous positions and momenta approach \(a/2\), and the standing wave planes approach \((a/2)Q_i e_i\) and \((a/2)P_i e_i\). These endpoint data are unchanged by a second application of clipping. They define `profile`.

`saturates` uses the joint filter `atTop ×ˢ 𝓝 z` on the real amplitude and the unrestricted product of labels. The convergence is first coordinatewise. After applying `weaken`, all states lie in a compact set on which the coordinate map is a topological embedding. This gives norm convergence there without a uniform lower bound on the pre-clipping lengths over the infinite lattice.

`uniform_state` proves uniformity in the scale argument because this common component cancels in differences. `uniform_symbol` applies the uniform continuity of the reduced symbol on the compact weakened chart to give uniform convergence on the entire allowed scale interval. The all-unit assignment is an element of the label product. No assumption that it is square summable, or by itself a normalizable Fock displacement, enters this limit.
