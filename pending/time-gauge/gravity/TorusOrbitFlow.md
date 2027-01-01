# Propagated neutral packets and the Einstein Hamilton equations

Import `TorusOrbitFlowCanonical`. All declarations below are in `ADM.Quantum.Osgood`. The result is conditional on a classical stability estimate. It extracts the equations of motion of the proposed limit from the quantum dynamics, without assuming derivatives of the reference curve.

## Inputs

Fix the atlas centered at \(s\), its `Clip.Window` of radius \(a\), positive widths \(\rho,\beta_i\) independent of \(h\), and \(0\le T\le a\). Quantize using \(h>0\) and take \(h\downarrow0\). The spatially infinite, charge-neutral Hilbert space and its clipped propagator are used throughout. `packetState_eq` identifies the state at \(t\) as
\[
 \psi_h(t)=\texttt{Clip.continuum.evolve}\big((-4/c)/h,s,s+t\big)\,\psi_h(0)
\]
in the frame of unit \(\sqrt h\). Let \(z_t\) denote the canonical circular labels of \(x(t),p(t)\) at unit one with these widths.

* `Comparison` from `TorusOsgoodCorrespondence` concerns classical functions independent of \(h\). It asks for bounded invariant detectors \(F_t\ge0,G_t\) with \(|G_t|\le C F_t\log(D/F_t)\), extended by zero at \(F_t=0\). For each accuracy, `ClassicalTest` must approximate \(F_t\) uniformly by time-differentiable invariant finite cylinders \(B_t\) and \(G_t\) by \(\partial_t B_t+\{B_t,K_t\}\), with the stated continuity, slope and two-derivative bounds. The Hamiltonian \(K_t=(-4/c)H_{\rm atlas}\) evaluates **all** clipped modes. The constants and finite set may depend on the accuracy. See `TorusOsgood.md` for the comparison proof.
* `ChartTrack` requires coefficientwise continuity, \(\|x(t)\|,\|p(t)\|\le a/4\) in the atlas norm, \(F_0(z_0)=0\), and `ClippedControl`. The latter says that each squared error of a clipped position or momentum entry relative to the reference is at most \(K_i F_t(z)\) after a common translation of the supplied raw label \(z\). All entries must use the same translation, which can depend on \(t,z\). Constants can grow without bound with the mode. No differentiability, Hamilton equations or prior conclusion about quantum observations enter these hypotheses.
* `prepare` asks for `LatticeExact.Vacuum` at the initial chart point. `ChartTrack.inside` supplies the required chart membership at every time. The translated formulas for the classical reference are consequences on the open interval. No additional condition on the quantum state at positive times is imposed.

The comparison and separation assumptions are substantial. They have to hold on the entire raw label space, including points far from the reference. These modules do not construct a nonlinear comparison or solve the Einstein initial value problem.

## Consequences on physical states

`ClippedControl.tube` proves uniform finite-coordinate control of the raw labels modulo one common translation. The radial clip has output squared length at least \(a^2/4\) once its input reaches that threshold. The small reference therefore makes clipping inactive on each fixed finite set when \(F_t\) is small. `Tube.reading` upgrades this to every continuous invariant bounded function by continuity near the compact reference image in the product topology. The more general `Comparison.propagates` only needs this finite-coordinate tube, a continuous label curve and any physical family initially localized on its orbit.

`prepare` constructs one unit family using `Packet.Chart.prepare`. It works for arbitrary fixed widths. Its finite preparation can depend on \(h\), independently of later measurements. `fixed` instead uses the normalized projected coherent state of the full infinite displacement when \(z_0\) is square summable. `Comparison.target_continuous` derives continuity of \(F_0\) from the uniform approximations. `Comparison.packet_initial` then proves initial comparison energy tending to zero from packet localization alone.

`Propagates` gives uniform conclusions over \(|t|\le T\). For every bounded continuous real function \(f\) of the countable labels,
\[
 \sup_t\left|\mathrm{Husimi}_h(\psi_h(t))[f]-
   \int_{\mathbb T^3} f(\theta\cdot z_t)\,d\theta_{\rm Haar}\right|
 \longrightarrow0 .
\]
Here Haar measure has unit mass. This includes probes that vary along the orbit. Exact translation neutrality permits Haar averaging before applying the invariant estimate. For invariant \(B\) the stronger vector norm \(\|(T_h(B)-B(z_t))\psi_h(t)\|\) goes to zero. `Propagates.energy_window` also proves this with the actual atlas energy operator at any frozen reading \(r\), uniformly in both \(t\) and \(|r-s|\le a\), with value \(u.H(r,x(t),p(t))\). `Propagates.energy_now` takes \(r=s+t\).

`Propagates.products` controls a fixed ordered list of invariant Heisenberg readouts in vector norm, uniformly over the separate observation times. `Selection.products` controls those products in operator norm after a single initial sublevel selector. The threshold can be chosen before the probes, using the square root of the initial comparison energy plus \(h\) under the root. The selector approaches identity on the packet in norm and its operator norm tends to one. It is an anti-Wick compression of a sharp indicator. Idempotence and a joint probability law for sequential noncommuting measurements are not asserted.

## Dynamics forced by propagation

`Comparison.hamilton` first treats bounded invariant cylinders with bounded first two derivatives. `physical_bracket` controls their rescaled commutators with the actual countably infinite Hamiltonian by the Poisson bracket with an \(O(h)\) remainder, with constant for a fixed measured block. `fullBracket_joint` and `Comparison.quantumRate_limit` give uniform convergence of the derivatives of the corresponding evolved expectations. Passing to the limit of the derivatives gives a genuine `HasDerivAt` at every \(|t|<T\). No derivative of a weak convergence error is taken.

`local_cylinder` makes a bounded replacement for any real \(C^2\) cylinder, using separate smooth complex radial saturations which commute with the translation action. Its value and all first derivatives agree on an arbitrarily large neighborhood of the observed finite labels. This removes every growth condition on the **classical** test without requiring convergence of unbounded quantum expectations.

For any finite set \(R\) of wave sites, retain the shears and both circular coordinates of each site. Write \(P_R\) for this restriction. `ChartTrack.canonical_equation` proves for every real \(C^2\) function \(f\) on this block invariant under the three translation actions,
\[
 \frac{d}{dt} f(P_R z_t)=
 Df(P_R z_t)\big[P_R\,\texttt{motion}(\beta,\rho,u,(s+t,x(t),p(t)))\big].
\]
Here `motion` encodes the chart velocity \(V(y)=(-4/c)D_p H[y]\) and force \(A(y)=-(-4/c)D_x H[y]\) on the actual unit displacements. For a wave site \(i\), write \(V_0,V_1,A_0,A_1\) for the rates on its sine and cosine modes, and \(b=+1,-1\) for the two circular senses. The complex rate is
\[
 \frac{\beta_i V_0-b A_1/\beta_i}{2}+
 i\,\frac{A_0/\beta_i+b\beta_i V_1}{2}.
\]
`canonical_wave`, `line_identity` and `wave_split` prove the inverse displacement and sign by differentiating the actual local atlas Hamiltonian where the clip agrees with the identity. The envelope factors cancel on physical unit modes. The formula uses only finitely many tested rates and does not assume these rates are summable in the strongest chart norm.

`ChartTrack.shears` gives separately for every \(g\in\{0,\ldots,4\}\)
\[
 \dot x_g=V(\texttt{shearUnit}\ g),\qquad
 \dot p_g=A(\texttt{shearUnit}\ g).
\]
These are unconditional within the input hypotheses. In particular there is no extra moment assumption and the shear width cancels. The nonzero modes obey the invariant-cylinder equation, which leaves the common translation gauge free. The argument gives no differentiability assertion for an arbitrarily chosen moving representative of this orbit.
