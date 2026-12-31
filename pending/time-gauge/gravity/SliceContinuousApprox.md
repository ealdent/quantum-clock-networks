# Finite measurements of the ordered defect

Import SliceContinuousApprox. Results are in ADM.Slice.ContinuousMeter.

## A common net with convergence in operator norm

For a compact topological space \(\Omega\), Mesh.Stage indexes a net by inclusion of finite sets \(S\subset C(\Omega,\mathbb R)\) and increasing \(n\in\mathbb N\). Use \(\delta=1/(n+1)\). Map \(\xi\) to \(V(\xi)=(u(\xi))_{u\in S}\). Select a finite cover of the image by open balls of radius \(\delta\), with centers \(V(\sigma_i)\) in that image. Normalize the continuous tents
\[
\max(0,\delta-\|V(\sigma_i)-V(\xi)\|_\infty)
\]
by their sum. These weights \(b_i\) are nonnegative, sum to one, and have \(|u(\xi)-u(\sigma_i)|\le\delta\) wherever \(b_i(\xi)\ne0\) for every \(u\in S\). Mesh.exists_fine and Mesh.Fine.bound prove this without a separation or metrizability assumption on \(\Omega\).

Given a normalized positive linear Readout \(D\), use effects \(P_i=D(b_i)\). Mesh.effect_self, effect_pos and effect_total prove this is a finite POVM. For every \(u\in S\), Mesh.sample_bound proves
\[
\left\|\sum_i u(\sigma_i)P_i-D(u)\right\|\le \|D\|\delta.
\]
Here \(D\) denotes the continuous linear map D.avg. Mesh.sample_limit and defect_limit give convergence in operator norm on every fixed symbol and every fixed ordered pair. The same net works for all of them. This is pointwise in the symbol, with no claim of uniformity on the whole unit ball of \(C(\Omega,\mathbb R)\).

## Physical tests

Mesh.anomaly_apply identifies the sampled bounded operator on probe vectors with the actual residual from the centered affine coordinate test, one lapse pulse at a time. For a common tilt \(r\) and one base index in \(\Omega\), Tilt.Realizes.measured_limit gives
\[
t^2\sum_k l(e_k)R_{k,n,S}\;\longrightarrow\; h^2[D(fg)-D(f)D(g)]
\]
in operator norm. The conclusion needs only the scalar continuity used to select the tilt. For \(h\ne0\), defect_of_measured_zero therefore forces vanishing of the ordered defect from convergence of the finite measured residuals to zero.

If \(\omega\mapsto (F_\omega).\mathrm{up}(z)l\) is continuous, each individual pulse also converges. For incoming covector \(b\), the exact tilted Gram identity in Tilt.Realizes.mixed gives
\[
 l\big((F_\omega).\mathrm{up}(Z)b\big)=b\big((F_\omega).\mathrm{up}(z)l\big)/f_\omega^2.
\]
Set \(g_b(\omega)=-t^2 b((F_\omega).\mathrm{up}(z)l)/f_\omega^3\). The theorem pulse_limit gives the same ordered defect formula for \(t^2R_k\) and \(g_b\), with \(b\) the kth input coordinate, assuming just that scalar coefficient is continuous. The theorem all_pulses gives simultaneous operator-norm convergence of the three entries. The net concerns these evaluated residual operators on the Hilbert fiber. No convergence of the full off-shell generator domains is asserted.
