# Every nonzero lapse fails the wave-only truncation

The metric and momentum solve all vacuum constraints at the examples below. Can **any** choice of lapse and shift produce an Einstein evolution inside [the finite wave chart](LatticeDynamics.md)? The answer is no, even at the initial instant of arbitrarily small single-wave kinetic data.

Import `LatticeGaugeObstruction` and open `ADM.Quantum.LatticeGauge`. Let \(S\) be any finite active set containing one polarization of a nonzero lattice vector \(k\). On either branch \(c\ne0\), use any chart centered at log scale zero. Take \(q=\delta\), vanishing position amplitudes, and momentum \(t\) in either one of that site's normalized sine or cosine quadratures. The theorem `obstruction` proves the following for **all sufficiently small \(t\ne0\)**.

* The reconstructed data satisfy the exact nonlinear Einstein vacuum constraints with \(\Lambda=3c^2/16\).
* At these data every smooth lapse \(N\not\equiv0\), including one that changes sign, and every smooth shift \(X\) fail a necessary test. No differentiable curve in the chart can have both the prescribed ADM derivative of every metric component at every point and the prescribed derivative of a single homogeneous shear momentum. The amplitude threshold is independent of \(N,X\) and the curve. A curve with zero log-scale speed cannot evade the result.

The proof tests the metric velocity and one negative directional derivative of the full constraint generator. It concerns preservation of a subfamily of initial data. It gives no obstruction to Einstein evolution that leaves this subfamily.

## Why the lapse cannot cancel the force

Write \(P=\pi-c\,dV\) for the volume-shifted momentum. [The shear calculation](LatticeShear.md) uses \(\theta=\delta-3kk^{\mathsf T}/|k|^2\). Every such chart has \(\langle\theta:P\rangle=0\) identically, including along any curve, where brackets denote normalized spatial average. At log-scale speed one the opposite requirement from the Einstein equation is
\[
 \dot P_\theta=\mathcal F_\theta,\qquad
 \frac{\mathcal F_\theta}{t^2}\longrightarrow \frac8c .
\]
Here \(t\) is the **amplitude** and the dot denotes differentiation in log scale. `uniform_force` makes the limit uniform over all lapse-shift pairs which solve the metric equation. It requires no choice of a continuous family of gauges.


For the estimate, let \(L X\) denote the flat Lie derivative and \(T\) the transverse trace-free part of the metric tangent. `velocity` and `rearrange` give the metric equation at unit speed,
\[
 f\delta-LX+T=N(2P-\operatorname{tr}(P)\delta),\qquad
 f=\tfrac c2(N+4/c).
\]
Periodic integration by parts gives \(\langle T:LX\rangle=0\). `energy` and `complete` give
\[
 \langle |f\delta-LX|^2\rangle
 =\langle f^2\rangle+2\langle(f-\operatorname{div}X)^2\rangle
 +2\langle|\partial X|^2\rangle .
\]
The exact momentum factors as \(P=t B_t\), with each entry of \(B_t\) bounded uniformly near zero by some \(M>0\). Thus
\[
 (c/2)^2\langle(N+4/c)^2\rangle\le225 M^2 t^2\langle N^2\rangle .
\]
By absorbing a small multiple of the left side, `uniform` forces \(\langle(N+4/c)^2\rangle=O(t^2)\). The mean-square force limit for \(a=-4/c\) now applies. `normalize` handles every nonzero log-scale speed by rescaling both smearings. At speed zero the same estimate holds with \(N\) in place of \(N+4/c\), so `stationary` forces \(N=0\).

The omitted homogeneous trace-free tensor has five independent directions. The force in this test singles out one of them at a time. Including more nonzero wave numbers while continuing to omit all five cannot cure this failure.
