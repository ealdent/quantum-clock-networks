# The gravitational Chern–Simons datum distinguishes the two helicities

A damped tensor Gaussian needs a real negative quadratic term in the logarithm of the wave modulus. Its late-time coefficient is proportional to \(k^3\) in the [selected mode solution](HJ-Clock.md). There is a natural cubic candidate in the [space of allowed initial data](ALL-ORDERS-CLOCK.md), namely the [gravitational Chern–Simons integral](CHERN.md) \(\theta\). The power alone is insufficient.

Write the transverse block of a metric perturbation as
\[
   \begin{pmatrix}X&Y\\Y&-X\end{pmatrix},
 \quad X=A\cos kx^0+B\sin kx^0,\qquad
 Y=C\cos kx^0+D\sin kx^0 .
\]
All other metric and matter components vanish. At the flat unit torus, [ChernHelicityVariation](ChernHelicityVariation.lean) computes the second variation of the actual local integral and [ChernHelicitySpectrum](ChernHelicitySpectrum.lean) obtains its action
\[
 (A,B,C,D)\ \longmapsto\ k^3(D,-C,-B,A).
\]
For \(e=\pm1\), \(u_e=(1,0,0,e)\) therefore has eigenvalue \(e k^3\). At positive frequency these two directions are distinct modulo infinitesimal spatial shifts. The second variation of the kinetic pairing of the two momenta of \(\theta\) is \(2k^6\) times the identity on this block.

[`theta_circular`](ChernHelicityFinite.lean) gives a finite displacement check. The straight line \(q=I+t u_e\) is admissible exactly for \(t^2<1\), and there
\[
   \theta(q)=e k^3\,t^2/(1-t^2).
\]
For the pure sine polarizations the integral is identically zero along the admissible line.

For any polynomial \(P\) with complex coefficients and \(P(0)\ne0\), [ChernHelicityAmplitude](ChernHelicityAmplitude.lean) evaluates the actual leading wave on these lines. The quadratic term in \(\log|P(\theta)|\) is
\[
   \operatorname{Re}\big(P'(0)/P(0)\big)\,e k^3 t^2 .
\]
It cannot damp both helicities to quadratic order. Higher powers can change higher variations. This result does not forbid other metric functionals or address a wave with a node at the expansion point.

The comparison with [Maldacena and Pimentel, section 2.1 and Appendix C](https://arxiv.org/pdf/1104.2846#page=7) concerns their equal-helicity power and discussion of parity-odd contact terms. The torus normalization, finite admissible paths and polynomial test above are separate calculations.
