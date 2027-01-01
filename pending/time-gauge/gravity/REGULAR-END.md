# Which gravitons are selected by a finite Euclidean action?

For the [quadratic gravitational modes](LatticeTT.md) of the flat de Sitter orbit, **each** nonzero frequency has exactly one complex Hamiltonian solution with boundary position 1 and finite Euclidean action beyond a single positive cutoff. The cutoff can be chosen arbitrarily. The corresponding Schrödinger width is precisely the damped reference width used by the [tensor clock](HJ-Clock.md). The test fixes even low frequencies independently. No common choice of a frequency parameter or assumption of analyticity of the history is needed.

This statement concerns a choice of state for linearized gravity. A finite action at the Euclidean end is an extra physical condition. Nothing in the algebra of the local constraints requires it. Compare the tensor equation and two-point function in [Maldacena and Pimentel, Eqs. 2.3–2.6](https://arxiv.org/pdf/1104.2846#page=6) and the continuation prescription in [Anninos et al., section 2.2](https://arxiv.org/pdf/1406.5490#page=7). The proof here works with ordinary Hamiltonian solutions and positive real integrals, with no assumed gravitational path integral.

## From real time to a complex coordinate

Set \(H=-c/4\ne0\), \(a=e^{Ht}\), \(k>0\). A complex history obeys
\[
   \dot x=2p/a^3,\qquad \dot p=-ak^2x/2 .
\]
The complex solution is a way of specifying a Gaussian wave. Neither \(x\) nor \(p\) is a measurement result. Use \(z=i/(Ha)\), so \(\dot z=-i/a\). For \(x(t)=F(z)\), Hamilton's first equation gives \(p=-ia^2 F'(z)/2\). The second becomes
\[
   z F''-2 F'-k^2z F=0 .
\]
[RadialTTRotate](RadialTTRotate.lean) proves this equivalence on the orbit and [RadialTTAnalytic](RadialTTAnalytic.lean) extends the equation by the identity theorem. The two entire solutions
\[
   U_k(z)=(1+kz)e^{-kz},\qquad U_{-k}(z)=(1-kz)e^{kz}
\]
have constant canonical determinant \(-ik^3/H^2\). [RadialTTPairing](RadialTTPairing.lean) proves conservation. [`History.continuation`](RadialTTAutomatic.lean) expands **every** history in this pair and proves existence and uniqueness of its entire extension. This explains why the Euclidean test is well-defined on the starting solution space.

## Selection and a variational principle

For a real component \(f\) of \(F\), real \(r>0\) and cutoff \(\epsilon>0\), use
\[
 J_\epsilon[f]=\lim_{R\to\infty}\int_\epsilon^R
 \frac{f'(r)^2+k^2 f(r)^2}{r^2}\,dr,
 \qquad A_k(r)=\frac{k^2}{r(1+kr)} .
\]
Finiteness means convergence to a finite real number. Both real and imaginary components must pass this test. No condition at \(r=0\) is imposed by this integral. In the complex problem we separately choose \(F(0)=1\).

[RadialTTAction](RadialTTAction.lean) completes the square. The derivative at \(R\) of the truncated integral plus \(A_k(R) f(R)^2\) is
\[
   \frac{(f'(R)+R^2 A_k(R)f(R))^2}{R^2}.
\]
This proves monotonicity. To control the far boundary without presuming it vanishes, [RadialTTBound](RadialTTBound.lean) uses \(k A_k f^2\le(f'^2+k^2 f^2)/r^2\). If the monotone expression ever exceeded the limiting action, the integrand would stay bounded below by a strictly positive constant from then on.

* For arbitrary real \(C^1\) competitors with \(f(\epsilon)=b\) and finite action, [`dirichlet_principle`](RadialTTMinimum.lean) proves \(J_\epsilon\ge A_k(\epsilon)b^2\). The bound is attained by \(b\,U_k(r)/U_k(\epsilon)\), and equality forces this function on the whole interval \([\epsilon,\infty)\).
* For a solution of the radial equation, finiteness alone suffices. [RadialTTGrowth](RadialTTGrowth.lean) bounds \(|f(r)/r|\) for large \(r\). The Wronskian calculation in [RadialTTRegular](RadialTTRegular.lean) excludes the growing component. Applied to the two real parts, [`History.selection`](RadialTTFinite.lean) gives \(F=U_k\) under the chosen normalization. Conversely this solution has finite action for every positive cutoff.

## The amplitude and the clock

The logarithmic outward response is \(-F'(z)/(z^2 F(z))\). On the positive axis it equals \(A_k\), with
\[
 A_k(r)-k^2/r=-k^3/(1+kr)\longrightarrow -k^3 .
\]
For the real-time solution the factor and sign are fixed by the canonical identity
\[
  i\,p/x=\frac{-F'(z)}{2H^2 z^2 F(z)}=i K_k(t).
\]
[`Selected.wave`](RadialTTSelection.lean) proves the position never vanishes there, and the ratio is the reference width \(K_k\). [`selects_iff`](RadialTTClock.lean) proves that among all Riccati parameters \(d\), matching this value at **one** positive scale forces \(d=i\,\operatorname{sign}(c)\). The same file verifies normalization and recovery of the volume reading by the two moments. State selection uses the Euclidean end. Calibration still uses the chosen \(a=1\) slice.

[The full tensor sum](TENSOR-FORM.md) retains the local curvature phase, tests the ordinary metric Hessian and controls the limit on all smooth field variations.
