# A scale and one tensor mode in the ADM symbol

**Result.** A fixed-volume tensor chart admits a canonical momentum that
satisfies the full spatial momentum constraint. In this chart the actual
unit-lapse ADM energy has the expansion
\[
 H_1=-\frac{P_\alpha^2}{24a^3}+2\Lambda a^3
       +a^{-3}p^2+\frac{ak^2}{4}u^2+R,\qquad a=e^\alpha.
\]
For fixed \(\alpha\), positive integer \(k\) and fixed unit polarization,
every \(\epsilon>0\) admits a neighborhood of \(u=0\) where
\[
 |R|\ \le\ \epsilon(u^2+p^2)
\]
for **all** \(\Lambda,P_\alpha,p\). No background constraint or energy
branch is assumed. The coefficients use \(16\pi G=1\) and the normalized
three-torus integral of the ADM development. The scalar field and its
momentum vanish in this chart.

The combined Lean theorem is
ADM.Quantum.HJ.Mini.fixed_volume_reduction in HJMiniReduction.lean.
The theorem includes the coordinate tangent tests against arbitrary
fixed covectors. Its spatial and canonical identities are exact wherever
the local chart is used. The error estimate concerns only the displayed
approximation of the energy.

## Scale convention

Let \(V\) be the integrated metric volume, \(dV\) its actual functional
momentum, \(X=(q,0)\) the metric dilation vector, and \(A\) the unit-lapse
inverse DeWitt map. The following identities hold on arbitrary configurations,
\[
 dV(2X)=3V,\qquad A\,dV=-X/4,\qquad
 \langle dV,A\,dV\rangle=-3V/8.
\]
They give the conjugate momentum and the corresponding energy,
\[
 \pi_\alpha(P)=\frac{P}{3V}\,dV,\qquad
 \pi_\alpha(P)(2X)=P,\qquad
 \langle\pi_\alpha,A\pi_\alpha\rangle=-\frac{P^2}{24V}.
\]
The flat reference has \(V=1\). At \(q=e^{2\alpha}\delta\) the volume
is \(a^3\) and the curvature term vanishes. HJMiniScale.lean derives these
normalizations and the exact homogeneous energy. For an arbitrary covector
\(D\), the projection
\[
 \mathcal P_q D=D-\frac{D(2X)}{3V}\,dV
\]
annihilates \(2X\) and is orthogonal to the scale momentum in the kinetic
form. Its kinetic coefficient is
\(\langle D,AD\rangle+D(2X)^2/(24V)\).

## Shape at fixed volume

Write \(m=\sin(kx^0)\), where \(x^0\) denotes the first **spatial**
coordinate. The tensor \(v\) has transverse block
\(m\bigl(\begin{smallmatrix}b&d\\d&-b\end{smallmatrix}\bigr)\), with
\(b^2+d^2=1\), and all other components zero. Both off-diagonal slots
count in \(\langle v,v\rangle=1\). With \(r(u)=\delta+uv\), set
\[
 s(\alpha,u)=2\alpha-\tfrac23\log V(r(u)),\qquad q=e^s r(u).
\]
The raw line is taken in the admissible metric neighborhood. The Lean
extension of the line outside that neighborhood is only a convenience
for defining functions on the real line. Volume homogeneity gives
\(V(q)=a^3\) exactly. The tangents are \(2X\) and
\(q_u=e^s v+s_u X\), with \(dV(q_u)=0\). Write \(J=1+u s_u\).
Then \(J\to1\), so division by \(J\) is valid near zero.

The first projected choice \(J^{-1}\mathcal P_q(e^{-s}v)\) pairs to one
with \(q_u\). HJMiniCanonical.lean proves the exact pullback of the
canonical one-form. This choice exposes a problem beyond first order.

## Why a longitudinal correction is needed

The uncorrected momentum
\(\pi=\pi_\alpha(P_\alpha)+(p/J)\mathcal P_q(e^{-s}v)\)
has spatial response
\[
 \langle\pi,\mathcal L_Y q\rangle
  =\frac{up}{J}\langle v,\mathcal L_Y v\rangle
  =-\frac{up}{J}\operatorname{avg}(m^2\partial_0Y^0).
\]
Here \(Y\) is any periodic spatial vector field. For
\(Y^0=\sin(2kx^0)\), \(Y^1=Y^2=0\), the value is \(upk/(2J)\).
Consequently this choice satisfies all shifts exactly if and only if
\(up=0\) near the origin. Along \((u,p)=(tx,tp_0)\), the residual divided
by \(t^2\) tends to \(xp_0k/2\). Dropping it on the grounds that the mode
is transverse at linear order would lose a term of the same order as
the tensor energy. HJMiniObstruction.lean proves the equivalence and limit.

Define \(W\) to have only the spatial 00 component
\[
 W^{00}=\tfrac12(m^2-\tfrac12).
\]
It has zero mean and pairs to zero with both \(\delta\) and \(v\).
The corrected momentum used in the result is
\[
 \boxed{\displaystyle
 \pi=\frac{P_\alpha}{3V}\,dV
       +\frac pJ\,\mathcal P_q\!\left(e^{-s}(v+uW)\right).}
\]
The payoff comes from three exact integrated identities,
\[
 \langle W,\mathcal L_Y\delta\rangle
     =\operatorname{avg}(m^2\partial_0Y^0),\qquad
 \langle W,\mathcal L_Y v\rangle=0,\qquad dV(\mathcal L_Y q)=0.
\]
The first cancels the entire source for arbitrary \(Y\). The second
prevents an additional higher-order spatial residual. Mean subtraction
keeps the correction orthogonal to \(q\) and \(q_u\), so the pulled-back
one-form is still \(P_\alpha\,d\alpha+p\,du\).
HJMiniSource.lean, HJMiniLongitudinal.lean and HJMiniBalanced.lean prove
these statements for every unit real polarization of this wave vector.

## Why the quadratic coefficient survives

Let \(K_r(D)=\langle D,A_r D\rangle\). After the correction the exact
coefficient of \(p^2\) in the energy is
\[
 \frac{1}{J^2}\left[e^{-3s/2}K_{r(u)}(v+uW)+\frac{u^2}{6a^3}\right].
\]
The dilation weight follows by representing a symmetric test covector
as the derivative of an integrated linear probe. Polarization of the
kinetic form reduces continuity for the moving covector \(v+uW\) to
continuity on the three fixed probes \(v,W,v+W\). Since
\(K_\delta(v)=1\), this coefficient tends to \(a^{-3}\).
The integrated curvature potential has weight \(1/2\), zero value and
zero first variation at the origin, and half-Hessian \(k^2/4\) on \(v\).
Rescaling the raw-line limit therefore gives \(ak^2/4\). The two errors
are bounded separately by \(\epsilon p^2\) and \(\epsilon u^2\), which
proves the uniform estimate without restricting the relative rates of
the two perturbations. HJMiniBalancedKinetic.lean and HJMiniReduction.lean
give the exact formula, limits and bound.

Multiplying the quadratic polynomial by \(24a^3\) gives
\[
 -P_\alpha^2+48\Lambda a^6+24p^2+6a^4 k^2u^2.
\]
This identity, constraint_rescaled in HJMiniControl.lean, supplies the
classical coefficients for a possible reduced wave equation.

## Scope

The construction is a local classical restriction of the unit-lapse
energy with all spatial shifts imposed exactly. It does not prove the
normal constraints for arbitrary position-dependent lapse, preservation
of the chart by the full nonlinear evolution, or a quantum truncation.
Quantizing the polynomial introduces separate questions of ordering,
state space, and control of interactions with omitted modes.
