# The Einstein force generates the missing gradient observable

[The first metric test](NORMAL.md) involved a spatial gradient of the volume half-density. Here the **initial** position readings contain no spatial derivatives. One force equation and the rules for differentiating position readings generate the gradient. This removes the freedom to discard it while keeping those rules unchanged on a common invariant domain.

## Data and conclusion

Write \(v=\sqrt{\det q}\), \(\sigma=\sqrt v\), \(T=\operatorname{tr}q\) in the chosen chart, \(h=T/v\) and \(I\) for the normalized integral. Use \(\delta_A B=i[A,B]\). The initial position readings are
\[
 I[v],\quad I[v^2],\quad I[v\sigma],\quad I[T],\quad I[T/v],\quad I[vT],\quad
 Y_f=I[f\sigma]
\]
for smooth real \(f\). The normal \(H\) has ordinary unit lapse. The six unsmeared densities are called probes in [NormalReach](NormalReach.lean).

The following hypotheses are inconsistent with a nonzero positive semidefinite form.

1. On one common invariant complex vector space, \(H\) and the initial positions are symmetric. A partial real-linear assignment of positions \(G\mapsto M_G\) respects equality of integrated readings, has commuting values and sends one to the identity. It can have a kernel. See [Positions](NormalReadings.lean).
2. The traced force satisfies
\[
      -2\delta_{\delta_H I[v]}H +\tfrac32 H = M_{I[a-2v R_q]} .
\]
Here \(Z_f q=2fq\) with the scalar fixed and \(Z_f a=fZ_1a\). Thus \(a\) contributes no derivatives of a conformal smearing. We impose no separate representation of either term in the force. A principal symbol alone cannot supply this premise.
3. When \(G\) is obtained from the traced force by fewer than three successive probe variations and real linear combinations, apply one more probe variation by the rule
\[
             \tfrac12\delta_{\delta_H I[p]} M_G = M_{\Gamma(I[p],G)} .
\]
The right-hand side must act on the domain whenever the left does. Here \(\Gamma\) is the mixed kinetic contraction. Two other entries of this rule are needed for the \(Y_f\). One tests another half-density mode. The other tests the gradient if it has a representative. [ForceData](NormalGenerate.lean) and [VolumeReadout](NormalForceReadout.lean) state the precise implications.
4. For every domain vector \(z\), \(\|Y_{\sin(nx^0)}z\|\le\|Y_1z\|\). This follows for ordinary multiplication on positive metrics. A common finite distribution order suffices in its place. [The one-vector version](NORMAL-RESOLUTION.md) trades this uniformity for some rational filters on just one vector.

See [ForceData.trivial](NormalForceGravity.lean). The result allows arbitrary representations with these properties, including a change in first-order terms if all the specified rules survive. It makes no use of an energy lower bound, an assumed measure on the configuration space, spatial generators or matter measurements.

## Calculation

Set \(X_p G=2\Gamma(I[p],G)\) on integrated positions. In particular \(X_v q=-q/2\). The six directions generate the following conformal variations on integrated readings
\[
\begin{aligned}
 Z_1&=-4 X_v, & Z_\sigma&=-\tfrac83 X_{v\sigma},& Z_v&=-2 X_{v^2},\\
 Z_h&=\tfrac85([X_{v^2},X_h]-2X_T),&
 Z_T&=4X_{vT}-8[X_{v^2},X_T].
\end{aligned}
\]
The last two identities are [brackets of moving directions](EraseBracket.lean). In particular \(X_T\) itself is not a conformal variation.

Use \(C^{ij}=v q^{ij}\) and \(J(f,g)=I[C^{ij}\partial_i f\,\partial_j g]\). The two variations
\[
 \mathcal P=Z_\sigma^2-Z_v Z_1-\tfrac32 Z_v,\qquad
 \mathcal Q=Z_v Z_h-Z_T Z_1+ Z_T
\]
annihilate \(I[a]\). Applied to \(B=I[a-2vR_q]\), they yield \(-8J(\sigma,\sigma)\) and \(-8J(v,h)\), respectively. The [curvature calculation](Conformal.md) accounts for the variations of the smearings. The [trace variation](EraseCurvature.lean) gives
\[
 \Gamma(I[T],J(\sigma,\sigma))=-I[|\partial \sigma|^2]-\tfrac18 J(v,h).
\]
In this last integral the squared gradient uses the coordinate identity matrix. Consequently
\[
 F=I[|\partial\sigma|^2]=\tfrac18\left(\Gamma(I[T],\mathcal P B)+\tfrac18\mathcal Q B\right).
\]
[EraseRecovery](EraseRecovery.lean) checks the identity in the space of integrated functions. [NormalReach](NormalReach.lean) bounds the number of differentiations and [NormalGenerate](NormalGenerate.lean) constructs a **symmetric** representative for \(F\). Commutativity of positions lets Jacobi interchange \(F\) and \(Y_{\sin(nx^0)}\) in the double commutator. This is why only the ultralocal positions have to act as differentiating probes. The resulting fixed symmetric operator \(-\tfrac83\delta_H F\) scales the \(n\)-th coordinate at rate \(n^2\), giving the [previous contradiction](NORMAL.md).

## Relation to the chosen ordering

[NormalForceInstance](NormalForceInstance.lean) checks every algebraic premise for the original ordinary Einstein–scalar Hamiltonian, including the force itself, for all project interactions and cosmological constants. The exact remainder is
\[
       a=3v(2\Lambda+u(\phi))+v q^{ij}\partial_i\phi\,\partial_j\phi .
\]
It passes the conformal test even though it contains a matter gradient. Strict ultralocality in the scalar would give a false premise. [ConformalNormalStrict](ConformalNormalStrict.lean) rules out even replacing the remainder by an equal integral of a density ultralocal in all fields.

This Lean result concerns the project's smooth integrated labels and operator domains with the stated closure. Renormalized responses, quadratic forms with fewer admissible products, a reduced Hilbert space or a distributional geometry can change the premises. Conformal polarization does not by itself extend a weak commutator law from smooth bounded cylinders to the force.
