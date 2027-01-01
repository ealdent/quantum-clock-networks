# What the normal constraints force into a test algebra

This analysis uses the contact-subtracted, scalar-lapse [ADM representation](LORENTZIAN.md), on all smooth positive metrics and smooth scalar fields on the torus. It applies to every admitted interaction and cosmological term. No restriction to small perturbations, homogeneous configurations or solutions of the classical equations enters the identities.

Take a complex linear subspace \(W\) of the polynomial waves containing 1 and closed under products and the indicated \(H[N]\). Let \(\ell\) be complex linear on \(W\), normalized by \(\ell(1)=1\), and **ordered** in the sense that a real pointwise nonnegative test has a nonnegative real value. Test only
\[
 \ell(H[1]p)=c\,\ell(p)\qquad(p\in W,\ c\in\mathbb C).
\]
No symmetry of multipliers, shift constraint, presentation by generators, or continuity is required. A functional can be extended linearly to the ambient space for convenience. All positivity and eigen-equation tests stay inside \(W\).

| Extra starting data | Positive lapses used for invariance | Consequence |
|---|---|---|
| Total volume \(V\) | 7 | No normalized ordered eigenfunctional, with a quantitative error bound |
| None | 9 | No eigenfunctional represented by probability sampling of smooth configurations |
| None | 19 | An ordered solution cannot extend positively even to the linear space adding volume. Controlled approximations escape every fixed volume cutoff. |

These are sufficient counts. Minimality is open. Ordered positivity before reduction is a restriction on how a state is represented. It does not follow from positivity of the physical inner product alone.

## A common error estimate

Write \(H=K+U\) at lapse one, \(U=H1\), \(E(p)=\ell((H-c)p)\), and \(B=E(U-\bar c)=\ell(|U-c|^2)\). The kinetic term kills the unit and all individual integrated labels. For real \(p\in W\), [ForcedResidual](ForcedResidual.lean) gives
\[
 \big(\operatorname{Re} E(p)-\operatorname{Re}\ell(Kp)\big)^2
 \le B\,\ell(p^2).
\]
Apply the order to \((p+t(U-\operatorname{Re}c))^2+t^2(\operatorname{Im}c)^2\) for every real \(t\) and take the discriminant. Thus the exact equation forces \(\operatorname{Re}\ell(Kp)=0\) independently of \(c\).

## Starting with volume

Let \(v=\sqrt{\det q}\), \(V=I[v]\), \(b=q^{-1}\), \(X_i=I[v b^{ii}]\), with no summation on repeated \(i\) unless indicated. The average \(I\) has mass one. Take lapse 1 and \(2+\sin x^i,2+\cos x^i\) for \(i=0,1,2\). Linearity recovers the individual profiles \(f\). Closure under \(H[N]\) implies closure under \(K_N\) by subtracting multiplication by \(H[N]1\).

* The response \(K_N V^2=3I[Nv]/4\) supplies the smeared volumes.
* The commutator of \(H[1]\) with \(H[f]\) supplies the shift by \(b\,df\). Adding the sine and cosine shift images on their respective smeared volumes gives \(iX_i\). See [ForcedAlgebra](ForcedAlgebra.lean).
* [The contraction](ForcedMetric.md) gives \(K X_i^2=-(5/4)I[v(b^{ii})^2]\). Consequently [ForcedWitness](ForcedWitness.lean) proves
\[
 G=\tfrac43 V^2-\tfrac45\sum_i X_i^2,\qquad
 KG=V+\sum_i I[v(b^{ii})^2]\ge 4.
\]

The [sharp bound](ForcedGap.md) holds including all off-diagonal components and is attained at the unit flat metric. No inverse-density generator was put in by hand. [ForcedNoGo](ForcedNoGo.lean) proves the contradiction and, when \(\operatorname{Re}E(G)\le4\),
\[
 (4-\operatorname{Re} E(G))^2\le B\,\ell(G^2).
\]

## Starting with the unit alone

For directions \(i,j\), take 1 and \(2+fg\), where \(f\in\{1,\sin x^i,\cos x^i\}\), \(g\in\{1,\sin x^j,\cos x^j\}\) and \(fg\ne1\). There are nine choices. Three cyclic pairs share the single-axis profiles, for nineteen choices in all. Every lapse used for invariance is strictly positive.

Let \(P(f)\) denote the metric and scalar momentum of the potential \(H[f]1\). In the [second lapse difference](ForcedPrincipal.md)
\[
 P(ab)-aP(b)-bP(a)+abP(1)
\]
only the principal metric tensor from the curvature variation remains. The scalar component vanishes. Adding the two cases \(a=b=\sin x^i,\cos x^i\) reduces the expression to \(2(P(1)-\sin x^i P(\sin x^i)-\cos x^i P(\cos x^i))\). Each product of coefficients from two such sums can be transferred inside the kinetic contraction as a lapse. Thus the integrated contraction belongs to \(W\). This step uses [trigonometry](ForcedTrigonometry.lean), [pairing](ForcedPairing.lean) and [domain closure](ForcedGenerate.lean).

For distinct \(i,j\) and complementary index \(k\), the [minor identity](ForcedMinor.md) gives
\[
 4I[v((b^{ij})^2-b^{ii}b^{jj})]=-4I[q_{kk}/v]=-4Y_k .
\]
Now \(Y_k\in W\), so the [lower-index contraction](ForcedLower.md) implies
\[
 K(-4Y_k^2/5)=I[q_{kk}^2/v^3]>0
\]
on every smooth metric. This rules out probability sampling of smooth configurations for even one pair of directions. The [theorem](ForcedOnly.lean) allows any sample space and only requires integrability for waves in \(W\). Strict positivity without a uniform gap does not suffice for a general ordered functional.

## What an approximate solution must lose

For all three pairs put \(P_*=-4\sum_k Y_k^2/5\) and \(A=KP_*=\sum_k I[q_{kk}^2/v^3]\). The [integrated bound](ForcedBound.md)
\[
 V^5 A^3\ge 27
\]
is sharp at every constant isotropic scale. For every \(r>0\) this gives \(V+r^8 A/3\ge r^3\). As \(\ell(A)=0\) in an exact solution, [ForcedExtension](ForcedExtension.lean) excludes even an ordered linear extension containing \(V\).

If the states are represented by probabilities on smooth configurations, the [outer measure estimate](ForcedMeasure.md) gives
\[
 \mu^*\{V\le r^3\}\le (r^5/3)\,\operatorname{Re}\ell(A).
\]
Consequently \(\operatorname{Re}E(P_*)\to0\) and \(B\,\ell(P_*^2)\to0\) force the mass below each fixed volume cutoff to vanish. [ForcedEscape](ForcedEscape.lean) permits varying domains, interactions, energies and sample spaces. It does not assume integrability of volume. Small unweighted errors alone do not provide this estimate when the second moment diverges.

The possibility of escape matters. For potentials with a stationary zero of \(2\Lambda+u\), [Escape](Escape.md) constructs actual ordered solutions on a smaller invariant algebra by taking smooth metrics to infinite scale. The scalar can distinguish characters while none supplies a changing physical clock. The [Chern–Simons construction](CHERN.md) instead uses square positivity and loses volume in the quotient. Neither construction recovers finite smooth geometry.
