# Rescaling the normal by a positive metric function

Multiplying the ADM constraint by \(v^5\), \(v=\sqrt{\det q}\), makes its vacuum density polynomial after expansion. It also changes the weight of the lapse, the structure shift and the kinetic test. The following results explain which obstructions survive this move. They concern a multiplication representation on smooth **positive** metrics, with a nonzero tested state and nonzero kinetic coefficient \(\kappa\).

## Two lapses, first readings only

Let \(B\) be a positive local configuration multiplier in the [local calculus](HalfLapse.md). Use unchanged insertions \(A_p=M(p a)\), \(a=(1+v)^{-1}\), with \(M\) normalized spatial mean. The [ordinary contraction and shift](LapseDressMetric.lean) become
\[
 -2M(\delta A_p:\mathcal A_{q,lB}\delta A_r)
   =\tfrac34 M(lpr\,Bv a^4),\qquad
 X=B^2 q^{-1}(l\,dm-m\,dl).
\]
The derivative of \(B\) cancels in the wedge. It still enters the divergence of \(X\).

[`positive_pair`](LapseDressMetric.lean) forces \(l\,dm-m\,dl=0\) everywhere under the real first-row symmetry, the two diagonal contact identities with the new contraction, a sup-norm bound on the unmatched velocities, and the spatial law of [LapseFirst](LapseFirst.md) for this new shift. The required moment is the state expectation of the spatial \(L^1\) norms of the shift components and divergence. The diagonal identities require the actual tested charges to be integrable. No uniform bound on \(B\) over the law is imposed. For exact velocity matching the unmatched projection is zero.

## One lapse, with power tests

If one assumes instead the [power table](LapseOne.md) on \(|p|\le1\), the ordinary readout, symmetry and integrability of those diagonal charges, [`single`](LapseDressSolo.lean) forces \(l=0\). This uses no second lapse, no matching and no spatial law. The proof uses the smoothness of the reading at individual samples, positivity of the new charge on a signed patch and the fixed-operator estimate from symmetry. Only the charge needs integrability, not all moments of the fields. In particular \(B=v\) gives a bounded charge factor \(v^2/(1+v)^4\).

For higher powers the original charge can grow at large volume. Use a different bounded reading to remove the moment condition. Suppose \(B>0\) has the density law at external weight \(w\) and obeys
\[
 v\,\delta B=-w B\,\delta v.
\]
[`Law`](LapseDressPower.lean) checks the two laws together under multiplication, reciprocals and square roots starting from volume. This includes \(B=v^{-w}\) for signed dyadic exponents. Write \(d=v/B,\ a_d=(1+d)^{-1}\) and \(A'_p=M(p a_d)\). Then
\[
 \delta a_d=-(1+w)B^{-1}a_d^2\,\delta v,\qquad
 -2M(\delta A'_p:\mathcal A_{q,lB}\delta A'_r)
   =\tfrac34(1+w)^2 M(lpr\, d a_d^4).
\]
The [contraction](LapseDressKinetic.lean) uses both Euler derivatives. \(d a_d^4\) lies in \((0,1]\) for every positive volume. Thus for a jointly measurable multiplier, the power tables with these insertions and the actual kinetic contraction have integrable right sides automatically. [`adapted`](LapseDressNormal.lean) forces \(l=0\) whenever \(1+w\ne0\). At \(B=v\), \(d=1\) and this probe is constant. The ordinary probe above handles that case.

In particular [`weight_five`](LapseDressNormal.lean) uses \(B=v^5,\ w=-5,\ d=v^{-4}\). Writing \(\Delta=\det q\), the reading has integrand \(p\Delta^2/(1+\Delta^2)\) and the coefficient on \(M(lp^2 d a_d^4)\) is \(12\kappa\). A construction using the polynomial density on unconstrained real fields or only as a form on a finite-particle domain must be checked against these representation and domain hypotheses before applying the result.
