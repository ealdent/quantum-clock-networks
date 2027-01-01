# From a gravitational operator to a positive conditional equation

Start with the [large-volume normal](Expanding.md), \(m>0\) and \(\lambda=-3c/8\ne0\). There is a precise connection between an operator on metric and scalar configurations and a family of Hilbert vectors. It also gives two separate reasons a nontrivial clock needs a larger space.

## Where the clock derivative comes from

Set \(\alpha=(2m)^{-1/2}\), \(X=\sigma\phi/\alpha\). Test a finite sum of products
\(v(q,\phi)=\sum a_j(\sigma)p_j(X)\), with smooth smearings and polynomial cylinder functions. Write \(F(\sigma)=\sum a_j(\sigma)p_j\) in the Gaussian polynomial space. Every positive smooth \(\sigma\) and every smooth \(X\) occur together. This makes the representation faithful on the positive cone, even after embedding in the Hilbert space. See [ExpandingSection](ExpandingSection.lean).

Let \(L_Y\) transport half-densities and \(N_f\) be second quantization of multiplication by \(f\). [ExpandingEquation](ExpandingEquation.lean) proves the following identities in the conditional representation.
\[
 A_r v\ \longleftrightarrow\
 -i\lambda\,\partial_\sigma[r]F + mN_{r/\sigma}F,\qquad
 D_Y v\ \longleftrightarrow\
 -i\,\partial_\sigma[L_Y\sigma]F+D_Y^{\rm Fock}F.
\]
The derivatives here exist in Hilbert norm. The proof first acts with the gravitational operator. Its trace momentum differentiates the half-volume, and part of the scalar drift cancels the induced scaling of \(X\). [ExpandingExcitation](ExpandingExcitation.lean) and [ExpandingGenerator](ExpandingGenerator.lean) give the creation and contraction calculation producing the number operator. There is no substitution of an externally prescribed time into a matter Hamiltonian.

The [profile analysis](OscillatorProfile.md) uses \(c\) there for \(\lambda\) here. In the weak Hilbert extension, testing against every fixed polynomial with local norm boundedness along lines fixes a unique evolution for each initial vector. For positive profiles \(u,\sigma\),
\[
 T(u,\sigma)=\lambda^{-1}\log(\sigma/u),\qquad
 W(u,\sigma)=\exp[-i m N_{T(u,\sigma)}].
\]
The notation for the exponential denotes the constructed rotation, including its action on the completion. It composes exactly through any intermediate positive profile. This is the conditional equation in the limit where the two normals commute.

## Two obstructions

* A polynomial in the clock has a limit as the clock profile shrinks to zero. More generally, if **all** fixed polynomial matrix elements of a weak solution have limits along even one ray \(e^{dt}\sigma,\ t\to\infty,\ d\ne0\), the solution is a constant multiple of the vacuum on the whole cone. The evolution is periodic along that ray. Its only nonoscillating sector is the vacuum. [ExpandingEndpoint](ExpandingEndpoint.lean) proves this at either endpoint. Consequently [ExpandingCore](ExpandingCore.lean) classifies the joint cylinder kernel of the normals as the line of the constant wave. The cylinder restriction matters.
* Allowing nonpolynomial dependence on \(\sigma\) solves the first problem. If \(\sigma\) is the **only** transforming gravitational variable, the spatial equation at a single positive profile still forces the vacuum. `Fixed.classification` in [OscillatorProfileClassification](OscillatorProfileClassification.lean) even treats arbitrary linear targets without continuity or positivity.

The [relational test](ExpandingTest.md) changes the second hypothesis. A conformal invariant of the metric supplies a reference half-density that moves under spatial deformation. The normal equation admits oscillatory solutions with no endpoint limit, and the spatial equation differentiates the reference as well. No positive measure on the original space of all smooth metrics is assumed.
