# The principal tensor of the lapse derivative

For a fixed configuration \(z\) in the unrestricted ADM torus chart, let \(P(f)\) denote the tensor and scalar components of the momentum of the actual curvature and matter potential \(U_f\). In [ForcedPrincipalBase.lean](ForcedPrincipalBase.lean), `potMom_test` identifies its pairing with every symmetric metric variation and arbitrary scalar variation using the variational formula of [ADMPotential.lean](ADMPotential.lean).

Write \(B=q^{-1}\) and \(v=\sqrt{\det q}\). For three independent smooth profiles \(a,b,f\), set
\[
 X=da\otimes db+db\otimes da,\qquad
 \Delta_{a,b}P(f)=P(abf)-aP(bf)-bP(af)+abP(f).
\]
The exact identity `diff2_potMom` in [ForcedPrincipal.lean](ForcedPrincipal.lean) is
\[
 \Delta_{a,b}P(f)
 =\left(fv\big[(B:X)B-BXB\big],0\right).
\]
The weights outside \(P\) multiply local fields. The formula is pointwise and includes a zero scalar component for every allowed interaction and cosmological constant.

## Derivation

In [ForcedPrincipalSymbol.lean](ForcedPrincipalSymbol.lean), `variation_difference` works over any ADM chart and its closed-slice average. Moving the weights to the test side replaces the variation \((h,\eta)\) by its products with \(a,b,ab\). Put \(T=BhB\) and \(\tau=q:T=B:h\). The once-integrated formula [ADMBridge.lean](ADMBridge.lean) contains the current
\[
 J(T)=v(\operatorname{div}_q T-B\,d\tau).
\]
The covariant product rule yields \(J(aT)=aJ(T)+v(T\,da-\tau B\,da)\). Expanding the four tests cancels every term without a derivative on each weight. This includes the scalar gradient contribution. The remaining integrand is
\[
 fv\left[\tau(B:X)-T:X\right].
\]
The symmetry of the metric and the test tensor moves both index raisings onto \(X\). Nondegeneracy of the packed-field pairing then turns the integrated formula into equality of smooth tensor and scalar fields. This step uses the symmetry projection on both sides, so it covers every packed test.

The tensor matches the `principal` of [ForcedMinorBase.lean](ForcedMinorBase.lean). The result assumes no constraints, no volume test in a chosen wave domain, and no distributional extension of configuration space. The separate kinetic contraction and domain arguments are needed for an obstruction to physical measures.
