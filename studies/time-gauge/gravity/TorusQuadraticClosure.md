# Dynamics of the completed wave observables

Import `TorusQuadraticClosure` in namespace
`ADM.Quantum.Osgood.Quadratic`. The algebra `completed` is the operator-norm
closure of `instruments` *inside* bounded operators on the translation-neutral
Hilbert space. Membership thus means uniform operator approximation by
supported operators whose adjoints have finite wave support.
`includeOp_approx P he` produces an approximant to any positive tolerance.

`closedDynamics w p q` is an isometric complex star algebra automorphism.
Its restriction is exactly `dynamics w p q`. The inverse is the map for
the two readings in reverse order. On every completed observable the
propagators satisfy
\[
 \Phi_{p,q}(\Phi_{q,r}(P))=\Phi_{p,r}(P),\qquad \Phi_{p,p}(P)=P .
\]
`closedDynamics_unique` works against any continuous candidate with the
same values on the dense algebra. `closedDynamics_sub_include` gives the
uniform estimate for replacing \(P\) by an instrument \(Q\),
\[
 \|\Phi_{p,q}(P)-\mathrm{dynamics}_{p,q}(Q)\|=\|P-Q\| .
\]

`Closure.extend` extends an isometric star automorphism by completeness
and the dense inclusion. Each algebraic law follows by passing a closed
identity on the dense subset or its square to the closure. The same
construction for the inverse gives surjectivity. No Hilbert-space limit
of implementing unitaries is assumed. Continuity here is in the operator
argument. There is no claim of operator-norm continuity in the times, or
of extension to every bounded operator.
