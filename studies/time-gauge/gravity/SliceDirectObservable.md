# Scalar observables in the continuum bundle

`SliceDirectObservableBase` proves `ADM.Slice.Direct.observable_of_ae`. Let
\(B:L^2(\mathbb R)\to L^2(\mathbb R)\) be bounded and complex linear. Assume
a fixed \(f\) satisfies \((B\psi)(r)=f(r)\psi(r)\) almost everywhere for
every \(\psi\), allowing a different exceptional set for each packet.
`observable_multiplier` specializes to the existing continuous bounded
multipliers. `observable_measurable` covers any measurable complex symbol
with an almost-everywhere bound.

For a pure tensor the new representative uses the packet \(B\psi\). By
finite linear combination, `packet_action` gives a core representative
equal almost everywhere to the original full scalar test multiplied by
\(f(r)\). Every field preserving the core is complex linear on each
fiber. It therefore commutes with the represented multiplier on the full
domain, before imposing constraints. This argument requires no derivative
of \(f\).

`SliceDirectObservable` gives `Observable.onFull`, `gen_commute` and
`raised_commute`. Restriction to the simultaneous solutions preserves the
kernel of evaluation, so `onPhysical` is the induced quotient map. The
formula `physical_action` intertwines it with exactly \(B\) by evaluation.
The predicate `Observable` expresses these algebraic compatibility
conditions. For a self-adjoint reading one chooses a real-valued symbol.
No conclusion about a preferred evolution follows from commutation alone.
