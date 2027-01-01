# Gaussian law under momentum reversal

`TorusReversalLaw` imports only `TorusReversalBase` and exports
`ADM.Quantum.Reversal.law_tau : MeasurePreserving tau (law AllMode) (law AllMode)`.

Conjugation is a real linear isometry of the complex plane, so it preserves
volume and the radial Gaussian density. `Measure.infinitePi_map_pi` lifts
this equality to all coordinates. Composing with `marginal swap.toEmbedding`
gives the full reversal without a finite-mode cutoff.

The serial Lean check passed with `-j2 --trust=0 -DwarningAsError=true`.
`#print axioms law_tau` reports only `propext`, `Classical.choice` and `Quot.sound`.
