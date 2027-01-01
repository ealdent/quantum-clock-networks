# Finite physical measurements from a stationary apparatus

Import `TorusCanonicalEffects` in `ADM.Quantum.Osgood.Quadratic.Canonical.Apparatus`. Let \(P\) be any apparatus from `TorusCanonicalFixed`, with its given reserve, finite layouts, width, chart window and bank schedule.

## Exact effects at every resolution

Write \(\Phi_h(B)=(P.\mathrm{fixed}\ h\ B).\mathrm{val}\). For a radiative POVM \(G\) indexed by \(\operatorname{Fin}(l)\), `RadiativePOVM G` asks for self-adjointness, nonnegative quadratic forms and sum \(I\). The finite measurement `P.effects h G` has \(l+1\) effects
\[
 E_0=I-\Phi_h(I),\qquad E_{i+1}=\Phi_h(G_i).
\]
The first outcome reports failure. These operators depend on the chosen device and scale, with no dependence on the input vector, time reading or frame. `P.effects_support` gives the same finite union of carrier sites and clock band for every effect. `P.povm h hG` proves `Pair.Sample.IsPOVM`. `P.clock_povm h hG β t` gives the same assertion after conjugation by the actual nonlinear clock unitary, even before imposing the matched-frame condition.

`P.fixedLinear h`, `P.fixed_star`, `P.fixed_norm` and `P.failure_positive` give a complex-linear, adjoint-preserving contraction with \(\Phi_h(I)\le I\). The identity on the selected radiative matrix acts by zero on the unmatched active complement. The proof never replaces \(\Phi_h(I)\) by the physical identity.

## Matrix positivity

`slice_sum` decomposes an encoded matrix element as a convergent sum
\[
 \langle x,\operatorname{encode}(B)y\rangle
 = \sum_{\xi}\langle Z_\xi x,B Z_\xi y\rangle,
 \qquad Z_\xi x=\sum_i x(\mu_i+\xi)e_i .
\]
Here \(\xi\) ranges over all spectator occupations. This includes arbitrary correlations with spectator modes. `carrier_positive J R L (convert_positive hb)` gives positivity after the traveling-wave convention change. `encoded_block` lifts the formula to every finite matrix size.

`P.fixed_block h` and `P.value_block h β t` establish complete positivity in quadratic-form terms. For a positive operator matrix \(A\) and any self-adjoint contraction \(K\) commuting with each entry, the increments of the quadratic form evaluated at \(K^n x\) are nondecreasing, by testing positivity on \(K^n x-K^{n+2}x\). The sequence is bounded above, so the form decreases. Testing again on \(x-Kx\) proves positivity after multiplication by \(1-K\). Apply this to \(K=1-W_k\), with \(W_k\) the Bernstein pointer effects. The complement is contractive by the blend norm estimate. Disjoint support gives commutation at each node. Summing proves the result for the actual detector without assuming that the target effects commute with one another.

## Probability limit

For a radiative input \(x\), `P.launched h β t x` is the actual nonlinear evolution of \(P.\mathrm{initial}\ h\ x\). `P.prob` evaluates the fixed effects on that state. `prob_clock` gives the equivalent Heisenberg expression. `target` uses the evolved free state \(y=\mathrm{Fock.flow}(\mathrm{elapsed}(s,c,t))x\), assigning zero to failure and \(\operatorname{Re}\langle y,G_i y\rangle\) to outcome \(i+1\). Both laws have total weight \(\|x\|^2\), giving normalized probabilities for every unit input.

For any fixed finite POVM and compact set of inputs, `P.law_limit G hK he` gives ℓ¹ error below any prescribed positive tolerance for all sufficiently small positive \(h\), simultaneously over all matched frames, inputs in the compact set and readings in the chart window. `event_limit` controls all subsets with a common threshold. `failure_limit` handles the failure probability independently of the chosen POVM. `born_family` covers bounded strongly continuous compact families of individual operators. The convergence uses the strong comparison `P.value_limit` and Cauchy–Schwarz. It gives no operator-norm convergence on the entire unit sphere or assertion about the state following a measurement.
