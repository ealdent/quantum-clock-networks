# A unitary experiment on the full translation-fixed space

Import `TensorCubicGroup` and `ParityCayleyGroup`. On the de Sitter tensor model, a **single real, smoothly switched cubic interaction** defines a densely defined symmetric operator. We construct a self-adjoint extension and a strongly continuous unitary group in the coupling. Its derivative on the vacuum is exactly the [Einstein response](SWITCHED.md). The [one-triangle clock](CALIBRATION.md) works on these unitaries.

The parameter here is pulse **strength**. Physical time is an integration variable inside the pulse. The group law adds strengths of the same integrated vertex. It does not assert a law for joining adjacent time intervals.

## Which operator?

Use `ADM.Quantum.HJ.TensorCubic.Window`. A `Drive s t c f` requires \(c\ne0\), \(f\) smooth and real, zero in neighborhoods of \(s,t\). At a free reference reading \(u\), for each finite occupation input \(x\) in the balanced sector,
\[
 A_f x=\lim_{K}\int_s^t a(r)f(r)
 U_{r\to u}\,C_K(r)\,U_{u\to r}\,x\,dr .
\]
The site cutoff \(K\) ranges over all finite sets ordered by inclusion. \(C_K\) has the sign of positive integrated spatial curvature, hence the interaction Hamiltonian has the opposite sign. The [occupied-state construction](DeSitterWick.md) obtains it from successive real Weyl derivatives. `Bump.matrix_rapid` discharges the rapid-decay hypothesis for all eight creation choices, with polynomial dependence on the incoming energy. `Drive.strong` puts the strong limit on the graph of `Drive.generator`. The graph includes the closure of the core action. `Drive.powers` supplies all powers on one dense invariant domain.

`Drive.sa` applies the [parity reflection](ParityCayley.md) to this closure. Conjugation by \((-1)^{\text{total occupation}}\) reverses the cubic. Essential self-adjointness of this cubic has not been proved. `ParityCayley.Data.evolve_unique_iff` identifies the missing test for unique dynamics as density of the original range of \(1-iA\).


## What can be measured?

`Drive.unitary` is the rational step \(U_{\alpha/2}\) with
\[
 U_b(x-ibA_fx)=x+ibA_fx .
\]
`Drive.flow` is \(W_f(\alpha)=\lim_n (U_{\alpha/(2n)})^n\), the [strong unitary group](ParityCayleyGroup.md) with generator \(+iA_f\). For the prepared vacuum \(\Omega\), `Drive.ground` and `Drive.image_eq` prove \(iA_f\Omega=\Xi(f;u)\). Both families realize the required first derivative, including its sign. `Drive.flow_error` gives
\[
 \|W_f(\alpha)\Omega-\Omega-\alpha\Xi(f;u)\|
 \le \tfrac12\alpha^2\|A_f^2\Omega\|.
\]
`Drive.smooth`, `Drive.derivatives` and `Drive.limit_power` identify each strong derivative at zero with \(i^n A_f^n\Omega\) and show that the corresponding finite-cutoff powers converge. The same initial derivatives would hold for any self-adjoint extension acting on this invariant domain.

`Readout.from_derivative` turns a unit preparation with this strong tangent into the tested probability slopes. `Readout.Scale.Protocol.exact_read` applies it to the rational step, and `Drive.calibrated_group` to the group. These conclusions require access to the response to a specified real control. They leave open the design of such a control in an isolated gravitational system.

For every active switch the vacuum orbit has [zero Taylor radius](WickRadius.md). Even the probability of returning to the vacuum is smooth and nonanalytic. The construction by rational steps avoids an expansion in powers of the interaction.

[Finite calibration](WickScale.md) uses this same unitary group. [The second-order calculation](EinsteinLoop.md) instead keeps the order of the two interaction times and isolates its extra phase.
