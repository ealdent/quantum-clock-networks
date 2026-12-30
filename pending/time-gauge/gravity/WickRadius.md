# A smooth cubic vacuum orbit with zero Taylor radius

Work in the physical, translation-invariant occupation space of
`DeSitterWick` at the chosen preparation parameters `e,c,t`. Write
`Ω` for its vacuum, `A` for the rapid-domain action, and
`b = B g allUp` for one ordered triad. The power estimates need only
`Rapid e B`. The claims about unitary groups also require Hermiticity.

## A coefficient with no cancellation

Each cubic channel changes an individual charged occupation by at most
one. Start from zero and ask for the occupation with exactly `n` copies
of each of the two positive charges and one negative charge of `g`.
This is a balanced pattern. To reach it in `n` steps, the last step has
to increment each of the three designated oscillators. The three sites
then force the ordered triad by support injectivity. Their charges fix
the orientation and all three creation signs. Reversing that live step
gives the unique predecessor. The argument uses the full absolutely
convergent path sum and a continuous coordinate functional, with no
restriction on the other channels.

For the normalized prepared ket `wₙ` this gives the exact coefficient

    ⟨wₙ,AⁿΩ⟩ = bⁿ (√(n!))³.

Thus `vacuum_power_lower` gives the same lower bound in absolute value
for the norm of the power. At every complex argument `α ≠ 0`, if `b ≠ 0`,

    ‖(αⁿ/n!) AⁿΩ‖ ≥ |α b|ⁿ √(n!) → ∞.

The ratio on the right eventually exceeds two. The result uses one
nonzero triad and survives arbitrarily rapid decay at large wave number.
It is a growth effect under repeated occupation of fixed modes.

## Scalar and vector analyticity

For a Hermitian coefficient table, moving half the factors across the
inner product gives `⟨Ω,A²ⁿΩ⟩ = ‖AⁿΩ‖²`. Since `(2n)! ≤ 4ⁿ (n!)²`, the
absolute even terms of the vacuum overlap expansion dominate the square
of the vector term at half the argument. They also grow without bound.

`WickRadiusAnalytic` applies this identity to any unitary group `V` with
the specified strong tangent on `closedOp`, expressed by
`ParityCayley.Generates`. This includes a parity extension using
`h.generates` when `h` is the data for that closed operator. It proves
the iterated derivatives of `⟨Ω,V(s)Ω⟩`, then rules out `AnalyticAt ℝ`
at zero for the scalar overlap and the Hilbert-valued orbit. A bounded
linear measurement of an analytic vector-valued germ would be analytic.

The parameter here multiplies a fixed integrated cubic generator.
The proof does not identify its ordinary powers with a time-ordered
Dyson series, prove nonuniqueness of the self-adjoint Hamiltonian, or
exclude nonperturbative evolution. In particular the real-parameter group
exists by the separate parity construction despite this Taylor obstruction.

## Actual Einstein pulses and a binary event

Import `TensorCubicSurvival` for the specialization to `ADM.Quantum.HJ.TensorCubic.Window.Drive`. The extra hypothesis on the switch is simply \(\exists r\in(s,t),\,f(r)\ne0\), in addition to the real smooth endpoint conditions in [the unitary construction](UNITARY-PULSE.md). `Drive.active` uses [profile injectivity](TENSOR-TIMING.md) against the zero pulse. At least one ordered all-creation coefficient is nonzero, even if many selected modes cancel. With the positive coupling sign of `Drive.flow`, `Drive.taylor_diverges` proves
\[
 \left\|\frac{\alpha^n}{n!}\frac{d^n}{db^n}
          W_f(b)\Omega\bigg|_{b=0}\right\|
 \longrightarrow \infty \qquad(\alpha\ne0).
\]
Each derivative exists.

This failure is visible in a probability. Use the orthogonal projection `Binary.project` onto the prepared vacuum and repeat the same controlled experiment at different strengths. It is a valid effect by `Binary.projection` on the translation-fixed space. Its probability is
\[
 p(\alpha)=|\langle\Omega,W_f(\alpha)\Omega\rangle|^2 .
\]
Parity fixes the vacuum and reverses the coupling, hence the overlap is real. It is positive near zero by continuity and equals one at zero. Analyticity of \(p\) at zero would give the overlap there as \(\exp(\tfrac12\log p)\), an analytic function. `Drive.survival_smooth` and `Drive.survival_not_analytic` prove smoothness and exclude analyticity for this binary event. The parity argument uses the actual chosen extension.

Summation prescriptions, essential self-adjointness and fully time-ordered dynamics remain separate questions.
