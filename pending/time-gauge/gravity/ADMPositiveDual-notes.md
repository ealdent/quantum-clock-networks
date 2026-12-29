# Two positivity obstructions on the ADM polynomial domain

Write V[f] for the normalized torus integral of f v, where v = √det(q),
V = V[1], and W for the integral of √v against the same coordinate
measure. W is a test, with no invariance requirement. Both atoms belong
to the smooth local algebra on all positive spatial metrics. Applying
the inverse DeWitt metric at unit lapse gives Γ(V,W) = −3W/16 and
Γ(W,W) = −3/32. The proof computes the Euler derivative of W in the
actual configuration calculus. It uses the reciprocal square root of v,
which is valid everywhere on the domain.

## Positive functional annihilating constraints

`positive_dual_four_tests` uses a real linear functional identifying
equal configuration functions, nonnegative on squares. Only four
values of this functional must vanish.

* Apply the real spatial derivative for cos(x₀) e₀ to V V[sin(x₀)] and
  for −sin(x₀) e₀ to V V[cos(x₀)]. Their sum is −V².
* Apply the unit-lapse normal Hβ to V W² and to W².

Here Hβ is the mixed-Hessian normal with arbitrary local potential U
plus β times metric dilation, for any real β. A zero square moment
kills every mixed moment with that factor by positivity. Thus all
multiples of V vanish under the functional. Modulo these multiples
Hβ(V W²) is 3 W²/4. This kills all multiples of W. Modulo them
Hβ(W²) is 3/16, which kills the unit and hence the entire functional.

`positive_wave_zero` proves the result for a complex-linear functional
on the full wave domain annihilating H(u,Λ,1) and the fixed shifts D X.
It requires real nonnegative values on real polynomial squares.
`ordered_positive_wave_zero` allows the dilation correction. No normal
symmetry, representing measure or topological continuity is required.

## Symmetric realization

`ordered_unit_null` assumes a linear realization in a complex inner
product space, allowing a kernel. Symmetry of Hβ, multiplication by V
and multiplication by W forces the constant wave to be null. First V
is null by the volume commutator. Then V W is null, and Hβ(V W)
equals 3 W/8 modulo multiples of V. Pairing with W gives zero norm
for W. Pair Hβ(W²) with the constant to finish. If every real atom
multiplier is symmetric, the constant generates the full domain by
multiplication and linear combinations. `ordered_form_zero` and
`normal_form_zero` show the entire realization vanishes, without
any shift hypothesis.

These are domain- and prescription-specific results. They leave open
distributional solutions lacking positivity on this square algebra,
reduced domains, and other kinetic or ordering prescriptions.
