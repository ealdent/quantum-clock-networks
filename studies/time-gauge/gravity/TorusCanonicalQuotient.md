# One-copy records on the physical history quotient

Import `TorusCanonicalQuotient` in
`ADM.Quantum.Osgood.Quadratic.Canonical.Quotient`.
For a launch family \(v_h\), use `relational β ρ w he hv hc`. Its inputs
require a finite POVM and unit launch vector at every \(h>0\), and uniform
convergence to zero of the probability of
\(|t-d_h(i)|\ge\varepsilon\) for every \(\varepsilon>0\) on \(|t|\le a\).
The outcome count can vary with \(h\). No matching condition, choice of
vacuum, or nonzero expansion parameter enters this implication.

## What is identified

At each \(h\), the group-averaged class is the inverse image of \(v_h\)
under the isometric evaluation at zero. Its value at \(t\) is exactly
\(\mathrm{clockU}(\mathrm{atPlanck}\ \beta\ h,\rho,w,t)\,v_h\).
`representative` chooses one test in \(L^1\cap L^2\) whose average has
norm one. Every joint translation represents the same class. This test
gives all event probabilities for every choice of finite effects,
decoded values and probability prior by integrating matrix coefficients
of the lifted effects over the entire translation group.

`branch_step` retains the order of the Kraus product at a sampled scale.
`branch_class` proves that applying it after changing the representative
by a translation gives the same outgoing class. The squared norms of all
these unnormalized branches sum to the original squared norm.
`branch_law` integrates the branch norms over the chosen scale prior to
obtain the joint law. This describes repeated interrogations of one
system at the sampled scale. It does not posit fresh copies or a lapse
between steps.

## Choice of prior and inference

The normalized scale prior is distinct from Lebesgue averaging over the
translation group. The joint POVM descends through the quotient and its
kinematical lift commutes with translations. Its first marginal is the
chosen prior. `miss_le` and `uniform_miss` transport the calibration bound
without increasing it, uniformly over all priors supported on the window.

For the uniform prior on \([-a,a]\), `Relational.diagonal` and
`Relational.marginal` give the weak limits of both the joint law and
the display. For a fixed interval \([l,r]\) of positive length in that
window, the display-bin mass tends to \((r-l)/(2a)\). Conditional on
this bin the actual scale tends to the uniform law on \([l,r]\), with
the error uniform over every Borel scale event. `concentrates` also
supports fixed priors and bins of positive mass with null boundary via
`Pair.History.Concentrates.conditional`. Shrinking bins and calibration
of a particular instrument require separate estimates.
