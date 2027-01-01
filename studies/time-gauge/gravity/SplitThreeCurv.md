# The seventh metric-trace coefficient of the ADM potential

Import `SplitThreeCurv`. Results live in `ADM.Split.Three` with `SplitThreeBase` and `SplitThreeJet` as shared dependencies. The grid has N = n + 1 sites in each dimension, count M = N³ and mesh h = 2π/N. The derivative Dᵢ is the centered one-step difference in direction i. A trace translation adds t times the identity to the raw metric at every site, leaving momenta fixed.

For every raw configuration, `trace_potential` proves degree at most seven along that line. `jet_potential_eval` evaluates the seventh derivative divided by 7! at its base point. With Q the symmetric projection of the raw metric, `curvature_field` identifies this coefficient as

    ∑ᵢₖ (DᵢDᵢ Qₖₖ − DₖDᵢ Qₖᵢ).

The leading cofactors are Kronecker deltas. A difference kills the constant trace translation, leaving each Christoffel numerator of degree at most two. Products of two such numerators therefore have degree at most four. Only the terms involving second differences of the metric contribute to Ricci degree five and potential degree seven.

`curvature_mean` transfers both differences to an arbitrary real grid weight using exact periodic summation by parts. Equality on all real configurations then transfers to the full Wick operators by `Repeat.wick_ext` and `Repeat.wick_zero`. With c(x) = cos(x₀) and λ = (sin h / h)² the identities at **every cutoff** are

* `smear_one_U7` gives `smear n 1 U7 = 0`.
* `smear_cos_U7` gives `smear n c U7 = (-(lambda n : ℂ)) • smear n c trans`. Here `trans` is the sum of the (1,1) and (2,2) diagonal metric fields.

For n ≥ 20, `lambda_pos` and `cosine_sq` prove λ > 0 and ∑ₓ cₓ² = M/2. The latter follows by exchanging the cosine and sine terms by periodic summation by parts. `lambda_tendsto` also proves λ → 1. These computations concern the potential contribution to the three-normal calculation. The kinetic terms and the full nested commutator require separate arguments.
