# Mixed curvature response at conformal lattice data

Import `SplitConformal`. In `ADM.Split.FlatPair`, `conformal_mixed hn f x w p` evaluates the two transverse traceless pulse derivatives of the actual grid normal at metric w I and momentum p. For n ≥ 20, put M = count n, h = mesh n and sᵢ = walk x i. The result is

    3 / (16 M h²) × (sample(f,s₁) w(s₁)⁶ + sample(f,s₂) w(s₂)⁶).

The identity allows any real w, arbitrary raw momentum, and any lapse f. It specializes to 3 / (8 M h²) at w = f = 1. The two weighted contributions may cancel for a signed lapse.

`conformal_mixed_value` gives the finite mixed difference as this expression times the two pulse amplitudes. `conformal_mixed_eval` only requires the symmetric part of the raw metric to equal w I. Both use the local comparison `Conformal.MetricScale.separated`. At an endpoint, locality excludes the other pulse. At every other center, the kinetic term is constant under both pulses. The affine second differences cancel in the mixed difference. Products of the first differences retain only the increments, leaving six powers of the central metric under rescaling. The flat transverse contraction then selects the two intermediate sites. No smoothness, positivity or small-amplitude hypothesis enters this finite lattice identity.
