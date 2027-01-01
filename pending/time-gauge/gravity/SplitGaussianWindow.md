# Time averages beyond the microscopic scale

Import `SplitGaussianWindow`. All declarations are in `ADM.SplitWick.Recovery`. The assumptions are the same as in `SplitGaussianPulse` with strictly positive V. They include existence of strongly continuous unitary groups matching the prescribed polynomial action up to arbitrary real scalar shifts, and the Gaussian moment identities for the operators divided by sⱼ > 0.

For a < b define

    window(Uⱼ,v,y,a,b) = ∫ₐᵇ |⟨v,Uⱼ(t)y⟩|² dt / (b−a).

For every compact set K of tests and every ε > 0, `Generates.window_uniform` gives L > 0 such that at every sufficiently large cutoff

    window(Uⱼ,v,y,a,b) ≤ ε ‖y‖²

simultaneously for every v ∈ K, every input y and every interval with (b−a)sⱼ ≥ L. Thus `Generates.window_compact` gives convergence to zero when the scaled lengths diverge, including for arbitrarily moving intervals and moving bounded inputs. `Generates.survival_collapse` specializes to the return probability of one fixed state.

In a complete space `Generates.coherent_uniform` also gives, with a possibly different L,

    ‖∫ₐᵇ α(t) Uⱼ(t)v dt / (b−a)‖ ≤ ε

for every v ∈ K and every measurable complex weight with |α(t)| ≤ 1. The weights can depend on the cutoff. `Generates.coherent_compact` gives norm convergence to zero for diverging scaled lengths. The results concern averages and allow exceptional times with large return probability.

## Proof

Take n translates of the measured vector at times −iD/sⱼ for integers 0 ≤ i < n. The compact Gaussian limit makes all distinct pairwise overlaps at most η for fixed n and sufficiently large D and j, uniformly in the measured vector. If K has norm bound R > 0, `finite_bessel` bounds the sum of the n squared overlaps against one y by (R² + n²η) ‖y‖². Integrating this estimate over an interval enlarged backwards by its own length includes all n translations of the desired integral as soon as (b−a)sⱼ ≥ nD. The resulting coefficient is at most 2(R² + n²η)/n. Taking η = 1/n² and then choosing n sufficiently large yields the claim. Testing the weighted vector integral against arbitrary y reduces its squared overlap to the same transition estimate on the reversed interval by Cauchy–Schwarz. Testing against the average itself gives the norm estimate.
