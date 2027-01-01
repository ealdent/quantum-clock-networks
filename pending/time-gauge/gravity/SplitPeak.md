# Positive vacuum variance of the on-site kinetic term

Import `SplitPeak`. For each lattice parameter n and site s let K be the Wick quantization of `expand n SplitADM.kinetic s` in the unit-amplitude site family `ADM.Split.Peak.F n`. Lean proves

* `kinetic_support` gives exactly ten letters, all at s, in every term with a nonzero coefficient.
* `kinetic_centered` gives a zero vacuum mean.
* `kinetic_variance` gives one real V > 0 such that ⟨1,K²1⟩ = V for all n and s.

## Proof

[SplitPeakBase](SplitPeakBase.lean) proves that an injective relabeling preserves the factorial Gram product. It also shows that Wick quantization of a product of symbols, applied to the vacuum, multiplies the corresponding creation polynomials. The placement of the vacuum matters here. A product of already quantized operators can have additional contractions.

[SplitPeakCreate](SplitPeakCreate.lean) follows the determinant, the lowered momentum, and the two tensor contractions. It checks degree and creation polynomial simultaneously. The resulting nine-variable polynomial `created` uses the symmetric part of the variable matrix for Q and i times that matrix for P. At every site, K1 is this same polynomial with the site attached to each variable name.

[SplitPeak](SplitPeak.lean) evaluates the polynomial at the identity matrix. The determinant is one, the first tensor contraction is −3 and the squared trace is −9. Thus −3 − (−9)/2 = 3/2. This value proves that K1 is nonzero. Its squared Gram norm gives V, independently of the site and cutoff. The evaluation 3/2 is a witness of nonvanishing and does not specify the variance numerically.

This result is local to the unit-amplitude site representation. Applying it to sums of regulated constraints also requires control of the terms involving different sites and the external states.
