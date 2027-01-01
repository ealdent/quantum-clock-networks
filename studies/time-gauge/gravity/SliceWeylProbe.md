# Real normalized probes on the spatial torus

Import `SliceWeylProbe` and open `ADM.Slice.Tidal.Smear`. The lighter import `SliceWeylProbeCombine` suffices for the coefficient product and support theorem.

For a `Profile δ`, `p.spatial` synthesizes the absolutely summable Fourier coefficients on the circle of period $2π$. Its real part `p.probe` is continuous and even. The proof recovers every prescribed coefficient by integration against the inverse character using normalized Haar measure. In particular the integral is one. The support is contained in $|\sin(x/2)|≤δ$.

The three-dimensional probe `p.probe3` is the spatial product over three axes. Its mean is one, its Fourier coefficient is exactly $\prod_i p.a(k_i)$, and it vanishes when the largest half-chord exceeds the radius. The coefficient is the multiplier used by `Tidal.area`. The proof uses probability Haar measure on each circle, with no extra factors of $2π$.

`p.combine q` has coefficient $p.a(n)q.a(n)$ by definition. The corresponding spatial probe is the normalized convolution. Because each probe is even this also gives the relative-displacement correlation. The half-chord triangle inequality gives support in radius $δ+ε$. This construction requires no smallness restriction, though the exterior statement becomes vacuous when the sum reaches one.

## Positivity for the concrete family

Nonnegative Fourier coefficients alone would not guarantee a nonnegative spatial probe. For the particular `profile hd hu` with $0<δ≤1$, the initial box autocorrelation is nonnegative pointwise. Each of the four sinc factors preserves nonnegativity. Indeed the time derivative of the unnormalized convolution is the mean of the values at the two translated endpoints. It is nonnegative, and the unnormalized convolution starts at zero. The proof differentiates the series using an absolutely summable majorant, including the zero frequency.

Consequently `profile3_bounds` gives a normalized, nonnegative individual spatial probe bounded by $(2π/δ)^3$. `Profile.combine_probe3` proves the convolution law for two different radii. No statement about positivity of an operator-valued tidal field follows from positivity of its smearing function.
