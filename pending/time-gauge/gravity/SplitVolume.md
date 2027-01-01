# Volume weights and the pullback of an ADM metric

All results are in `ADM.Split.Finite.GNS`.

`SplitVolume` represents a volume density by a smooth strictly positive periodic function ρ. Its weight is the positive square root of ρ¹¹ and has a smooth reciprocal. The flat density has weight one. Under a positive Jacobian J and a positivity-preserving pullback σ, the density becomes J σρ. The weight then obeys

\[
w(J\,\sigma\rho)=\sqrt{J^{11}}\,\sigma(w(\rho)),\qquad
w(J\,\sigma\rho)^2=J^{11}\,\sigma(w(\rho)^2).
\]

`SplitVolumeStretch` specializes this identity to φ(x) = (x₀ + a sin x₀, x₁, x₂) with |a| < 1 and J(x) = 1 + a cos x₀. A nonzero a changes the flat density.

`SplitVolumeTensor` constructs the two-index pullback of an arbitrary smooth tensor q. The first coordinate contributes J for each index equal to zero. The result on tangent vectors u and v is exactly q at φ(x) applied to Dφ(x)u and Dφ(x)v. Its determinant is J² σ(det q). Both smaller leading principal minors also gain J², which preserves the ADM admissibility criterion and pointwise positive definiteness. This includes all mixed metric entries.

`SplitVolumeMetric` transports an actual configuration in `ADM.Quantum.Q`, including the scalar field. Its canonical ADM volume is exactly the transported density by positivity and the determinant identity. Integrals of pulled-back scalars against this transported metric volume agree with the original integrals. For a flat starting metric the resulting ADM volume equals J.

The tensor and configuration results apply to this explicit stretch family. The abstract weight law uses the stated positivity assumptions. The choice of exponent eleven comes from the lapse covariance condition in `SplitCovarianceADM`.
