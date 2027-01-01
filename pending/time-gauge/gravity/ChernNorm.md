# The Chern–Simons self-contraction is nonnegative and nontrivial

Write \(S=I[\mathrm{CS}]\) for the integrated label in the fixed periodic frame. Write \(P^{ij}\) for its metric momentum in the existing ADM normalization. The scalar component vanishes. For a smooth lapse \(N\), [ChernNormPair.lean](ChernNormPair.lean) proves

\[
\Gamma_N(S,S)=\operatorname{avg}\!\left[
  \frac{N}{\sqrt{\det q}}\,P^{ij}q_{ik}q_{j\ell}P^{k\ell}
\right].
\]

* The conformal and scalar tests of [ChernDerivative.lean](ChernDerivative.lean) give zero when the smearing is the trace \(q_{ij}P^{ij}\) or the scalar momentum itself. The mean of the square vanishes in each case. Smoothness and positivity of the normalized torus integral force both fields to vanish pointwise.
* [ChernNormTensor.lean](ChernNormTensor.lean) factors the positive metric at each point as \(B^\mathsf{T}B\). The remaining quadratic form is the sum of squares of the entries of \(BPB^\mathsf{T}\). It is strictly positive wherever \(P\ne0\).
* For \(N\ge0\) the mean is nonnegative. For \(N>0\) everywhere it is strictly positive precisely at configurations with nonzero momentum. [ChernNormSegment.lean](ChernNormSegment.lean) takes two configurations of values 0 and 1 from [ChernFamily.lean](ChernFamily.lean). Positive definiteness holds along their affine segment, where the mean value theorem gives a nonzero tested derivative at an interior point.

Consequently [ChernNorm.lean](ChernNorm.lean) proves on the entire polynomial wave domain that

\[
[[H_{u,\Lambda}[N],M_S],M_S]=-2 M_{\Gamma_N(S,S)}\ne0
\]

for every strictly positive lapse, every admitted interaction and every real cosmological constant. This is an off-shell operator calculation. No physical Hilbert space, operator closure or on-shell spectrum enters the argument.

## A limitation of the Chern–Simons coordinate alone

[ChernNormScale.lean](ChernNormScale.lean) proves that for a single fixed configuration with nonzero momentum, rescaling \(q\mapsto e^s q\) keeps \(S\) and the scalar unchanged while multiplying \(\Gamma_N(S,S)\) by \(e^{-3s/2}\). Thus for every strictly positive lapse the pairing realizes all positive real values on that one orbit. No function of \(S\) alone can give the double-commutator coefficient on the full configuration space.
