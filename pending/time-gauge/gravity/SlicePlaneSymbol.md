# Plane averaging of the clipped spatial metric

In `ADM.Slice.NeutralPoint`, `plane β ρ w h t x` proves exactly
\[
 \operatorname{circle}_1\operatorname{circle}_2(\operatorname{value}(x,0,1))
   =\operatorname{mean}(0,1)
\]
as functions on the full label space. `plane_spatial` gives the evaluated
formula for each label, integrating the metric at
\(x+p e_1+q e_2\) with \(p,q\in[0,2\pi]\), each with normalized Lebesgue
measure. Every point in that integral has first coordinate \(x_0\).
`plane_continuous` records continuity as a function of the labels.

For a smooth periodic function \(f\), the normalized circle average is
\(A_j f=f-(2\pi)^{-1}M_j\partial_j f\), where \(M_j\) is the first
moment of translates. Integration by parts proves this formula.
\(A_j\) commutes with all coordinate derivatives, kills derivatives in
direction \(j\), and preserves the full mean. For a divergence-free
column of \(q\), applying \(A_1A_2\) to its divergence gives
\(\partial_0 A_1 A_2 q_{0k}=0\). Thus the plane average has all three
derivatives zero and equals its full mean.

`atlas_transverse` uses the exact chart identity
\(q=e^{2s}(\delta+X)\) and the flat coordinate divergence of \(X\).
`plane_row` covers every row and column with the complementary two
translation directions. The equality holds for the actual clipped
infinite chart without a wavelength limit. It concerns the raw
covariant spatial block in this marking. It makes no such assertion
about nonlinear functions of the block, inverse entries or operator
commutators.
