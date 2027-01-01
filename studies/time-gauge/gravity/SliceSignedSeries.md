# Signed series at the first characteristic root

Import `SliceSignedSeries`, built from `SliceSignedSeriesBase` then `SliceSignedSeriesCompare`. All results are in `ADM.Slice.Signed`.

For a signed band with \(0<b<a\le1\), write \(q(t)=(1-at)(1-bt)\), \(s=((a-b)/2)^2\). For a positive normalized mean \(m\), let \(F_n,G_n\) be its signed averages of the coefficients of \(r\sqrt{q(t)}\) and \(rs/q(t)^{3/2}\). Here \(r\) can have both signs.

* `p.F_sum m pk hb ht` gives the actual root mean as a sum on **all** of \(|t|\le1\). This includes \(t=1\) where the pointwise root can vanish.
* `p.G_sum m pk hb ht Y he` gives the inverse cubic row for \(|t|<1\). No finite value is asserted for this row at a characteristic endpoint.
* `p.F_majorant m pk hb` bounds \(|F_n|\le u_n M_n\) with summable \(u\) and \(M_n=m(a^n)\).
* `p.square_bound m pk hb` gives the same form of estimate for the Cauchy square of \(F\).

The unsigned root has nonpositive coefficients beyond degree zero. Its partial losses at unit argument are bounded by the existing finite endpoint estimate. This gives absolute summability, and radial continuity identifies the boundary values without differentiating a singular root.

Compactness supplies \(0<\rho=\max b/a<1\). Comparing each nonnegative binomial term against the fixed pair \((1,\rho)\) retains the factor \(a^n\) for the root and \(a^{n+2}\) for the inverse cubic row. A single finite constant \(K=2+((1-\rho)/2)^{-2}\) covers both estimates, including the root's constant and linear terms. The inequality \(M_i M_j\le M_{i+j}\) then makes \(u*u\) a summable majorant for the normalized square. No sign restriction on the averaged coefficients is needed.
