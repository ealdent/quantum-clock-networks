# A logarithmic weight for two boundary intervals

Import `SliceHarmonicWeight` and open `ADM.Slice.Confidence.Harmonic`.
For \(0<a<b\) the weight is
\[
 W(a,b,z)=-\frac i\pi\bigl[
   \log(z+ib)-\log(z-ib)-\log(z+ia)+\log(z-ia)
 \bigr].
\]
Each argument of the principal logarithm has real part \(\Re z\).
Thus the negative real cut is avoided throughout the right half-plane,
including the imaginary axis except for the four endpoints.

- `SliceHarmonicWeightBase` proves `W_hasDeriv` on the closed half-plane
  at `Regular` points, `W_diff` in the interior, and `W_cont` at all
  regular points of the closed half-plane.
- `SliceHarmonicWeightBounds` expresses the real part as a difference
  of subtended angles divided by \(\pi\). At a fixed nonnegative real
  part the argument increases with the imaginary part. Nesting the
  angle intervals gives `W_bounds`, \(0\leq\Re W\leq1\).
- `SliceHarmonicWeightBoundary` gives `W_inside` and `W_outside`.
  At \(z=it\) the real part equals one for \(a<|t|<b\) and zero for
  \(|t|<a\) or \(b<|t|\). `regular_axis` supplies the regularity proof
  for \(|t|\ne a,b\). `W_zero` gives the full complex value at zero.
- `SliceHarmonicWeight` proves the complex derivative `W_origin`,
  real derivative `W_deriv` and one-sided limit `W_ratio_limit`,
  \[
     \lim_{x\downarrow0}\frac{\Re W(a,b,x)}x
          =\frac{2}{\pi}\left(\frac1a-\frac1b\right).
  \]

The bound `W_bounds` holds also for Lean's totalized logarithm at zero.
No continuity at the four singular endpoints is claimed. A use of a
boundary maximum principle must still handle these points separately.
