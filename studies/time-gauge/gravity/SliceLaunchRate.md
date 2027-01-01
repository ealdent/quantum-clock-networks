# Initial normal rate for homogeneous vacuum launches

Import `SliceLaunchRate` for the results in `ADM.Slice.LaunchRate`. The input is an existing `Motion.Launch` on an Einstein atlas of log scale \(s\) and nonzero branch \(c\). The choice of any of the five orthonormal trace-free slots is allowed.

At time zero the spatial metric is \(e^{2s}\delta\). Translation invariance and orthogonality to constant trace-free tests force the corrected momentum to be \(e^{-2s}p B_j + r\delta\). The scalar constraint and the traced velocity equation give
\[
3cr=e^{-s}(2 e^{-4s}p^2-3r^2),
\qquad (c+2e^{-s}r) N=-4.
\]
Eliminating \(r\) recovers the unsigned rate in the actual metric at every spatial point,
\[
  |N|^{-1} = \sqrt{c^2/16 + e^{-6s}p^2/6}.
\]
The correction is essential to this exact identity. The proof uses neither a linearized constraint nor a choice of root of the quadratic trace equation.

* `rate_eq_iff` identifies equality of the rates with equality of absolute kick magnitudes at fixed \(s,c\).
* `lapse`, `normal`, and `raised` give the inverse physical lapse, the future normal \((|N|^{-1},0)\), and the full raised covector \(e^{-2s}\ell\) in horizontal coordinates. The diagonal coordinate component is `up`.
* `ratio` computes the sampled normal ratio as the second rate divided by the first, allowing different slots, gauge witnesses, durations, and clock intervals.

These are initial-surface identities in the marked Einstein chart. They make no identification of physically distinct spacetimes after arbitrary changes of marking.
