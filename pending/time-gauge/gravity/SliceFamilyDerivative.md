# Time regularity of the spacetime entries

For any atlas gauge and segment with $T>0$, `Family.smooth_upper` and
`Family.smooth_lower` give $C^\infty$ time dependence in operator norm for
every fixed spatial point and each entry of the contravariant and covariant
metrics. `Family.deriv_upper` and `Family.deriv_lower` are the single-time
statements. No small-time restriction is needed on the extended family.

Write a symbol as $Y_t(r)=f(d(r),t)$, with the continuous sampling map
$d=\operatorname{index}(T,\cdot)$ taking values in the compact band.
The real function $f$ is jointly smooth by the frame theorems. For the
inverse entries, equality of the scalar inverse on the common patch with
the unrestricted scalar follows from coverage and `restrict_scalar`.
The fixed sampling map need only be continuous.

The sampled partial derivative is a bounded continuous symbol at each
time. Compact uniformity gives continuity in multiplier norm. The
one-dimensional mean value theorem at each $r$ places its difference
quotient at an intermediate time within $|h|$ of the evaluation time.
The multiplier isometry bounds all those errors by the same modulus of
continuity. Thus `Sampled.norm_rate` identifies the operator-norm derivative,
and iteration gives `Sampled.smooth`. Outside the central time window this
concerns the smooth cut and common frame used to define the family. It
does not extend an original Einstein solution beyond its given segment.
