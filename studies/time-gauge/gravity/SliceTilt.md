# Independent tilts recover the inverse metric

`ADM.Slice.tilt_metric_commute` proves (5) of `OperatorMetric.md` for two fixed symmetric real bilinear forms `G H : TiltMetric A`, where `A` is an associative normed real algebra. For each slope pair in a neighborhood of zero in `X × X`, it assumes normals satisfying (4) and componentwise commutation across the events. The normals may depend on the entire pair. No commutation within either event, square root choice, or regularity of the normals is required. The separate-field version is `tilt_metric_commute_of_normals`.

For \(k(p)=(1,-p)\), the contractions \(\beta=n^0-\sum_i p_i n^i\) commute across sites, so their squares commute. By (4) these squares are the negatives of the diagonal evaluations. Homogeneity extends each diagonal test to a neighborhood of \(e=(1,0)\), since \((r,x)=r k(-x/r)\) there. Writing \(Q(w)=G(w,w)\), symmetry gives
\[
Q(e+t(u+v))-Q(e+tu)-Q(e+tv)+Q(e)=2t^2G(u,v).
\]
Choose any sufficiently small nonzero \(t\). Applying `tilt_polarize` at each event yields `Commute (G u v) (H w z)` for all four covectors.

Given this conclusion as `h`, `tilt_entries_commute h` gives (5) for `tiltMatrix G` and `tiltMatrix H`. Time is `none` and space is `some i`. With two-sided matrix inverses, `tilt_inverses_commute (tilt_entries_commute h)` gives the corresponding covariant entries. The inverse argument commutes a constant diagonal matrix through the inverse and works over any semiring.

The independent realizability of the slopes and the two-point normal commutation from (3) are inputs. No time differentiation or diagonal limit is used here.
