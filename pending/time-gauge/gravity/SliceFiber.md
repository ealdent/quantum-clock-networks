# Homogeneous operator metrics on the translation space

Namespace `ADM.Slice.Fiber`. Import `SliceFiber` for the algebraic construction, `SliceFiberFrame` for a general path of events, or `SliceFiberEinstein` for the actual atlas application.

## Algebraic inputs and outputs

`Coeff` takes slice time \(t\), history coordinate \(\eta\), then two spacetime indices. `none` denotes time and `some i` a spatial direction. `Bounds A` requires continuity and boundedness in \(\eta\) separately for each \(t,i,j\). `DualAt G g t` requires symmetry of \(G\) and the two pointwise matrix identities \(Gg=gG=1\) at time \(t\).

`inverse G hG` contracts covectors with the four-by-four matrix of multiplication operators for \(G\). `metric g hg` is the corresponding lower-index block. `onBox` proves both matrix identities at operator level. Since every coefficient is multiplication on the same \(L^2(\mathbb R)\), even different-time and different-event contractions commute. `graphLaw` therefore holds for every frame whose horizontal jets lie in its domain on the marked box at the selected time.

`realized_constant` normalizes the integral by the inverse mass of the box, \((2\pi)^{-3}\). Every spatially constant double-commutant reading then equals an actual admissible spatial mean. `fits_metric` and `fits_inverse` cover each component, and `fits_sum` covers finite real combinations. `fits_view_metric` and `fits_view_inverse` give the exact Heisenberg reading \(U_{-t}M_f U_t\) whenever the selected coefficient equals \(f(\eta+t)\). `entry_view_iff` also proves necessity of this equality everywhere in \(\eta\).

## Evaluation on a spacetime segment

`CoveredPath f p` requires each history \(\eta\mapsto p(t,\eta)\) to be continuous with image in a compact subset of the covered events. The bounds on both index positions follow from the frame's automatic smoothness there. `CoveredPath.dual` derives the component equations using the frame inverse.

For `q : Segment u a T ε γ` and gauge `b`, fix \(x\) and evaluate `Einstein.segmentFrame b q` at

\[
 p(t,\eta)=(\max(-T,\min(T,\eta+t)),x).
\]

`segment_metric_entry` and `segment_inverse_entry` identify the entries at every time as exact translates of `covSignal` and `invSignal`. For \(|t|\le T\), `segment_fits_metric b q x i j ht` and `segment_fits_inverse b q x i j ht` prove `Fits` using this same frame. `covSignal_eq` recovers the original unmodified atlas line element on the observation interval.

If the initial translation charge vanishes, `segment_ricci` evaluates the original Einstein equation at every sampled event. The spacetime derivatives are taken before endpoint clipping. This gives no curvature assertion for a metric differentiated through the clipping function. Spatial labels of the lifted operators all refer to the chosen \(x\). For an inhomogeneous metric this is a single-point reading, without reconstruction of its full spatial dependence. The construction establishes `GraphLaw` and `Fits`. A realization of the seven-lapse generator tests, or a derivation of translation dynamics from the constraints, would require more input.
