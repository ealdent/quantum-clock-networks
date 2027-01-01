# A uniform spacelike graph criterion

Import `SliceCone` in `ADM.Slice`. If every horizontal immersion jet at time \(t\) lies in the open frame domain, `slopeCone_frame_realizes` gives a single \(C>0\) for the closed fundamental box. The hypothesis for two events is
\[
 C|s-t| < \max_{i=1,2,3}\max\{|\sin x_i-\sin y_i|,|\cos x_i-\cos y_i|\}.
\]
`ConeGraph.gap` is this maximum, `ConeGraph.gap_gt_iff` converts it to the coordinate witness in the theorem, and `ConeGraph.separated` recovers torus separation. The conclusion gives a periodic smooth graph through both events for every slope pair in a neighborhood of \((0,0)\). All its immersion jets over the box lie in the frame domain.

`ConeGraph.tube` obtains a common height and operator-norm slope tolerance \(\delta>0\) by compactness. Set \(C=(\pi+2)/\delta\). For a witnessing sine or cosine \(\chi\) and \(\Delta=\chi(y)-\chi(x)\), use
\[
 F_0(z)=t+\frac{s-t}{2}\left[1-\cos\left(\pi\frac{\chi(z)-\chi(x)}{\Delta}\right)\right].
\]
Its endpoint slopes vanish. Its height change is at most \(|s-t|\) and its slope at most \(\pi |s-t|/(2|\Delta|)\). Since \(|\Delta|\le 2\), both are below \(\delta\). `ConeGraph.perturb` adds the zero-height two-slope family from `SliceSlopeFrame`. Compactness and continuity of the jets retain admissibility.

Only \(C\) is uniform. The neighborhood of the two slopes may shrink with the events. The criterion is sufficient and makes no optimal light-speed or distributional claim.
