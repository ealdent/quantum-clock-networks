# Volume of the periodic near-coincidence set

Import `SliceVolume` and open `ADM.Slice`. For each $x$ in the marked period box and $r\ge0$, the closed set `coneCell x r` consists of points $y$ in the same box satisfying
\[
 |\sin x_i-\sin y_i|\le r,\qquad |\cos x_i-\cos y_i|\le r
\]
on all three axes. These are the six differences measured by the sine and cosine lapses. The constants added to the lapses cancel.

`measurableSet_coneCell` proves measurability. `coneCell_volume_le` proves
\[
 \operatorname{vol}(\mathrm{coneCell}(x,r))\le (2\pi/\sqrt 2)^3 r^3
\]
for ordinary Lebesgue volume. `coneCell_volume` hides the explicit positive constant.

In one coordinate the squared chord length is at most $2r^2$, so $\cos(x_i-y_i)\ge1-r^2$. Taking the representative $d$ of the difference with $|d|\le\pi$ and using $\cos d\le 1-2d^2/\pi^2$ gives $|d|\le\pi r/\sqrt 2$. Splitting an arc that crosses the boundary preserves the length bound. A radius at least $\pi$ already covers the full period. The three-dimensional set is a Cartesian product, including when $r=0$.

`SliceVolumeArc` imports `SliceSlopeFrame`, `Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds` and `Mathlib.MeasureTheory.Measure.Lebesgue.Basic`. No additional overlay was needed. Both modules pass serial Lean verification with `-j2 --trust=0 -DwarningAsError=true` using only `propext`, `Classical.choice` and `Quot.sound`.
