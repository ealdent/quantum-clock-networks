# Smooth lapse and shift for arbitrary surface velocities

Import `SliceSpan`. In `ADM.Slice` fix a spacelike immersion jet \(z=(p,E')\) in the domain of `f : Frame`. The adapted map
\[
 A_z(r,u)=r n(z)+E'u
\]
is a continuous linear equivalence (`Frame.spanEquiv`) by `Lorentz.splitting`. The operator `Frame.coefficients` is its inverse. `Frame.coefficients_smooth` uses smoothness of the normal and smooth inversion of invertible linear maps. This step requires no separate smoothness hypothesis on the spacetime metric. `Frame.coefficients_formula` identifies the components with
\[
 A_z^{-1}v=\big(-g_p(v,n(z)),\ (g_p(v,E'\,\cdot))^\sharp\big).
\]

For a surface \(E\) and any velocity field \(U\), `lapseOf f E U` and `shiftOf f E U` take the two components of \(A_{jE}^{-1}U\). `deform_span hz U` reconstructs \(U(x)\) at each good jet, and `deform_span_iff hz U N S` proves uniqueness of these coefficients at that point. `deform_span_near he hz U` gives equality on a neighborhood by continuity of the jet and openness of the patch.

`lapseOf_smooth he hz hu` and `shiftOf_smooth he hz hu` give smoothness at \(x\). `smooth_deform_span` gives a representation of the whole velocity field whenever the whole surface stays in the patch and both fields are smooth. `lapseOf_plot` and `shiftOf_plot` give joint smoothness in the spatial point and parameters in any real normed parameter space when both fields are jointly smooth.

This spans the kinematic variations of a parametrized surface. It does not require every finite displacement to be an admissible immersion or prove reachability of one surface from another.
