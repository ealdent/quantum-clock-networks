# Moving detector densities on a periodic graph

The map on the cover is $ψ_s(x)=x+sV(x)$, with periodic $V$. For every smooth $V$ one open interval around zero works for every mark. The global inverse is $y↦y+\mathrm{undo}(V,s)(y)$. The arbitrary extension used away from this interval plays no role.

In `ADM.Slice.GraphFlux.ProperNormal`, `jac_eval` identifies the periodic scalar `jac d` with the real determinant of the Fréchet derivative of $x↦x+d(x)$. The chain rule gives reciprocal Jacobians at corresponding points. Both derivatives are invertible and both determinants strictly positive on the common interval by `pushSlot_exact`. Smoothness of the inverse in the parameter and position was proved in `SliceFluxMarkedInverse`.

For each fixed-frame scalar component $f$ of the detector, `pushSlot` is
$$f_s(y)=\det Dψ_s^{-1}(y)\, f(ψ_s^{-1}(y)).$$
The identity $f_s(ψ_s(x))\det Dψ_s(x)=f(x)$ holds exactly. The inverse displacement has first derivative $-V$, so the determinant has derivative $-\mathrm{div}\,V$. Hence $\dot f_0=-\sum_i∂_i(V^i f)$. The proofs use the actual Jacobian, including its sign.

`pushDensity_zero`, `pushDensity_smooth`, `pushDensity_exact` and `pushDensity_jet` give the result on both arrays of `GraphFlux.Data`. The derivative is exactly `drag V F` in every spatial jet. Spatial labels and their measure move. Tetrad indices label fixed components, so no derivative of a frame appears. This is a finite nearby push and its first derivative, with no assumption that the affine curve is a one-parameter group.
