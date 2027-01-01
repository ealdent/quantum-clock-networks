# Spatial Parseval identities for the infinite TT frame

Import `TorusStaticMass` and open `ADM.Quantum.Osgood`. For every `x : TorusAtlas.Coord`, `modalSlope_frame` gives the sum of squared first derivatives and `modalCurve_frame` gives the sum over all ordered second derivatives, including mixed derivatives. Both use `TorusSpace.avg`, the integral over the full three-torus divided by `(2π)³`.

The homogeneous shear has zero spatial derivative. Testing the weak Fourier expansion of the remaining field against `−ΔA` multiplies each reading of `A` by `K²`. Periodic integration by parts transfers one derivative to the frame. Taking `A = frame x` and then `A = −Δ(frame x)` gives `modalSlope_hasSum` and `modalCurve_hasSum`. The second calculation uses commutation of spatial derivatives.

Both series converge unconditionally. Since each nonzero lattice frequency satisfies `1 ≤ K`, termwise comparison gives `modalSlope_le_modalCurve`. No cutoff, smallness condition, or extra summability hypothesis is required.
