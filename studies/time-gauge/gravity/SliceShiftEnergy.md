# Every real energy expectation in the translation model

Import `SliceShiftEnergy`. On \(L^2(\mathbb R)\), write \(U(t)\psi(r)=\psi(r-t)\). The theorem `ADM.Slice.Shift.attains_all_times` gives, for each \(e\in\mathbb R\), a unit vector \(x\) and one vector \(w\) such that for every real \(t\),
\[
 (U(t)x)'=U(t)w,\qquad -\operatorname{Im}\langle U(t)x,U(t)w\rangle=e .
\]
In particular, `Shift.attains t e` proves `Attains unitary t e`. The sign uses the convention \(U'=-i H U\). The expectation range has neither a lower nor an upper bound. The theorem asserts no energy eigenstate or spectral resolution.

## Density and the moving observable

`SliceShiftEnergyDense` depends only on Mathlib. For a jointly continuous linear group on a complex Hilbert space, define
\[
 A_\delta x=\delta^{-1}\int_0^\delta U(r)x\,dr.
\]
The fundamental theorem of calculus gives \(A_\delta x\to x\) as \(\delta\downarrow0\). The group law shifts the integration interval, so
\[
 (U(t) A_\delta x)'=\delta^{-1}(U(t+\delta)x-U(t)x).
\]
Thus `ADM.Slice.orbit_dense_all` gives a common dense set of differentiable vectors at every time, and `orbit_dense U hu h0 ha t` gives the individual-time version. These facts require no operator-norm continuity of \(U\).

`SliceShiftEnergyReading` uses the existing translation covariance and faithful multiplication algebra. The Heisenberg translate of multiplication by \(\sin r\) is multiplication by \(\sin(r+t)\). The addition formulas reduce differentiation in operator norm to two scalar derivatives. The rate multiplies by \(\cos(r+t)\), commutes with the reading, and has norm one for every \(t\). The verified theorem `EvolvesAt.unrestricted` now gives each energy expectation. Translation of the initial derivative and preservation of inner products give the same expectation for the entire orbit.

This example shows the role of energy semiboundedness for a moving reading with a commuting rate. The sine observable is periodic and cannot by itself distinguish arbitrary real times. No spatial metric fitting assumption is asserted here.
