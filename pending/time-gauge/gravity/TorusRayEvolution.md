# From approximate eigenvectors to a propagator phase

For a norm-continuous bounded self-adjoint Hamiltonian path on a complex Hilbert space, let
\(U_\kappa(r,t)\) solve the evolution equation with generator \(-i\kappa H(t)\).
Fix \(r\le t\) and a real branch \(h\) continuous on \([r,t]\).

* `TorusRayEvolutionUniform.lean` proves `Ray.uniform_residual`. If the same sequence of unit vectors \(x_n\) has \(\|(H(v)-h(v))x_n\|\to0\) for every \(v\) in the interval, convergence is uniform there. The defect operators form a norm-compact set. A finite cover by operator balls reduces the estimate to finitely many times.
* `TorusRayEvolution.lean` proves `Ray.approximate_phase`. If \(\|(H(v)-h(v))x\|\le\varepsilon\) throughout the interval, then

\[
\left\|e^{-i\kappa\int_r^t h(y)\,dy}x-U_\kappa(r,t)x\right\|
\le |\kappa|\,\varepsilon\,|t-r|.
\]

The proof differentiates \(e^{-i\kappa\int_r^v h(y)\,dy}U_\kappa(v,t)x\) with respect to the intermediate time. Unitarity preserves the residual norm. Extending \(h\) by its endpoint values permits an ordinary derivative at both endpoints.

* `Ray.scalar_phase` gives the exact phase above whenever \(U_\kappa(r,t)=zI\) and the uniform residual can be made arbitrarily small on a unit vector. Two such branches giving different phases therefore rule out scalar evolution. Only the exponentials must agree under scalar evolution, so accumulated phases can still differ by integer multiples of \(2\pi\).

The result includes zero coupling and intervals of length zero. It requires simultaneous control on a vector for the entire path. Independent approximate eigenvectors chosen separately at each time do not meet the hypothesis. No commutation assumption on the Hamiltonians is needed.
