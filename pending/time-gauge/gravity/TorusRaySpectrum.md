# Spectrum from a continuous family of saturated energies

Let \(U=U_\kappa(r,t)\) be the unitary propagator of a bounded, norm-continuous, self-adjoint path. The approximation criterion `Approx U z` requires a unit vector with arbitrarily small norm residual \(\|Ux-zx\|\).

* `TorusRaySpectrumPhase.lean` proves `phase_approx`. A continuous branch \(h\) on \([r,t]\) contributes \(e^{-i\kappa\int_r^t h}\) to the approximate point spectrum whenever, for each tolerance, one unit vector approximates the instantaneous eigenvalue \(h(v)\) at every time \(v\) in that interval. This follows from the error estimate in `TorusRayEvolution`.
* The theorem `circle` takes a continuous family of integrated energies \(f(\theta)\) with approximate phases \(e^{-i\kappa f(\theta)}\). If \(|\kappa|\,|f(\pi)-f(0)|\ge 2\pi\), every phase is approximate. The intermediate value theorem applies after shifting the desired argument by an integer number of turns. No monotonicity is needed.
* `TorusRaySpectrumPoints.lean` proves that an approximate eigenvalue belongs to the spectrum. A bounded inverse would violate the unit norm condition when the residual is sufficiently small. Also \(\|U-zI\|\ge |w-z|\) for every approximate eigenvalue \(w\).
* `TorusRaySpectrum.lean` combines these facts with the unitary spectral bound. Under the full-turn hypothesis, `circle_spectrum` gives

\[
 \sigma(U)=\{w\in\mathbb C:|w|=1\},
 \qquad \|U-zI\|=1+|z| \quad(z\in\mathbb C).
\]

The matching lower bound uses a phase opposite to \(z\). In particular the propagator has operator-norm distance exactly two from every scalar phase. The unit vectors may vary with the phase and tolerance. This gives no assertion about spectral type, existence of eigenvectors, or the behavior of a prescribed initial state. The full-turn condition is sufficient only.
