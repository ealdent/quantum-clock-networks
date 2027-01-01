# Leakage of the positive quadratic probe

`ADM.Quantum.Osgood.Quadratic.leakage w ρ` concerns the real anti-Wick symbol
\[
 G(z)=\bigl(\mathrm{stiffness}(Q)+l\,\mathrm{physicalMass}(Q)
             +4 e^{-4(s+t)}\,\mathrm{physicalMass}(P)\bigr)
\]
on the weakened, clipped, finite projection of `Noise.phasePoint`. The position weight may be anywhere in \(0\le l\le1\). For a fixed chart window and shear width, every frequency-matched frame \(\beta\), every retained set of sites of frequencies at most \(L\ge1\), every \(|t|\le a\), and every full Fock vector \(x\),
\[
 \|G.\mathrm{residual}\,x\|^2
 \le C\;\beta.\mathrm{hbar}\,L\,\mathrm{Re}\langle x,G.\mathrm{op}\,x\rangle .
\]
The squared norm on the left equals the expectation of the anti-Wick operator of \(G^2\) minus the square of the anti-Wick operator of \(G\). This measures the loss from multiplying in the Gaussian representation and projecting back.

* `TorusQuadraticLeakBand` derives the differential from `vacuumJet` and `massJet`. The coefficient \(l+\mathrm{lapWeight}\) occurs twice in the squared position derivative. Bound one copy by twice the squared band frequency and retain the other in the positive modal energy. This includes the shear block at zero mass.
* `TorusQuadraticLeakCost` applies `Pair.matched_gradient`, which supplies one inverse frequency and the Planck factor. The remaining single frequency is bounded by \(L\). Summing real blocks and signed labels costs a factor of at most four. One admissible constant is \(32(1+\mathrm{Pair.gradientFactor}(s,\rho,J))(2+\mathrm{timeBudget}(s,a))\), where \(J\) bounds the derivatives of the fixed clipping profiles.
* `TorusQuadraticLeak` first gives `relative_leakage` for any finite differentiable symbol whose first cost is pointwise bounded by a multiple of the symbol. `residual_first` controls each finite form, and `Spectator.forms` sums the forms over all spectator occupations. No assumption of a spectator vacuum or a product state enters the proof.

The estimate controls this positive observable. Comparing evolution operators also requires a bound on the remaining dynamical terms. The factor \(\beta.\mathrm{hbar}\,L\) need not vanish when the cutoff grows without a restriction on its rate.
