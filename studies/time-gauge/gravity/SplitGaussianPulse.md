# Gaussian evolution on microscopic time intervals

Import `SplitGaussianPulse`. All declarations are in `ADM.SplitWick.Recovery`.

Let J preserve the polynomial Gram product and have dense range. Let Aⱼ be symmetric on the polynomial tests. The unitary groups Uⱼ have derivative −i(Aⱼ−eⱼ) on those tests at zero, with arbitrary real subtractions eⱼ. For sⱼ > 0 set Bⱼ = Aⱼ/sⱼ. The `GaussianMoments` hypothesis is that, for each fixed polynomial pair u,v and each fixed k,

    ⟨u,Bⱼᵏv⟩ → gₖ(V) ⟨u,v⟩,

where g₀ = 1, g₁ = 0, gₖ₊₂ = (k+1)Vgₖ. This is a hypothesis about the regulators. The result also applies to V = 0 and does not require divergence of sⱼ.

If tⱼ → t and xⱼ → x, yⱼ → y in norm, `Generates.gaussian_moving` gives

    exp(−i eⱼ tⱼ/sⱼ) ⟨xⱼ,Uⱼ(tⱼ/sⱼ)yⱼ⟩ → exp(−Vt²/2) ⟨x,y⟩.

`Generates.gaussian_joint` gives uniformity on compact sets of triples (t,x,y). For one unit v, `Generates.gaussian_survival_uniform` gives |⟨v,Uⱼ(t/sⱼ)v⟩|² → exp(−Vt²) uniformly on compact time sets. This is a matrix element law. The fixed-time microscopic limit for t ≠ 0 and V > 0 has strictly smaller norm than a unitary image of a nonzero vector.

## Proof

The more general `Pulse.gaussian` needs bounded continuous solutions of the weak test equations whose initial states converge in norm. Phase cancellation reduces the derivatives of the k-th tests on r ∈ [0,1] to −itⱼ times the next test. A telescoping finite Taylor polynomial and the fundamental theorem of calculus bound the degree n−1 remainder by

    |tⱼ|ⁿ ‖J(Bⱼⁿu)‖ C / n!

for an orbit norm bound C. At fixed n symmetry makes the squared norm a moment of order 2n. After the cutoff limit the square of the error bound is at most (2|V|t²)ⁿ ‖Ju‖² C² / n!, which tends to zero. Thus no power series for the individual cutoff groups is assumed. Pairing consecutive terms of the limiting polynomial gives the exponential series. Density and uniform norm bounds extend the result to arbitrary vectors.
