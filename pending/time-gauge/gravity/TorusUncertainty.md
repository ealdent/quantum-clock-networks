# What survives quantizing the torus atlas

The analytic ball forces both canonical standing-wave coefficients into intervals of half-width
\(r_i=t\exp[-(\lVert k_i\rVert_1+K_i)]\).
At fixed nonzero \(\hbar\), no preparation can have high probability for both tests across the tower. This remains true for experiments using only translation-invariant tests on the neutral Hilbert space. All results here concern two separate measurements on the same preparation.

## One Weyl pair

In `ADM.Quantum.TorusAtlas.Uncertainty`, `Spectral` gives sharp real observables by cuts and finite vector laws. `Weyl` assumes their characteristic functions and the exact Weyl relation
\(V(t)U(r)=e^{-i\hbar rt}U(r)V(t)\).
For closed intervals of arbitrary centers and half-widths \(a,b\ge0\), let \(P,Q\) denote their position and momentum projections. The formalized bounds are

\[
  \|QP\psi\|^2\le \frac{2ab}{\pi|\hbar|}\|P\psi\|^2,
  \qquad
  \sigma(P)+\sigma(Q)\le 1+\sqrt{\frac{2ab}{\pi|\hbar|}}.
\]

* `Weyl.shift` and `Weyl.disjoint` derive translated support directly from characteristic functions. For \(r>2a/|\hbar|\), every nonzero integer multiple of that translation moves the support of \(P\psi\) off itself. The corresponding Fourier coefficients of its momentum law vanish, even after subtracting the center of the momentum window.
* `fold_eq`, `folded_law` and `arc_mass` determine the pushforward under \(p\mapsto\cos(rp)\) from its cosine harmonics by a moment recursion and a bounded exponential series. This pushforward is the cosine of a uniform angle on \([0,\pi]\), with mass \(\|P\psi\|^2\). The window captures a fraction at most \(rb/\pi\). Taking the right limit gives `Weyl.overlap_sq`. Strict separation before this limit handles closed endpoints and zero widths.
* `Weyl.vector_bound` uses the cross term in \(\|P\psi+Q\psi\|^2\). `Weyl.sum_bound` takes a positive normalized real expectation of this operator inequality. The hypothesis covers real parts of states on bounded operators, including non-normal states. `Expectation.mixed_law` constructs arbitrary ensembles explicitly. Entanglement with spectators needs no independence assumption.

The excess is linear in the common half-width. We claim sharpness of the limiting ceiling 1, without claiming that this finite-window inequality attains the optimal overlap at nonzero widths.

## Actual coordinates and neutral measurements

`chart_widths` applies the atlas norm. `canonical_pair` identifies the coefficients by the metric pairing and the \(e^{2r}\)-rescaled momentum pairing and evaluates the pullback of the Liouville form after subtracting the exact volume differential. `uniform`, `high_limsup` and `high_sharp` allow frequency-dependent states and representations. `full_windows` bounds any proposed full-chart probabilities dominated by their respective one-coordinate marginals.

`Standing.representation` instantiates the Weyl hypotheses on the countable paired tensor tower. At site \(i\), the first coordinate has scale \(a_i\) and its Fourier momentum has scale \(b_i\), where \(a_i b_i=\hbar\). This is a choice of quantization. A single sine or cosine component mixes with its partner under torus translations. `positionSquare` and `momentumSquare` instead realize the two squared radii as sharp observables **on** `Torus.fixed e`. The paired Fourier map commutes with all these rotations.

`chart_disks` enlarges each square to its circumscribed disk of radius \(\sqrt2 r_i\), giving a necessary condition even modulo translations. For any fixed enumeration of sites and any reciprocal calibration, `neutral_bound` gives

\[
   \Pr(q_0^2+q_1^2\le2r_i^2)+\Pr(p_0^2+p_1^2\le2r_i^2)
   \le 1+\frac{2r_i}{\sqrt{\pi|\hbar|}}.
\]

`neutral_uniform` and `neutral_limsup` are uniform in the state and the calibration. `neutral_sharp` reaches limiting sum 1 with a sequence of pure neutral states by cutting the vacuum to one increasingly small position disk and normalizing. This uses positivity of the vacuum law on every neighborhood of the origin.

For a **fixed** normal preparation the statement is stronger. Whenever \(r_i/a_i\to0\), `position_vanish` gives strong convergence of the position cuts to zero. `momentum_vanish` gives the analogous result when \(r_i/b_i\to0\). The proof uses the remote-site vacuum law, diffuseness at zero, and local Fourier invariance of the reference oscillator. Thus `fixed_score` gives sum tending to **zero** for any fixed ensemble under both conditions, including constant nonzero scales. `dominated_zero` shows that a projection subordinate to every one of the shrinking tests in such a family must vanish.

These are obstructions to quantum localization in a particular classical analytic chart. They leave open extensions of its Hamiltonian away from the chart, finite-resolution observations, and simultaneous changes of frequency and Planck scale. A bound on particle number in the preparation is harmless if measurements still use the full Weyl operators. A genuinely finite-dimensional truncation cannot be assumed to obey exact Weyl covariance. The radial tests are necessary, with no converse or joint sharp phase-space measurement asserted.

## Verification

Compile `TorusUncertainty` modules in order `Spectral, Fold, Arc, Overlap, Sum, States, Chart, Limit, Phase, Position, Weyl, Radial, Neutral, Sharp, Tail, Fixed`. All passed Lean 4.24.0 with `-j2 --trust=0 -DwarningAsError=true`. The printed main results use only `propext`, `Classical.choice` and `Quot.sound`.
