# A classically quiet survey

Import `TorusGravitonSurveyQuiet` in `ADM.Quantum.Osgood.Pair.Survey`. The fixed
window, matched frames and unitary `Edge.travel` are the ones used by the
two-endpoint experiment.

## Uniform classical limit

For each norm-compact set \(B\) of normalized neutral input states and
each bounded measurable real \(f\) on all labels continuous at zero,
`quiet_uniform` proves
\[
 \sup_{y\in B,\ \beta\ {\rm matched},\ |x|,|t|\le a}
 \left|\operatorname{Husimi}_h(U_\beta(x,t)y;f)-f(0)\right|
 \longrightarrow 0\qquad (h\downarrow0).
\]
The input may vary with \(h\) inside \(B\). No occupation cap, energy
moment or rate of approach for \(B\) is assumed. The test need not be
translation invariant. The result uses the raw product topology on
labels, with the physical scaling \(\sqrt h\).

`probe_uniform` gives the corresponding vector norm bound on the full
Fock space. Every normalized finite particle approximation has a finite
per-mode occupation cap, eventually allowed by `Edge.cap_limit`.
Unitarity and the anti-Wick operator bound control the residual's
change by \((\operatorname{cap}(f)+|f(0)|)\|y-z\|\). Density gives the
result for each fixed state. A finite norm cover makes it uniform on
\(B\). For translation-invariant physical detectors `strong_uniform`
restricts the same bound to the neutral Hilbert space.

`Apparatus.quiet_accurate` combines the classical limit and the survey's
accuracy guarantee for the same \(h\) and input. The survey uses
measurements that vary with resolution.

## Spectral probabilities

Fix a real physical detector \(P\) with bounded invariant symbol continuous
at zero, let \(r=P(0)\), and write \(K_h\) for its anti-Wick operator at
scale \(\sqrt h\). `Spectral.law` constructs the scalar spectral measure
on the real spectrum by Riesz representation of the vector state on
the continuous functional calculus. `Spectral.integral` identifies every
continuous spectral expectation. The measure has mass one for a unit
vector \(v\), and `Spectral.centered` proves the exact identity
\[
 \int (\lambda-r)^2\,d\mu_{K_h,v}(\lambda)
       = \|K_h v-rv\|^2.
\]
The spectral law comes from the operator itself. The construction
uses no identification with the law of a symbol applied to a Husimi sample.

For a Borel event \(E\) with membership constant on \((r-\delta,r+\delta)\),
`Spectral.buffered_error` gives
\[
 \delta^2 |\mu_{K_h,v}(E)-{\bf 1}_E(r)|
       \le \|K_h v-rv\|^2.
\]
`Spectral.no_contrast` proves that at any fixed \(\delta>0\) the event
probability gap tends to zero uniformly over all such events, both
launch and readout pairs, and both inputs in \(B\). This controls all
unions of bins whenever one bin contains that neighborhood. A sharp
threshold at \(r\), or a bin boundary approaching it as \(h\) decreases,
has no such fixed margin. The result makes no assertion of total variation
convergence of the unbinned sharp laws or norm convergence of the states.

For a continuous event response \(g\) obeying
\(|g(x)-g(r)|\le L |x-r|\), `Spectral.response_bound` gives
\[
 \left|\int g\,d\mu_{K_h,v}-g(r)\right|
 \le L\|K_h v-rv\|.
\]
`Spectral.responses` is uniform over all such response functions at any
fixed \(L>0\). This also covers randomized detector events with a
common response bound even when a transition lies at \(r\).

## Lean dependencies

Build `TorusGravitonSurveyQuietBase`, `TorusGravitonSurveyQuietSpectral`
and `TorusGravitonSurveyQuiet` in order. The first imports
`TorusGravitonSurveyAccuracy` and `TorusGravitonEdgeQuiet`. The second
uses `Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic`
and `Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real`. All
dependencies were available in the existing cache and Mathlib overlays.
