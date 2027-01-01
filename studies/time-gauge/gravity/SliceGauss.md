# Positive-energy Gaussian clock packets

Import `SliceGauss` and open `ADM.Slice.Hardy`. Frequency is the positive generator of the existing translation flow. Every constructed state belongs to its strong domain.

## Resolution and confidence

`gauss_energy` takes a lower frequency \(a>0\), any prescribed mean energy \(E>a\), and any time half-width \(\delta>0\). It gives a unit state whose spectrum throughout the orbit lies in \([a,2E-a]\), with generator norm at most \(2E-a\). At every time \(t\) the embedded state differs from the translate of one fixed unit comparison vector supported in \([t-\delta,t+\delta]\) by at most
\[
2\exp[-(E-a)\delta/2].
\]
`gauss_band` uses \(a=1/\delta\) and \(E=(1+R^2)/\delta\) for every \(R>0\).

`gauss_confidence` bounds the probability outside this window by \(\varepsilon\) at every time, for \(0<\varepsilon\le 1\). The exact mean is \(a+\log(4/\varepsilon)/\delta\), the spectral cap is \(a+2\log(4/\varepsilon)/\delta\), and the norm error is at most \(\sqrt{\varepsilon}\). `gauss_localize` states the norm-error version at \(a=1/\delta\).

## Proof

Cut the normalized Fourier-invariant Gaussian on \([-R,R]\). The discarded probability is at most \(e^{-R^2}\) by comparison to outward translations of the positive and negative half-densities. Write \(c\) for the norm of the cut and \(g\) for its normalization. The distance from \(g\) to \(c\) times the original vacuum equals the original truncation error. The inverse Fourier transform of \(g\) therefore lies within \(2e^{-R^2/2}\) of \(g\). Modulate both vectors by the same carrier, then dilate by \(\delta/R\). The spectral density is even about its carrier, which fixes the mean exactly. The compactly supported comparison lives in the ambient line space. Only the band-limited preparation is required to have positive energy.

## Uniform Einstein clock rate

`tracks_of_leakage` controls the fractional rate loss by \((1+\mathrm{rateFactor})\) times the initial probability outside \([-T/4,T/4]\). On this interval the translating multiplier obeys the exact launch slope bound throughout \(|t|\le T/4\). On its complement the uniform cutoff Lipschitz estimate controls the worst negative slope. Integrating the two pointwise bounds uses the probability directly.

For \(0<\eta\le 1\), `gauss_budget` supplies one state up to dilation with mean \(P/T\) and band \([1/T,(2P-1)/T]\), where
\[
P=1+4\log\!\left(4(1+\mathrm{rateFactor})/\eta\right).
\]
The state satisfies `Tracks η T` simultaneously for every admissible launch of duration \(T\). For each launch, the existing binary effect has a probability increment at least \((1-\eta)\) times the launch speed times elapsed parameter across the whole quarter-window. The effect can depend on the launch. The independent time-window probability bound concerns the ambient position measurement compressed to the positive-frequency sector. These are sufficient budgets and make no optimality or single-shot precision claim.
