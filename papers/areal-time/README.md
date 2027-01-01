# Reading areal time from an unknown quantum state in polarized Gowdy cosmology

[Working PDF](paper/areal-time.pdf) · [LaTeX](paper/areal-time.tex) · [Literature comparison](../../studies/emergence-research/AREA-LITERATURE.md) · [Contributions](AUTHORSHIP.md)

This draft follows the [instantaneous oscillator study](../../studies/emergence-research/AREA-PHASE.md). It asks when an observer can recover the area label of a slice of the reduced polarized vacuum Gowdy model. The reduction already uses area as time. The argument does not construct time in the unreduced theory.

The preparation condition weights the occupation of harmonic $j$ by $j^p$. There are two different thresholds.

* **Can one read the label?** Raw momentum with reciprocal gains needs $p\ge1$, relative position powers need $p\ge3$, and an unknown common shift with independent reciprocal gains generally needs $p\ge5$. Section 11 gives the qualifications and the exact loss of identification for an allowed half shift in the instantaneous convention.
* **Does the condition allow a whole history?** For the instantaneous vacuum this holds below $5$. For full WKB iteration $n\ge1$ it holds below $4n+3$. At and above the threshold, finite occupation at two distinct areas is impossible for that reference. The exact transported reference has no finite upper threshold.

Sections 7–11 give numerical-budget bounds and many-preparation limits. Section 12 counts the increase in the scaled field Hamiltonian from balanced dilation measurements on systems at a common area. These systems may be jointly entangled under the total occupation allowance $mE$. For bandwidth and copy count tending to infinity and a sufficient occupation weight, consistency requires and suffices that $\min(R,m)\mathcal B$ diverge. Here $R$ counts coherent interactions per independently initialized meter, $m$ counts copies, and $\mathcal B$ bounds the total expected field energy added. The result excludes apparatus costs.

Section 13 derives an exact many-copy risk under the joint allowance at fixed bandwidth. A shared draw between two Gaussian states per label suffices for the lower bound. Raw momentum with an instantaneous vacuum has the same limiting worst-case risk on the full interval as independent preparations. For two prescribed slices, even a rare shared draw can create a strictly positive error where independent preparations would give perfect asymptotic discrimination.

For position readings and calibrated collective measurements the same section gives an explicit finite-copy upper bound by measuring groups of $M$ doublets. Appendix B uses Hardy's inequality for recorded power and a radial wavelet measurement for canonical data. For the instantaneous vacuum the exact limiting values on the full interval survive arbitrary correlations, including the calibration penalty at $p=4$.

Section 14 and Appendix C characterize when the exact constants hold as bandwidth and sample size increase together. Above the critical exponent $2\nu-1$ every available scale in (14.1) must grow faster than $N$. At equality only their logarithms need keep up. With one pair per system and $p=4$, reaching the leading position constant requires $m/N^5\to\infty$ at fixed positive $E$.

Section 15 withholds an auxiliary clock record until the estimate is made. For arbitrary correlations, the exact fixed-bandwidth mean risk under one overall budget follows from two pairs of marks. A conditional guarantee at marks of mass at least $q$ replaces $E$ by $E/q$ with the same heat allowance in the rate. At $p=1$, rare marks can stay unreliable even when the mean squared error vanishes.

Section 16 and Appendix D impose a single orbit of the reduced dynamics. The minimum occupation budget for a probability law of clock readings leaves an exact residual budget for the unknown state. For the instantaneous convention at $p=4$, equal readings at $1$ and $1+h$ cost $\pi h/128+O(h^2)$ as $h$ decreases to zero. With the transported Hankel reference the minimum is zero. The single-orbit assumption removes the rare-mark penalty below the propagation threshold.

The end of Section 16 treats average heating on a known clock law. The raw result is unchanged. At unknown shift and $5<p<p_{\rm c}$ a fixed multiple of $B_0$ in (16.7) can attain the leading precision exactly when the mean of $(v-l)^{-1}$ is finite. In the finite case the necessary and sufficient multipliers agree up to constants. The interaction can use a preliminary reading, including when the two groups of systems are entangled.

Section 17 and Appendix E quantify imperfect evolution. In the transported frame the mean excitation is bounded by $E$ and the integrated squared speed with weight $(1+K)^a$ by $\delta^2$. For raw momentum at finite energy, put $S=1+\log(1+\min(N,m,m\mathcal B,R\mathcal B))$ and omit heat entries for unrestricted measurements. The minimax worst-mark mean squared error has order $\min(1,S^{-1}+\delta S^{-(1+a)/2})$. Thus even a bounded nonzero state-norm residual can slow the RMS rate. The exact leading constant also requires control of the residual at the scale in (17.5). All of this concerns a prescribed clock law and a family of conditional states.

Section 17.3 gives a common test for all four readouts. The resource limits determine an occupation scale $Y$ in (17.6). The chance of $K\ge\epsilon Y$ must vanish uniformly over conditional states for every fixed $\epsilon>0$. Sufficiency uses the mean budget and access assumptions. Necessity requires separated labels and the freedom (17.8) to spend part of the excitation on a different state. Exact histories, the imperfect histories above and finite linked clocks allow this replacement. At each critical exponent the worst conditional mean squared error is of order $\sup\langle\min(1,K/Y)\rangle$. The two powers above the critical exponent are both attainable. The test places no condition on the phases of the conditional states.

Section 18 and Appendix F treat a finite register with arbitrary probabilities and specified propagation links. For raw momentum, the minimum point capacity times the occupation scale in (18.5), divided by $E$, must diverge for consistency when the mark values have nonvanishing spread. The same criterion works when only changes in occupation probabilities are restricted, with arbitrary phases. At finite energy the reciprocal price gives the error order once the price is large. Two clocks with identical propagation spectra can give the sharp leading precision and maximal worst-case error respectively. The propagation links are assumptions, not a proposed fundamental Hamiltonian.

Section 19 and Appendix G restrict the raw reading to one real wave packet per system in an angular arc of length $\ell$. A rotor supplies the spatial reference. At finite energy put $K=\min(\sqrt m,(R\mathcal B)^{1/3})$, omitting the heat term for unrestricted access to each packet. Consistency is equivalent to $\ell K\to\infty$ and the leading RMS error is $2\sqrt{E/\log(\ell K)}$. The coupling is on a single slice. The theorem does not model causal switching or the preparation cost of the reference.

Section 20 and Appendix H add a clock coordinate to the reduced theory. In a fixed log-area window the clock distribution can vary. The squared residual in window units has a floor of $\pi^2$. Let $d$ be the excess allowed above the floor, and retain $[s,1-s]$ with $0<s\le1/4$. A branch of integrated probability $0<e<1$ can become certain at a retained reading exactly when $d\ge(1-e)d_s$, where $d_s=\pi^2((1-s)^{-2}-1)$. The sharp probability below the transition follows from a scalar maximization. For fixed $s$, reliability is equivalent to $Y(d_s-d)_+^3\to\infty$. Without trimming, any positive excess allows the maximum conditional error. The normalized vectors have finite constraint residual. The group-averaged exact solutions belong to a separate Hilbert space.

Section 21 and Appendix I give the sharp limiting risk for all three experiments with known momentum convention or position measurements, at the critical exponent for arbitrary growing effective bandwidth and above it under the sharp resource conditions. Write $D$ for the scored diameter and $B_*$ for the leading occupation cost of imitating the opposite endpoint. In Section 20 let $r=P_s(E/B_*,d)$, capped at $1/2$. The minimax mean squared error is asymptotic to $D^2r(1-r)$. The maximum is reached in the limit as soon as the endpoints can imitate each other half the time.

For a prescribed uniform clock law define $\epsilon=E/B_*$, $\kappa=\delta\sqrt E/B_*^{(1+a)/2}$ and $T=\kappa/\epsilon$, with the derivative cost of Section 17. If $\kappa\to0$, the sharp mean squared error is asymptotic to $D^2\epsilon U(T)$ where $U(0)=1$ and $U(T)=\min_{k>0}(T^2+k^2)/(k\tanh k)$ otherwise. If $\kappa$ tends to a positive limit, the normalized error reaches $1/4$ at $1-1/\sqrt2$ for $a=0$ and at $2^{-2-a}$ for fixed $a>0$. Theorem 39 gives the whole risk curve, including exponents tending to zero. The result still holds with unconstrained phases when only the evolution of the occupation probabilities is bounded.

## Checking the draft

Run from the repository root. The Lean check uses Lean 4.24.0 and the pinned Mathlib environment of [cycle-obstruction](../cycle-obstruction/formal/). It builds the local sources afresh in a temporary tree, including the required Gowdy dependencies. It audits axioms and replays the logical declarations. Use one build at a time.

```sh
python3 -B papers/areal-time/checks/check.py --jobs 3
```

The [theorem inventory](checks/lean.tsv) gives statements, source locations, dependencies and axioms. [Replay data](checks/replay.json) includes source hashes. These scripts live under `checks/` so the repository's older release runner does not mistake the draft verifier for an archived numerical example. The default command compares both files. Use `--write` only to record a reviewed change. These checks cover this draft and its imports.

| Part | Formal entry points under [ModularTime](formal/ModularTime/) | Boundary |
| --- | --- | --- |
| Preparation | AreaGeometry, AreaAmbiguity, AreaDynamics, AreaBare | The direct WKB proof takes physical moment equations as input. |
| Sampling | AreaDesign, AreaUpper, AreaConverse, AreaAdaptive | Assumes the indicated Born probabilities, projection bounds and purified updates. |
| Calibration and radius | AreaMask, AreaReadout, AreaDiameter, AreaClip | Includes scalar minimization, uncertainty and compactness steps. |
| Momentum | AreaEnergy, AreaConvention, AreaOrbit, AreaFusion | Includes propagation, the observation bound as a hypothesis, cross moments and inverse stability. |
| Disturbance | AreaHeating, AreaCharge, AreaHeatPair, AreaAlignment, AreaMeterBound, AreaCoherence, AreaPointer | Energy identity, charged design, local comparisons, coherence groups and pointer normalization. |
| Adaptive lower bound | AreaAffinity, AreaRecords, AreaCapped, AreaBlockRisk | Finite records, refinement and risk given the local physical comparisons. |
| Shared errors | AreaProxy, AreaProxyEnergy, AreaTwoPoint, AreaEnvelope, AreaSupport, AreaBinary, AreaInterval | Posterior inequalities for finite sums and exact minimax risk in the classical problem for two labels and the raw instantaneous interval. |
| Radial and calibration bounds | AreaRadial, AreaMatrixRoot, AreaMatrixRisk, AreaPowerLine, AreaPowerRisk | Finite algebra after Hardy and Plancherel inputs, general covariance criterion and exact position value in the classical experiment. |
| Simultaneous limits | AreaSharpScore, AreaSharpAverage, AreaSharpFit, AreaResource, AreaFourLabel | Unit leading coefficient, sharp scalar fitting, count caps, four-label cost and risk for the limiting linear model. The asymptotic expansions and physical construction are in the manuscript. |
| Clock record | AreaMark, AreaMarkBudget, AreaMarkHeat, AreaMarkSeparation | Two-pair reduction, conditional budgets, first-input heating comparison and three-risk example given the price bounds. |
| Common history | AreaHistoryCenter, AreaHistoryTail, AreaHistoryPhase, AreaSineBand, AreaSineSum, AreaHistoryWindow, AreaHistoryInstant | Optimal finite weighted covariance, comparisons on a tail, whole-band phase bound and the exact linear slope from the specified amplitude and phase bounds. Analytic Bessel inputs remain in the paper. |
| Averaging the heat | AreaClockSlope, AreaClockPilot, AreaClockAverage | Secant sensitivity, pilot error, centered pointer variance, weighted loads and the two limiting averages conditional on the local comparison. |
| Departures from evolution | AreaClockTrace, AreaClockExtend, AreaClockFlag, AreaClockScale, AreaClockRate, AreaClockTruncate, AreaClockMixture | Point estimate and exponential extension, flag normalization, spectral truncation, rate exponents and strict four-label penalty. The extension to Hilbert-space paths is in the text. |
| Conditional probability test | AreaClockDiagnostic, AreaClockReliability, AreaClockReplace, AreaClockResolution, AreaClockExtremes | Equivalence for families of probability measures, error bounds conditional on the reader and two-input comparison, compression and replacement of amplitudes, resource exponents and the two extreme classes. |
| Finite clocks | AreaClockCapacity, AreaClockNetwork, AreaClockGreen, AreaClockSpectral, AreaClockPopulation | Finite variational minimum, normalized extension, price scaling, spectral cutoff, population-only trace and its implication from bounds on vectors. |
| Clock comparison | AreaClockPath, AreaClockEndpoint, AreaClockGap, AreaClockSpectrum, AreaClockThree | Path bounds, gap inequality and equality case, projected resolvent comparison, single-mark substitution costs and the three-label strict risk penalty. The spectral decomposition and asymptotic transfer are in the paper. |
| Spatial packets | AreaArcHeat, AreaArcMask, AreaArcPrice, AreaArcTail, AreaArcRows, AreaArcRotor, AreaArcProjection, AreaArcScore | Heating and invisible-kernel algebra, finite sums, row and projection bounds, averaging and score estimates. Fourier asymptotics, Gaussian purification and the infinite-dimensional realization remain in the paper. |
| Normalized window | AreaWindowPrimitive, AreaWindowAction, AreaWindowModes, AreaWindowExact, AreaWindowLaw | Actual integrals of real arcs, sharp Dirichlet bound, dual maximization, attaining profiles, worst retained reading and exact node threshold. The order estimates, field and clock realization and asymptotic risk arguments are in the text. |
| Sharp clock risk | AreaWindowScale, AreaWindowBins, AreaWindowAverage, AreaWindowDecision, AreaWindowStability | Finite bins with integrated error and kinetic budgets, first and second moment bounds, the endpoint decision and stability in the allowance. The passage to the limiting statistical experiment is in the text. |
| Prescribed clock law | AreaFreeEnds, AreaFreeParameter, AreaFreeAttain, AreaFreeCenter, AreaFreeCorrection, AreaFreeWeights | Sharp point evaluation, extremizing profile and correction for the normalization of conditional states. |
| Evolution of measurement probabilities | AreaSpectralSplit, AreaSpectralPower, AreaSpectralMeasure, AreaSpectralSpeed | Integrated derivative cost for finitely many outputs from spectral decompositions, given the ordinary norm and first weighted bounds on finite superpositions. |
| Attaining the probability bound | AreaClockChain, AreaClockChainRule, AreaFreeAction, AreaFreeIntegrated, AreaFreeOutcomes, AreaFreeInverse, AreaFreeBranch, AreaFreeSaturate | Chain rule with integrable velocity, integrated speed inequality for normalized bins and the attaining two-amplitude profile. |
| Estimation under a moment bound | AreaMomentPowers, AreaMomentSlope, AreaMomentSupport, AreaMomentWidth, AreaMomentPair, AreaMomentDecision | Exact interval decision problem, compatible answers and matching two-observation obstruction at the specified parameter. The asymptotic realization by field alternatives remains in the text. |
| Entangled systems | AreaOccupation, AreaCutoff, AreaShared, AreaRotation, AreaSharedRisk | Clipped bound given the ladder and spectral inputs, cyclic randomization, actual random schedule and risk given the conditional score bounds. |

The Hilbert-space realization, special-function identities, measurement implementations and parts of the minimax proofs remain arguments in the text. For example, the passage from continuous meter outcomes to conditional sector integrals needs human mathematical review.

The numerical checks use Python 3.12, NumPy 2.3.5 and mpmath 1.3.0. They use synthetic data only. Build the paper with Tectonic.

```sh
for name in design vacua calibration diameter momentum disturbance correlated shared radial simultaneous marks history clock_heat defect diagnostic clock_graph aperture normal frontier fixed
do
  python3 -B -Werror "papers/areal-time/checks/$name.py" || exit 1
done
tectonic papers/areal-time/paper/areal-time.tex
```
