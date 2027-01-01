# The log area when a given log volume is crossed

For every state of the [bounded-wave quantum theory](GowdyVolumeFlow.md), including the two orientations together, there is an exact reciprocal probability law

$$
\Pr_{\text{volume }c}[b_{\rm cross}\le b]
 = \Pr_{\text{area }b}[G>c].
$$

Here $b$ is log orbit area and $G$ the spatial mean of log volume density in the marked areal gauge. The two sides describe measurements relative to different clocks. The identity requires neither a simultaneous measurement nor a trajectory. It holds for *each* threshold, without positing a joint distribution for several thresholds.

## How a crossing becomes a sharp observable

In initial data at $b=0$, let $S_b=\mathcal F U(0,b)$ be propagation followed by the signed scale Fourier transform. Take

$$
 Q_c(b)=S_b^\dagger\,\mathbf 1_{(c,\infty)}\,S_b.
$$

Each $Q_c(b)$ is a projection. The [forward cone](GowdyVolumeFlowCone.lean) orders their expectations for *all* inputs, so the projections are nested. Strong continuity and the two endpoint limits make them a [spectral family](GowdyVolumeCrossingLaw.lean). [The Borel construction](GowdyVolumeSpectral.lean) builds the unique projection-valued measure $E_c$ with $E_c((-\infty,b])=Q_c(b)$, including strong countable additivity and zero singleton projections. Its norm-squared law is normalized for unit inputs.

For $W_r X(k)=e^{ikr}X(k)$, [translation covariance](GowdyVolumeCrossingCovariant.lean) identifies the law at $c$ with the law of $E_0$ on $W_{-c}X$. The [volume evolution](GowdyVolumeCrossingSwitch.lean) from $c$ to $d$ is thus $W_{c-d}$ with generator $k$ on the multiplication domain. The wave interaction enters the observable $E_0$. Simply replacing the area Hamiltonian by $k$ without changing the observable would lose that interaction.

[`switchClock`](GowdyVolumeCrossing.lean) is an onto isometry between the two reduced history spaces. The inverse recovers the original physical history. Matching at one log volume determines the switch, and `history_reciprocal` gives the displayed identity at every pair of readings. This construction starts from the area propagator. It does not derive an independent quantization of either classical square root.

## What fixing the orientation costs

Area propagation preserves each sign of $k$. The sharp crossing event generally mixes them. In one sign sector $\Pi_s$ the [compressed measurement](GowdyVolumeCrossingEffects.lean) is the normalized positive operator-valued measure $\Pi_s E_c(\cdot)\Pi_s$ on that sector. It gives the same probabilities on sector inputs.

For **either** sign and **every** $c,b$, on a nonzero wave Hilbert space there is a unit sector state $x$ with

$$
 \langle x,(D-D^2)x\rangle \ \ge\ \pi^{-2},\qquad
 D=\Pi_s Q_c(b)\Pi_s.
$$

[The witness](GowdyVolumeCrossingGap.lean) measures the amplitude lost to the opposite sign when a spatial half-line is selected. The [Fourier calculation](GowdyVolumeCompressWitness.lean) uses exponential momentum profiles and the unitary transport carries the example to any area. This is a defect of projectivity. Reciprocal probabilities stay exact. The distinction matters if a physical prescription restricts orientations. Nothing here establishes a superselection rule or the survival of this theory when a wave regulator is removed.
