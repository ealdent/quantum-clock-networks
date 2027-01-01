# The volume test fixes the divergent part of the phase

The [polarized tower](GowdyVolumeUVSum.md) can be used at a single signed momentum $k$. An overall phase disappears from all probabilities there. A volume measurement needs a superposition in $k$, since the canonical term is $-k\,dG$. Across these sectors the same phase becomes observable.

## Keep the geometric reading fixed

The state space is $L^2(\mathbb R,dk;\mathcal R)$ with $\mathcal R$ the vacuum-based radiation product. The volume law is the squared norm after [Fourier transformation](GowdyArealFourier.lean) in $k$, with the sign fixed by the [translation identity](GowdyVolumeUVCdf.lean). In particular multiplication by $e^{ikd}$ moves a packet **right** by $d$. Write $M_x(c)=\Pr_x(G\le c)$ for a unit packet.

In the [direct integral](GowdyVolumeUVDirect.lean), strong continuity of the unitary fibres off zero suffices. The calibrated [evolution](GowdyVolumeUVFlowBase.lean) from $a$ to $b$ acts by

$$
 U_r(a,b)x(k)=e^{ik(r(b)-r(a))} U^{\rm corr}(k;a,b)x(k).
$$

The global Hamiltonian term $-3k/4$ gives $r(b)=3b/4$. Every continuous $r$ yields a strongly continuous history. At a fixed pair of times no regularity of $r$ is necessary. There is no lower bound on $|k|$ in the proof.

## What the uncorrected cutoff predicts

Let $x_J$ denote the corrected finite evolution, including $r$, applied to a fixed input. Define $D_J=\delta(a,b)h_J$, where $h_J$ is the partial harmonic sum and $\delta=(e^{-a}-e^{-b})/(32\pi)$. With only instantaneous zero-point subtraction the raw output is exactly $e^{ikD_J}x_J(k)$. [Strong convergence](GowdyVolumeUVFlowCut.lean) gives $x_J\to U_r(a,b)x$ in norm for every input.

For $a<b$, $D_J\to+\infty$. Thus every fixed threshold has [limiting left probability zero](GowdyVolumeUVFlow.lean), even for a packet supported on an arbitrarily small positive momentum interval. For $b<a$ the probability tends to one. For forward evolution the magnitude of the [overlap with every fixed test packet](GowdyVolumeUVFlowEscape.lean) tends to zero while the norm stays constant. A single overall phase at each cutoff cannot restore convergence.

## Necessity from one preparation

Allow arbitrary cutoff-dependent translations $-q_J$ of the raw output. The following tests are equivalent for fixed $a,b$ and a fixed sequence $q_J$.

* For **one** unit input the left probabilities converge at every threshold to a function with limits zero and one at the two ends.
* $D_J-q_J$ converges to some finite $u$.
* For **all** inputs the translated vectors converge in norm.

The first two are [`counterterm_iff`](GowdyVolumeUVFlow.lean). Given $u$, [`renormalized`](GowdyVolumeUVFlow.lean) gives the limiting state $e^{iku}U_r(a,b)x(k)$ on every input. Norm convergence gives convergence of the cumulative law. [`VolumeUVRigid.classify`](GowdyVolumeUVRigid.lean) also identifies the only other pointwise limits as escape to one end or the other.

Thus within volume translations the required subtraction is determined up to a convergent remainder. The argument does not select the finite origin, prove that volume runs forward, or justify replacing the interacting two-polarization dynamics by this one. The homogeneous free particle is separate from this calculation.
