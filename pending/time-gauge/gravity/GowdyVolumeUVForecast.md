# What future binary measurements fix

In the balanced, nonzero-mode continuum model, compare a reference propagation $U$ obeying the single-pair laws with **any** jointly continuous unitary two-time propagation $V$ with composition and identity. Allow $V$ its own continuous assignment $\tau$ of log area to the comparison labels. No prior momentum conservation or locality is imposed on $V$.

For a normalized preparation $x$ at $a$, read frequency $\nu=n+1$ at $b>a$ with either of two reference phases $\zeta=1,i$. Use the same specified gate for both settings. The candidate predicts plus probability
$$
 \frac14\left\|V(a,b)x+\zeta\,P_n(2e^{-\tau(b)}) V(a,b)x\right\|^2.
$$
In the unscaled wave coordinates this gate is $\exp(i\nu(q_{c,n}^2+q_{s,n}^2))$. The reference uses $U$ and log area $b$. The [complementary ports](GowdyBinaryFringe.lean) sum to probability one.

The [prediction theorem](GowdyVolumeUVForecast.lean), `forecast_iff`, proves that the following are equivalent.

1. For every $a$ there is a length $\delta_a>0$ such that the probabilities agree for **all** $a<b<a+\delta_a$, both phases, every harmonic and every normalized input.
2. $\tau$ is the identity and for some endpoint functions of unit modulus
   $$
   (V(a,b)x)(k)= L(b,k)\overline{L(a,k)}\,\mathrm{tower}(k,a,b)x(k).
   $$

The formula is an almost-everywhere equality for each input and pair of endpoints. `prediction_iff` specializes to the phase convention `flow (fun _ => 0)`. Any reference satisfying the hypotheses yields the same equivalence. In particular the interval of agreement can be arbitrarily short at each preparation slice. Its length is common to all probes at that slice.

## Recovering the information

- **Area.** Even one normalized input on each side, with unrelated final states, suffices if its real-port probabilities agree for every frequency. Their averages determine $1/(1+e^{-2b})$ after subtracting the offset and rescaling. [Strict monotonicity](GowdyVolumeUVCalibration.lean) identifies each sampled area. Continuity fills in any accumulation points.
- **The bounded operator.** For every preparation the two phases give the real and imaginary parts of the diagonal matrix element of the transported gate. [Complex polarization](GowdyBinaryFringe.lean) determines the operator.
- **Signed momentum.** Let $G$ be the strength as a function of log area. For $G$ continuous at $a$ and $g=G(a)\ne0$, [the field comparison](GowdyVolumeUVFixedRead.lean) now gives the multiplier
  $$
   [1+(g/2)^2(1-e^{ip/k})]^{-1}.
  $$
  [Inversion](GowdyVolumeUVFixedSignal.lean) gives the same momentum projections as for the [arbitrary-strength family](GowdyVolumeUVCommutant.md).
- **Missing strengths.** Commuting with a single unitary implies commutation with all its integer powers and its inverse. Take one site at a time. Write $c,d$ for the two transported position coefficients and $h$ for an integer multiple of $g$. Conjugating the later gate by the reference power changes its two coefficients to
  $$
    C=c+\tfrac{i h}{2}(d-c),\qquad D=d+\tfrac{i h}{2}(d-c).
  $$
  The [exact ray action](GowdyVolumeUVFixedKick.lean) and [integer rounding](GowdyVolumeUVFixedFront.lean) let $C,D$ approach any common real number $t$ as the slices coalesce. This yields [a reference shear of strength $g t^2$](GowdyVolumeUVFixedScale.lean). Inverses give the other sign. Now allow arbitrary $h$ and align $D=-C$ exactly. Since $C=(c-d)/2$ tends to zero through nonzero values, the strengths of the opposite shears from repeated later gates have spacing tending to zero. [A countable dense set](GowdyVolumeUVFixedGlue.lean) suffices to pass to the direct integral. Thus [`fixed_iff`](GowdyVolumeUVFixedClass.lean) has the same commutant as the whole family. This step still works with any one-sided accumulating sequence.
- **Propagation.** Nearby preparations $a<b$ have overlapping future tests just after $b$. Composition then puts $U(a,b)V(b,a)$ in the commutant at $b$. Each transported one-pair operator is therefore intertwined locally. [Continuity plus right-local constancy](GowdyVolumeUVFutureGlobal.lean) extends this to every pair of endpoints, where the [previous classification](GowdyVolumeUVInfer.lean) applies. With two-sided neighborhoods [the propagation implication](GowdyVolumeUVNearGlobal.lean) needs no continuity of the candidate at all.

## Limits on interpretation

The operator proof takes powers and limits of identified operators. It does not assume that a completed destructive measurement can be repeated on its original state. The empirical hypotheses involve exact probabilities, arbitrarily high harmonics and access to all preparations, including coherent superpositions. The first real setting suffices for the area comparison. This proof uses the second phase for dynamics.

[Corichi, Cortez, Mena Marugán and Velhinho](https://arxiv.org/abs/gr-qc/0607136) [[1]](https://consensus.app/papers/corichi-cortez-quantum-gowdy-t-3-model-a-uniqueness-result/w:79ad2409-e8a4-4783-85ba-0a37f9c60d92/?utm_source=chatgpt) address Fock representation uniqueness under translation invariance and unitary evolution. Here the Hilbert space, representation of the detector, and identification of the input states are fixed. The result is an inverse problem for the time evolution in that representation.

The undetected phase is physically consequential. For instance, changing the coefficient of the term linear in $k$ translates the geometric log-volume distribution, even though all the probabilities above stay fixed. Geometric data are required to determine that part of the dynamics.
