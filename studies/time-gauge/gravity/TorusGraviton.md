# Reading time in the gravitational field

**One fixed input state suffices in this model.** Launch it at known log scale \(s\).
At an unknown offset \(t\) measure two commuting observables of the gravitational
waves. A single pair of outcomes estimates elapsed log scale and signed proper
duration. Away from zero duration the outcomes also determine the sign and
magnitude of the expansion rate. The probability of any fixed error goes to
zero as \(h=\hbar\downarrow0\). This includes launch in the neutral vacuum.

Import `TorusGravitonIdentify` for `ADM.Quantum.Osgood.Pair.duration_and_rate`.
The probability refers to one measurement on one evolved state. The number
of wave modes, frequency range, and number of possible outcomes all grow.
There is no estimate here that would put the experiment within reach.

## Which theory and which time?

Use the exact two-time propagator of [the bounded continuation](TorusClip.md)
of the nonlinear, vacuum, scale-reduced torus Hamiltonian. The Hilbert space
keeps all five homogeneous shears and both polarizations of the nonzero
waves, with total translation momentum zero. We choose the anti-Wick
prescription and the matched wave widths \(e^s\sqrt{K/2}\) for spatial
frequency \(K\). The homogeneous width is arbitrary and fixed. The time
coordinate was chosen in the classical reduction. What the result adds is
an independent reading from quantum correlations, even at a stationary
classical point of the reduced shape variables.

At that point \(H=-c/4\ne0\), \(d=e^sH\), and the signed proper duration
on the corresponding [homogeneous spacetime](TorusRicci.md) is \(t/H\).
This is a calibration by the central metric. No proper-time operator for
an arbitrary superposition of spacetimes is assumed. Both signs of \(H\)
are allowed. The physical branch, clock window and shear width are fixed
when taking the limit. Thresholds in \(h\) may depend on them.
The detector uses only \(h\). The reconstruction table uses a compact
prior on \((t,d)\) avoiding \(d=0\), and a bound on \(|t|\).
Accuracy is uniform over all admissible \(t\) and every norm-compact set
of unit inputs. One cannot take the whole unit sphere at once. At any
fixed \(h\) the propagator is onto, so an arbitrary time-dependent choice
of input can produce the same output at different times.

## How a signal survives the classical limit

1. **Control the nonlinear error.** [Energy growth](TorusGravitonEnergy.md)
   and [initial data](TorusGravitonInputFinite.md) control the spectators.
   Erasing a single opposite-momentum pair from the actual Hamiltonian
   leaves the [quadratic increment](TorusGravitonSymbol.md) and a remainder.
   Its matrix elements after division by \(h\) still tend to zero. For
   the vacuum the [uniform bound](TorusGravitonUniform.md) has the form
   \(C e^{2K}L^2h^{1/16}\) for occupation indices below \(L\).
   The proof never evolves the state with a truncated free Hamiltonian.
2. **Transport one pair.** On balanced occupations the limiting entries are
   \((1-|v|^2)\bar v^j v^\ell\). Writing \(g=K/d\), the [exact solution](TorusGravitonWave.md)
   obeys
   \[
      i v'=2 A v+B(1+v^2),\qquad v(0)=0,\quad
      (A,B)=\tfrac g2(e^t+e^{-3t},e^t-e^{-3t}).
   \]
   [Finite overlap transport](TorusGravitonOverlap.md) cancels all interior
   contributions from the unbounded pair generator. A [fidelity inequality](TorusGravitonFidelity.md)
   bounds the norm error when replacing a truncated simultaneous lowering
   by the complex number \(v\). These estimates apply even to a pair
   entangled with all the other modes.
3. **Read the leading term.** As \(K\to\infty\),
   \(|v+\tanh t|\le 2/|g|\). Average the Hermitian parts of the lowerings
   on \(n+1\) axial sites. Distinct sites commute. The extra squared
   error is at most \(1/(2(n+1))\) without an independence hypothesis.
4. **Read the smaller term.** Use the imaginary quadrature on a disjoint
   [set of \(n^{12}\) sites](TorusGravitonWedge.md) of frequency between
   \(n^5\) and \(4n^5\). Weight by \(K/(4n^5)\), then multiply the reported
   value by \(4n^5\). The [oscillating part](TorusGravitonImag.md) cancels
   after multiplication by \(1-e^{-t}\), even as \(t\) approaches zero.
   The two ideal coordinates become
   \[
     -\tanh t,\qquad \frac{d(1-e^t)}{2\cosh^2t}.
   \]
   The first fixes \(t\). The second fixes \(d\) unless \(t=0\). At that
   point every branch has the very same input, and the duration is zero.
5. **Make the joint measurement.** With the [level](TorusGravitonLevel.md)
   \(n=\lfloor(\log(1/h)/256)^{1/5}\rfloor\), a [finite joint POVM](TorusGravitonJoint.md)
   has sufficient resolution for both coordinates. The first observation
   supplies the time used in the factor \(1-e^{-t}\). The [decoder](TorusGravitonDecode.md)
   only sees the outcomes. Density of finite inputs and positivity of
   the effects extend the bound to arbitrary fixed physical inputs.
   The conservative calibration can require exceptionally small \(h\).

## Further tests of the interpretation

* `single_clock` in `TorusGravitonStrong` gives a [one-coordinate clock](TorusGravitonSample.md).
  `relational_clock` in `TorusGravitonObserve` passes this result to a
  [joint measurement on group-averaged histories](TorusGravitonHistory.md)
  for the vacuum, with a specified scale distribution on the window.
  `repeatable` in `TorusGravitonRepeat` controls [two successive readings](TorusGravitonSequence.md)
  including the disturbance of the first one.
* Different times, or different \(d\) at the same nonzero time, have
  asymptotically vanishing cross matrix elements for every fixed test in
  the [specified norm-closed algebra](TorusGravitonCentral.md).
  See `pair_off` in `TorusGravitonSectors`. The [escape of vacuum states](TorusGravitonEscape.md)
  also permits a fixed projection outside that algebra with interference
  gap tending to \(1/2\) along a subsequence for two such nonzero times.
  This rules out a blanket claim of decoherence for all bounded tests.
* The canonical variables and the observable algebra matter.
  [Agullo, Bonga and Ribes Metidieri](https://arxiv.org/abs/2203.07066)
  discuss the ambiguity of squeezing in cosmology.
  [Quantum estimation of cosmological parameters](https://arxiv.org/abs/2507.12228)
  studies estimation in cosmological perturbations.
  [Detector limitations](https://arxiv.org/abs/2608.08803) are a separate
  physical question. Here the observables are specified matrix elements
  of occupation shifts in a particular representation. No direct
  experimental access to them follows from the proof.

The result is conditional on the chosen reduction and quantization. It does
not select a preferred representation, prove time is fundamental or emergent
in every quantum theory, or construct the unreduced gravitational Hilbert space.
