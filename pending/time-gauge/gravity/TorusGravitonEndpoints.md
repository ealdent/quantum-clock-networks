# A gravitational clock with both endpoint scales unknown

Fix a reference scale \(e^s\) that calibrates the canonical coordinates and a
window \(|x|,|t|\le a\). The clock is prepared at \(e^{s+x}\), read at
\(e^{s+t}\), and evolves by the full [nonlinear unitary](TorusClip.md)
\(U_h(t)U_h(x)^*\). There is no matter clock. The three unknowns are
\[
  p=(k,x,t),\qquad H=-c/4,\qquad k=e^{-s}/H .
\]
One preparation and one measurement recover all three uniformly on compact
sets away from \(k=0\) and \(x=t\), in the limit \(h=\hbar\downarrow0\).
The launch can be earlier or later in log scale than the reading.
The preparation uses four spatial frequencies, with 24 sites counting
directions and polarizations. Its increasing occupation is the resource.

The Lean namespace is `ADM.Quantum.Osgood.Pair.Edge`. Import
`TorusGravitonEdgeQuiet` and `TorusGravitonEdgeGeometry`. The two main
theorems are `quiet_endpoints` and `durations`. The compact search set
may include the diagonal. The estimator uses that set, and the apparatus
uses \(h\). For each fixed window, branch and homogeneous width, one
threshold works over all the admissible endpoints and matched frames.
This does not assert a rate uniform over the class of all Hamiltonians.

## Which physical quantities survive a zero interval?

`geometric` and `geometry` give the central geometric calibration
\[
  \Delta=t-x,\qquad \Delta\tau=e^s k\Delta,\quad
  H=e^{-s}/k,\quad \Lambda=3H^2=3c^2/16.
\]
The signed duration is calibrated along the homogeneous central metric.
Both signed and absolute duration remain inferable through zero. So does
any continuous report that is constant on the diagonal of the search set.
At zero duration the propagator is the identity for every possible
launch. The individual endpoints or expansion cannot be inferred there
unless the prior already removes their ambiguity. The [converse](TorusGravitonEdgeDecode.md)
`launch_limit` applies even when only the **closure** contains two
indistinguishable launches, for finite measurements with continuous
probabilities agreeing there. Continuity of probabilities across a
family of different Hamiltonians is a hypothesis of that converse.

## How four frequencies remove aliasing

At frequency \(K\) the [real transfer](TorusGravitonEdgeFlow.md) satisfies
\[
 Q'=kK e^{-3t}R,\qquad R'=-kK e^t Q .
\]
Its determinant is one. Three input lines through \((1,0),(0,1),(1,1)\)
determine the projective transfer. The [torus device](TorusGravitonEdgeDevice.md)
uses both polarizations to read separate components of
\(z=(Q+iR)/(Q-iR)\). The pairs \(K=1,2\) and \(K=\sqrt2,2\sqrt2\)
cannot both resonate at nonzero signed lag \(k(e^{-x}-e^{-t})\).
[Global identification](TorusGravitonEdgeGlobal.md) therefore needs no
small-angle restriction. Two harmonics alone fail. The triples
\((\pi,-\log 2,0)\) and \((2\pi,-2\log 2,-\log 2)\) have identical
projective readings at 1 and 2, but different signed proper durations
for the same \(s\). The example concerns the transfer map. Membership
of both examples in a particular atlas is a separate question.

## From a phase on a line to a quantum measurement

* At each site [prepare](TorusGravitonEdgePrep.md)
  \((N+1)^{-1/2}\sum_{j=0}^N z^j|j,j\rangle\), with \(z\) the input
  phase. The two travelling modes have opposite momenta. Multiplying
  these preparations gives a unit vector with exactly zero total charge.
  Finite equal-weight number superpositions have a precedent in
  [Pegg–Barnett phase states](https://arxiv.org/abs/2604.23086). Here
  each number labels a neutral pair.
* For \(L=(N+1)^2\) use a [tapered lowering](TorusGravitonEdge.md)
  with weights \((1-j/L)_+\) and expectation \(M_1\). The loss
  \(V=1-\operatorname{Re}(\bar z(t) M_1)\) accounts for high occupations
  and for amplitude outside the matched sector. The [boundary sums](TorusGravitonEdgeFlux.md)
  and the Riccati equation give
  \[
    |V'|\le 8|B|(V+1/L)+L\epsilon
  \]
  for a per-entry dynamical residual \(\epsilon\). No closure assumption
  on the evolved pair is needed.
* The [energy estimate](TorusGravitonEdgeEnergy.md) and `prepared_phase`
  imply \(V\le C/(N+1)\) if \((N+1)^8 h^{1/16}\le1\) for sufficiently
  small \(h>0\). Choose \(N=\lfloor h^{-1/128}\rfloor-1\).
  The [24 commuting meters](TorusGravitonEdgeMeter.md) have one
  [joint POVM](TorusGravitonArray.md). `reading_bound` gives a probability
  at most \(C/((N+1)\eta^2)\) of missing the ideal real signature by
  \(\eta\) in any channel. Converting this to endpoint errors uses
  compactness. The same constant need not apply to endpoint errors.
* [Classical limit](TorusGravitonEdgeQuiet.md). The actual launch support
  obeys \(h\sum_i K_i n_i\le192h^{127/128}\). At all epochs the scaled
  Husimi law assigns at most \(C_Uh^{571/640}\) to the complement of
  each fixed open product neighborhood \(U\) of zero. Thus the clock
  can succeed while the classical distribution of shape and momentum
  approaches a point independent of the date. This says nothing about
  the energy required to implement the detector.

This is a result in the chosen matched variables, representation and
local continuation. The [known-launch protocol](TorusGraviton.md) instead
uses growing spatial frequencies. Both use the same nonlinear dynamics.
