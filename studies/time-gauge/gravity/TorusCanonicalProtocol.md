# What a second gravitational measurement reads

Can an observer learn the time from curvature and use it to predict another
part of the gravitational system? In the [reduced vacuum chart](TorusCanonicalOneSystem.md)
the answer is yes in a specific limit. The input of the second signal can
be unknown. The procedure supplies a single isometry at each regulator and
its output is **one** translation-neutral system. A finite sequence interrogates
its clock. A second test may depend on the entire resulting record. There is
no measured value of the log scale supplied to either operation.

For a compact set \(K\) of radiative vectors, take its unit inputs \(x\).
Write \(F(\eta)\) for free radiative flow, \(S\) for the two-mode clock
source and \(D_S(R)\) for its Weyl displacement. The nonlinear evolution
of the combined system at regulator \(h\) is `clockU`. In the theorem the
tested operator \(B\) is a self-adjoint contraction satisfying
\[
 \langle F(\eta)D_S(R)x,B F(\eta)D_S(R)x\rangle
 =\langle F(\eta)x,B F(\eta)x\rangle
 \qquad\text{for all }R,\eta,x .
\]
This is the signal isolation condition `Scan.Blind`. Its definition uses real
parts, equivalent for these operators. [Two local tidal kicks](TorusCanonicalSpectator.md)
supply a nonconstant example. It is a statement about operators, independent
of the prepared state.

Given a sampled scale \(t\) in the window \([-a,a]\), the predicted flag
probability is
\[
 g_{x,B}(t)=\frac{1+\langle F(\eta_t)x,BF(\eta_t)x\rangle}{2},
 \qquad \eta_t=-\frac{1}{H e^{s+t}},\quad H=-c/4 .
\]
We establish it by separately controlling the installed test and the
disturbance from reading the clock.

## An operator bound that allows a late choice

`Apparatus.born_uniform` in [BornBall](TorusCanonicalBornBall.lean)
strengthens convergence for each observable to convergence on the entire
unit ball. For a unit vector \(y\), let \(Q=|y\rangle\langle y|\).
The installed expectation is a positive real-linear functional \(\varphi\)
with \(\varphi(1)\le1\). The [rank-one comparison](TorusCanonicalPureEstimate.lean)
uses Cauchy–Schwarz and \(2ab\le a^2+b^2\) before applying positivity.
For every \(\|B\|\le1\),
\[
 e\,|\varphi(B)-\varphi(Q)\operatorname{Re}\langle y,By\rangle|
 \le e^2\varphi(1)+\varphi(1-Q) .
\]
A deficit below \(e^2\) gives an error below \(2e+e^2\) relative to the
ideal mean. The rays swept out by the compact family and bounded time
window suffice to certify the whole ball. This is convergence of the
state functionals for these preparations. No operator norm convergence
of the propagators is implied.

## One input map and one scale schedule

[Protocol](TorusCanonicalProtocol.lean) fixes the number of interventions
\(n\), a displacement index \(m\ge n\), and particle cutoff \(k\ge m\),
all functions of \(h\). The isometry `Protocol.input` loads
\(D_S((m+1)^2)x\) with the common initial phase and neutral encoding.
It is linear even on superpositions of possible inputs. Compactness of
\(K\) lets the weak local pulse converge on all the original inputs.
The exact [displacement identity](TorusCanonicalOverlay.lean) retains the
same encoded classical phase as in the vacuum experiment.

For each fixed \(n\), first choose \(m\) so that the intrinsic disturbance
is at most \(1/(n+1)^2\) per chip. Then choose \(k\) and a range of small
\(h\) making the physical comparison at least as accurate. Diagonalization
can also make \(h(m+1)^4\to0\) and \(h\) times any specified finite price
of \((n,m,k)\) vanish. This controls the free displacement scale. It does
not put all the encoded states in the domain of an unbounded energy
operator. The compact input selection and the chosen price may affect this
schedule. The schedule has no dependence on \(x,t,B\), the matched frame or
the target confidence. The existence proof gives no useful laboratory
scale for \(h\).

For sufficiently small \(h\), with \(n>0\), the following hold uniformly
over the window and the unit inputs in \(K\).

* For every record event, changing the signal input changes its probability
  by at most \(40/n\) in [ProtocolStable](TorusCanonicalProtocolStable.lean).
* For any assignment of allowed tests \(B_r\) to full clock records \(r\),
  [Adaptive](TorusCanonicalAdaptive.lean) bounds the sum over records of
  \(|P_h(r,\mathrm{yes})-p_t(r)g_{x,B_r}(t)|\) by
  \((40n+1)/(n+1)^2\le41/n\). Here \(p_t\) is the ideal product of the
  clock's chip probabilities. Even adaptive decisions have a fixed
  [joint POVM](TorusCanonicalProtocolPOVM.lean).
* For a fixed second test, [ProtocolMarginal](TorusCanonicalProtocolMarginal.lean)
  bounds the probability of display error at least \(\epsilon>0\) by
  \((20G)^2/(n\epsilon^2)+20/n\), with \(G\) the decoder gain. The flag's
  marginal differs from \(g_{x,B}(t)\) by at most \(41/n\).

## Conditioning on the report

The [history class](TorusCanonicalProtocolHistory.lean) has norm one.
Joint translations of its representative do not alter the probabilities.
A probability measure \(\mu\) for sampling the scale in the chart is a
separate input. The [conditional probability](TorusCanonicalConditional.md)
is a ratio of two coarse grainings of one physical measurement. Both discard
the sampled scale. For any positive-mass display bin \(I\) of null boundary,
[ProtocolLaw](TorusCanonicalProtocolLaw.lean) gives
\[
 P_h(\mathrm{yes}\mid\mathrm{display}\in I)
 \longrightarrow \frac{1}{\mu(I)}\int_I g_{x,B}(t)\,d\mu(t).
\]

With uniform sampling in log scale, one can take a single joint limit.
Choose an interior \(t\), a radius \(r_h\to0\), and require
\(\sqrt n\,r_h\to\infty\). In [ProtocolMoving](TorusCanonicalProtocolMoving.lean)
the displayed bin \([t-r_h,t+r_h]\) eventually has positive mass and the
conditional probability tends to \(g_{x,B}(t)\). The
[finite bin bound](TorusCanonicalShrinking.md) accounts for misclassified
events and does not divide a fixed error bound by an arbitrarily small
probability. [ProtocolPoint](TorusCanonicalProtocolPoint.lean) takes
\(r_h=n^{-1/4}\).

For a specific physical test, choose `Spectator.patch` and apply
`protocol_exists` to the supplied compact qubit family. In
[ProtocolWitness](TorusCanonicalProtocolWitness.lean) two orthogonal inputs
have equal limiting yes probabilities at launch. For every sufficiently
small fixed nonzero change of display their conditional probabilities
eventually differ by a positive amount independent of \(h\). No change to
the detector is required. This checks a prediction across preparations. Successive observations
at different scales on the same disturbed history require additional analysis.

## Relation to the clock literature

[Höhn, Smith and Lock](https://arxiv.org/abs/1912.00033) connect
conditioning, quantum reduction and invariant observables using covariant
clock measurements. Our display is an estimator from one marked gravitational
system on a chosen chart. Exact time covariance of that estimator is neither
assumed nor proved. [Hausmann et al.](https://arxiv.org/abs/2308.10967)
distinguish invariant measurements from changing the constraint to include a
measurement interaction. Here the POVM is installed on the history quotient.
There is no derivation of its hardware from a further Hamiltonian constraint.
[Smith and Ahmadi](https://arxiv.org/abs/1712.00081) show how interactions
can give a time-nonlocal conditional equation. The free target above relies
on the proved small-\(h\) approximation and an explicit cancellation of
the driver. It provides no general law for arbitrary clock coupling.

The launch scale, branch, marking, smearing, reduced quantization and prior
remain supplied. The center positions can be confined to a small patch of
the **limiting** curvature field. The physical encoding still uses auxiliary
modes. Group averaging implements the history constraint of this reduction.
Covariance under unrestricted local refoliation remains open.
