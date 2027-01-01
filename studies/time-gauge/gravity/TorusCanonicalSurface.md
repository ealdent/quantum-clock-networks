# Graph pulse statistics in the nonlinear torus clock

Import `TorusCanonicalSurface`. All new declarations are in
`ADM.Quantum.Osgood.Quadratic.Canonical.Surface`.

## What is realized

For `b := Trial.ofGraph ht k i F` the expression `b.prob x r` is definitionally
`GraphFlux.chance k x i T F r`. Here `ht` and `k` certify spacelike test and
reference graphs \(T,U\). The two programmed signed TT arrays are

\[
 A=\operatorname{creator}(T,\operatorname{inverseAt}(T,F)),\qquad
 B=\operatorname{creator}(U,\operatorname{wave}(U,\operatorname{flipIndex}(i))).
\]

The second kick has strength \(1/\operatorname{probeFactor}(i)\), including
its sign and inverse cube of the frequency. The first has strength \(r\).
Write \(Q=\operatorname{avg}(F\cdot\operatorname{wave}(T,i))\).
The graph exchange phase is \(\omega=\exp(-2irQ)\). For \(U_1,V_1\)
the two physical kicks, the false and true ports are respectively
\((U_1V_1+iV_1U_1)/2\) and \((U_1V_1-iV_1U_1)/2\). The latter probability
tends to \((1+\sin(2rQ))/2\) on unit inputs. `Built.circuit` realizes
this by a controlled order and a phase on one arm of a qubit.
The identity holds at finite cuts for the circuit and its probabilities
sum to one. The graph exchange identity is a limit on the physical inputs.

## Actual controls and resources

`program` combines the chart's neutral carrier matrix units
`Stationary.bankLetter` and the existing stationary detector. In each entry,
the only modes needed occur in one of its two occupations. `entryTerm` uses
the square roots of occupation counts, the canonically rephased coefficient
(\(+i\) or \(-i\) for opposite traveling directions) and its conjugate. Both
occupations must pass the number cutoff. `program_eq` proves agreement
with the bounded radiative field calculation. The construction of the
controls never calls the desired probability or inserts the ideal output.

For \(m\) signed slots and cap \(n\), each complex coefficient can be
rounded to a pair of rationals with error at most
\(h/(1+\sqrt{m(4n+2)})\). The corresponding unitary kick changes in norm on
any unit input by at most \(h|r|\). `table_povm` is exact even for arbitrary
tables. `book` gives a finite list of normalized finite neutral superpositions
within \(h\) of the chosen launches on a compact family of unit inputs.

`physical` supplies a window, the six-graviton compensation, a common
apparatus and one cap schedule tending to infinity for any countable menu.
The compensation adds six quanta per occupation before the dial
(`six_resources`), with \(6h\,\mathrm{level}(h)\to0\). The physical reference
also uses a disjoint clock band, the calibrated reference pulse and the order
qubit. This estimate concerns the common carrier offset only. The construction
gives existence of finite settings at fixed small \(h\), with real apparatus
calibration and no complexity or total energy bound.

`Calibrated.outputs` proves both output amplitudes converge under the
actual matched nonlinear evolution, compared in a common free rotating
frame. The argument uses the fixed-generator limit, Duhamel's estimate,
a diagonal choice of cap, and compactness of the intermediate pulse orbits.
`finite` gives uniform probabilities for finite submenus over the whole
chart reading interval, every matched frame, compact unit inputs and bounded
strengths. `separate_finite` preserves more than half any nonzero target gap
using a common finite launch list. The two physical readings may differ.

## Disturbance without sorting the two ports

Measure \(d=\langle z,U_1z\rangle\) by interfering \(U_1\) with identity.
The two reference phases \(1,-i\) yield its real and imaginary parts as
differences of probabilities. Repeat on fresh preparations after applying
\(V_1\), or after the controlled order with its record discarded. In the
latter case the characteristic is exactly the average of the two
ordered-output characteristics (`Back.discard_eq`). If the exchange error
on \(z\) is below \(\epsilon\), these two readings differ from \(\omega d\)
by less than \(\epsilon\) and \(2\epsilon\), respectively. `Back.read_after`
uses genuine joint Born probabilities summed over the first port.

`Calibrated.back_action` chooses one positive integer \(j\) per trial,
uniform on the prescribed compact set and strength range. Using \(r/j\)
keeps \(|d|>1/2\). Dividing the changed characteristic by \(d\) and raising
the ratio to \(j\) recovers the phase at the requested \(r\). This is
classical postprocessing of expectation values. `Response.disturbance`
forces a fixed nonzero change in both measurements if the requested
probability differs from \(1/2\). `comparison` and `separate_unread` give
the simultaneous finite protocols and separation for this indirect statistic
and the direct port probability.

The graph is an input to the pulse design. The proofs establish a disturbance
of the physical quantum state under those programmed interventions. They do
not derive a graph from the interacting metric, implement evolution between
arbitrary hypersurfaces by changing the chart reading, or establish a change
of the Einstein geometry sourced by the apparatus. Uniformity concerns
compact inputs and finite submenus. The statistical statements compare Born
laws and their functions, with no finite-shot guarantee.

## Unequal clock graphs give unequal outputs

[`countable_family`](TorusCanonicalSurfaceFamily.lean) connects the physical
tables with the [separating experiment](SliceFluxExperiment.md). Supply any
countable family of signed expansion parameters and proper clock graphs
with spacelike conformal images. One carrier chart, reference, apparatus
and sequence of cutoffs suffice for every pair of distinct entries. The
nonzero carrier parameter is independent of the parameters on that list.

For each pair and minimum resolution index, [`Candidate.finite`](TorusCanonicalSurfaceCandidate.lean)
supplies a common setting valid for both, with the three control indices
at least that large. Its ideal probability gap is \(\Delta>0\). For any
compact family of normalized radiation inputs and all sufficiently small
\(h>0\), there are finite controls for both programs and a common finite list
of neutral launches. Each input has a launch within \(h\) of its encoding
that works for both programs at all the allowed readings and matched frames.
Both the probability gap and the gap computed from the disturbed field
exceed \(\Delta/2\), even with the two first outcomes summed over in the
latter test. See [`Resolves`](TorusCanonicalSurfaceResolves.lean).

The aperture threshold can depend on the pair, the compact family and the
setting. The two programs load the same prescription evaluated on two
different graphs. An experiment on unknown geometry would need a physical
coupling that performs this evaluation.
