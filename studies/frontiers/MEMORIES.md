# Does a record have to start blank?

**No. An unknown classical position works. An arbitrary quantum state can defeat the test.** This is a way to pinpoint what we trust when we say the observers chose independently.

Lina and Max each have a switch, a memory for the first reading, a clock and a connection that can supply their later meter. Each memory has as many positions as the switch. Each person couples their switch to their memory, turns the clock and the entire connection according to the switch, and compares the clock to the meter. Neither the switch label nor the memory goes to the supplier or the detector. Both are read by the scorer. Every trial counts.

## What can the supplier arrange?

| Starting condition | Can a stationary supplier reproduce the three-level prediction? |
|---|---|
| Blank memories, arbitrary switches, every connection covered | No. Even a joint response must give equal rates when both labels change together. |
| Unknown classical memory positions, even correlated with everything else | No. The setting probabilities still become independent on every trial. |
| Two independent memories in an equal coherent superposition of positions, switches may be correlated with the input | Yes. Both writers leave the switches as they were. |
| All four control registers untrusted, even if together they look perfectly random | Yes. The plan can live entirely in correlations with the apparatus. |
| Blank memories, genuinely independent settings, clocks and meters may start correlated outside the turns | Yes. One stationary input works for all these turns and all conserving readouts. |

The middle two imitations violate actual independence. They test how we **establish** independence. The last example grants it and changes the restriction on the meter supply. No row changes the energy law to a trivial one.

## Can we tell if anybody read the memory early?

Give each memory position zero energy. A [reversible local writer](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Renew.reversible) adds the switch's Fourier outcome to the old position, with wraparound. For a two-position switch, the plus component leaves the memory alone and the minus component flips it. Start at zero and it records the outcome. The two writers [factor by observer](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Renew.local_writers).

Let $k$ be the two recorded positions, $q$ the two switch labels, and $y$ the two answers. Write $\sigma_k$ for the remaining state after recording $k$ and tracing out the switches. Its trace is the probability of $k$. For $s$ settings on each side, the [complete law](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Renew.deferred) is

$$
 p(k,q,y) = \frac{1}{s^2}\operatorname{tr}(T_y U_q\sigma_k U_q^\dagger).
$$

The result holds if the observers read the memories as soon as they write them, or leave them quantum until **after** both turns. The prescribed readout cannot distinguish these timings. It gives every switch pair the same weight even given the first classical record and the whole remaining input. The [sum over $k$](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Renew.retained) is exactly the [internal choice experiment](RENEW.md). Nothing is inferred about an observer's experience while the registers are coherent.

The old position can differ on every trial. If it is classical, each possible value only permutes the written positions. This holds even for a [correlated mixture of positions](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Renew.classical_records). Here “classical” means the **joint state** has zero blocks between different memory positions. Looking at the memory alone does not establish this. A trusted dephasing in the position basis enforces it.

## Why a quantum memory changes the answer

An equal coherent superposition $s^{-1/2}\sum_b|b\rangle$ is unchanged by any shift. The two writers then [act as the identity](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Renew.ineffective) on the input, including entangled switches. The supplier can reuse the [six-register stationary imitation](SIX_INPUTS.md). Although no new choice was generated, each recorded position looks uniform and independent. For the ideal source with initially uniform classical switches and blank memories, [the corresponding positions have exactly that law](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Renew.clean_records). Keeping all four labels and both answers fails to distinguish these experiments.

A stronger result covers **any fixed unitary on the four neutral control registers**. Choose the stationary schedule just before the turns, add independent, completely random memory positions, then apply the inverse of that unitary to prepare the initial state. It is stationary because the control registers have zero energy. The unitary restores the schedule. All four controls taken together start maximally mixed, since the inverse leaves the identity matrix unchanged. [Lean proves this construction for every $m\ge2$ with $2m$ settings](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Renew.arbitrary_writer). Each fixed unitary may require a different initial state. The construction would fail a trusted blank check. It does not give one state for multiple independently selected writers.

The limitation remains even with a trusted memory if the meters carry uncontrolled prior information. [Dephasing the entire initial state by total energy](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Renew.all_still) preserves every $k,q,y$ probability for all diagonal turns and conserving detectors on those same registers. This replacement can correlate the meters with the clocks.

## What this says about measurement

A trustworthy local intervention can remove a prearranged correlation. The evidence survives when every readout is postponed. It cannot establish that an early measurement occurred or caused time to pass. [Gurevich and Blass](https://arxiv.org/abs/2107.08324) establish deferred measurement in quantum circuits. The application here follows the complete record through a stationary imitation and locates the preparation assumption that defeats it. That comparison is a candidate contribution awaiting independent review.

[Reproduce all 1,024 records](../../explainer/index.html#check/time/check_clock_pointer) · [How the settings work](RENEW.md) · [Return to the question](REVIEW.md)

## Lean proofs
* [Build the two memory writers](../../explainer/index.html#source/studies/formal/ClockInterveneFreshWriter.lean)
* [Undo a unitary preparation](../../explainer/index.html#source/studies/formal/ClockInterveneFreshReverse.lean)
* [Keep the spectator in the state](../../explainer/index.html#source/studies/formal/ClockInterveneFreshRegister.lean)
* [Keep the first readings](../../explainer/index.html#source/studies/formal/ClockInterveneFreshOutcome.lean)
* [Delay all readings](../../explainer/index.html#source/studies/formal/ClockInterveneFreshDeferred.lean)
* [Check honest record probabilities](../../explainer/index.html#source/studies/formal/ClockInterveneFreshUniform.lean)
* [Disable both writers](../../explainer/index.html#source/studies/formal/ClockInterveneFreshTransparent.lean)
* [Allow arbitrary classical starting positions](../../explainer/index.html#source/studies/formal/ClockInterveneFreshClassical.lean)
* [Test every control register together](../../explainer/index.html#source/studies/formal/ClockInterveneFreshDisguise.lean)
