# Does the JT clock pass the loop test?

24 December 2026 · Research notes · Unreviewed, with Lean checks

**It passes, and it could not have failed.** The reading of the proposed Jackiw–Teitelboim clock runs along a single open line and the constraint is first order in it. The only closed walks on such a dial retrace themselves, and their block products are numbers whatever the matter does. So the constraint and the reading cannot select which matter observable counts as staying the same. The geometry offers at least three such rules, and each comes with its own clock energy built from the dilaton.

Part of [Which part of a quantum clock fixes the history?](../README.md) The model is the one in the [review](../../../processed/jt-clock-review/README.md), the [observer study](../../../processed/jt-observer/README.md) and the [autonomy study](../../../processed/jt-autonomy/README.md). Its inputs are taken from those notes and were not checked again against the source paper.

## The JT clock as a dial

The [geometry note](../../../processed/jt-observer/geometry/README.md) puts the model on $L^2(\mathbb R,ds;\mathcal M)$. The reading is $s=\log(u_*/L)$, the logarithm of the affine length of a ray. The constraint fixes the dilaton gain, $G=g$. With matter described at fixed fractions $q=u/u_*$ of the ray, $G=i\hbar\,\partial_s$. With matter described at fixed affine distance, the change of description is

$$W\psi(s)=U_s\psi(s),\qquad U_s=e^{isK/\hbar},\qquad WGW^\dagger=i\hbar\,\partial_s+K,$$

with $K$ the matter boost. $W$ acts separately at each reading. It is a frame in the sense of the main note, and it is the frame that freezes an ideal clock. At fixed fractions the constraint is a clock energy and nothing else, and matter is still. At fixed affine distance it is a clock energy plus $K$, and matter moves.

## The test and its result

If some frame removes all interaction from a constraint, its block between readings $l$ and $k$ is a number times $g_l^{-1}g_k$, and the product around any closed walk is a number. A closed walk with any other product excludes every frame.

On a line there is nothing to test.

| Statement | Lean |
|---|---|
| Invertible blocks between neighbouring readings of a line always have the form $g_{k+1}^{-1}g_k$. | [Loop](../rigidity/Loop.lean) `line` |
| If the block one step up is invertible and the block one step down is a number times its inverse, every closed walk by single steps gives a number. | `line_loop` |
| If the clock part $d$ differentiates, a frame $g$ with $dg-gd=gs-s'g$ exchanges the matter term $s$ for $s'$: $g\,(d+s)=(d+s')\,g$. Here $s$ may vary with the reading. | [Rigid](../rigidity/Rigid.lean) `retarget` |

With $d=i\hbar\,\partial_s$ the condition on $g$ is a linear differential equation in $s$, which has a solution for any bounded continuous matter term. That step is written, not formalized. So the proposed constraint passes, and so would any first-order constraint on this dial: one with the label correction of the review's second section, or with the rate-dependent term below. Passing carries no information about the JT clock.

## Three rules and their clock energies

Choose labels along a ray. A matter profile held fixed in those labels changes at fixed fraction as $\partial_s\phi=\xi\,\partial_q\phi$ for some field $\xi$. By the relabelling formula of the [review](../../../processed/jt-clock-review/README.md), holding matter fixed at those labels moves a term $\int\xi\,T$ from the clock's energy into the matter. With $\Phi''=-T$ in the fraction $q$, two integrations by parts turn that term into dilaton values ([Anchor](Anchor.lean) `weight`). For one ray:

| Matter held fixed at | Frame from the first row | Matter term | Clock energy |
|---|---|---|---|
| Fraction $q$ from the tip | none | none | $\Phi(1)-\Phi(0)$, the gain |
| Affine distance $u$ | dilation about the tip by $e^{s}$ | $\int_0^1 q\,T\,dq$ | $\Phi'(1)$, the slope at the corner |
| Fraction $v$ of the paired side from the opposite tip | the map that multiplies $q/(1-q)$ by $1+e^{2s}$ | $r(s)\int_0^1 q(1-q)\,T\,dq$ | the gain minus $r(s)\,[\,2\!\int_0^1\!\Phi-\Phi(0)-\Phi(1)\,]$ |

with $r(s)=2e^{2s}/(1+e^{2s})$.

- **Second row.** $\Phi(1)-\Phi(0)=\Phi'(1)+\int_0^1 q\,T\,dq$ (`gain`). The constraint "gain $=g$" is the same statement as "corner slope plus boost $=g$". The second form is an ordinary constraint with a clock and a moving system. Both clock energies are properties of the dilaton.
- **Third row.** Free transport pairs each lower side with the opposite upper side, and the tangent subtraction rule relates the two fractions ([free propagation](../../../processed/jt-autonomy/free/README.md)). `tips` and `odds` check that rule, `compose` shows the maps form one flow in $\log(1+e^{2s})$, `velocity` gives the field $q(1-q)$ and `rate` gives $r(s)$. `modular` gives the dilaton form of the matter term.
- **The third frame is the thermal one.** The flow with weight $q(1-q)$ keeps both ends of the ray in place. The review's fourth section identifies it as the flow selected by the conformal vacuum on a fixed interval. In this model it is the change of description between the two tips' fractional rules, run at a rate that depends on the reading. It is a frame like the other two, and on an open dial it leaves no invariant.

None of the three rows is preferred by the constraint. Which matter observable stays the same as $s$ changes is the question the review asked as "which physical relation holds the apparatus fixed". The loop test confirms that this cannot be answered from the constraint and the reading.

## A division of the matter does not help unless the frames break it

A division of the rest into parts gives quantities that are the same in every description respecting it ([parts](../parts/README.md)). Here matter is still at fixed fractions, so every such quantity is constant along the dial under all three rules, for any division the three frames respect. In the two-qubit boost model the boost is a sum over the qubits, the frame to fixed affine distance acts on each qubit separately, and the entanglement between the qubits never changes. Change that no description removes would need a division the frames do not respect, such as a cut at fixed affine distance, supplied independently. The source construction supplies one, its own labels for cuts of a ray, and the dilaton supplies the opposite kind ([cuts](../cut/README.md)).

## What a finite clock would add

The loop test is necessary and not sufficient on a finite dial. The complete condition is that the frame turns every block between different readings into a number times the frame, and every block at one reading into one system matrix plus a number ([Rigid](../rigidity/Rigid.lean) `freed_iff`). The second half concerns single readings and is invisible to loops. A system matrix present at one of two readings passes the loop test and has no frame (`switched_loop`, `switched_not_free`).

Three consequences for a JT clock with finitely many readings, each checked exactly in [check.py](check.py):

1. A matter term that is the same at every reading is free. This is the second row.
2. One generator at different rates at different readings has no frame. The third row would be a real interaction.
3. The still constraint seen through frames that turn with the reading is free in the still labels and not in the turned ones. The first and second rows become different constraints.

For the two-level boost model of the [relative comparison](../../../processed/jt-observer/exchange/Relative.md), with matter levels 0, 1, 1, 2 and a gain with $N$ equally spaced levels, the first and second rows differ on exactly four states, those whose gain level lies below the boost level, and by $N$ on each. They have the same physical vectors. This is the band-edge term of [Wrap](../rigidity/Wrap.lean) for that model.

So a JT clock with a lowest gain level or with discrete readings would distinguish "the gain is the clock's energy" from "the corner slope is the clock's energy". The model in the notes has neither feature, and the difference would not show on physical vectors.

## Limits

- **Inputs.** The identification of the gain with the momentum of $s$, the normalization $\Phi''=-T$, the relabelling formula and the pairing of sides come from the earlier notes. The second row applies the relabelling formula to a label field that does not vanish at the corner. The review's first derivation covers that case and its second does not.
- **Quantum matter.** The frames are assumed to be unitary on the matter space. The [continuum study](../../../processed/jt-autonomy/continuum/README.md) found that whether a reparametrization is implemented depends on the representation. Where a frame does not exist as a unitary, two rows are different models and this classification says nothing about them. Number-valued corrections to the stress under a change of labels add a number at each reading and do not affect the test.
- **The vacuum is not still at fixed fractions.** For the scalar field in the lowest state of the strip, the mutual information of the two rays increases strictly with the reading ([field](../field/README.md)). The frames of the three rows act on each ray separately and cannot change it. So that state is not a solution of the constraint in the first row at more than one reading. What a solution is instead, and what it costs in one spacetime, is in the [sharp](../sharp/README.md) note.
- **Capped readings.** A cap leaves the dial open, so nothing changes. If the range of readings were closed by a boundary condition, the conjugacy class of the loop product would be the first invariant ([Monodromy](../gauge/Monodromy.lean) `classification`). The model has no such condition.
- **Not computed.** Whether the clock energy in the third row is the gain measured from the opposite tip.
- Nothing here concerns measurement, records or collapse.

## Checks

[Anchor.lean](Anchor.lean) proves eight real-variable statements with the indicated derivatives and integrability assumed. [check.py](check.py) verifies the dilaton identities on polynomial profiles, the two-ruler map, 248 closed walks on a line of five readings, every pair of frames over the field with three elements for the switched example, 230,400 frame pairs for the rate example, and the band-edge count for $N=3$ to $8$.
