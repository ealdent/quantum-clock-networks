# Can the entanglement of the two rays be pulled apart from the clock?

Part of [Which part of a quantum clock fixes the history?](../README.md) · 25 December 2026 · AI-assisted mathematics and verification · Unreviewed

**Yes, in both directions, on one fixed diamond.** A wave added to the field changes the dilaton and leaves every entanglement number exactly where it was. A family of states with the same energy at every point of the strip, and so the same source for the dilaton, has a mutual information between the rays that runs from 0.064 to 0.164 nats and a negativity that runs from 0.021 to 0.077. What every state shares is that the entanglement cannot fall as the diamond grows, and that follows from one ray containing another. The two quantities are tied in one class of states, those reached from the lowest state by relabelling the line. There the entropy of an interval gives the energy, by an exact formula, and a wave breaks that formula by exactly its own energy.

The [field](../field/README.md) note found that in the lowest state of the strip the entanglement of the two rays rises with the reading of the clock. That calculation took the diamond as given and computed the entanglement from it. This note asks the question an experiment would ask: hold one of the two fixed, change the other, and see whether it follows. It stays inside one fixed spacetime. It does not impose the gain constraint.

**Sources.**

- The setting, the mutual information $I(\eta)$ and the negativity are those of the [field](../field/README.md) note and its sources.
- That the entropy of an interval in one dimension is a logarithm of its length with the central charge in front is Calabrese and Cardy, [arXiv:hep-th/0405152](https://arxiv.org/abs/hep-th/0405152), after Holzhey, Larsen and Wilczek, [arXiv:hep-th/9403108](https://arxiv.org/abs/hep-th/9403108). The second treats states excited by a moving mirror, which are the relabelled states used here. Both were read as abstracts. The form of the entropy in a relabelled state used below is the standard one and is quoted from memory of that literature.
- Callebaut and Verlinde, [arXiv:1808.05583](https://arxiv.org/abs/1808.05583), state that the entanglement entropy of a conformal field with a boundary obeys local equations of the same form as JT gravity coupled to the field. Read as an abstract. The formula of the last section is of that kind. It was derived here and not compared with theirs.

## Two ways to change the state

The matter on the two rays is one current $j$ on a circle of circumference $2\pi$ ([field](../field/README.md)). The right ray is the arc $(-\sigma_S,\sigma_S)$ and the left ray is the opposite arc, with $\tan\sigma_S=e^{s}=\sinh(w/2L)$. The energy density above the lowest state is that of $\tfrac12 j^2$.

**A wave.** Add a classical solution to the field. Every current is shifted by a number, $j(\theta)\to j(\theta)+d(\theta)$, and nothing else changes. With walls that hold the field at zero the wave has no net charge, $\oint d=0$.

**A relabelling.** A smooth map $F$ of the circle to itself carries the lowest state to a squeezed state whose two-point function is the lowest state's at the image points, $F'(x)F'(y)$ times the kernel at $F(x)$ and $F(y)$.

| Statement | Lean |
|---|---|
| A shift of each observable by a number leaves every covariance alone. This holds for observables that do not commute. | [Apart](Apart.lean) `cov_shift`, `shifted_product` |
| It adds the cross term and its own square to the mean square, and for an observable of mean zero it raises it. | `energy_shift`, `energy_rise` |
| Splitting the two points of the relabelled kernel and subtracting the lowest state's leaves one sixth of a Schwarzian. Lean has this for the first three derivatives. The script has it for polynomials with every order kept. | `split`, `split_value` |
| The Schwarzian vanishes on linear fractional maps, obeys the chain rule, and is one half for the tangent of half the angle. | `sch_lf`, `sch_comp`, `sch_half_tan` |
| So the energy of the relabelled state is $e_F=\tfrac1{12}\bigl(\tfrac12-\tfrac12F'^2-\{F,\theta\}\bigr)$, which is zero with no relabelling. | `excess_eq`, `excess_vacuum` |

A state relabelled by $F$ and then given a wave $d$ has

$$\text{energy density}=e_F(\theta)+\tfrac12\,d(\theta)^2 .$$

Its two rays are in the state the lowest state gives to the images of the rays under $F$, whatever $d$ is. The first half of that is the statement that the relabelling acts as a unitary carrying each arc's observables to the image arc's, which is standard and quoted. The second half is `cov_shift`: the wave shifts the observables of each ray by numbers, one ray at a time, and changes no covariance. For the maps below, the images are the rays of a centred diamond of another width.

[numerics.py](numerics.py) compares $e_F$ with a direct subtraction of the two kernels at nine relabellings and six angles. The worst difference is $5\times10^{-9}$.

## The same entanglement and a different dilaton

Take the lowest state and add the wave $d=A\sin\theta$. The diamond has width $4L$.

| $A$ | Mutual information | Negativity | $\int_0^1 q\,\Delta T\,dq$ | Dilaton at the middle of a ray |
|---|---|---|---|---|
| 0 | 0.092846 | 0.035529 | 0 | 0 |
| 0.5 | 0.092846 | 0.035529 | 0.0720 | 0.0282 |
| 1 | 0.092846 | 0.035529 | 0.2879 | 0.1127 |
| 2 | 0.092846 | 0.035529 | 1.1516 | 0.4507 |

The entanglement columns are the same number in every row, because the wave changes no covariance. The last two columns use $\Phi''=-T$ in the affine fraction $q$ of a ray, as in the [cuts](../cut/README.md) note, in that note's units.

- The fourth column is the change in the gain $\Phi(1)-\Phi(0)$ minus the slope at the corner ([Anchor](../jt/Anchor.lean) `gain`). The wave moves the two clock energies of the JT note apart.
- The fifth is the rise of the dilaton at $q=\tfrac12$ with its values at the tip and the corner held fixed.

| Statement | Lean |
|---|---|
| The response at fraction $q$ to energy at fraction $x$ is $\min(q,x)-qx$, which is positive inside the ray. | `kernel_nonneg`, `kernel_pos` |
| A change of the dilaton that vanishes at both ends and whose second derivative is minus an energy that is nowhere negative is nowhere negative. | `rise` |

So the wave raises the dilaton everywhere between fixed end values. No measure of entanglement that is unchanged by operations on the parts separately registers it, between the rays or between any two regions.

## The same dilaton source and different entanglement

For a number $p$ near 1 let

$$F(\theta)=\theta+a\sin2\theta+b\sin4\theta,\qquad b=\frac{(p-1)(p^2+p-8)}{96},\qquad a=\frac{p-1}{2}-2b .$$

This map is odd and commutes with the half turn, so it carries the two rays of a centred diamond to the two rays of another. Its slope at the centre of each ray is $p$, and $a$ and $b$ are chosen so that its energy $e_F$ vanishes there. Add the wave

$$d(\theta)=\sin\theta\,\sqrt{A^2-\frac{2\,e_F(\theta)}{\sin^2\theta}} .$$

Then the energy density is $\tfrac12A^2\sin^2\theta$ at every angle, for every $p$. The state with $p=1$ is the lowest state with the wave $A\sin\theta$.

| Statement | Where |
|---|---|
| The three derivatives of $F$, and its two symmetries. | `wiggle_deriv`, `wiggle_sym` |
| With that choice of $a$ and $b$ the slope at the centre is $p$ and the energy there is zero. | `tuned_zero` |
| If the squares of two waves differ by twice the difference of the squeezed energies, the total energies agree. | `same_stress` |
| For $p=\tfrac45,\tfrac9{10},\tfrac{11}{10},\tfrac65,\tfrac{13}{10}$ and $A=1$: the slope of $F$ is positive at every angle, $e_F/\sin^2\theta$ is regular at the centres, and $A^2-2e_F/\sin^2\theta$ has no zero. | [check.py](check.py), by Sturm sequences in exact arithmetic |

The wave is smooth, it reverses under the half turn, so its charge is zero, and it is real at every angle. Every state in the family is a state of the field between walls that hold it at zero.

With $A=1$ on the diamond of width $4L$:

| $p$ | Width whose rays are in the same state | Mutual information | Negativity |
|---|---|---|---|
| 0.8 | $3.49L$ | 0.0639 | 0.0205 |
| 0.9 | $3.73L$ | 0.0771 | 0.0271 |
| 1 | $4.00L$ | 0.0928 | 0.0355 |
| 1.1 | $4.30L$ | 0.1119 | 0.0461 |
| 1.2 | $4.63L$ | 0.1352 | 0.0596 |
| 1.3 | $5.02L$ | 0.1641 | 0.0768 |

All six states have the same energy at every point of the strip and in both directions of travel. The metric of the JT theory is the same for every state, and its dilaton is sourced by the energy. So within the theory with the mean energy as source, the six are one gravitational configuration. Their two rays are in six different states, each the lowest state's for a diamond of a different width.

In this family and the next the squeezed energy $e_F$ is negative at some angles, which is why a wave is needed on both sides of the comparison.

## One state on many diamonds

Take the state with $p=1.3$ and read it on diamonds of several widths.

| Width | Reading $s$ | Width whose rays match | Reading it matches | $I$, lowest state | $I$, this state |
|---|---|---|---|---|---|
| $L$ | $-0.652$ | $1.31L$ | $-0.349$ | 0.00093 | 0.00259 |
| $2L$ | $0.161$ | $2.64L$ | $0.555$ | 0.0114 | 0.0282 |
| $4L$ | $1.288$ | $5.02L$ | $1.809$ | 0.0928 | 0.1641 |
| $6L$ | $2.304$ | $7.09L$ | $2.853$ | 0.2471 | 0.3523 |
| $8L$ | $3.307$ | $9.11L$ | $3.860$ | 0.4471 | 0.5705 |

The entanglement still rises with the diamond. The reading it would be taken for, on the scale of the lowest state, is ahead by an amount that varies from 0.30 to 0.55.

A second family makes the offset the same on every diamond. The relabelling $\tan F=\lambda\tan\theta$ multiplies $\tan\sigma_S=e^{s}$ by $\lambda$.

| Statement | Lean |
|---|---|
| Its slope is $\lambda(1+t^2)/(1+\lambda^2t^2)$ with $t=\tan\theta$. | `dilation_deriv` |
| Its energy is one eighth of the square of the slope minus one. | `dilation_excess` |
| It multiplies the odds of the cross ratio of the two rays by $\lambda^2$. | `offset` |
| Those odds are $e^{2s}$, so the reading the rays match is $s+\log\lambda$. | `reading_offset` |

| $\lambda$ | Offset of the reading | Width whose rays match, at $4L$ | Mutual information | Negativity | Squeezed energy between |
|---|---|---|---|---|---|
| 0.5 | $-0.693$ | $2.71L$ | 0.0306 | 0.0061 | $-0.094$ and $0.375$ |
| 0.8 | $-0.223$ | $3.57L$ | 0.0684 | 0.0228 | $-0.045$ and $0.070$ |
| 1.25 | $+0.223$ | $4.43L$ | 0.1211 | 0.0513 | $-0.045$ and $0.070$ |
| 2 | $+0.693$ | $5.36L$ | 0.1915 | 0.0935 | $-0.094$ and $0.375$ |

In such a state the two rays of every centred diamond are exactly as the lowest state would have them at a reading moved by $\log\lambda$. Nothing measured on the two rays tells the two apart. The geometry does: the diamond has the width it has.

**What survives in every state.** An odd map that commutes with the half turn and increases is free on a quarter of the circle. On any closed range of readings it can be taken to send each reading to any other, smoothly and in order. So for any smooth increasing change of the readings on such a range there is a state of the same spacetime whose two rays, at each reading, are as the lowest state has them at the changed reading. This is a written argument. The scale that turns entanglement into a reading belongs to the state.

The order belongs to every state. The ray at a later reading contains the ray at an earlier one, and neither the mutual information nor the negativity can fall when both regions grow. That is quoted and holds for any state at all. Among relabelled states the order is also the statement that an increasing map composed with an increasing function is increasing (`order_kept`). So the rise found in the field note is the one feature that needs nothing from the state, and it comes from the nesting of the rays.

## Where entanglement and energy are tied

For a state relabelled by $F$ with no wave, write $f=\tan(F/2)$. The entropy of the arc from $v$ to $u$, with the cutoff held fixed in the angle, is

$$S(u,v)=\frac1{12}\log\frac{\bigl(f(u)-f(v)\bigr)^2}{f'(u)\,f'(v)}+\text{const}.$$

This is the quoted formula. With no relabelling it is $\tfrac16\log\bigl(2\sin\tfrac{u-v}{2}\bigr)$.

| Statement | Lean |
|---|---|
| The first and second derivatives of that logarithm in $u$. | `endpoint_first`, `endpoint_second` |
| The second derivative plus half the square of the first is minus the Schwarzian of $f$ at $u$. The other end drops out. | `endpoint` |
| So $e_F(u)=\tfrac1{24}+\partial_u^2S+6\,(\partial_uS)^2$. | `entropy_stress`, `excess_eq` |

The energy at a point is fixed by how the entropy of any interval ending there changes as that end moves. In the affine label of a ray, which is a linear fractional function of $\tan(\theta/2)$, the constant goes and

$$\Delta T=S''+6\,S'^2,\qquad\text{so}\qquad \Delta\Phi''=-\bigl(S''+6\,S'^2\bigr),$$

with the cutoff held fixed in that label (`endpoint` and `sch_lf`). In the lowest state the right side is zero. Among relabelled states the entropy of an interval therefore fixes the source of the dilaton. This is the sense in which the entanglement accounts for the gravitational field in this model, and it is an equation of the kind Callebaut and Verlinde describe.

A wave leaves $S$ alone and adds $\tfrac12d^2$ to the energy. For the general state of this note,

$$\text{energy density}=\tfrac1{24}+\partial_u^2S+6\,(\partial_uS)^2+\tfrac12\,d(u)^2 .$$

The entropy gives the squeezed part of the energy and none of the wave's. The first table is the case with only the last term, and the second is a case where the two parts trade against each other with the sum held fixed.

## What this says about the question

The question was whether the rising entanglement explains the time the clock reads or reflects the geometry it was computed from.

- **It is not needed.** With rays that carry independent fields, as in flat space, the diamond grows, the reading advances and the entanglement of the rays is zero ([field](../field/README.md)).
- **It does not fix the dilaton.** A wave changes the dilaton and no entanglement.
- **The dilaton does not fix it.** With one energy at every point, the entanglement of the rays varies by a factor of 2.6 in the mutual information and 3.7 in the negativity.
- **It does not fix the reading.** On a given diamond the rays can be put in the state the lowest state has at another reading, and the change can be chosen freely in order.
- **What it always does is rise,** and that is the nesting of the rays.

So within one fixed spacetime the entanglement of the rays is a record of two things: which ray contains which, and which state the field is in. The first is geometry. The second is not fixed by the geometry or by the dilaton. The sentence of the field note, that the matter alone tells the reading, holds once the state is known to be the lowest one.

The tie in the last section is the part of the proposal that survives. For states made from the lowest state by relabelling, entanglement and the dilaton's source carry the same information. A wave is the simplest thing outside that class, and it is also what ordinary matter looks like.

None of this touches the other reading of the field note, in which the gain constraint is kept and no spacetime is assumed. That test is the [next note](../sharp/README.md). The constraint holds the entanglement of the rays fixed, and the rise needs the one spacetime.

## What this does and does not show

- **One fixed spacetime.** Every state here is a state of the field on the strip. The gain constraint is not imposed and no solution with a sharp gain is examined.
- **The dilaton sees the mean energy.** "The same gravitational configuration" means the same mean energy at every point, as the source in $\Phi''=-T$. Fluctuations of the energy differ between the six states and are not treated. The stress of the lowest state itself and any correction to the dilaton equation are the same for every state and drop out of the differences used here.
- **Relabellings as unitaries are quoted.** That a smooth map of the circle acts on the lowest state by a unitary, carrying each arc's observables to the image arc's, is standard and not derived. The numbers for the two rays of a relabelled state are the lowest state's numbers at the image. They were not recomputed from the relabelled kernel with the modes of the field note. The [rebuild](../rebuild/README.md) note has since done that for the mutual information of six pairs of regions in two relabelled states, and finds the value at the image to 3.5 parts in 10,000. The negativity was not recomputed.
- **The entropy formula is quoted,** from memory of the literature and with the cutoff fixed in the angle. Lean and the script cover what follows from it.
- **The freedom to change the readings is a written argument,** and is limited to closed ranges of readings and smooth increasing changes. The two families are worked in full.
- **That entanglement cannot fall when regions grow is quoted.**
- **The negativity** is extrapolated from 48 and 64 modes on each ray, as in the field note, and has no closed formula.
- **Units.** The dilaton columns use the cuts note's $\Phi''=-T$ with the energy density of $\tfrac12j^2$. They scale with $A^2$ and with the coupling.
- **Lean covers identities only.** No field, state, entropy or unitary is formalized.

## Files

| File | Contents |
|---|---|
| [Apart.lean](Apart.lean) | The shift and its energy, the Schwarzian identities, the entropy formula's derivatives, the two families, and the rise of the dilaton. Twenty-nine audited declarations. |
| [check.py](check.py) | Exact arithmetic: shifts on two qubits, point splitting on polynomials, the Schwarzian, the entropy identity as an identity of rational functions, the family with one energy (Sturm sequences), the offset family, and the response of the dilaton. |
| [numerics.py](numerics.py) | Floating point: the energy formula against direct point splitting, and the four tables. |
