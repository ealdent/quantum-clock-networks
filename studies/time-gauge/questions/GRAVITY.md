# Does time come out of empty space?

**For one kind of universe without matter: yes. The universe is filled with gravitational waves only, and its clocks are made of the geometry itself. All constraints of general relativity hold. Take the bare questions "is the wave so, when the clocks show this?" and forget what the clocks show. The questions then fix the times, the distances and the light, and no other spacetime explains them. What comes before what has the same definite answer in every quantum state. How long it takes does not. On the axis of the waves no state gives a sharp length of time, and the lengths of two hours obey an uncertainty relation.**

Lean checks the theorems. The waves are the same all around an axis and along it. This symmetry is assumed from the start, and facts about these waves are taken from the literature. This is not quantum gravity in full.

## The universe

Einstein and Rosen found exact solutions of general relativity without matter in which gravitational waves run towards an axis and away from it. The waves may be strong. The geometry is

$$ds^2=e^{\gamma-\psi}\,(-dT^2+dR^2)+R^2e^{-\psi}\,d\varphi^2+e^{\psi}\,dz^2 ,$$

where $\psi(T,R)$ is the wave and $\gamma$ is the energy of the wave within the distance $R$. The script [cylinder.py](cylinder.py) computes Einstein's equations from this geometry in exact arithmetic. They hold for twelve random waves, and they fail if $\gamma$ is changed.

**The clocks are in the geometry.** Kuchař showed in 1971 that $T$ and $R$ need not be put in by hand. On any moment, $R^2$ is the product of the size around the axis and the size along it. The time $T$ is found by adding up, from far away to the place, how fast the geometry changes across the moment. So there is a clock at every place, and all of them can be read together.

> **The constraints become the law of the wave** ([Cylinder](Cylinder.lean) `constraints`). At every place general relativity has one constraint for going on in time and one for renaming the places. After the change to the clocks $T$ and $R$ both hold exactly if
>
> $$\Pi_T+h_T=0,\qquad \Pi_R+h_R=0 ,$$
>
> where $\Pi_T$ and $\Pi_R$ are the momenta of the clocks, and $h_T$ and $h_R$ contain the wave only. The energy $h_T$ is not negative.

The total energy of gravity has both signs, and [earlier theorems](UNIVERSES.md#limits) could not be used for this reason. Here the clocks take up the part with the other sign. What is left is the energy of the wave, and it has a lowest value.

In quantum theory these constraints say how the state of the wave depends on what the clocks show. The wave obeys the linear equation $\psi_{TT}=\psi_{RR}+\psi_R/R$, so it is a free quantum field on the half line of the distances $R$. This quantum theory is known and exact (Kuchař 1971, Ashtekar and Pierri 1996, Cho and Varadarajan 2006).

## Time and light

A question is "is the wave so, when the clocks show the moment $T(R)$?" ([Cylinder](Cylinder.lean) `given`, `answer`, `seen`). Now forget the moment and keep the question. As in the study of [light](LIGHT.md#a-field-in-our-own-spacetime), one occasion is later than another one if no question draws energy without limit on some way between them.

> **Time comes out of empty space** ([Cylinder](Cylinder.lean) `only`). Every spacetime that explains the bare questions has the same events, the same nearness of events, and the same order "can influence" as the plane of the times $T$ and the distances $R$ with its light.

> **The clocks come out as well** ([Cylinder](Cylinder.lean) `times`). Take a second account that gives each place $R$ a time on every occasion. Let its questions ask for the value of the wave with the same weights on the places. Then its times are the times that the clocks of the geometry show, plus one number that is the same everywhere.

Here nothing outside the geometry is used: no matter, no dust, no clock from outside, and no given spacetime. The light that comes out is the light of the solutions, because in every one of them light that runs straight to the axis or away from it moves with $dR=\pm dT$. The order does not depend on the state of the wave. So before and after are sharp, even in states in which the geometry is not.

The general theorems ([Ripples](Ripples.lean) `only`, [Tally](Tally.lean) `shift`) need smooth functions and smooth moments on the half line. Near the axis this means that they stay smooth when they are continued to the other side. Lean proves that there are enough of them ([Cylinder](Cylinder.lean) `smooth`, `fine`, `two`).

## How long it takes

Someone who stays on the axis has their own time $\tau$. There $\gamma=0$, so it runs at the rate

$$\frac{d\tau}{dT}=e^{-\psi/2}.$$

How fast time passes on the axis, compared with the clock $T$, is therefore the wave itself. The logarithm of this rate, averaged over a stretch of the time $T$, is one of the questions about the field:

$$\lambda(g)=-\tfrac12\int g(T)\,\psi(T,0)\,dT,\qquad \int g=1 .$$

> **No state gives a sharp length of time** ([Unsharp](Unsharp.lean) `never`). No state of the wave has a definite value of $\lambda(g)$.

> **Two hours** ([Unsharp](Unsharp.lean) `relation`, `hours`). Let $g_1$ average over one stretch of time, and $g_2$ over a later one. Let $d$ be the time from the start of the first stretch to the end of the second one. In every state with finite spreads,
>
> $$\Delta\lambda(g_1)\,\Delta\lambda(g_2)\;\ge\;\frac{1}{8\,d}.$$

The better one knows how long the first hour lasted, the less can be known about the later one. Units are chosen such that the speed of light, Planck's constant and $8G$ are one, where $G$ is the constant of gravity for each unit of length along the axis. The reason is that the wave at two times on the axis does not commute:

$$[\psi(s,0),\psi(t,0)]=\frac{i}{t-s}.$$

This follows from the known form of the quantum wave, $\psi=\int_0^\infty\frac{dk}{\sqrt2}\,J_0(kR)\,(A_k e^{-ikT}+A_k^\dagger e^{ikT})$. In the vacuum of the wave, the spread of $\lambda$ over a stretch of the length $\tau_0$ with an even weight is $\sqrt{\pi/(8\tau_0)}$. For stretches much longer than the unit it is tiny.

Far away from the axis it is different. There the rate is $e^{\gamma_\infty/2}$, where $\gamma_\infty$ is the whole energy of the wave. It is the same for all stretches, and it can be sharp for all of them together.

## What it says about time

The study of [light](LIGHT.md) ended with a field in a spacetime that somebody has to know at first. Here nobody has to know one. The spacetime with its light is a part of the solutions of general relativity, and it comes back from the bare questions.

It also separates two things that are called time. **The order of events is exact.** It is the same in all states, and the energies fix it. **The length of time is a quantity like the position of a particle.** It has a spread in every state, and two lengths of time can exclude each other. In this universe time as an order comes out of the quantum clocks completely, and time as a length comes out only as far as quantum theory allows.

## Limits

- **The symmetry is put in before the quantum theory.** All waves are the same around the axis and along it, and they have one of the two possible polarizations. Whether anything changes without the symmetry is not known. With both polarizations the waves act on each other. The [polarized](../polarized/README.md) study has a quantum theory for them, and time comes out of it. The events come out only roughly there: the geometry at an event is an operator only behind a haze in time, and the limit set by light holds at distances that are large compared with it. Clocks that bring the constraints into the form used here are known only for universes with enough symmetry.
- **The clock $T$ is not a local thing.** It adds up a property of the geometry from far away to the place. It is also not the time that somebody would measure with a watch. Barbero, Mena Marugán and Villaseñor studied the watch of somebody far away. Its time is $e^{\gamma_\infty/2}\,T$, and for it the light is not sharp. The order found here is sharp because it compares the wave with the clocks $T$ and $R$, and not with that watch.
- **Another choice of clocks** may give another answer. This was shown for simpler universes in this study, and it is not excluded here.
- **The states on all moments.** It is known that the constraints can be solved from moment to moment if the places are named by $R$ and the moments are flat near the axis (Cho and Varadarajan 2006). The theorem `only` uses the questions about the field for all smooth moments. For the known ones they agree with the questions about the solutions (`seen`).
- **One sharp event.** At one sharp time the wave has an infinite spread, on the axis and elsewhere. So only averages have a meaning, and the logarithm of the rate is averaged, not the rate. Angulo and Mena Marugán concluded that quantum theory makes the smoothness of the geometry at the axis doubtful. The condition $\gamma=0$ there is part of the model.
- **An infinite axis.** The universe is not empty far away along the axis, and $G$ is the constant of gravity for each unit of its length. A universe that is closed in all directions is the subject of [the big bang](BANG.md).
- **The questions are an input**, as in the rest of the study.

## Prior work

The search was done on the web. It cannot show that something has not been done before.

| Source | What it has | Relation |
|---|---|---|
| Kuchař 1971, [DOI](https://doi.org/10.1103/PhysRevD.4.955); Romano and Torre 1995, [arXiv:gr-qc/9509055](https://arxiv.org/abs/gr-qc/9509055) | The clocks $T$ and $R$ and the change of the constraints. | **The model and the clocks are Kuchař's.** The first paper is known from the others. |
| Cho and Varadarajan 2006, [arXiv:gr-qc/0605065](https://arxiv.org/abs/gr-qc/0605065) | The state of the wave can be moved between curved moments if the places are named by $R$, and in general not if they are named in another way. | Why the states exist, and a reason to use a definition of "later" without motions. The first third was read. |
| Ashtekar and Pierri 1996, [arXiv:gr-qc/9606085](https://arxiv.org/abs/gr-qc/9606085); Angulo and Mena Marugán 2000, [arXiv:gr-qc/0002056](https://arxiv.org/abs/gr-qc/0002056) | The exact quantum theory. The geometry on the axis has a large spread in all coherent states. | **The nearest work for `never`.** That theorem is about all states and about lengths of time. The second paper was read. |
| Barbero, Mena Marugán and Villaseñor 2003, [arXiv:gr-qc/0304047](https://arxiv.org/abs/gr-qc/0304047) | The light in these universes, seen from the commutators of the wave. It is not sharp for the time of somebody far away. | **The nearest work for `only`.** Times and distances are given there. Here they are the result. Parts were read. |
| Sivaramakrishnan 2025, [arXiv:2506.16109](https://arxiv.org/abs/2506.16109) (preprint) | In weak quantum gravity, the times that light needs there and back, begun at two moments, do not commute. | **The nearest work for `hours`.** It holds for our spacetime without a symmetry, but only for weak gravity, and no uncertainty relation was found in it. Parts were read. |

That fields at two times do not commute, and that this gives an uncertainty relation, is standard. No paper was found that gets the events and the light of these universes from questions without times and places, or that states the uncertainty relation for two stretches of time on the axis. No priority is claimed.

## What Lean does not cover

- That the geometry solves Einstein's equations. The script checks it for examples, and it is known.
- That Kuchař's change of variables keeps the brackets of the theory. `constraints` shows what it does to the constraints at one place.
- The facts about the waves in `Waves`, `Rest` and `way`, as in the study of [light](LIGHT.md#what-is-taken-from-textbooks). For waves around an axis they are the same as for a field without mass in a flat space with two dimensions, restricted to the waves that are the same all around.
- The commutator on the axis. It enters `hours` as the condition `link`.
- The remarks on the vacuum and on the time far away.
- The names: clock, geometry, wave, hour.

## Files

| File | Contents |
|---|---|
| [Cylinder.lean](Cylinder.lean) | The constraints with the clocks of the geometry, smooth moments around an axis, and the only spacetime and the only times that fit. Seven audited declarations. |
| [Unsharp.lean](Unsharp.lean) | No sharp values for questions about a field, and an uncertainty relation for two stretches of time. Five. |
| [cylinder.py](cylinder.py) | Einstein's equations and the constraint of the clock on bent moments, in exact arithmetic. |
