# Can a closed universe with a big bang tell its own time?

**For one kind of universe: yes. Space is closed in all directions, so nothing is outside and no clock can be there. There is no matter, only gravitational waves, and the universe begins with a big bang. Take the numbers that quantum theory gives for questions about the waves, in one single state that obeys all constraints of general relativity. Forget the times and places that belong to the questions. The numbers then fix one spacetime only. In it time has a beginning and no end, and the time since the beginning comes out too, measured by the size of space. This time does not depend on which question at one time one calls the same question at another time. Whether the states move does depend on it, and for the plain choice they do not. Close to the big bang, how the area of space is split between two of its directions has no nearly sharp value in any state in which it has a spread at all.**

Lean checks the theorems. The waves are the same along two of the three directions of space. This symmetry is assumed from the start, and facts about the waves are taken from the literature. This is not quantum gravity in full.

## The universe

Gowdy found these solutions of general relativity without matter. All three directions of space are closed, like a circle. The waves run around the space in one direction, and they may be strong. The geometry is

$$ds^2=\ell\,\Big(e^{\gamma-\psi}\,(-dT^2+dX^2)+T^2e^{-\psi}\,dy^2+e^{\psi}\,dz^2\Big),\qquad T>0 .$$

$X$ is an angle, $\psi(T,X)$ is the wave, and $\gamma(T,X)$ adds up its energy and its flow. The script [bang.py](bang.py) computes Einstein's equations from this geometry in exact arithmetic. They hold for twelve random waves, and they fail if $\gamma$ is changed.

**The clock is in the geometry.** The area of the two directions $y$ and $z$ is $T$ times a constant. It is zero at the big bang and grows for ever. The angle $X$ is shown by the geometry too, except for where the angle zero is. The number $\ell$ sets the size of the universe. It never changes, and it can be sharp together with all questions about the wave.

> **The constraints become the law of the wave** ([Bang](Bang.lean) `constraints`). At every place general relativity has one constraint for going on in time and one for renaming the places. After the change to the clocks both hold exactly if
>
> $$\Pi_T+h_T=0,\qquad \Pi_X+h_X=0 ,$$
>
> where $\Pi_T$ and $\Pi_X$ are the momenta of the clocks, and $h_T$ and $h_X$ contain the wave only. The energy $h_T$ is not negative.

The wave obeys the linear equation $\psi_{TT}+\psi_T/T=\psi_{XX}$. So it is a free quantum field on a circle, with a law that changes in time.

> **One constraint is left** ([Bang](Bang.lean) `total`). Space is closed, so the geometry has to come back to itself after one turn. A geometry that does this and obeys both constraints at every place exists if and only if the momentum of the wave, added up over the whole space, is zero.

In quantum theory this says that the state must not change if the wave is turned around the space. Such states exist (Torre 2002). The state of the universe has to be one of them.

## What is given

In a closed universe one has to be careful about what a prediction is. A state that obeys the last constraint may stop doing so after a question. So here only the numbers in the state of the universe itself count: the mean of any row of questions, asked one after the other, $\langle\psi,A_1A_2\cdots A_n\,\psi\rangle$.

> **The numbers are enough** ([Numbers](Numbers.lean) `agree`, `later`). If two systems of questions have the same numbers in the given states, and all other states come out of these by questions, then the two systems are the same up to names. So the numbers fix which occasion is later than which.

> **One state is enough, and it may be any state** ([Numbers](Numbers.lean) `reach`, `enough`). For a free quantum field, the numbers of one single state are enough. This also holds for the theorems on [light](LIGHT.md) and on [empty space](GRAVITY.md).

> **Nobody can tell where the angle zero is** ([Bang](Bang.lean) `origin`, [Numbers](Numbers.lean) `turned`). If all questions are turned around the space together, no number changes in a state that obeys the last constraint.

## Time and its beginning

One occasion is later than another one if no question draws energy without limit on some way between them, as in the study of [light](LIGHT.md#a-field-in-our-own-spacetime).

> **One spacetime only** ([Bang](Bang.lean) `only`). Every spacetime that explains the numbers has the same events, the same nearness of events, and the same order "can influence" as the plane of the times $T>0$ and the angles $X$ with its light.

> **The age comes out** ([Bang](Bang.lean) `age`). Take any other account that gives each angle a time on every occasion, and whose questions ask for the value of the wave with the same weights on the angles. Nothing is assumed about how far its times go back or forward. Then its times have a beginning $\tau$ and no end, and on every occasion the time since $\tau$ is the $T$ that the clock of the geometry shows.

The unit comes out as well: in the time $2\pi$ light goes once around the space.

> **The beginning can be read from the order of events alone** ([Bang](Bang.lean) `beginning`, `begins`). In a universe whose space is a circle, time has a beginning if and only if there are two events without a common past. In every account of the numbers there are two such events, and any two events have a common future.

So the big bang is not put in with the clock. It is part of what the numbers say, and one cannot describe it away. Some events have nothing in their past that belongs to both, however far one goes back.

## Time without motion

One is used to states that move on in time. For the questions about $\psi$ this fails here.

> **There is time, but no motion** ([Bang](Bang.lean) `still`, [Unmoved](Unmoved.lean) `unmoved`, `not_later`). Let $t$ be earlier than $u$. By the energies of the questions, the occasion at $u$ is later than the one at $t$. But no motion of the states takes the questions about $\psi$ at $t$ to the same questions at $u$.

The reason is short. In every state the values of very short waves spread in the same way ([Unmoved](Unmoved.lean) `fades`). At the time $t$ this spread is $c/t$, so it is less at later times. A motion of the states could not change it.

That no motion exists was found by Corichi and coauthors and by Torre, who also showed it for the states that obey the last constraint. The point here is that it does no harm. What is before and what is after is fixed all the same, so time in this universe does not need states that move.

## Which question is the same question later

All this uses that one knows which question at one time is the same question as which one at another time. Nature does not say so. One may ask for $\psi$ at both times. One may also ask for $F\psi$, where $F$ is any positive function of the time, for example because the unit in which the wave is counted changes. Then other questions count as the same.

> **Time does not depend on this choice** ([Bang](Bang.lean) `rescaled`, [Named](Named.lean) `scaled`, `order`). The questions about $F\psi$ have all that the theorems use. So they give the same order, the same spacetime, the same beginning and the same time since then. This holds for [every free field](LIGHT.md#which-question-is-the-same-question-later), also if the factor changes from place to place.

> **It does not depend on the angle zero either** ([Bang](Bang.lean) `turning`, [Observers](Observers.lean) `order`). One may choose the place of the angle zero anew at each time. If it does not move faster than light, the order stays the same.

> **Motion depends on it** ([Bang](Bang.lean) `root`, [Named](Named.lean) `moves`). If the states have a motion for the questions about $F\psi$, from every time to every later one, then $F$ is $\sqrt T$ times a constant.

For $F=\sqrt T$ there is a motion (Corichi, Cortez and Mena Marugán 2006). That no other factor allows one was shown by Cortez, Mena Marugán and Velhinho in 2007. The proof here is short. So the time is contained in the numbers, and whether the states move is a matter of names.

The theorems on time use that no question draws energy without limit. For a factor $F$ this can be reached by the names of the questions about the change of the wave, which are free as well. With suitable names the energy that a question adds is a sum of squares ([Named](Named.lean) `squares`, `partner`).

## Close to the big bang

The two directions $y$ and $z$ have the sizes $T e^{-\psi/2}$ and $e^{\psi/2}$, times a constant. So $\psi$ says how the area $T$ is split between them. Let $M(T)$ be the mean of $\psi$ over all angles.

> **The split at one time disturbs the split at another time** ([Bang](Bang.lean) `sizes`). If the action of the wave is $\ell\int T\,\tfrac12(\psi_T^2-\psi_X^2)\,dT\,dX$ and Planck's constant and the speed of light are one, this means
>
> $$\Delta M(T)\;\Delta M(T')\;\ge\;\frac{1}{4\pi\ell}\,\Big|\log\frac{T}{T'}\Big| .$$

> **Nothing nearly sharp at the beginning** ([Bang](Bang.lean) `lost`). In every state in which $M$ has a mean and a spread at all times, the spread of $M(T)$ exceeds any limit if $T$ is close enough to zero.

The logarithm has no limit at $T=0$. The better the split is known today, the faster it is lost on the way back to the big bang. The order of the events does not suffer from this. It is the same in all states.

## What it says about time

In this universe nothing is outside, no matter is needed, and no spacetime is given. Three things that belong to time are found in the numbers of one state: which event can influence which, that time has a beginning, and how long ago the beginning was. A fourth thing is a matter of names: whether the states move. A fifth is there without sharp values: the shape of space.

So "time emerges" is a theorem for this universe, in the following sense. If the numbers have any account by a spacetime, they have this one only, and it is shown that they have it.

It does not say why there was a beginning, or what the numbers are for a universe like ours.

## Limits

- **The symmetry is put in before the quantum theory.** All waves are the same in two directions and have one of the two possible polarizations. Whether anything changes without the symmetry is not known. For waves with both polarizations around an axis see the [polarized](../polarized/README.md) study. For a closed universe this is open here.
- **This shape of space only.** Universes of the same kind whose space has another shape begin and also end. There the wave has to obey one more condition, on the light that leaves the two poles at the big bang. Gowdy found it in 1974, and Ståhl shows that it leaves only two values for how the wave starts at the poles. The script [bang.py](bang.py) finds the same two values for the even solutions. The papers on the quantum theory of these shapes say that no constraint is left after the clocks are used, and in the parts that were read this condition is not treated. How a quantum state can obey it is open here, and the theorems do not cover these shapes.
- **The clock is not a watch.** $T$ is an area, and it is also the time that light needs. The time on a watch that is carried along contains $\gamma$ and $\psi$ and is not sharp.
- **Another choice of clocks** may give another answer.
- **The place zero.** The questions use the angle $X$. By `origin` the zero of the angle cannot be seen, but the questions are still written down with it. The numbers of whole rows of questions stand for quantities that obey the constraint. A single question in a row does not obey it.
- **The larger space.** Which occasion is later is defined with states that come out of the state of the universe by questions. They need not obey the last constraint. By `later` everything about them is contained in the numbers, so they are a tool for reading the numbers.
- **Any state.** The proof of `only` does not use that the state obeys the last constraint. It holds for every state that is not zero. The constraint is what makes the numbers mean something, by `origin`.
- **The big bang** need not be a place of unlimited curvature. In general it is, but there are exceptions (Isenberg and Moncrief 1990).
- **The questions are an input**, as in the rest of the study. Which question at one time is the same as which one at another time is an input too, but time does not depend on it if the choices differ by a factor that changes in time, or by an angle zero that moves slower than light. Other choices are not covered.

## Prior work

The search was done on the web. It cannot show that something has not been done before.

| Source | What it has | Relation |
|---|---|---|
| Torre 2002, [arXiv:gr-qc/0206083](https://arxiv.org/abs/gr-qc/0206083) | The quantum theory, the last constraint and the states that obey it. The field changes in time without a motion of the states, also among the states that obey the constraint. | **The model is this one, and the nearest work for `still`.** It was read. Time is given there. The proof here is another one and only for the larger space. |
| Corichi, Cortez and Quevedo 2002, [arXiv:gr-qc/0204053](https://arxiv.org/abs/gr-qc/0204053); Corichi, Cortez and Mena Marugán 2006, [arXiv:gr-qc/0510109](https://arxiv.org/abs/gr-qc/0510109), [arXiv:gr-qc/0603006](https://arxiv.org/abs/gr-qc/0603006) | No motion of the states for $\psi$, but one for $\sqrt T\,\psi$. | **Used here** for the motion with $\sqrt T$. Known from the abstracts and introductions. |
| Cortez, Mena Marugán and Velhinho 2007, [arXiv:gr-qc/0702117](https://arxiv.org/abs/gr-qc/0702117) | Only one factor allows a motion of the states. | **`root` is their result**, for the questions used here and with another proof. Known from the abstract. That the time does not depend on the factor was not found in print. |
| Torre 2005, [arXiv:gr-qc/0508008](https://arxiv.org/abs/gr-qc/0508008) | All quantities of the theory without quanta that obey all constraints. | The numbers here belong to such quantities. The introduction was read. |
| Niedermaier and Sedighi Jafari 2025, [arXiv:2509.13162](https://arxiv.org/abs/2509.13162) (preprint); 2026, [arXiv:2602.03663](https://arxiv.org/abs/2602.03663) | Quantities that obey the constraints and stay finite at the big bang. | **The nearest recent work.** Time and the big bang are given there. Parts were read. |
| Barbero, Gómez Vergel and Villaseñor 2007, [arXiv:0707.3333](https://arxiv.org/abs/0707.3333), [arXiv:0711.1790](https://arxiv.org/abs/0711.1790) | The same for the other shapes of space. | See the limits. Parts of the first one were read. |
| Gowdy 1974, described in Tanimoto 2000, [arXiv:gr-qc/0003033](https://arxiv.org/abs/gr-qc/0003033); Ståhl 2002, [arXiv:gr-qc/0109011](https://arxiv.org/abs/gr-qc/0109011) | The condition on the wave where the area stops growing along light, and its values at the poles, for the other shapes. | See the limits. The parts on this condition were read. |
| Isenberg and Moncrief 1990, described in Isenberg 2015, [arXiv:1505.06390](https://arxiv.org/abs/1505.06390) | In general the curvature has no limit at the big bang of these universes. | Known from the review. |

That numbers in a state fix a quantum theory up to names is the theorem of Gelfand, Naimark and Segal, and `agree` is a version of it. That $M(T)$ and $M(T')$ do not commute can be read from Torre's formulas. No paper was found that gets the events, the light or the beginning of time from the numbers without times and places. No priority is claimed.

## What Lean does not cover

- That the geometry solves Einstein's equations. The script checks it for examples, and it is known.
- That the change of variables keeps the brackets of the theory. `constraints` shows what it does to the constraints at one place.
- The facts about the waves in `Waves`, `Rest` and `way`, as in the study of [light](LIGHT.md#what-is-taken-from-textbooks). That the questions mix all states (`Mixing`). That the spread of short waves comes near to $c/t$ (`fade`). It can be read from the formulas in Torre's paper.
- That states exist that obey the last constraint. Torre builds them.
- That the energy on a moment has the form that `squares` starts from. For the questions about $\psi$ it is the energy in `constraints`.
- The names: universe, big bang, clock, wave, state of the universe.

## Files

| File | Contents |
|---|---|
| [Around.lean](Around.lean) | Closed spaces: smooth moments come near to all moments, on a circle in particular. Five audited declarations. |
| [Numbers.lean](Numbers.lean) | The numbers in given states fix the questions, the order and the spacetime, and one state is enough. Six. |
| [Unmoved.lean](Unmoved.lean) | Short waves have the same answers in all states, and what follows if they change in time. Three. |
| [Bang.lean](Bang.lean) | The constraints, the only spacetime, its beginning and its age, time without motion, other names for the questions, and the split of the area close to the big bang. Fourteen. |
| [bang.py](bang.py) | Einstein's equations, both constraints on bent moments, the momentum that has to be zero, and the even solutions of another shape of space, in exact arithmetic. |
