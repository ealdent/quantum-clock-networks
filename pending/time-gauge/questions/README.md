# Can time come out of yes/no questions alone?

29 December 2026 · Research notes · Unreviewed, with Lean checks

**Yes, if the questions change smoothly. Take a universe with an energy operator, in a state that never changes, and one yes/no question about it. The energy operator turns this question into a family of questions, one for each reading of a clock. If the family changes smoothly, it fixes how to compare the rest of the universe at two readings, it fixes the time up to the zero point, the unit and the direction, and the rest obeys Schrödinger's equation. The clock and the rest may act on each other in any way. If "yes" at one reading excludes "yes" at every other reading, nothing of this is fixed.**

- **Time is common.** Take a universe with infinitely many states, any energy operator that is not a number, and a state that never changes and has no finite length. Then almost every yes/no question with two or more "yes" states, finitely many, supplies a time and a rest that changes in it by Schrödinger's equation.
- **All or none.** Take the numbers and the order away from the readings, so that only a bare set of questions is left. Then there are two kinds of universe and nothing between them. Either almost every question still tells the time, for ever and in one way only, and with it the law of motion. Or no question does for ever, but every question that changes does for a while. The first holds if and only if at least one state of the universe never comes back close to what it was.
- **It holds for an equation of general relativity.** Take the flat empty universe that expands at different rates in different directions (Kasner), with or without fields without mass. In every state that solves its equation, almost every question tells the time and the law, for ever. The same is true for every constraint that is a smooth function of the momenta and holds only on a set without volume. It is also true for curved universes, also when they are empty, and for universes with a positive cosmological constant, matter, radiation, heavy fields that act on each other and fermions, in a model with finitely many places. If space expands evenly, light and charged matter can be quantum fields that act on each other, with all the infinitely many waves of light. A free field is not needed. See [Which universes have time, and for how long?](UNIVERSES.md)
- **How long there is time.** For every quantum universe there is an exact answer: until the whole universe is again what it was. If this never happens, there is time of every length. If the energies of the universe are separate and all their differences are multiples of one largest number, this is Planck's constant divided by that number. In a closed universe of light the time lasts for exactly one life of the universe, from its beginning to its end ([Duration](Duration.lean) `exactly`, [Gaps](Gaps.lean) `energies`, [Lifetime](Lifetime.lean) `lifetime`, [Shining](Shining.lean) `light`).
- **Space comes out as well.** Let the clocks at different places go on by different amounts, and take the bare set of the questions for all settings of the clocks. If a space with a clock at every place explains this set at all, then only one space and one time at every place do, up to the zero point and the unit of each clock. Under one condition on the energies nobody has to say that there is a space. In flat spacetime the set fixes the light cones, the future and the number of dimensions. See [Does space come out of the questions as well?](PLACES.md)
- **So does a spacetime with light.** Call one occasion later than another one if the questions can be moved from the one to the other with an energy that has a lowest value. If any spacetime explains this order, flat or curved, then only one does: the events, which ones are near each other, and which can influence which. For a quantum field without mass on a line this spacetime is the flat one, and one property of the field for this is taken from the literature. With another definition of "later", by the energy that questions add, the same holds for free fields in flat space with three dimensions or any other number. If the field has a mass, the questions also fix how long it takes between two occasions. See [Does a spacetime with light come out of the questions?](LIGHT.md)
- **For one kind of universe without matter, time comes out of the geometry alone.** It is filled with strong gravitational waves around an axis, and its clocks are parts of the geometry. The bare questions about the wave, asked when the clocks show something, fix the times, the distances and the light. What is before and after is sharp in every state. How long it takes is not, and the lengths of two stretches of time obey an uncertainty relation. See [Does time come out of empty space?](GRAVITY.md)
- **A closed universe tells its own time, and that it had a beginning.** Space is closed, there is no matter, and the universe begins with a big bang. The numbers for questions in one single state that obeys all constraints fix the spacetime, its beginning, and how long ago the beginning was. Whether the states move in this time depends on which questions at two times are called the same. The time does not depend on it. See [Can a closed universe with a big bang tell its own time?](BANG.md)
- **It also holds for gravitational waves that act on each other.** For waves around an axis with both polarizations there is a quantum theory by Korotkin and Samtleben. It was open whether it has states of negative length. It has none, and in its one state that never changes almost every question about the waves tells the time and the law. See [the polarized study](../polarized/README.md).
- **What is new against the other studies here.** They take the clock, the rest of the universe and the law as given. Here only questions are given. Which part of the universe is the clock and which is the rest comes out.
- **Why real clocks differ from ideal ones.** The known arguments against time from quantum clocks use an ideal clock, whose readings exclude each other. Its history can be removed by a change of description. Readings of a clock with finite energy overlap, and then it cannot.
- **Interaction helps.** If the clock and the rest act on each other enough, the questions leave no freedom at all. The bare set of questions, without times, order or energy operator, then fixes the time and the law. If the energy takes infinitely many values, almost every question leaves no freedom.
- **An expanding universe.** The volume of space, read with a blur of one wave length, is such a clock. The waves in it obey Schrödinger's equation to any precision from some volume on.
- **What this is not.** The question is an input. Another question gives another clock and another rest. The theorems say what follows from a question. They do not say which question is ours. But the choice need not be special: almost every question sees a rest that changes in time.

See [Limits](#limits).

Part of [Which part of a quantum clock fixes the history?](../README.md)

## What is given

A space of states $J$ of the universe, and a set of yes/no questions $E_r$ about it. In quantum mechanics such a question is a projection. Nothing says which part of $J$ is a clock, what the readings are called, or in which order they come.

A **change of description** is a map $W$ of $J$ that keeps all the questions, $WE_r=E_rW$. A statement counts as a **fact** if no change of description alters it.

Two questions **overlap** if a universe that answers "yes" to the one can answer "yes" to the other. Two readings are **linked** if a chain of overlapping readings leads from one to the other. Readings that move without jumps are always linked ([Linked](Linked.lean) `all_linked`).

## Clocks that do not act on the rest

> **When do questions belong to a clock?** If and only if every loop of questions gives back a number: asking $E_r$, then other questions, then $E_r$ again is the same as asking $E_r$ and multiplying by a number ([Built](Built.lean) `built`, `exactly_one`, `loops_of_dial`).

> **The clock, the rest and the history are then fixed** up to one constant change of basis of the rest ([Division](Division.lean) `one_division`). The clock is made of the overlaps and nothing else ([Factor](Factor.lean) `factor`). Being linked is also necessary ([Needed](Needed.lean) `exactly`).

> **Coarse readings.** For questions of any kind, also unsharp ones: if only numbers commute with all readings on the clock, a change of description does one and the same thing to the rest at all readings. If something else commutes with them, there is freedom ([Coarse](Coarse.lean) `one_map`, `free`).

> **One law.** If a symmetry of the universe takes questions to questions, the rest obeys one law, the same at all readings ([Moved](Moved.lean) `law`, `group`). The converse holds too: the law is the same at all readings if and only if there is such a symmetry ([Steady](Steady.lean) `law_iff`).

> **Time.** The overlaps fix the time up to the zero point, the unit and the direction ([Ruler](Ruler.lean) `one_time`). So "earlier than", up to direction, and "twice as long as" are facts.

> **Direction.** Three questions in a loop give a number. If one such number is not real, the direction is fixed too ([Direction](Direction.lean) `direction`).

> **When does the rest change?** If and only if the clock and the rest are entangled ([Woven](Woven.lean) `still_iff`). This is a fact, because the questions decide what the clock and the rest are (`fact`).

> **All of it together**, from the states, the questions and a symmetry ([Arises](Arises.lean) `emerges`). Every law without a preferred time occurs ([Allowed](Allowed.lean) `possible`). One question and the symmetry are enough: the other questions are the same question asked after the symmetry has acted ([Again](Again.lean) `time`).

> **The same question about the rest at different times.** An operator that commutes with all questions of the clock does the same to the rest at every reading ([Another](Another.lean) `same_question`). The main study had to put this rule in.

> **Two clocks** moved by one symmetry run at a fixed ratio ([InStep](InStep.lean) `in_step`). A clock with the energies 0, 1, 2, … can be used as well ([Lowest](Lowest.lean)).

## Clocks that act on the rest

If the clock and the rest act on each other, a loop of questions does something to the rest, and no exact division into a clock and a rest exists. Recent papers find that the evolution relative to such a clock is "generally not unitary". Here is another way to proceed.

Take one question $E$ and the energy operator $H$ of the universe. Let $E_t=e^{-iHt}Ee^{iHt}$. Call $S$ the space of the "yes" states of $E$. These are the states of the rest at the reading 0.

**How to compare two readings.** Take a "yes" state at the reading 0 and ask the questions $E_{t/n},E_{2t/n},\dots,E_t$ one after the other. For large $n$ there is a limit, and it is a "yes" state at the reading $t$. This is what "the same state of the rest" means at $t$. The rule uses nothing but the questions.

> **The rule exists, and it is the only one** that changes a state no more than the question changes ([Always](Always.lean) `always`, [Carried](Carried.lean) `Rule.only`). It is the limit of asking neighbouring questions ([Stepwise](Stepwise.lean) `limit`).

> **Schrödinger's equation.** Let every "yes" state change smoothly. Then there is an operator $h=EHE$ on the rest, the energy of the universe averaged over the clock. In every state with $H\Psi=0$, and for any interaction, the rest obeys
> $$i\,\frac{d\psi}{dt}=h\,\psi$$
> at all readings (`always`). If $S$ is too large for this, because the rest has energies without limit, the same holds with the domains of the operators given ([Averaged](Averaged.lean) `rule`, `schrodinger`). States $\Psi$ of infinite length are included ([Lawful](Lawful.lean) `unmeasured`).

> **It is a fact.** A change of description that keeps the questions does one thing to the rest at all readings ([Carried](Carried.lean) `Rule.one_map`). The same holds if only the solutions of $H\Psi=0$ have a meaning, and only products of two readings are kept ([Unchanged](Unchanged.lean) `history_kept`).

> **Time.** If the symmetry never brings a question back close to an earlier one, the differences $\lVert E_a-E_b\rVert$ fix the time up to the zero point, the unit and the direction ([Pace](Pace.lean) `one_time`, `clocks`).

> **Direction.** If the energy has a floor and no ceiling, no change of description turns the questions into the same questions in the opposite order ([Floor](Floor.lean) `one_way`). This assumes that only numbers commute with what the questions do to the rest. A clock without a rest is included.

> **Interaction leaves less freedom.** The one change of the rest that is still allowed has to commute with everything that the questions do to the rest. If only numbers do so, no freedom is left, not even the choice of a basis, and every symmetry that moves the questions gives the same law. The questions then know the law ([Bound](Bound.lean) `nothing_free`, `law_fixed`).

> **Then the set of questions is enough.** Suppose that nobody is told the times, the order or the energy operator. Two people each find a time and a symmetry that moves the questions along in it. Then their times agree up to the zero point and the unit, and their symmetries up to a number. The direction agrees too, if the energy of the one has no ceiling and that of the other has a floor ([Solely](Solely.lean) `alone`, `direction`).

> **Where change comes from.** The rate at which the rest changes at $t$ depends only on the part of $\Psi$ in which the clock does not show $t$. If the clock shows $t$ for certain, the rest is not changing. This holds for every state and every smooth family of questions ([Unsure](Unsure.lean) `driven`, `sure`).

> **Sharp questions.** If "yes" at one reading excludes "yes" at every other one, no state at all is carried from one reading to the next (`sharp`). This is the ideal clock.

> **Nearly.** If $H\Psi$ is not zero but small, so that the symmetry moves $\Psi$ by at most $\varepsilon t$, the history is off by at most $\varepsilon t$ (`nearly`).

[interacting.py](interacting.py) checks this for a clock with four states and a rest with two. The energy operator is random, and the interaction has the strength $g$. The last columns give the distance between the state found by asking $n$ questions and the solution of Schrödinger's equation, at the time 1.5.

| $g$ | How far a loop is from a number | Free numbers in the description | How far the rest has moved | $n=10$ | $n=100$ | $n=1000$ | $n=10000$ |
|---|---|---|---|---|---|---|---|
| 0 | 4·10⁻¹⁵ | 4 | 2.00 | 0.13 | 0.013 | 0.0013 | 0.00013 |
| 0.1 | 0.13 | 1 | 1.26 | 0.14 | 0.015 | 0.0016 | 0.00016 |
| 1 | 0.17 | 1 | 1.81 | 0.71 | 0.11 | 0.012 | 0.0012 |
| 3 | 0.25 | 1 | 1.10 | 1.0 | 0.57 | 0.081 | 0.0085 |

One free number is the common factor of the whole state, which has no meaning.

The second part of the script is given only the questions at some readings, without the energy operator, and finds the law from them. It is compared with $e^{-iht}$ at the time 1.5. The next column says how clearly the law found is the only one. Without interaction it would be zero.

| $g$ | Error of the law found | How clearly it is the only one | Difference of the names at $t=0.5$ | Its limit $2g\lVert B\rVert t$ |
|---|---|---|---|---|
| 0.01 | 1.4·10⁻⁸ | 0.008 | 0.014 | 0.096 |
| 0.1 | 6.3·10⁻⁷ | 0.092 | 0.14 | 0.96 |
| 1 | 4.5·10⁻⁵ | 0.57 | 1.1 | 9.6 |
| 3 | 1.8·10⁻⁵ | 0.41 | 1.6 | 29 |

The last two columns are about names. An observer may call the state of the rest at $t$ by a simple name, "the hand shows $t$ and the rest is in the state $u$". This differs from the state that the questions call $u$ at $t$ by at most $2g\lVert B\rVert t$, where $gB$ is the interaction ([Weakly](Weakly.lean) `apart`, `names`). So for a weak interaction the two ways agree for a long time.

## Almost every question sees time

The results so far start from one question. Which questions will do? Here nothing is chosen.

> **Finite universes.** Take a universe with finitely many states and an unchanging state $\Psi\neq0$, and all questions with a given number of "yes" states, at least two and not all. There are two cases. Either $H$ multiplies every state at right angles to $\Psi$ by one and the same number. Then no question sees the rest change. Or $H$ does anything else. Then the questions that see the rest change are open and dense: there is one near every question, and near such a question there is no other kind ([Almost](Almost.lean) `almost`, [Passes](Passes.lean) `dichotomy`). To see change means that $\psi$ is not an eigenstate of $h$ (`means`).

> **Infinite universes.** A state with $H\Psi=0$ usually has no finite length if the universe has infinitely many states. It is then known only by its products $\langle\Psi,x\rangle$ with the states $x$ on which $H$ is defined. Let $H$ be anything but a number. Then for every number of "yes" states from two on, near every question there is a question that sees time. That means all of the following ([Typical](Typical.lean) `typical`):
> - The question, moved by the energy operator, supplies one rule that says what is the same state of the rest at two readings.
> - There is an energy $h$ of the rest, and a history $\varphi(t)$ that holds everything the state of the universe says at the reading $t$.
> - The history obeys $i\dot\varphi=h\varphi$, and it is not one state for ever.
>
> A suitable straight line through any question has only finitely many questions that do not see time ([Boundless](Boundless.lean) `line`, `endless`).

> **States of finite length.** If the unchanging state $\Psi$ of an infinite universe does have a finite length, there are again two cases. Either $H$ multiplies each state at right angles to $\Psi$ by a number, and no question sees change. Or near every question with finitely many "yes" states, two or more, there is a question that sees time ([Measured](Measured.lean) `either`).

> **The conditions can be met** in every space of states with infinitely many dimensions ([Occurs](Occurs.lean) `occurs`).

> **A rest of any size.** The theorem `typical` is about finitely many "yes" states, so the rest has finitely many states. If no state has a sharp energy, there is no such limit. Take a question with two "yes" states or more, there may be infinitely many, that finds a state of the rest. As near to it as one likes there is a question that sees time ([Vast](Vast.lean) `near`, `vast`).

So time does not need a carefully chosen clock. A universe without time, with an energy operator and an unchanging state, contains a changing history for almost every question one can ask. All these questions are moved by the same energy operator, so they share one time $t$. What differs from question to question is the rest and its history, and the theorem does not say that one of them is special. It also does not say that the history looks like the world around us. It says that something changes, and by which law.

## Can the time be read from the questions alone?

So far each question $E_t$ came with a number $t$. One can object that time was put in with these numbers. Now take away the numbers and the order. What is left is a set of questions, and how much any two of them differ, $\lVert E_a-E_b\rVert$.

A time **fits** this set if it gives every question a real number and uses every real number once, if questions at nearby times differ in proportion to the time between them, and if questions are nearly the same only at nearby times ([Pace](Pace.lean) `Fits`). A question **comes back** if at some times, as late as one likes, it is as close as one likes to what it was at the start. This section is about questions with finitely many "yes" states unless it says otherwise.

> **Exactly the questions that do not come back have a time** ([Criterion](Criterion.lean) `exactly`). It is the time $t$ of the energy operator, up to the zero point, the unit and the direction ([Untold](Untold.lean) `untold`). The same holds for every family of questions that changes smoothly and evenly, also for unsharp questions and for questions with infinitely many "yes" states (`family`). Smooth means here that $E_t$ has a derivative in the norm.

> **All or none.** Take any universe with an energy operator, in any state that never changes. If the state has a finite length, the energy operator has to be defined on it. One of two things is true ([Decided](Decided.lean) `time`):
> - No time fits the bare readings of any question.
> - Near every question with two or more "yes" states there is one that sees time and whose bare readings fit this time and no other.
>
> In the second case one can say more. On a suitable straight line through any question all but countably many questions do not come back ([AllOrNone](AllOrNone.lean) `spread`).

Which of the two cases holds is decided by the energy operator. The state of the universe and the choice of the question have no part in it.

> **When does time come out of the questions for ever?** If and only if at least one state of the universe never comes back, in the same sense as for a question ([Beats](Beats.lean) `exactly`).

The reason for this sharp division can be told in a few words. Let the state $x$ never come back, and let $y$ be any other state. Suppose that $y+\varepsilon x$ comes back at some time. Then the change of $y$ at this time undoes the change of $\varepsilon x$. Suppose that this happens for two different numbers $\varepsilon$, each with its own time. Then the changes of $x$ at these two times are nearly at right angles to each other. Yet none of these changes is at right angles to $x$, and there is room for only few such directions (`room`). So $y+\varepsilon x$ comes back for at most countably many numbers $\varepsilon$, and there are more numbers than that as near to zero as one likes (`few`).

> **Which universes are of which kind?** If the states with a sharp energy make up the universe, no question has a time. This includes every universe with finitely many states ([Returns](Returns.lean) `sharp`, `finite`). If there is at least one state that becomes, in the long run, as different as possible from every given state, almost every question has one ([Suffices](Suffices.lean) `enough`). This is so in the universe of Kasner (`kasner`).

> **One free field is enough.** Let the universe contain one field without mass that only gravity acts on. Whatever else it contains may act on each other in any way, and space may be curved. If the state is the same at every place, and time is measured in steps proportional to the volume, the constraint is $p^2+g$. Here $p$ is the momentum of the free field, and $g$ is any energy of all the rest. Take any solution that is not zero. Then near every question with two or more "yes" states, finitely many, there is one that tells time and law, for ever ([FreeField](FreeField.lean) `time`).

The proof gives the field a push. Its momentum $p$ becomes $p+1$, so the pushed state picks up an extra motion with the energy $2p+1$, and this motion carries the state away. If every state came back, a state and the pushed one would come back together. Then the extra motion alone would come back too, and it does not ([Kicked](Kicked.lean) `away`). `FreeField` writes the rest in the form in which its energy multiplies by a function $g$. Every energy operator has such a form (spectral theorem, not proved in Lean here). [Kicked](Kicked.lean) `time` says the same for any universe with such a push, in any form.

> **Dust, or a cosmological constant that is not fixed.** Let one momentum $p$ enter the constraint without a square, so that it is $p+g$, with any energy $g$ of the rest. This is so for a universe with dust, the same at every place, if time is measured by a clock carried along. It is also so if the cosmological constant is a quantity of the universe and not a fixed number, and time is measured by the four-dimensional volume. Then every state goes away in the long run. Near any two questions there are two that each tell time and law, for ever, and that share one time ([Dust](Dust.lean) `leaves`, `share`). Here $p$ may have either sign. For the energy of dust this is a strong assumption.

> **For a while, every question that changes tells the time.** This holds in every universe, also in a finite one. Let a question at no time up to $T$ be exactly what it was at the start. Then its bare readings in any interval no longer than $T$ fix the time there. Every question that changes at all has such a $T>0$ ([Awhile](Awhile.lean) `awhile`, `always`).

> **The law can be read as well.** The division above holds with more on its second side, again for any universe with an energy operator and any state that never changes ([Beats](Beats.lean) `all_or_none`). Near every question with two or more "yes" states there is one that **tells** time and law ([Bare](Bare.lean) `Tells`):
> - It sees time.
> - Suppose that somebody knows only the bare set of questions, and finds a time for them and a symmetry of the universe that moves them along in it. Then this time is $t$, up to the zero point, the unit and the direction. The symmetry does the same as $e^{-iHt}$ to every state in which the question has a sharp reading, up to a number.
> - No freedom is left. A change of description that keeps the questions is a number on everything the clock shows.
>
> The proof needs one question that leaves no freedom. Take a state that never comes back, look at it at a few even steps of time, and let the states that it has then be the "yes" states (`good`).

> **The law with given numbers.** If the numbers $t$ are given, the law can be read off near every question in every universe whose energy takes infinitely many values, in a state of no finite length, also if every state comes back ([Levels](Levels.lean) `every`).

> **More than this cannot be read.** Every other zero point, every other unit and also the opposite direction is an equally good reading of the same set of questions ([Bare](Bare.lean) `free`). The direction is fixed only if one asks for more, for instance that the energy has a floor and no ceiling ([Solely](Solely.lean) `direction`).

> **One time for two questions.** Look at the bare readings of two questions, and also at the size of the product of a reading of the one and a reading of the other. Suppose that this size depends only on the time between them. The two questions share one time if all times found in this way run at the same rate and in the same direction. For two questions that do not come back this is so if and only if the size of the product is not the same for all readings ([Jointly](Jointly.lean) `exactly`). In a universe in which every state goes away as described, there are near any two questions two that each tell time and law, and that share one time (`pairs`). Every universe with one free field beside anything else is of this kind ([Scatters](Scatters.lean) `leaves`, `share`).

> **The ideal clock fails here too.** If "yes" at one reading excludes "yes" at every other one, any two readings differ equally. No time fits ([Returns](Returns.lean) `ideal`).

So time in this sense is not put in with the numbers. It is in the relations between the questions, for a while in every universe, and for ever in those with a state that never comes back. The energy operator is still given. It makes the family of questions out of one of them.

> **For how long?** Almost every question tells the time in every interval shorter than $T$ if and only if the whole universe is not again what it was after any time shorter than $T$ ([Duration](Duration.lean) `exactly`). This holds for every quantum universe. [Universes](UNIVERSES.md#how-long-is-there-time) has the details and an example.

## The universe of Kasner

This is an example from general relativity. Space is flat and empty, and it expands at different rates in different directions. It may contain any number of fields without mass. If time is measured in steps that are proportional to the volume of space, the constraint is a sum of squares of momenta, one of them with a minus sign:

$$y_0^2+y_1^2+\dots+y_n^2-p^2=0 .$$

Here $p$ belongs to the logarithm of the volume, and the $y_i$ belong to the differences between the rates of expansion and to the fields. The energy operator multiplies a function of the momenta by the left side. A state that never changes lives on the cone where the left side is zero. It has no finite length.

> **Almost every question sees time.** Let $\Psi$ be any solution that is not zero. Near every question with a given finite number of "yes" states, two or more, there is one that sees time ([Kasner](Kasner.lean) `kasner`). The same holds for every constraint that multiplies by a continuous real function $f$ of the momenta, if the places with $f=0$ have no volume (`constraint`). There are such solutions (`sharp`, `solution_on`).

> **The time can be read off from the questions.** In this universe every state becomes, in the long run, as different as possible from every given state ([Departs](Departs.lean) `cone_leaves`). The reason is that the cone contains directions of light. Now take away the numbers $t$ and the order from the questions $E_t$. What is left is a set of questions, and how much each two of them differ. Whoever knows only this finds the time $t$ again, up to the zero point, the unit and the direction ([Untold](Untold.lean) `untold`). Near every question there is one that sees time and tells it in this way ([Departs](Departs.lean) `read`), and one that tells the law too ([Suffices](Suffices.lean) `kasner`).

> **The same for every smooth constraint on the momenta.** Let the constraint multiply by any function $f$ of finitely many momenta that has a continuous derivative, with no volume where $f=0$. Take any solution that is not zero. Then near every question with two or more "yes" states, finitely many, there is one that tells time and law ([Sloped](Sloped.lean) `time`). If $f$ had no slope anywhere, it would be constant and would have no solution. If it has a slope at some place, there is a state around this place that never comes back (`away`): the phases $e^{-itf}$ at two neighbouring momenta run apart, and at no late time are all of them close to one. The theorem does not depend on the light directions of the cone. It holds for a particle with mass, and also after the constraint of Kasner is multiplied by any smooth function of the momenta without zeros, which is another choice of slices. The time that is read is then the one of these slices.

> **Different questions tell the same time.** Take two questions that do not exclude each other for ever. Suppose that somebody finds a time for the readings of each, and that the size of the product of a reading of the one and a reading of the other depends only on the time between them. Then the two times run at the same rate and in the same direction ([Common](Common.lean) `common`).

> **Infinitely many "yes" states.** The theorem `vast` holds in this universe, with the largest possible domain of the energy operator ([Wide](Wide.lean) `kasner`). It is not empty: there are a solution and a question with infinitely many "yes" states that finds a state of the rest ([Plenty](Plenty.lean) `plenty`, `endless`).

> **Which time is it?** Let the energy operator move any state of its domain, for instance a "yes" state of a question. The mean of the logarithm of the volume then changes at a constant rate, $-2\langle p\rangle$, and $p$ does not change ([Swells](Swells.lean) `steadily`, `kept`). So the volume grows or shrinks by the same factor in equal times $t$. A clock carried along in this universe shows only a finite time since the volume was zero. In the time $t$ this beginning lies infinitely far back.

## More than one direction of time

Relativity has many constraints and not one. A clock can be moved forward, sideways or tilted, and there are many ways to go from one slice of space-time to another. Each way is a path of symmetries $V_t$ of the universe.

> **Time along any path.** Let a path of symmetries change one question smoothly. The $V_t$ need not form a group, as they do not in general relativity, where the commutator of two constraints depends on the metric. The questions $V_tEV_t^{-1}$ along the path supply one rule that compares the rest at different slices. In every state with $V_t\Psi=\Psi$ the rest obeys Schrödinger's equation, with the energy at $t$ that moves the universe there, averaged over the clock ([Slices](Slices.lean) `slices`, with [Solve](Solve.lean) for laws that change in time).

> **Does the route matter?** Let two symmetries with the energies $X$ and $Y$ commute, and let $h$ and $k$ be their averages over the clock. Go to the reading $(s,t)$ along $s$ first or along $t$ first. Both routes give the same comparison for all $s$ and $t$ if and only if $hk=kh$ ([Routes](Routes.lean) `agree`). If so, there is one history $\psi(s,t)$ for all readings, with one Schrödinger equation in each direction (`history`).

> **By how much.** Two routes differ by at most $\lvert s\rvert\,\lvert t\rvert\,\lVert hk-kh\rVert$ (`apart`). The commutator $hk-kh$ is made only of the parts of the changes that leave the question, and it is at most $2ab$, where $a$ and $b$ are the speeds at which $X$ and $Y$ change the question (`curve`, `speeds`).

> **Clocks that do not act on the rest have no such trouble.** If loops of questions give back numbers, all routes agree ([Agrees](Agrees.lean) `loops`). If the clock acts on the rest, routes can differ. This happens in a universe with three states (`happens`).

> **A slight interaction makes a slight difference.** Split the changes that leave the question into a part of the clock alone, of the sizes $a$ and $b$ for the two directions, and a part made by the interaction, of the sizes $a'$ and $b'$. Up to one phase, two routes to $(s,t)$ differ by at most $2(ab'+a'b+a'b')\lvert s\rvert\,\lvert t\rvert$ ([Slight](Slight.lean) `slight`, `routes`).

> **Space-time symmetry of the rest.** Let any group $G$ of symmetries move the question, for instance the symmetries of flat space-time. The route never matters if and only if the rest itself carries the group: there is a representation of $G$ on the rest whose laws are the averaged energies. A clock's own part in $h$ is a number, so the natural statement is the one up to numbers, and it holds too ([Represent](Represent.lean) `carries`, `rays`). Then the rest has one state $\rho(g)u$ at each place $g$ of the group (`history`). For the group of special relativity this says that the rest is a relativistic quantum system.

> **When does this happen?** Whenever the clock does not act on the rest, for any group. If the group acts on the clock and on the rest separately, the state that the questions carry along has the same name at every reading, up to a number that is the same for all states of the rest. The law of the rest is then the action of the group on it, and all routes with the same end agree up to a number ([Aloof](Aloof.lean) `named`, `alone`).

So what one calls the same state of the rest at two far slices can depend on the slices in between, if the clock and the rest act on each other. The dependence is small for small areas and for slow clocks. For large areas it is known that such routes can turn a state into almost any other (see [Prior work](#prior-work)). The questions themselves and what they say about $\Psi$ do not depend on a route.

[routes.py](routes.py) checks this for a clock with four states and a rest with two, moved by two commuting energies, with the interaction of strength $g$. It asks 400 questions on each part of each route.

| $g$ | $\lVert hk-kh\rVert$ | Limit from the speeds | Difference at $s=t=1$ | The same from questions | Its limit |
|---|---|---|---|---|---|
| 0 | 0 | 0.32 | 0 | 3·10⁻¹² | 0 |
| 0.01 | 0.00086 | 0.32 | 0.00076 | 0.00076 | 0.00086 |
| 0.1 | 0.0095 | 0.35 | 0.0084 | 0.0084 | 0.0095 |
| 1 | 0.12 | 0.80 | 0.11 | 0.11 | 0.12 |

## The volume of an expanding universe

In general relativity the constraint of an expanding universe with waves is an equation of second order in the volume $v$. Its solutions have an expanding part $e^{-i\kappa v}$ and a contracting part $e^{i\kappa v}$. The [direct study](../direct/README.md) shows that the expanding part comes close to Schrödinger's equation.

Read the volume with the packet $(1+\cos\kappa s)\frac{\kappa}{2\pi}e^{-i\kappa s}$, which is $\frac{2\pi}\kappa$ wide.

> **One history.** With this blur the readings are linked, and no change of description alters the history. With a sharp volume a change of description removes it ([Blurred](Blurred.lean) `one_history`, `sharp`).

> **Schrödinger's equation to any precision.** The packet lets nothing of the contracting part through ([Volume](Volume.lean) `bell_leak`). For every $\varepsilon$ there is a volume from which on twice the blurred reading differs from a solution of Schrödinger's equation by less than $\varepsilon$, for ever (`volume`). The waves have no limit of energy and act on each other directly.

The largest distance at all later volumes up to 3000, for one state of the waves that starts with the given part of the contracting solution ([numerics.py](numerics.py)):

| Contracting part at the start | Agreement set at the volume | Sharp volume | Blurred volume |
|---|---|---|---|
| 0 | 10 | 0.520 | 0.460 |
| 0 | 100 | 0.246 | 0.186 |
| 0 | 1000 | 0.102 | 0.040 |
| 1 | 10 | 1.201 | 0.459 |
| 1 | 100 | 1.065 | 0.185 |
| 1 | 1000 | 1.033 | 0.040 |

With a sharp volume the contracting part spoils the agreement for ever. With a blurred one it has no effect.

## How firm this is

> **The price of removing time.** A change of description that keeps the questions only nearly can treat two readings differently, but the error is at least half the overlap times the difference ([Price](Price.lean)).

> **Clocks that are only nearly clocks.** If loops give numbers up to an error $\varepsilon$, the history is fixed up to $2\varepsilon$ divided by the overlap ([Rough](Rough.lean) `nearly`).

> **A law that changes from reading to reading** has to disturb the clock ([Disturbed](Disturbed.lean) `changes`).

> **Chances are enough.** A linear change of description that keeps the chance of each reading in every state keeps the questions. By Wigner's theorem the only other possibility is a mirror image, and it is excluded if one loop of three questions is not real ([Chances](Chances.lean) `keeps`, `no_mirror`).

> **Solutions are enough.** If only solutions of the constraint have a meaning, and products of two readings are kept, the history is still fixed ([Solutions](Solutions.lean) `one_map`).

> **Can the energy operator alone hide time?** For some clocks the rest never changes, in any state. If the energy operator has a level that belongs to one state only, no clock that leaves out more than one state is of this kind ([Unfrozen](Unfrozen.lean) `level`).

[check.py](check.py) counts the freedom of 60 random clocks. It is the number of linked groups times the square of the size of the rest. [numerics.py](numerics.py) hides a clock and a rest by a random change of basis and finds both again from the questions, with errors below 10⁻¹⁴.

## What this says about time

"Time emerges from quantum clocks" can mean two things.

1. **From the state of the universe alone.** This fails. Any state can be read as any other after a change of description. This is known as the clock ambiguity.
2. **From the state of the universe and what a clock is asked.** This holds if the questions change smoothly. The time, the comparison of states at different times, and the law follow. If the questions exclude each other, it fails even with a clock, a rest and a constraint given.

So an ideal clock is the one kind of clock for which the statement fails, and it is the kind that is mostly used to discuss it. An ideal clock needs energies without a floor and without a ceiling. A clock with a finite spread of energy has readings that overlap.

Each part of time needs something else:

| What | What it needs |
|---|---|
| The same state of the rest at two readings, and a history | Questions that change smoothly. No symmetry and no constraint ([Gradual](Gradual.lean) `history`). |
| The length of time | That the questions change at an even pace and do not come back. For a while, that they change ([Criterion](Criterion.lean), [Awhile](Awhile.lean)). |
| A law of motion | That a symmetry moves the questions and leaves the state of the universe as it is ([Always](Always.lean), [Slices](Slices.lean)). |

The last row has a converse. Take all states of the universe and not only those that never change. If the history of each of them obeyed one law, so that the rate of change of the rest were a function of the state of the rest and of $t$, then the questions would not change at all ([Gradual](Gradual.lean) `lawless`). So the rest has a law of motion only because the state of the universe is not just any state.

Time as a real number is not put in either. It can be read from the bare set of questions, for ever if some state of the universe never comes back, and otherwise for a while ([Beats](Beats.lean) `exactly`, [Awhile](Awhile.lean) `awhile`).

Change is a fact, and so is the lack of it: the rest changes if and only if it is entangled with the clock, for a clock that does not act on it. In general the change comes from the part of the state in which the clock shows another reading.

## Limits

- **The question is an input.** If $T$ is any map that commutes with the energy operator, the questions $T^{-1}E_tT$ are as good as $E_t$. They make another clock with another rest. For a clock with all energies from $-\infty$ to $\infty$ there is a choice for which the rest never changes. Stoica makes this point against the usual account. The theorems here say that each question fixes a history. They do not remove the choice. Almost every choice gives a history in which something happens (`typical`), and the histories differ from question to question. This is known as the multiple choice problem. The theorem shows how large it is. It does not solve it.
- **Finitely many "yes" states.** `typical` treats questions with finitely many "yes" states. In such a question the rest has finitely many states. `vast` has no such limit, but it assumes that no state has a sharp energy. That almost every question or none tells the time (`time`, `all_or_none`) is proved for finitely many "yes" states only.
- **"Almost every"** means: near every question there is such a question. For finitely many "yes" states it also means all but finitely many questions on a suitable line through any question, or all but countably many where a question must not come back. One direction does this for all lines, so if the amount that is added is left to chance, the result holds with certainty ([Chance](Chance.lean) `many`). No probability is assigned to the set of all questions.
- **Which kind of universe is ours** is not said by the theorem `all_or_none`. If the energy of the whole universe takes only separate values, every state comes back, and its questions tell the time only until the whole is again what it was ([Duration](Duration.lean) `exactly`). For models with a positive cosmological constant and all known kinds of matter the other case is proved ([Particles](Particles.lean) `emerges`), with finitely many places and for clocks that are carried along. Which case holds also depends on the choice of clocks ([Universes](UNIVERSES.md#limits)).
- **What the bare readings show.** The theorems use the differences between questions, exactly and for all readings. Nobody can measure this. It is a statement about what the set of questions contains.
- **Slices.** General relativity lets one multiply the constraint by any function. The solutions stay the same, but the energy operator, the family of questions and the time change. For the universe of Kasner the time belongs to slices with steps proportional to the volume. The theorems say what each family of questions tells. They do not prefer one choice of slices. If the constraint of Kasner is multiplied by a smooth function of the momenta without zeros, almost every question still tells a time, but another one ([Sloped](Sloped.lean) `time`).
- **Few degrees of freedom.** The universe of Kasner has the same state at every place of space. Its constraint is exact in general relativity, but it is the constraint of a very special universe, and it is made quantum after the choice of slices. The theorem for smooth constraints covers functions of the momenta only. If space is curved, or a field has a mass, the constraint also contains the volume or the field itself. [Universes](UNIVERSES.md) treats these cases, also with more than one place. They have finitely many quantities, but for the theorems that start from a symmetry of space and those about light and charged matter as quantum fields in a universe that expands evenly ([Coupled](Coupled.lean), [Shining](Shining.lean)).
- **What the rest is called.** For a clock that acts on the rest, "the same state at $t$" is defined by neighbouring questions. It need not be what an observer would call the same, for instance a state with the same number of particles. The two agree up to $2g\lVert B\rVert t$, so they part for a strong interaction or a long time. The questions $E_t$ also contain the interaction. If one keeps the simple questions "the hand of the clock shows $t$" instead, the comparison is simple, but the law changes with $t$ and need not keep lengths.
- **Far readings.** With an interaction, the comparison of two far readings depends on which readings are asked in between. Neighbouring readings have no such choice. A clock with one direction of time has a natural order, so this is no gap in the theorems. With several directions of time there is no such order, and the comparison depends on the route as far as the averaged energies fail to commute (`apart`).
- **Asking questions one after the other** on states that satisfy the constraint is what Kuchař criticized. The answer of Höhn, Smith and Lock is used here. `Solutions` and `Unchanged` show that solutions and products of two readings are enough.
- **A constant change of basis** of the rest stays free if the clock does not act on it.
- **Direction.** The theorem `one_way` uses that a change of description is linear. A map that is not linear, such as the mirror image $\Psi\mapsto\overline\Psi$, can reverse a clock whose loops are all real. That a clock with an energy floor and no ceiling has a loop that is not real is shown for one example only.
- **The expanding universe.** The blurred volume is a question about the volume and does not contain the waves. The constraint has the form of the [direct study](../direct/README.md), with its limits: finitely many waves, regular solutions, a choice of slices before the quantum theory.
- **Space.** Nothing is said about how space comes out. [Everywhere](Everywhere.lean) takes the points of space and their symmetries as given.

## Prior work

| Source | What it has | Relation |
|---|---|---|
| Page and Wootters 1983 | A clock and a rest in a state that does not change. | The starting point. |
| Mackey 1949 (the imprimitivity theorem) | Sharp questions with a symmetry fix the division into a clock and a rest. | Does not fix the law. For sharp questions the law can be removed. |
| Stoica 2026, [arXiv:2604.21805](https://arxiv.org/abs/2604.21805) | The clock ambiguity for ideal clocks, extended to all laws. On unsharp readings: "at least at the level of available decompositions, such generalizations enlarge rather than shrink the space of candidates". The first version says that its theorems "only work for ideal clocks". | The case `sharp`. For overlapping questions that are kept, `one_division` shows the opposite: one division and one history. |
| Stoica 2026, [arXiv:2608.16732](https://arxiv.org/abs/2608.16732) | For a fixed clock, different time operators give different histories. | This is the choice of the question, which stays an input here. |
| Höhn, Smith and Lock 2021, [arXiv:1912.00033](https://arxiv.org/abs/1912.00033) | Three descriptions of a clock are the same. The map that removes the history needs a clock with all energies. | The nearest work for clocks with overlapping readings. The questions and the division are given there. |
| Smith and Ahmadi 2019, [arXiv:1712.00081](https://arxiv.org/abs/1712.00081) | Clocks that act on the rest. The equation is not local in time. | Uses the simple questions. |
| Semião and Chataignier 2026, [arXiv:2610.40791](https://arxiv.org/abs/2610.40791) | One frame for several approaches to such clocks. The evolution "is generally not unitary if the clock and the system of interest interact with one another". | With the questions moved by the full energy operator and compared by their neighbours, it is unitary. |
| Giesel and Sathe 2026, [arXiv:2611.36434](https://arxiv.org/abs/2611.36434) | Questions moved by the full energy operator, for clocks that act on the rest. To first order the energy contains the interaction averaged over the clock, with corrections. | **The nearest work for interacting clocks.** The comparison by neighbouring questions is not used there. With it, the averaged energy is exact. |
| Favalli and Smerzi 2022, [arXiv:2112.04057](https://arxiv.org/abs/2112.04057) | For "the vast majority of randomly chosen wave-functions of the Universe" a small system changes in time relative to its surroundings as the clock. | The state is random there, and the clock and the rest are given and do not act on each other. In `typical` the state and the energy are given and the question is random. |
| Vishal and Nandy 2026, [arXiv:2605.06093](https://arxiv.org/abs/2605.06093), [arXiv:2610.21528](https://arxiv.org/abs/2610.21528) | The universe of Kasner with a quantum clock. The clock is one difference between the rates of expansion, with sharp readings, and does not act on the rest. | The same constraint. Here no clock is chosen, and the questions are moved by the whole constraint. |
| Ashtekar, Pawłowski and Singh 2006, [arXiv:gr-qc/0602086](https://arxiv.org/abs/gr-qc/0602086) | A field without mass as the clock of a universe that is the same at every place ("emergent time"). | The field is chosen as the clock there. In `FreeField` it only has to be present, and almost every question tells time. |
| Gielen and Menéndez-Pidal 2020, [arXiv:2005.05357](https://arxiv.org/abs/2005.05357) | A cosmological constant that is not fixed enters the constraint without a square and supplies a time (unimodular gravity). What happens at the beginning of the universe depends on the clock that is chosen. | The time in `Dust` is this one. There it is read from almost every question, and the clock is not chosen in advance. |
| Pawłowski and Ashtekar 2012, [arXiv:1112.0360](https://arxiv.org/abs/1112.0360) | With a positive cosmological constant and a field without mass, the energy that moves the universe in the time of this field is not fixed by its formula alone. | An example of the choice named under [What Lean does not cover](#what-lean-does-not-cover). The theorems take the energy operator as given. |
| Albrecht and Iglesias 2008, [arXiv:0708.2743](https://arxiv.org/abs/0708.2743) | With a free choice of the clock, a state contains almost any law ("clock ambiguity"). | Here the energy operator is given and moves the question. Then each question gives one law. |
| Kato 1950; Wilczek and Zee 1984 | How a moving family of projections compares its states. | The rule `Rule`. It is standard. |
| Misra and Sudarshan 1977; Burgarth, Facchi, Giovannetti, Nakazato, Pascazio and Yuasa 2013, [arXiv:1305.6433](https://arxiv.org/abs/1305.6433) | Asking a question again and again gives the evolution with $EHE$ (quantum Zeno dynamics). | The energy of the rest is this operator. |
| Burgarth, Facchi, Giovannetti, Nakazato, Pascazio and Yuasa 2014, [arXiv:1403.5752](https://arxiv.org/abs/1403.5752) | Two energies that commute need not commute after projection. "Almost any quantum dynamics will become universal once 'observed'". | The example `happens` is of this kind. For two directions of time it means that routes can turn a state of the rest into almost any other. |
| Höhn, Russo and Smith 2023, [arXiv:2308.12912](https://arxiv.org/abs/2308.12912); Calcinari and Gielen 2024, [arXiv:2407.03432](https://arxiv.org/abs/2407.03432) | Many directions of time for clocks that do not act on the rest: a field relative to slices of flat space-time, and group field theory. The evolution between two slices does not depend on the slices in between, because the states do not change under the symmetries. | Agrees with `loops`. The route matters only for clocks that act on the rest. |
| Schindler and Bukov 2025, [arXiv:2410.07029](https://arxiv.org/abs/2410.07029) | For driven systems, the same comparison splits the evolution into a geometric part and one with an average energy. | The same step in another setting. |
| Oszmaniec, Brod and Galvão 2024, [arXiv:2109.10006](https://arxiv.org/abs/2109.10006); Chien and Waldron 2016, [arXiv:1312.5393](https://arxiv.org/abs/1312.5393) | A set of quantum states "can be completely characterized using relational information only": overlaps and loops. | The case of a clock without a rest. |
| Zanardi, Lidar and Lloyd 2004, [arXiv:quant-ph/0308043](https://arxiv.org/abs/quant-ph/0308043) | What can be observed decides what the parts of a system are. | The same idea for the division. |
| Ahmad, Galley, Höhn, Lock and Smith 2022, [arXiv:2103.01232](https://arxiv.org/abs/2103.01232) | Different clocks have different parts. | Agrees with the limit on the choice of the question. |
| Wigner 1932 | An energy with a floor excludes a linear map that reverses time. | The proof of `one_way` uses this argument. |
| Furstenberg and Weiss 1978; Bergelson, del Junco, Lemańczyk and Rosenblatt 2014, [arXiv:1103.0905](https://arxiv.org/abs/1103.0905) | In ergodic theory a state that comes back is called rigid. If no state but zero does, the motion is called mildly mixing. | The idea of coming back is taken from there. A short search found no paper that uses it to ask which clocks have a time. The fact behind `few` can also be shown with spectral measures. |
| Anandan and Aharonov 1990; Sumaya-Martinez 2026, [arXiv:2605.03958](https://arxiv.org/abs/2605.03958) | The distance between states as a measure of time. | The idea of `Pace`. |

No paper found says that overlapping questions fix the clock, the rest and the law, or that the comparison by neighbouring questions gives Schrödinger's equation for any interaction. The search cannot show that there is none. The parts are standard mathematics, and the step from them to these statements is short. No priority is claimed.

## What Lean does not cover

- That a question in quantum mechanics is a projection, and that a change of description is a map of all states.
- The existence of the group $e^{-ith}$ if $h$ is not bounded. `Energy` takes it as given. For bounded $h$ it is proved in `Always`.
- That the readings of a given real clock change smoothly.
- That a given question never comes back close to an earlier one. This is a hypothesis of `clocks`, and it fails for a clock that repeats. The theorem `all_or_none` shows that it holds for almost every question or for none, and it is proved for the universe of Kasner, for every smooth constraint on the momenta, for every universe with one free field, and for the [universes](UNIVERSES.md) with curved space or a positive cosmological constant.
- That every energy operator can be written so that it multiplies by a function. This is used for one free field and for dust only. That the energy operator of a curved universe exists is proved ([Founded](Founded.lean) `exists_energy`). There can be more than one, which is a choice of what happens at infinite volume. The theorems hold for each.
- The step from general relativity to the equation in `Volume` and to the constraint of the universe of Kasner.
- That the time since the volume was zero is finite for a clock carried along. This is a one-line calculation in classical relativity.
- The names: clock, rest, question, time.

## Files

| File | Contents |
|---|---|
| [Overlap.lean](Overlap.lean) | Overlapping readings fix the history. Sharp ones do not. Imports Mathlib only. Six audited declarations. |
| [Linked.lean](Linked.lean) | Readings that move without jumps are linked. Three. |
| [Price.lean](Price.lean) | The cost of treating two readings differently. Four. |
| [Solutions.lean](Solutions.lean) | Only solutions of the constraint. Three. |
| [Lowest.lean](Lowest.lean) | A clock with the energies 0, 1, 2, …. Three. |
| [Division.lean](Division.lean), [Built.lean](Built.lean), [Factor.lean](Factor.lean), [Needed.lean](Needed.lean) | The clock and the rest from the questions. Four, four, three, two. |
| [Moved.lean](Moved.lean), [Steady.lean](Steady.lean) | A symmetry and the law. Four, two. |
| [Ruler.lean](Ruler.lean), [Direction.lean](Direction.lean) | Time and its direction from overlaps and loops. Five, four. |
| [Arises.lean](Arises.lean), [Allowed.lean](Allowed.lean), [Again.lean](Again.lean) | All together, that it can happen, and with one question. Three, two, three. |
| [InStep.lean](InStep.lean), [Another.lean](Another.lean) | Two clocks. The same question at different times. Three, two. |
| [Woven.lean](Woven.lean), [Unfrozen.lean](Unfrozen.lean) | When the rest changes. Three, three. |
| [Disturbed.lean](Disturbed.lean), [Rough.lean](Rough.lean), [Chances.lean](Chances.lean), [Coarse.lean](Coarse.lean) | Weaker assumptions. Four, two, two, five. |
| [Carried.lean](Carried.lean) | The comparison made by smoothly changing questions. Imports Mathlib only. Six. |
| [Lawful.lean](Lawful.lean), [Averaged.lean](Averaged.lean), [Always.lean](Always.lean) | One law, its energy, and the theorem without further assumptions. Five, five, four. |
| [Stepwise.lean](Stepwise.lean) | The comparison as a limit of asking questions. Four. |
| [Unsure.lean](Unsure.lean) | Where change comes from. Sharp questions. Four. |
| [Pace.lean](Pace.lean), [Floor.lean](Floor.lean) | Time and its direction for clocks that act on the rest. Five, two. |
| [Bound.lean](Bound.lean), [Unchanged.lean](Unchanged.lean) | How much freedom is left. Only solutions, and nearly unchanged states. Three, three. |
| [Solely.lean](Solely.lean), [Weakly.lean](Weakly.lean) | Only the set of questions. A weak interaction. Two, two. |
| [Almost.lean](Almost.lean), [Passes.lean](Passes.lean) | Which questions see change in a finite universe. Three, four. |
| [Boundless.lean](Boundless.lean), [Typical.lean](Typical.lean), [Measured.lean](Measured.lean), [Occurs.lean](Occurs.lean) | Almost every question sees time in an infinite universe. Five, three, three, two. |
| [Kasner.lean](Kasner.lean), [Swells.lean](Swells.lean) | The universe of Kasner, and which time it has. Eight, three. |
| [Untold.lean](Untold.lean), [Departs.lean](Departs.lean), [Common.lean](Common.lean) | The time read off from the bare set of questions. Two questions with one time. Six, six, three. |
| [Criterion.lean](Criterion.lean), [AllOrNone.lean](AllOrNone.lean), [Decided.lean](Decided.lean), [Beats.lean](Beats.lean) | Which questions have a time, why it is almost every one or none, and why the law comes with it. Three, six, five, six. |
| [Sloped.lean](Sloped.lean) | Every smooth constraint on the momenta gives time and law. Two. |
| [Kicked.lean](Kicked.lean), [FreeField.lean](FreeField.lean) | One free field beside anything else gives time and law. Three, two. |
| [Scatters.lean](Scatters.lean) | With such a field every state goes away, and different questions share one time. Three. |
| [Dust.lean](Dust.lean) | The same if one momentum enters the constraint without a square. Three. |
| [UNIVERSES.md](UNIVERSES.md) | Curved and filled universes, one constraint at every point, clocks at different rates, and how long time lasts, with 59 more Lean files. |
| [PLACES.md](PLACES.md) | Space and a time at every place, and flat spacetime, from a bare set of questions, with 6 more Lean files. |
| [LIGHT.md](LIGHT.md) | Curved spacetimes with light, energies that do not commute, quantum fields in any number of dimensions, how long it takes, and which question is the same question later, with 18 more Lean files. |
| [GRAVITY.md](GRAVITY.md) | Time and light from empty space with gravitational waves, and lengths of time without sharp values, with 2 more Lean files and [cylinder.py](cylinder.py). |
| [BANG.md](BANG.md) | A closed universe with a big bang, told by the numbers in one state that obeys all constraints, with 4 more Lean files and [bang.py](bang.py). |
| [Returns.lean](Returns.lean), [Awhile.lean](Awhile.lean) | Universes in which every state comes back. Time for a while. Eight, four. |
| [Enough.lean](Enough.lean), [Tones.lean](Tones.lean), [Bare.lean](Bare.lean) | Questions that leave only numbers free: one is enough for almost every one, an example, and what they tell. Four, six, eight. |
| [Levels.lean](Levels.lean), [Suffices.lean](Suffices.lean), [Jointly.lean](Jointly.lean) | Time and law from almost every question, from infinitely many energies and from one state that never comes back. Two questions with one time. Five, eleven, three. |
| [Vast.lean](Vast.lean), [Wide.lean](Wide.lean), [Plenty.lean](Plenty.lean) | Questions with infinitely many "yes" states. Six, six, four. |
| [Gradual.lean](Gradual.lean) | What needs a symmetry and what does not. Five. |
| [Routes.lean](Routes.lean), [Agrees.lean](Agrees.lean), [Represent.lean](Represent.lean) | More than one direction of time. Eight, five, five. |
| [Slight.lean](Slight.lean) | Routes for a clock that acts on the rest slightly. Three. |
| [Aloof.lean](Aloof.lean) | Any group of symmetries and a clock that does not act on the rest. Two. |
| [Solve.lean](Solve.lean), [Slices.lean](Slices.lean) | Laws that change in time. Any path of symmetries. Three, two. |
| [Blurred.lean](Blurred.lean), [Carrier.lean](Carrier.lean), [Volume.lean](Volume.lean) | The volume of an expanding universe. Four, three, five. `Volume` uses files of the [direct study](../direct/README.md). |
| [check.py](check.py) | The freedom of random clocks, the ratio of times, and the price. |
| [interacting.py](interacting.py) | The first two tables above. |
| [routes.py](routes.py) | The table for two directions of time. |
| [waves.py](waves.py) | The energy that a wave carries through a curved moment, for [LIGHT.md](LIGHT.md). |
| [numerics.py](numerics.py) | A hidden clock found again, the order of readings, and the table for the volume. |
