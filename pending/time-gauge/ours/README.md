# Does this hold for our universe?

30 December 2026 · Research notes · Unreviewed, with Lean checks

**Yes, if quantum mechanics holds for all of it. Take any stretch of our history in which clocks show the time with a small error. Leave out the time. What remains is one state of the universe that hardly changes any more. The clocks in it divide this state into moments. In each moment every question has nearly the chance that it had at that time, if this chance does not change too fast. The errors are computed. The moments are found with the clocks and with nothing else. It also works the other way round, and no history has to be given for this. Take any state that never changes, with clocks in it that the law turns at the same rate. For everything that does not reach the clocks it is a mixture of histories that follow the law, and in each of them the clocks show the same time. The clocks need not agree before: comparing them makes them agree. This does not prove that there is no time outside. It proves that none is needed, and that no comparison of things inside could show one.**

- **What is used.** The rules of quantum mechanics, and clocks that show the time up to a known error. For the main result it is not used that the universe never changes, that the clocks are perfect, that they run for ever, that the readings do not disturb each other, or what the spacetime is.
- **What is observed.** The time scales of national laboratories are within a few billionths of a second of each other ([numbers](#in-numbers)).
- **What stays open.** Quantum mechanics for the universe as a whole is an assumption. Somebody still has to say which things are the hands of the clocks. Where clocks come from is the subject of the page [Where do the clocks come from?](../light/README.md): light and other fields contain them.

See [Limits](#limits). The whole answer is on the page [Does time emerge from quantum clocks?](../VERDICT.md)

Part of [Which part of a quantum clock fixes the history?](../README.md)

## The question

The earlier studies show that an unchanging universe can contain a complete time, and when it does. They take several things for granted that are not known for our universe, or that are not true of it. This study goes through them one by one.

| Taken for granted before | Now |
|---|---|
| The universe as a whole never changes | **Not needed.** Name some things in it and say how each of them turns. Then there is a universe that never changes and gives the same answer to every comparison of these things, and there is only one, as far as these things reach |
| All clocks run perfectly and at one rate | **Not needed.** Each clock has to show the time up to a known error, only in our own history and only for the stretch that is looked at. Readings of clocks with different rates have to be converted to one time first |
| Somebody says what the parts of the universe are | **Not needed.** But somebody has to say what the hands are |
| Somebody says what the clocks are | **Partly needed.** Given each part and how fast its operators turn, the state decides whether there is a crowd of clocks and supplies the hands. But energy and state alone can never say what is the case at which moment. A field such as light contains clocks, in nearly all of its states with much energy ([light](../light/README.md)) |
| Gravity only in simplified models | **Not needed for the time itself.** The main theorem uses no model of spacetime. If every place can be moved on by itself, as in general relativity, every place where clocks are read together and agree has a time of its own. If only comparisons between clocks have a meaning, they are enough to fix the time that the clocks show, if the theory of gravity obeys the rules of quantum mechanics and it is known how fast the clocks run |
| Black holes have two sides | **Not needed, under conditions.** An evaporating hole is itself a clock, if it loses energy as Hawking's law says. A hole with one side and its radiation also have a time together, if all states with the right energy have the same chance and the hole is still the larger part ([black holes](../holes/README.md)) |
| Quantum mechanics holds for the whole universe | **Still needed.** This is a question for observation |
| The clocks agree | **Not needed.** If the law turns two clocks at the same rate, comparing them once makes them agree, and they agree for ever after. That there are clocks with the same rate is observed, and light contains them: two waves of one frequency ([light](../light/README.md)) |

## The main result

At the time $t$ between $0$ and $T$ the universe is in the state $\psi_t$. It may change in any way. A clock is one fixed thing in the universe. Its hand is an operator $b$ of length at most one, the same at all times. A hand that shows exactly the time $t$ points at the angle $\omega t$, and the hand goes round once in the stretch. The clock shows the time up to an error $\delta$:

$$\lVert b\,\psi_t-e^{i\omega t}\,\psi_t\rVert\le\delta .$$

This has to hold for every clock at every time in the stretch. If a clock is off by $\tau$ seconds in a stretch of $T$ seconds, then $\delta$ is at most $2\pi\tau/T$. Here $\tau$ is the root mean square of the error, so rare failures count too. Nothing else is asked of the clocks. (In Lean the hand may also go round several times. Then a moment is several times at once, and point 4 is only useful for questions that repeat with it.)

Now leave out the time. Nobody says any more which $t$ it is. What remains of the universe is its average over the stretch: the thing $B$ shows the average of $\langle\psi_t,B\,\psi_t\rangle$ over all $t$. This is one state of the universe, a mixture. The question "is it the moment $z$?" can still be asked, because it can be put together from the hand alone: $\frac1{\sqrt K}\sum_{l<K}\bar z^{\,l}\,b^{\,l}$. For many clocks $b$ is their average hand.

> **Clocks inside the universe make its time.** Let $K$ be a number of moments with $(K-1)\,\delta\le1$. Then ([Within](Within.lean) `time`):
>
> 1. Without the time nothing changes. If the universe moves on by $1/n$ of the stretch, no chance changes by more than $2/n$.
> 2. The state is the even mixture of the $K$ moments, up to $2(K-1)\,\delta$. All moments weigh the same, up to $3(K-1)\,\delta$.
> 3. In every moment every single clock shows this moment, up to $(2K-1)\,\delta+2/\sqrt K$.
> 4. In every moment everything else shows what it showed at that time. Take any question with the answers yes and no. Let its chance be within $\eta$ of the one at that time whenever the hands point within $r$ of the same direction. Then its chance in the moment is the one at that time, up to $\eta+3(K-1)\,\delta+\dfrac{16}{K\,r}$.

Point 4 is the reason why this is about the whole history and not only about clocks. The question can also be about several things at once, such as whether a record agrees with what is there now. Each question has its own error, which depends on how fast its chance changes. The chance in a moment is not divided by the weight of the moment here.

> **The law comes along.** If there is a law, the moment of a later time is what the law makes of the moment of the earlier one, up to twice the error in point 4 (`Clock.law`). The questions for the $K$ moments are one measurement: their chances never add up to more than one (`chances`).

> **It holds in any spacetime.** In a curved spacetime there may be no operator that takes the state of the universe from one slice to the next. It is enough that things stay the same things. The operators that stand for them may be others on each slice, as long as sums and products are respected. Quantum field theory has this in any given spacetime (`anywhere`). What the operator of the hand is on each slice has to be given by the theory. Here too, moments come only from what happens: if everything shows the same on two slices, no hand points in opposite directions on them ([Happens](Happens.lean) `quiet`).

> **Where nothing happens there is no clock.** If the universe is in the same state at two times, no fixed hand can point in opposite directions at these times, unless its error is at least 1 (`none`). A hand that shows nothing at all has the error 1. So the moments come from what happens in the universe and not from the time that was left out.

> **The conditions can be met by clocks that are not perfect.** Clocks with a dial of $n$ marks that jump from mark to mark at the same moments and are apart by a fixed number of up to $q$ marks meet them, with $\delta=2\pi(q+1)/n$ ([Digital](Digital.lean) `fixed`). So does a black hole that evaporates, if it loses its quanta as Hawking's law says and what is outside is read in the same way at all times ([Itself](../holes/Itself.lean) `fixed`).

> **The better the clocks, the sharper the time.** Choose a large enough number of moments first and then clocks that are good enough. Then all errors are as small as one likes, except $\eta$, which belongs to the question ([Realclocks](Realclocks.lean) `better`). With the same clocks, more moments first make the errors smaller and then larger.

### The other way round: no history is given

The main result starts from a history and leaves the time out. One can also start from a state that never changes, and from nothing else. Let there be clocks in it with these properties:

- The law does nothing to the state of the whole, but it turns each hand at the rate $\omega$. This is what it means that the clocks run.
- The clocks do not disturb each other.
- Any two hands do the same to the state, up to $\delta$. This is what it means that the clocks agree.
- Each hand always shows something, except in rare cases with a chance of at most $\varepsilon^2$. For a clock with a lowest energy this is the chance that its energy is among the $K-1$ lowest steps.

Now ask the clocks in this state whether they show the time $t$. This leaves a state $\psi_t$.

> **A history comes out of a state that never changes.** Let $(K-1)\,\delta+\varepsilon\le\frac12$. Then ([Unfolds](Unfolds.lean) `Crowd.history`):
>
> 1. $\psi_{t+s}$ is what the law makes of $\psi_t$ in the time $s$. So everything is moved by the law.
> 2. Every clock shows the time $t$ in $\psi_t$, up to $2\,(\sqrt K\,\delta+2/\sqrt K)$.
> 3. The unchanging state is the even mixture of all $\psi_t$ for everything that leaves at least one clock alone. No chance differs by more than $4\,((K-1)\,\delta+\varepsilon)$.

> **What happens in this history can be read from the unchanging state.** Take anything that leaves one clock alone. In the unchanging state it may be connected with one step of the hand of this clock, with two steps, and so on. What it shows at the time $t$ is a sum over these connections, up to an error that is computed ([Happens](Happens.lean) `happens`, `told_course`). So a thing changes in the history exactly if it is connected with the hand (`idle`, `silent`). If nothing else is connected with the clocks, only their hands move.

> **Only somebody who reaches all clocks at once can tell the difference.** Such a being could ask whether the universe is in this one unchanging state. The chance for yes is 1 in this state, and about $1/K$ in the mixture of its moments (`noticed`). For everybody else the state is a history of which nobody says which time it is.

> **Two clocks are enough.** For every number of moments there is a universe that consists of two clocks and nothing else and meets all conditions (`two`). Its state never changes, and none of the clocks points anywhere by itself. Only the angle between them is nearly fixed. So nothing from outside plays the time in secret: each clock has only the other one.

> **The two ways fit together.** Take any universe with an outside time in which a law turns the hands, and in which the clocks agree, always show something and do not disturb each other. Without the outside time it is a universe of this kind (`seen`). It does not matter much which clocks are asked, if $\sqrt K\,(K-1)\,\delta$ is small (`either`).

One clock is enough for a history, because it always agrees with itself. But then nothing else has to show the time of this clock. With several clocks that agree there is one time that all of them show.

> **Real clocks are good enough.** Let the law turn the hands only up to an error $\gamma$, and let it leave the whole unchanged only up to an error $\rho$. Then the same history comes out, and it follows the law up to $4\sqrt K\,(\rho+\frac{K-1}2\gamma)$. In point 3, half of this is added to $(K-1)\,\delta+\varepsilon$, and this sum must be at most $\frac12$ ([Loosely](Loosely.lean) `Loose.history`).

With an error of 10 nanoseconds in 30 days for $\delta$, $\gamma$ and $\rho$, and with clocks that always show something, this allows ten million moments, one every quarter of a second. That the state of the whole universe is unchanged up to $\rho$ is assumed here, because no clock measures it. The history then follows the law up to 0.0015, every clock shows the time up to 0.0013 of a radian, which is 9 minutes in 30 days, and no chance differs by more than 0.0031 for anything that leaves at least one clock alone ([numerics.py](numerics.py)).

This way back needs more than the main result: a law that turns the hands, and clocks that do not disturb each other at all.

### The clocks need not agree

So far the clocks had to agree. This condition can be dropped. Take any state that never changes, and two clocks in it that the law turns at the same rate and that do not disturb each other. They may know nothing of each other. Each of them alone gives a history, but the two histories need not have anything to do with each other.

How far one hand is ahead of the other does not change by the law ([Matched](Matched.lean) `Two.steady`). So this can be asked in a universe without time. Compare the clocks with a dial of $L$ marks. The answer is one of the marks, and each has a chance.

> **Comparing two clocks makes them agree.** After the comparison ([Matched](Matched.lean)):
>
> 1. The state still never changes, whatever the answer is (`Two.rest`).
> 2. The two hands do the same to it, once the second clock is set back by the answer. On average over the answers, the mean square of the difference is at most $(2+\varepsilon)^2/L$ (`Pair.agrees`, `Pair.average`). Here $\varepsilon^2$ is the chance that nothing is found if the difference is asked $L+K$ times in a row.
> 3. So nearly every answer leaves a state as in the section before. A history that follows the law comes out of it, and both clocks show the time in it (`Two.crowd`, `Pair.often`).

> **Every state that never changes and has two such clocks in it is a mixture of histories in which both show the same time.** This is so even if nobody compares the clocks. Take anything that leaves the second clock alone, and also the difference between the two clocks. What it shows in the unchanging state is the average of what it shows in these histories, over all answers and all times. With many marks the error is as small as one likes, if $\varepsilon$ is small enough (`Two.time`). For clocks with a lowest energy this means that there is enough energy in them. With one number $x$ for all errors, $L\ge5K^2/x^3$ marks are enough for $K$ moments (`Two.histories`). Whoever measures the energy of one of the two clocks can tell the state from the mixture.

> **Any number of clocks at once.** Take one clock whose hand can be set back from every position, and any finite number of others that run at whole multiples of its rate. Compare each of them with the first one. Then all of them show the time of the first one. So every state that never changes and has such clocks in it is a mixture of histories in which all these clocks go on together. With $n$ other clocks, $L\ge4nK^2/x^3$ marks are enough for $K$ moments ([Allwaves](Allwaves.lean) `Choir.all`).

> **An extreme example.** Two clocks and nothing else. Every position of the one goes with every position of the other, and all have the same chance. The two hands are at right angles, so they do not agree at all. The state never changes, and all of this holds for it (`two`, `strange_rest`).

A small calculation shows what happens ([numerics.py](numerics.py)). One clock has a fixed energy. A second clock and a needle with two positions have a fixed energy together. So the needle is connected with the second clock and not with the first. Ask the first clock for the time: the chance to find the needle up is 0.500, whatever time it shows. Now compare the two clocks with 8192 marks. The state still never changes. But now the first clock tells where the needle is: the chance is 0.992 at one time, 0.500 a quarter turn later and 0.008 after half a turn.

> **Clocks that agree once agree for ever.** The law does not change by how much two hands miss each other. This holds in every state, also in a universe that changes (`Two.stays`). Comparing the first clock with a third one does not spoil the agreement of the first two, if the first clock is perfect (`Two.lasting`). So any number of clocks can be set one after the other.

> **The clocks need not have the same rate.** It is enough that some number of steps of one takes as long as some number of steps of the other. Then these steps are two clocks with one rate, and everything above holds for them (`geared`). Their common hand goes round faster, so it shows the time within one of its own rounds.

This is why the agreement of the clocks is not one more assumption about the state of our universe. Two clocks with the same rate have a fixed difference, and one has to ask for it once. The mathematics of this is simple. What is needed is that there are clocks whose rates have a common measure. We observe this: atoms of one kind all have the same frequency.

> **Clocks that gain and lose can be compared as well.** Let the law turn the two hands only up to an error $\gamma$, and let it leave the state unchanged only up to $\rho$. Then the state is still a mixture of histories in which both clocks show the same time ([Meddled](Meddled.lean) `Shaken.time`). The law and the chances then have an extra error of the size $\sqrt{KL}\,(\rho+L\,\gamma)$. So the number of marks $L$ is limited: more marks make the clocks agree better, but the error $\gamma$ counts more. All errors go to zero if $\rho$ and $\gamma$ go to zero (`enough`, `Shaken.suffices`). It is also computed what a weak disturbance by the rest of the universe does to a clock (`disturbed`, `weak`).

For the clocks of our laboratories this bound is weak. With an error of 10 nanoseconds in 30 days for $\rho$ and $\gamma$ it allows 10 moments with a total error of 0.21, and 100 moments with 0.85, which says little ([numerics.py](numerics.py)). The next section does much better.

### Any clocks with any rates

A comparison asks only for the difference of two clocks. This keeps the state unchanging, but it needs rates with a common measure. One can also ask every clock for its own position. Then the rates can be anything.

> **Every state that hardly changes is a mixture of histories in which every clock goes on.** Take any number $n$ of clocks that do not disturb each other, each with its own rate. The law may turn them unevenly by up to $\gamma$ and may change the state by up to $\rho$, during the whole stretch that is looked at. Let $L\ge4n/x^3$ steps of every hand find something, except with a chance of at most $x^2$. Then the state is a mixture of finitely many histories that follow the law exactly. In each of them every clock shows at every time of the stretch the position that it had at the start, moved on at its own rate, up to $x+\gamma$. For everything that does not disturb the clocks, the mixture shows at every time what the state shows, up to $2x+2\,(\rho+nL\gamma)$ ([Anyclocks](Anyclocks.lean) `Runs.histories`).

Nothing is said here about moments, so their number is not limited: the time in the histories is a continuous one. And the clocks need not be compared or agree. In each history each clock has its own zero point, and the same time $t$ moves all of them on. Let all clocks be read once. Whoever then reads one of them again, within one round of its hand, knows how far all others have moved since.

With an error of 10 nanoseconds in 30 days for $\rho$ and $\gamma$, the total error is 0.003 for 2 clocks, 0.006 for 10 clocks and 0.02 for 100 clocks. The clocks show their positions up to 0.001, 0.002 and 0.007 ([numerics.py](numerics.py)). Each hand then has to be able to make between one and seven billion steps.

The mixture is the same as the state for everything that leaves the hands alone. Whoever measures the energy of a clock can tell the two from each other. This is the price for asking a clock for its position.

Such a mixture exists for every state, also for one that changes. For a state that never changes, the law moves the histories while their mixture stays the same. And it is one way to divide the state among others. The histories are what one finds if the clocks are read.

### The same with one pure state

A mixture can always be written as a pure state of something larger. Here the larger thing is the universe together with the time that was left out. Then the statement gets sharper ([Realclocks](Realclocks.lean) `time`): the state does not change at all, it is exactly an equal sum of $K$ moments at right angles to each other, and the movement takes each moment exactly to the next. The errors for the clocks and for everything else are about the same as above.

This version has a weakness, and it is the reason why the first one is the main result. It lets the hand be another operator at each time without saying how. The bare number $e^{i\omega t}$ then counts as a hand as well, and even an empty universe has moments. These moments come only from the time that was written into the state. `Within` asks that the hand is one thing, and then an empty universe has none.

### In numbers

The Bureau International des Poids et Mesures publishes every month how far the time scales of the national laboratories are from the common one. In November 2026 the ones of NIST, PTB, USNO, Paris and Tokyo were at most 1 nanosecond away and the one of NPL at most 4.2, with uncertainties of up to 2.7 nanoseconds ([Circular T 467](https://webtai.bipm.org/ftp/pub/tai/Circular-T/cirt/cirt.467)).

Take 10 nanoseconds as the error, for 30 days. This is an assumption: the published differences do not say how often a clock fails. Then $\delta=2.4\cdot10^{-14}$, and ([numerics.py](numerics.py)):

| Moments | Distance of two moments | Everything else in a moment, at most off by |
|---|---|---|
| $10^{6}$ | 2.6 seconds | 0.0018, plus its change within an hour |
| $10^{8}$ | 0.026 seconds | 0.0011, plus its change within a minute |
| $10^{10}$ | 0.26 milliseconds | 0.0014, plus its change within a second |

More than $4\cdot10^{13}$ moments are not covered, which is one every 63 nanoseconds. If the universe moves on by one second, no chance in the state without time changes by more than one millionth. The clocks themselves show the moments up to $0.0005$ of a radian for $10^{10}$ moments, which is about 3 minutes in 30 days. This is much more than the distance of two moments. It is an upper bound, and almost all of it is the error of the clocks, which is counted once for every step up to $K$. Point 4 is the better measure of how sharp the moments are.

The script also computes small universes: one with four noisy clocks, one with a clock whose hand is not sharp, and one that never changes and has two clocks with a lowest energy. The sixth part is the calculation with the needle. All errors stay below the bounds. In such small universes the bounds are weak: those for the chances are often above 1.

## What was needed on the way

### The universe may change

> **Every universe has exactly one unchanging counterpart.** Take any universe with any law, also one that changes with time, and name some things in it that turn evenly or stay as they are. Then there is one universe that never changes and gives the same answer to every question that does not depend on the time outside, such as every comparison of these things. As far as these things reach, there is only one ([Anyhow](Anyhow.lean) `always`, [Nochoice](Nochoice.lean) `exactly_one`). Questions whose answer depends on the time outside are lost. Only their average over all times is left (`exactly`, `shows`), and for a single hand that turns this average is zero (`lost`).

> **The state at one instant is enough**, if one says how each thing is to turn (`one_instant`). So the description without change says nothing about whether there is a time outside. It exists for every rate at which one lets the things turn.

This is why "the universe never changes" is no longer on the list of assumptions. It is a choice of description, and both descriptions give the same answer to every comparison of things inside.

### Real clocks

> **The agreement of the clocks is what one measures.** If every clock always shows something, it is one minus half of the mean square difference of two hands, averaged over all pairs ([Scatter](Scatter.lean) `agreement`).

> **Imperfect clocks still give exact moments.** Uneven clocks do not blur the moments. They limit how many there are ([Imperfect](Imperfect.lean) `emerges`). It is enough that the clocks behave in our own history, also after they have been read, and not in every state one can think of ([Foretold](Foretold.lean) `Reliable.emerges`), and only for a stretch ([Ourtime](Ourtime.lean) `ours`).

> **Clocks of different rates.** In a universe without change two hands of different rates never agree ([Assorted](Assorted.lean) `apart`). If some number of steps of one clock agrees at least a little with some number of steps of every other clock, then the ratios of the rates follow, and the hands turn at one common rate ([Assorted](Assorted.lean) `emerges`). If the pairs agree well enough, there are moments. If the rates have no common measure, this never happens, and there is no common time that holds for ever (`no_measure`). For a stretch there is one, by the main result.

### Which things are the clocks, and what are the parts

> **The state decides whether there is a crowd of clocks.** Let each part have a list of operators that turn at one rate. Make the table of all pairs of these operators in the state. If it has a large value, it supplies hands that agree, with their zero points. For larger and larger universes it has large values exactly if there are hands that agree ([Found](Found.lean) `Parts.emerges`, `criterion`). The parts and the rate are given here.

> **A crowd settles which time it is, and a single clock does not.** One clock can be read in many ways that fit equally well ([Preferred](Preferred.lean) `alone`). For a crowd every other reading agrees less, unless it shows something else (`rival`), and what the crowd shows fixes every step that takes part in it, up to one zero point for all (`unique`). But one state can hold two crowds, and they can show different times.

> **No division into parts is needed.** The hands only have to disturb each other little enough ([Partless](Partless.lean) `emerges`). In the main result not even this is asked.

> **But energy and state alone never say what is the case at which moment.** If there is one crowd that agrees, then every row of states that begins with the state itself and has the right energies is the history for some choice of the hands ([Retold](Retold.lean) `any`, `undecided`). Such other choices are rare. Take a universe with finitely many levels and $N$ clocks that keep their own energy, and change the division into clocks in all ways that keep the energy. At most a share $1/(\varepsilon N)$ of these divisions agrees with the strength $\varepsilon$ ([Evenhanded](Evenhanded.lean) `share`).

### Gravity

Three problems come with gravity. In quantum field theory there is in general no operator that takes the state at one time to the state at another. This is so already in flat spacetime with more than two dimensions, if the two times are allowed to be curved surfaces (Torre and Varadarajan). In a theory of gravity only comparisons between things inside have a meaning. And there is not one law that moves everything on, but one for every choice of how far each place goes on. None of them changes the state of the universe. This is what the constraints of general relativity say.

The main result avoids the first problem in the form `anywhere`. It asks only that things stay the same things from slice to slice. For the second:

> **Comparisons between clocks are enough for the time of the clocks.** Take any theory that supplies the comparisons between each two clocks, with lengths that are never negative. If all clocks agree with one of them well enough in the one state that exists, there is a universe without change with a row of moments, and its hands compare as the clocks do, up to what the comparisons lose ([Unaided](Unaided.lean) `time`). Loops of comparisons need not close. The rate at which the hands turn is put in here. Comparisons say that the clocks agree, but not that they run: clocks that all stand still agree perfectly. Nothing is said here about what other things show.

> **The comparisons fix the time of the clocks.** Take two universes without change whose hands turn at the same rate. If all comparisons of any number of hands show the same in both, then their movement and their moments are the same, as far as the hands reach ([Pinned](Pinned.lean) `fixed`). The rate itself is not fixed. Comparisons of more than two hands are needed for this: pairs alone do not fix it (`pairs_fail`). If the comparisons are nearly the same, then what they show in the moments is nearly the same ([Closely](Closely.lean) `nearly`).

> **It does not matter much which clock is the reference**, if the clocks agree with both very well. The bound grows with the number of moments ([Whichever](Whichever.lean) `references`). Where comparisons lose much, it does matter (`differs`).

For the third:

> **Clocks at different places never agree.** For such clocks the difference is not left alone by the law, so it cannot be asked as in [the section above](#the-clocks-need-not-agree). Let the state obey the constraint of every place, and let each of two hands be turned only if its own place is moved on. Then the hands are at right angles in this state: their agreement is exactly zero ([Somewhere](Somewhere.lean) `strangers`, `never`). So the state does not say which moment here goes with which moment there. Whoever compares distant clocks has to read them at one place, for instance by signals. This is also how the laboratories do it.

> **But every place has a time.** Let clocks be read at one place and agree there. Then a history with a law comes out for this place, as in [the other way round](#the-other-way-round-no-history-is-given) (`here`). It does not matter how far all other places are moved on (`slices`). So the history does not depend on how space is cut out of spacetime. In a simple model there are states that obey every constraint and have clocks that agree at every place (`possible`).

Here it is taken for granted that a place can be named and that there are things that are turned in this way. Brown and Kuchař showed that general relativity has this form if spacetime is filled with dust. The dust names the places and carries a clock at each of them. For empty spacetime such a form is not known, and a full quantum theory of gravity would have to supply something in its place.

> **What gravity can do to comparisons.** Comparisons that lose nothing have loops that close exactly ([Compared](Compared.lean) `lossless`). A loop fails to close by at most what the comparisons lose (`Sound.price`). If they lose nothing and loops fail to close only by numbers, one correction for each pair of clocks removes this ([Corrections](Corrections.lean) `corrected`). If every clock agrees well with one of them, then all pairs agree well on average, once each clock has a suitable zero point (`survives`).

## What this says about time

Suppose that somebody believes in a time outside, and somebody else does not. The first describes our history with a state that changes. The second describes it with one state that does not, and with the time that the clocks in it make. The theorems say that the two give the same answer to every comparison of things inside, that answers that do not change too fast come out in the moments up to small errors, and that under the conditions above each description can be made from the other, up to errors. The second does without the time outside.

So "time emerges from quantum clocks" holds for our universe in this sense: the clocks we have are good enough to divide one unchanging state into the moments of our history, and the time that they make is the one we use. Whether there is another one outside is not a question that observation or mathematics can decide.

## Limits

- **Quantum mechanics for everything.** One state for the whole universe, operators for the things in it, and probabilities as squares. If quantum mechanics fails for large systems, this fails with it.
- **Equivalence and not evidence.** The unchanging description exists for every history. So the clocks we have do not count as evidence against a time outside.
- **The hands are given.** The theorem does not say which operator is the hand of the clock on the wall. Its question for a moment is made from the hand, so the moments are those of the clocks that one has chosen. One universe can hold two crowds of clocks with different times.
- **What is put in.** The main result starts from a history with a time $t$ and leaves the time out. `Unfolds` and `Loosely` start from a state that never changes, but there the law is put in, and that it turns the hands. None of them says why there is a universe whose state has such clocks in it.
- **A mixture.** The state without the time is a mixture. In the version with a pure state there is something in addition to the universe, and one may see in it the time that was left out.
- **A stretch, closed to a circle.** The history from $0$ to $T$ is looked at as if its end were followed by its beginning. This also holds for the histories of `Unfolds`: they come back after one round. So the last moment is followed by the first. The first moment shows about half of the beginning and half of the end. Near both ends point 4 is therefore only useful if the question has a similar chance at both ends, or if one takes a larger stretch and uses the middle.
- **Number of moments.** It is limited by the clocks. One can choose fewer moments, and the state without the time is the same for each choice.
- **Where the hands act.** In `Pinned` the universes are the same on everything that can be reached from the state with the hands. Nothing is said about things that no clock ever touches.
- **Comparisons in gravity.** `Unaided` assumes a comparison for every two clocks, not only for clocks that meet, and that the comparisons come from states with positive lengths. A full theory of gravity that supplies them is not known.
- **The direction of time** is not treated here. It needs records ([direction](../direction/README.md)).
- **Mixtures of histories.** For given clocks that keep their own energy, most states have no agreement, so there is no single time that everybody would read. They are mixtures of histories in which the clocks agree, with other zero points in each. Which of these histories one is in shows when the clocks are compared.
- **Why there are clocks** is not explained: things that the law turns evenly and that do not disturb each other. A part of the answer is on the page [Where do the clocks come from?](../light/README.md): the waves of a free quantum field are such clocks, and if the field has enough energy, nearly every state of it that never changes contains them.

## Prior work

| Source | What it has | Relation |
|---|---|---|
| Page and Wootters 1983 | A clock and a rest in an unchanging state. | The idea behind all of this. |
| Howland 1974 | A law that depends on time turns into one that does not, for functions of time. | The construction of `Histories` and `Anyhow`. |
| Gelfand and Naimark 1943, Segal 1947 | Averages of all words fix the space and the state. | `Pinned` and `Same` are of this kind, with the words left out that a movement turns. |
| Bartlett, Rudolph and Spekkens 2007; Poulin 2006 | What can be said without an outside frame. | The equivalence of the two descriptions is known in this form. |
| [Höhn, Smith and Lock 2021](https://consensus.app/papers/details/w:4e110633-741a-474c-9fb3-b14ee88b635c/?utm_source=claude_desktop) | Three ways to describe a clock and a rest are equivalent. | For ideal clocks with a constraint. Here the clocks have errors and are many. |
| [Chataignier, Höhn and others 2026](https://consensus.app/papers/details/w:b4ccfa6f-4a3e-4355-9f80-aa77c779137b/?utm_source=claude_desktop) | Clocks that are periodic. | The circle of the main result. |
| [Kuypers and Rijavec 2025](https://consensus.app/papers/details/w:473e04c5-7a09-412c-9f27-e996470ab9ad/?utm_source=claude_desktop) | A clock in an unchanging state can be measured, and two clocks can be synchronous. | Near `Unfolds` and `Matched`. There the clocks are ideal and are made synchronous by a force between them, and the state is given as a history. |
| Milburn and Poulin 2005, [arXiv:quant-ph/0505175](https://arxiv.org/abs/quant-ph/0505175) | Two oscillators with a fixed total energy. One is the clock for the other, because their phases belong together in the state. | Near `Matched` and `Happens`. There the phases belong together from the start, for one kind of state, and errors are not bounded. |
| [Moreva and others 2014](https://consensus.app/papers/details/w:bfef150d-8e4f-425c-a2a7-0b237fc016cf/?utm_source=claude_desktop) | An experiment with two photons. Inside, one photon is the clock for the other. Outside, one can show that the pair does not change. | The idea of `noticed`. |
| Cable, Knight and Rudolph 2005, [arXiv:quant-ph/0411167](https://arxiv.org/abs/quant-ph/0411167); Javanainen and Yoo 1996 | Two cavities with a fixed number of photons, or two condensates with a fixed number of atoms, have no phase between them. Measuring it makes one. | The mechanism of `Matched`, for light and atoms. Cable's thesis ([arXiv:quant-ph/0602107](https://arxiv.org/abs/quant-ph/0602107)) names the synchronising of quantum clocks as a use and does not carry it out. |
| Zurek 2009, [arXiv:0903.5082](https://arxiv.org/abs/0903.5082) | If many things carry a record of something, whoever sees only a part finds no trace of a superposition. | The reason behind `Unfolds`, used there for time. |
| [Marletto and Vedral 2017](https://consensus.app/papers/details/w:bd62b431-0a53-43e0-9b80-3dc2f504f1cb/?utm_source=claude_desktop) | The choice of the clock is settled by asking that it does not act on the rest. | `Retold` shows what remains free. |
| [Stoica 2026](https://consensus.app/papers/details/w:ea769270-c6d4-4060-9454-1bada890086f/?utm_source=claude_desktop), preprint, [arXiv:2604.21805](https://arxiv.org/abs/2604.21805) | The choice of clock and parts changes even the law. | `any` and `undecided` agree with this. `share` says how rare the other choices are for crowds. |
| [Stoica 2026](https://consensus.app/papers/details/w:be98d539-cf49-48c1-ab8d-cc733c9691c2/?utm_source=claude_desktop), preprint | One clock can be read in many ways that are equally valid. | `Preferred`: true for one clock, not for a crowd. |
| [Ludescher and others 2026](https://consensus.app/papers/details/w:1c8877e4-08e7-40f7-bb28-3c1f94d19bf9/?utm_source=claude_desktop); [Chataignier and Smith 2026](https://consensus.app/papers/details/w:1518952d-6bac-431d-939a-5efb702da7d1/?utm_source=claude_desktop), preprint, [arXiv:2610.28732](https://arxiv.org/abs/2610.28732) | Reference frames that are not parts, or that act on each other. | Near `Partless`. |
| Kolmogorov 1941, Naimark 1943 | Comparisons with positive lengths come from hands in a larger space. | `Hands` and `Compared`. |
| Choi 1974 | When a map that keeps positive things positive also respects products. | The reason why comparisons that lose nothing close in `Compared`. |
| Penrose and Onsager 1956, Yang 1962 | Order as a large value in the table of pairs. | `Found` uses this for hands. |
| Brown and Kuchař 1995, [arXiv:gr-qc/9409001](https://arxiv.org/abs/gr-qc/9409001) | With dust, the constraints of general relativity say how each place goes on by itself. | A theory of the form of `Somewhere`. |
| Torre and Varadarajan 1999, [arXiv:hep-th/9811222](https://arxiv.org/abs/hep-th/9811222) | For free fields in flat spacetime with more than two dimensions, the step from one curved time surface to another is in general not an operator on states. | The reason why the main result does not use one. |

The ingredients are known. No paper was found that has the main result with its errors, that shows for clocks with errors that an unchanging state is the mixture of a history for everything that leaves one clock alone, that shows that comparing two clocks in any unchanging state leaves a history, or that says that comparisons of more than two hands are needed and enough. The search cannot show that there is none. No priority is claimed.

## What Lean does not cover

- That quantum mechanics holds for the universe.
- That real clocks are described by hands with an error $\delta$, and the measured numbers.
- The numbers in the table. They follow from the formulas.
- The names: clock, moment, universe, label.

## Files

| File | Contents |
|---|---|
| [Within.lean](Within.lean) | The main result: clocks that are fixed things in the universe divide the state without time into moments, in any spacetime. Thirty-five audited declarations. |
| [Unfolds.lean](Unfolds.lean) | The other way round: a history with a law from a state that never changes. Thirty. |
| [Matched.lean](Matched.lean) | Any two clocks that run by one law agree after they have been compared, so every unchanging state with two of them is a mixture of histories. Thirty-eight. |
| [Happens.lean](Happens.lean) | What happens in such a history, read from the unchanging state. Eight. |
| [Loosely.lean](Loosely.lean) | A history from an unchanging state for clocks that run only nearly evenly. Ten. |
| [Allwaves.lean](Allwaves.lean) | One clock compared with any number of others at once, and the mixture of histories in which all of them go on together. Fourteen. |
| [Anyclocks.lean](Anyclocks.lean) | Any number of clocks with any rates, also ones that gain and lose: every state that hardly changes is a mixture of histories in which all of them go on. Twelve. |
| [Meddled.lean](Meddled.lean) | The comparison of two clocks that gain and lose, and what a weak disturbance does to a clock. Twenty-four. |
| [Somewhere.lean](Somewhere.lean) | Clocks when every place can be moved on by itself, as in general relativity. Nine. |
| [Realclocks.lean](Realclocks.lean) | The main result with one pure state. Forty-one. |
| [Peaked.lean](Peaked.lean) | How sharp a moment is. Ten. |
| [Digital.lean](Digital.lean) | An example: digital clocks that jump and differ from each other. Thirteen. |
| [Overall.lean](Overall.lean) | The average over all times, also where no ordinary average exists. Eighteen. |
| [Histories.lean](Histories.lean) | Whole histories as states. Twenty-eight. |
| [Anyhow.lean](Anyhow.lean) | Every universe has an unchanging counterpart. Thirty-three. |
| [Same.lean](Same.lean) | When two unchanging universes are the same. Twenty-six. |
| [Nochoice.lean](Nochoice.lean) | The counterpart is the only one. One instant is enough. Fourteen. |
| [Changing.lean](Changing.lean) | Examples of universes that change. Seven. |
| [Scatter.lean](Scatter.lean) | The agreement of clocks from the differences that one measures. Eight. |
| [Imperfect.lean](Imperfect.lean) | Uneven clocks still give exact moments. Ten. |
| [Foretold.lean](Foretold.lean) | Clocks that only have to behave in our own history. Sixteen. |
| [Ourtime.lean](Ourtime.lean) | The same for a stretch of time, with only the differences between clocks. Fifteen. |
| [Assorted.lean](Assorted.lean) | Clocks of different rates. Twenty-one. |
| [Elapsed.lean](Elapsed.lean) | How long something takes, compared between two kinds of clocks. Fourteen. |
| [Unspoken.lean](Unspoken.lean) | Examples for clocks of different kinds. Nine. |
| [Unasked.lean](Unasked.lean) | Which hands agree best, from the table of all pairs. Twelve. |
| [Found.lean](Found.lean) | The state supplies the hands. Nine. |
| [Preferred.lean](Preferred.lean) | One clock can be read in many ways, a crowd in one. Nine. |
| [Rivals.lean](Rivals.lean) | How many different times one universe can have. One. |
| [Sample.lean](Sample.lean) | Examples for these. Seventeen. |
| [Retold.lean](Retold.lean) | What another division into parts changes. Thirty. |
| [Unlikely.lean](Unlikely.lean) | Other choices of the hands are rare. Four. |
| [Evenhanded.lean](Evenhanded.lean) | The same for all divisions, each with the same weight. Seven. |
| [Partless.lean](Partless.lean) | Time without parts. Twenty. |
| [Otherparts.lean](Otherparts.lean) | Examples for these. Nine. |
| [Compared.lean](Compared.lean) | What comparisons between clocks must obey. Twenty. |
| [Corrections.lean](Corrections.lean) | When corrections make all comparisons fit. Five. |
| [Hands.lean](Hands.lean) | Sound comparisons come from hands. Twelve. |
| [Cases.lean](Cases.lean) | Examples for comparisons. Seven. |
| [Unaided.lean](Unaided.lean) | Time from comparisons alone. Nineteen. |
| [Whichever.lean](Whichever.lean) | Which clock is the reference. Seven. |
| [Pinned.lean](Pinned.lean) | The comparisons fix the universe. Thirteen. |
| [Closely.lean](Closely.lean) | Nearly equal comparisons. Twenty. |
| [Detours.lean](Detours.lean) | Comparing through other clocks. Two. |
| [Meetings.lean](Meetings.lean) | Clocks that are compared only where they meet. Three. |
| [numerics.py](numerics.py), [rarity.py](rarity.py) | Small universes with imperfect clocks, the numbers for real clocks, and how rare divisions with agreeing clocks are. |
