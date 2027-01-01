# Which universes have time, and for how long?

29 December 2026 · Research notes · Unreviewed, with Lean checks

**[The study of questions](README.md) shows how time comes out of yes/no questions about a universe that does not change. This page asks in which universes this happens, and for how long the time lasts. The answer to the second question is exact and holds for every quantum universe: time lasts until the whole universe is again what it was. If this never happens, there is time of every length. If one state never comes back at all, there is time for ever.**

**The curved universes of general relativity do not need a free field for this. Universes with curved space, a positive cosmological constant, matter, radiation, heavy interacting fields and fermions have time for ever, in a model with finitely many places. If space expands evenly, light and charged matter can be quantum fields in continuous space that act on each other, with all the infinitely many waves of light. A closed universe of light has time for exactly one life, from its beginning to its end.**

| Universe | What the clocks count | How long there is time | Lean |
|---|---|---|---|
| Curved, expanding at different rates in different directions (Bianchi IX, "Mixmaster"), with or without a field, with any cosmological constant | steps in proportion to the volume | for ever | [Bianchi](Bianchi.lean) `mixmaster`, `even` |
| Positive cosmological constant, curved space, matter, radiation, finitely many places | time of clocks that are carried along | for ever | [Observed](Observed.lean) `emerges` |
| The same with heavy fields that act on each other, and with fermions | the same | for ever | [Contents](Contents.lean) `emerges`, [Particles](Particles.lean) `emerges` |
| Positive cosmological constant, expanding evenly, with light and charged matter as quantum fields that act on each other, all waves of light included | the same | for ever | [Coupled](Coupled.lean) `fields`, `charged` |
| Flat, without a cosmological constant, with matter at rest, all waves of light and fields without mass, at different rates in different directions | the same | for ever | [Slowing](Slowing.lean) `emerges`, `light` |
| Any finite number of places or regions that do not act on each other, each with its own constraint, all of them satisfied at once | steps in proportion to the volume, or clocks that are carried along; each place at its own rate | for ever | [Separated](Separated.lean) `mixmaster`, [Regions](Regions.lean) `filled` |
| Infinitely many places or regions that do not act on each other, each with its own constraint, all of them satisfied at once | the same, with the clocks of any finite number of places running | for ever | [Allplaces](Allplaces.lean) `emerges`, [Everyplace](Everyplace.lean) `mixmaster` |
| One constraint at every point of space, any matter | steps in proportion to the volume at the place, at suitable rates | for ever | [Everywhere](Everywhere.lean) `time`, `slicings` |
| One such constraint together with the constraint of a flow of space that does not commute with it, any matter | the same | for ever | [Zoom](Zoom.lean) `both`, `space`; the space of solutions, [Lengths](Lengths.lean) `solutions` |
| General relativity with dust at every place, if its energy densities can be written as operators that commute | the time of the dust, which goes on by different amounts at different places | for ever | [Uneven](Uneven.lean) `dust`, `clocks`, [Genuine](Genuine.lean) `geometry` |
| Any universe with an energy operator for all rates of the clocks, whose places may act on each other, if the energy of one state is not zero, stays bounded and does not gather where the rates have no slope | any smooth rates that differ from place to place | for ever | [Evened](Evened.lean) `clocks` |
| The same, closed, with energy that is nowhere negative, if one state has energy where the rates vary | the same | for ever | [Wherever](Wherever.lean) `clocks` |
| The vacuum of special relativity, beside a horizon | time of someone with constant acceleration | for ever | [Horizon](Horizon.lean) `vacuum` |
| Closed, with light and fields that move like light | clocks made of light | exactly one life of the universe | [Lifetime](Lifetime.lean) `lifetime`; with all waves of light, [Shining](Shining.lean) `light` |
| The same, if two quantities swing at rates with an irrational ratio | the same | every length | [Lifetime](Lifetime.lean) `unequal` |
| Any quantum universe | its own time | until the whole is again what it was | [Duration](Duration.lean) `exactly`, from its energies [Gaps](Gaps.lean) `energies` |

Read [Limits](#limits) before you use any row of this table. The second column matters: the same universe can have time for ever with one kind of clock and for a while with another.

## What "has time" means here

The universe has an energy operator $H$ and is in a state $\Psi$ with $H\Psi=0$, so nothing about it as a whole changes. A yes/no question $E$, moved by the energy operator, gives a family of questions $E_t$. Take away the numbers $t$ and the order. What is left is a set of questions and how much any two of them differ. A question **tells time and law** if this set alone fixes $t$ up to the zero point, the unit and the direction, and if the rest of the universe changes in $t$ by one law of motion that the set also fixes ([Bare](Bare.lean) `Tells`).

A state **comes back** if at some times, as late as one likes, it is as close as one likes to what it was. If one state of the universe never comes back, almost every question tells time and law for ever. If all come back, none does for ever ([Beats](Beats.lean) `exactly`). So for each universe there is one thing to show: that some state never comes back.

**Almost every** now has a stronger meaning than in the first study. Take any finite number of questions, each with two or more "yes" states, finitely many. Add to them any amount of some fixed questions. For all amounts but countably many, all of the sums tell time and law, and any two of them tell one and the same time ([Chance](Chance.lean) `many`). If the amount is left to chance, this happens with certainty. One state that never comes back is enough for the shared time as well ([Concur](Concur.lean) `many`).

## Curved universes without a free field

The first study needed one field without mass that only gravity acts on. It is not needed.

If the state is the same at every place, and time is counted in steps in proportion to the volume, the constraint is a sum of squares of momenta, one with a minus sign, and a function $W$ of the quantities themselves. Curvature, masses and the cosmological constant are all in $W$.

> **Enough for time.** Let $W$ be continuous and fade away in at least one direction. Then there is an energy operator. Whichever one takes, there are states that never change, and in each of them almost every question with two or more "yes" states tells time and law, for ever ([Curved](Curved.lean) `emerges`).

> **The Mixmaster universe** (Bianchi IX) is closed, curved, and expands at different rates in different directions. All parts of $W$ carry a power of the volume, so $W$ fades away towards the volume zero. The theorem applies, with or without a field that acts on itself in any way that grows at most exponentially, and with any cosmological constant (`mixmaster`). The same holds for the closed and the open universe that expands evenly (`even`).

In these slices the volume zero lies infinitely far back, so a state can move towards it for ever.

A warning. The states that go away near the volume zero are not solutions of the constraint in the empty universe. They are used to show what the energy operator does. The theorem speaks about every solution, but it does not say that the solutions themselves become simple near the volume zero.

> **Walls that also act on the rest** of the universe are allowed, if all of them fade away in one direction. Near every question there is then one that tells time and law ([Walls](Walls.lean) `time`).

## A universe with what is observed

Now count time with clocks that are carried along with the matter. Take a finite number of places. Each has a size, and any curvature, distortion, matter and radiation. Linked places act on each other. The cosmological constant $\Lambda$ is positive, as is observed. The constraint is the sum of the constraints of the places. The factors of the momenta now depend on the size, so the constraint is no longer a simple sum of squares.

> **There is time for ever.** There is an energy operator. Whichever one takes, there are states that never change, and in each of them almost every question tells time and law, for ever ([Hubble](Hubble.lean) `emerges`, [Observed](Observed.lean) `emerges`).

The state that never comes back is one that grows with the rate $\sqrt{\Lambda/3}$ of Einstein's equations (`rate`). All that disturbs it thins out.

> **Heavy fields that act on each other.** Add any finite number of fields with masses, such as the Higgs field and the fields of the W and Z particles. A field without a direction has to be heavier than $\tfrac32\sqrt{\Lambda/3}$, and a field with a direction heavier than $\tfrac12\sqrt{\Lambda/3}$. They may act on each other, on space and on all else with any energy density that thins out faster than the volume grows. There is still time for ever ([Contents](Contents.lean) `emerges`).

The larger bound is about $2\cdot10^{-33}$ electronvolt. The Higgs, W and Z particles are heavier by more than forty orders of magnitude.

> **Which interactions thin out fast enough?** All products of three or more fields, all products of two fields with one slope, and one field with two slopes (`products`).

> **Fermions**, such as electrons, quarks and neutrinos. They can occupy the places in finitely many ways. They have any masses, go from place to place, and act on the fields and on each other with any symmetric matrix that dies out as one over the size or as a heavy field ([Fermions](Fermions.lean) `emerges`, [Particles](Particles.lean) `emerges`).

> **The energy operator exists** if the laws have a mirror image, as they have when all motions can be reversed. Reversing the motion of an electron twice gives a minus sign, and this is covered (`energy`). Laws that treat matter and antimatter differently may have no such mirror image. Then there is an energy operator if the space of states has room for a second copy with the laws reversed. The constraint does not lead from one copy to the other ([Particles](Particles.lean) `wider`). The theorem about time holds for every energy operator, also for this one.

## Light and charged matter with all their waves

The universes above have finitely many quantities. A quantum field has infinitely many waves. If space is continuous and expands evenly, this can be treated as well.

Sort the states into **sectors**. A sector $b$ says how many quanta there are in each wave of light and in each state of motion of the matter. There are infinitely many sectors, and in each of them the size of the universe and a field without mass have a wave function. In the time of clocks that are carried along the constraint contains

- in each sector the terms of the size, of the curvature and of $\Lambda$, the rest masses $M_b$, which may depend on the field without mass, and $E_b/a$, the energy of the light and of all else that goes as one over the size $a$;
- from sector to sector the terms $z_{cb}/a$, by which the interaction makes and takes up quanta. The electric charge has no unit, so the terms of electrodynamics have this form. They may be as large as one likes.

> **There is time for ever.** Let each sector lead to finitely many others at a time. Then there is an energy operator. Whichever one takes, there are states that never change, and in each of them almost every question tells time and law, for ever ([Coupled](Coupled.lean) `fields`). If the laws have no mirror image, or if reversing time twice gives a minus sign, it is enough that the space of states has room for a second copy (`charged`).

> **One sector is enough** (`one`). Let what leads out of one sector die out as the universe grows. Nothing is asked of the other sectors, and the first may lead to infinitely many. Every energy operator that agrees with this gives time for ever. Elsewhere the interactions may have any form (`emerges`).

> **Light alone, or any matter whose laws contain no length**, however strongly it acts on itself, does not lead from sector to sector ([Sectors](Sectors.lean) `light`, `emerges`).

The condition of finitely many sectors at a time is met if there are finitely many states of motion for the charged matter. With momentum conserved, each step between two of them goes with one wave of light. So the waves of light need no upper limit, but those of the matter do. Without this limit the first step already leads to infinitely many pairs of particles, and the constraint is not defined on such simple states. This is a known problem of quantum fields, and it is not solved here.

## Without a cosmological constant

With $\Lambda>0$ the universe grows faster and faster, and all that disturbs a state thins out quickly. This is not needed if space is flat. Without $\Lambda$ the growth slows down. In the state that is followed here the size goes as the time to the power $2/3$, as it does in Einstein's theory with matter at rest.

> **There is still time for ever.** Take a flat universe with matter at rest, light, any finite number of fields without mass, and different rates of growth in different directions. There may be infinitely many sectors, so light can be a quantum field with all its waves. Then there is an energy operator. Whichever one takes, there are states that never change, and in each of them almost every question tells time and law, for ever ([Slowing](Slowing.lean) `emerges`, `light`).

The error of the state that is followed falls as the time to the power $-4/3$ (`falls`), so all of it together stays finite. This is just enough. Three things are not covered without $\Lambda$, because what they add does not thin out fast enough: curved space, a rest mass that depends on a field without mass, and the action of light on charged matter.

## Every place with its own constraint

So far only the sum of all constraints was used. General relativity asks for more: the energy has to be zero at every single place, and the clocks at each place may run at any rate. For places that do not act on each other all of this can be done.

There are two cases where places stop acting on each other. Close to a beginning or an end of time, or where gravity is very strong, the slopes from place to place are expected to matter less and less. Dropping them gives the strong-coupling limit of general relativity, in which the constraints of different places commute. And in a universe with $\Lambda>0$, regions that are far apart lose sight of each other for ever.

> **One state obeys all constraints.** Take any finite number of clocks, one at each place, which can be set forward separately without any of them changing what another one does. Let there be states of length one on which the energies of all places are as small as one likes. Then there is a state that no clock changes. If places with the same laws are exchanged, it does not change either ([Eachplace](Eachplace.lean) `exists_state`).

> **Time at every place.** Let each place have its own space of states, with an energy operator that leaves some state running away for ever. In every state of the universe that obeys all constraints, almost every question tells time and law, for ever, however the clocks of the places run, as long as one of them runs. This holds for any finite number of choices of the rates at once, and any two questions share one time in each ([Separated](Separated.lean) `emerges`).

This covers a Mixmaster universe at every place, with its own curvature, field and cosmological constant ([Separated](Separated.lean) `mixmaster`). It also covers regions with everything in `Particles`: places inside a region that act on each other, heavy fields and fermions ([Regions](Regions.lean) `filled`). There is exactly one family of clocks for given energy operators of the places (`exists_places`, `only_one`), and the product of the spaces of states exists ([Room](Room.lean) `exists_product`).

That time at one place is not enough by itself needs a proof. The states of two places could each pick up a number while they move, and the two numbers could cancel. The proof shows that a place that comes back up to a number also comes back without it (`returns`).

> **Infinitely many places.** Let there be any set of places, finite or infinite, that do not act on each other, with what was asked of them above. Then there is a space of states of the universe in which one state obeys the constraints of all places. In every such state almost every question tells time and law, for ever, when the clocks of any finite number of places run, at any rates ([Allplaces](Allplaces.lean) `emerges`). If places with the same laws are exchanged, by one of finitely or infinitely many exchanges such as the shifts of a lattice, there is a state that says the same about all sums of products ([Everyplace](Everyplace.lean) `exists_state`).

This includes a Mixmaster universe at each of infinitely many places ([Everyplace](Everyplace.lean) `mixmaster`), and infinitely many regions with everything in `Particles` ([Allplaces](Allplaces.lean) `region`). The state is a product of states of the single places. The space of states is von Neumann's infinite product: all places but finitely many are in a given state. It exists for any states of the single places (`exists_product`). Another choice of the given states makes another space. If the clocks of infinitely many places run at once, the universe can leave this space, and the theorem says nothing about this.

The exchange of places is what is left here of the constraint that says that moving the points of space changes nothing. With slopes between the places the constraints no longer commute, and the theorem does not apply.

## One constraint at every point of space

In general relativity there is not one constraint but one at every point. One may let the clocks at the point $p$ run at any rate $N(p)$, and the state must not change for any choice of $N$. The symmetries that move the points of space carry the constraint with $N$ to the one with the moved $N$. This alone gives a result. Nothing has to be known about the matter or the number of points.

> **Time from a stretch.** Let $V_s$ be the motion that the energy operator makes. Let there be a second motion $U_t$ with $U_tV_sU_{-t}=V_{e^{lt}s}$ and $l\neq0$, so that it stretches the first. Then every state of finite length without an unchanging part never comes back. So almost every question tells time and law, for ever ([Stretched](Stretched.lean) `never`, `time`). No state but zero then has a sharp energy other than zero (`no_levels`).

> **For general relativity.** Let a flow of space multiply $N$ by a number that depends only on the time of the flow. Then the constraint with this $N$ gives time and law, whatever the matter is ([Everywhere](Everywhere.lean) `time`). If one state obeys the constraints with all $N$, almost every question tells time and law in each of finitely many such ways to slice at once (`slicings`).

> **Two constraints that do not commute.** General relativity also asks that nothing changes when the points of space are moved. Moving them moves the clocks too, so the constraint of a flow $U_t$ does not commute with the constraint of the energy. For two such constraints the theory of constraints asks that the motion $V_s$ leaves the state of the universe $\psi$ as it is, and that the flow multiplies it by $e^{lt/2}$. There is such a state, and it can be given as a limit. For $l>0$ it is
> $$\psi(d)=\lim_{r\to-\infty}e^{-lr/2}\,\langle u,U_rd\rangle$$
> with a suitable $u$. The flow brings ever lower energies into view, and $\psi$ is what remains. It is defined on a set of states that is close to every state. In every state of the universe on this set that obeys both constraints, almost every question tells time and law, for ever ([Zoom](Zoom.lean) `both`, `space`). Nothing is assumed about the energy operator but that the flow stretches it and that it changes some state.

> **The solutions form a space of states.** Solutions of constraints usually have no finite length among the states one started with, so a length has to be found for them. Here there is one. Look at $U_rd$ through a short mean of the energy motion, with the same factor. In the limit a state $\eta(d)$ is left, and not only a number. For every state $c$ the function $\psi(d)=\langle c,\eta(d)\rangle$ obeys both constraints, unless it is zero. The product of $\eta(d)$ and $\eta(d')$ gives lengths and angles. Every symmetry that respects both motions acts on the $\eta(d)$ as it acts on the states, so it keeps these lengths and angles ([Lengths](Lengths.lean) `solutions`). This is what the theory of constraints asks of a space of solutions.

> **Closed universes.** If $N$ is a plain number at each point and does not exceed some limit, no flow multiplies it by a number (`unbounded`). If $N$ counts steps per volume, there are such $N$ on a sphere of any dimension, zero at one point only (`sphere`). They have to be zero somewhere (`positive`).

> **Beside a horizon.** Someone with a constant acceleration has a horizon behind them. What is time for them is a change of speed for others, and it stretches the shifts along a ray of light. So in the vacuum of every theory with the symmetries of special relativity, almost every question tells their time ([Horizon](Horizon.lean) `vacuum`). For one particle the two motions are built in Lean (`particle`).

The mathematics of such pairs of motions is well known. What is added is what it says about bare questions in an unchanging state.

## Clocks that run at different rates from place to place

The section above needs a flow of space that multiplies the rates $N$ by a number. In a closed universe with rates that stay below some limit there is none. This section needs no such flow. It is enough that the clocks do not all run at the same rate. The result holds for spaces of any shape and any number of dimensions.

The proof uses small moves of space. Let a state come back after a long time $s$. Move space by a very small amount, about $1/s$. The move hardly changes the state, so the moved state comes back too. But it comes back under rates that differ a little from the old ones, at the places where the rates vary. Over the time $s$ this small difference adds up to a fixed amount. So the state must also come back under this fixed amount of extra time at these places alone. For most states this is false, so they never come back.

> **Only clocks that all run at one rate can bring everything back.** Let the energies of different points of space commute, and let the symmetries of space carry them along. Let space be closed and connected, and let the constraints do anything at all. Take any smooth rates $N$ that are not the same everywhere. Then there are states that never come back ([Uneven](Uneven.lean) `forever`), and one state serves for all such $N$ at once (`one_state`). In every state of the universe that obeys all constraints, almost every question tells time and law, for ever (`clocks`). The energies may have any sign, and nothing is said about the matter.

The even clocks are a true exception. Take particles that stay where they are, each with an inner energy that has only the values $1,2,3,\dots$ With clocks that all run at one rate every state is back after the time $2\pi$. With uneven clocks no state that has a particle at a place where the rates vary ever comes back. This example is by hand.

> **General relativity with dust.** Brown and Kuchař showed in 1995 that dust turns the constraints of the full theory into a simple form. The dust gives a time $T(z)$ at every place $z$ of the dust. The geometry of space has an energy density $h(z)=-\sqrt{G(z)}$, where $G$ is made of the metric and its momenta only, and the densities at different places commute. The state of the geometry at the dust time $T$ is
> $$\Psi[T]=\exp\Big(-i\int (T-T_0)(z)\,\hat h(z)\,d^3z\Big)\,\Psi[T_0].$$
> This is the motion $V_N$ of the theorem, with $N=T-T_0$. So if there is dust at every place, and the dust time goes on by different amounts at different places, no quantum state of the geometry ever comes back ([Uneven](Uneven.lean) `dust`). The slopes from place to place are not dropped here, and space may be curved in any way.

> **With dust, no unchanging state is needed, and the time is seen.** A solution of all constraints gives a state $\Psi[T]$ of the geometry for every dust time $T$. These states differ for different $T$, so the motion does something to them. A question about the geometry at one dust time turns solutions of all constraints into solutions ([Genuine](Genuine.lean) `respects`), as a physical question in the strict sense must. Asked at the dust times $T_0+sN$, it is the family of questions of this study (`seen`). Ask a finite number of questions about the geometry alone, each with two or more "yes" states, at all these times. Take away the times and the order. For almost all questions, what is left fixes the dust time up to the zero point, the unit and the direction, and the law by which the geometry changes. All of them tell one and the same time, for ever, and no state has to be chosen (`geometry`).

The usual objection is that such a time is not physical, because the questions do not commute with the constraints. These questions do. The general fact behind it needs no gravity: if one state never comes back, almost every question fixes the time and the law, whether or not there is a state that never changes (`many`).

The dust time may go on by any uneven amounts. What all these times together tell about space is on a [page of its own](PLACES.md).

This rests on three things that nobody has proved for the full theory. The densities have to be written as operators that commute, which Brown and Kuchař assume as well. There has to be a space of states for them. And a small move of space may change a state only a little. The last point fails in loop quantum gravity, so the theorem says nothing there.

> **Places that act on each other.** Now drop the condition that the energies of different points commute. Let there be an energy operator $H(N)$ for all rates $N>0$, such that $H(N)$ is a sum over the places and the symmetries of space carry $N$ along. What the motions for different rates do to each other is left open. This is the form of the constraints of general relativity without any dust, where their brackets are the hard part. Then a state that comes back has, on average over the time until it is back, exactly the energy zero at every place where the rates vary ([Evened](Evened.lean) `vanishes`, `region`). The state must be one whose energies stay bounded.

> **Time for ever from uneven clocks.** So if there is one state with a mean energy that is not zero, and its energies stay bounded and do not gather at the places where the rates have no slope, then this state never comes back. In every state of the universe that the motion does not change, almost every question tells time and law, for ever ([Evened](Evened.lean) `empty`, `clocks`). The energies may have any sign, and space may be open or closed. A state with a sharp energy has the energy zero (`sharp`).

> **If the energy is nowhere negative** and space is closed, nothing has to be asked of the later energies. It is enough that one state has some of its energy, at the start, at places where the rates vary ([Wherever](Wherever.lean) `upright`, `clocks`, [Neighbours](Neighbours.lean) `nothing`). The proof is a different one. It adds up many slightly moved copies of the state and uses an inequality of Hilbert ([Climb](Climb.lean) `apart`).

An example by hand shows that these conditions can hold together when the energies do not commute. Two particles sit at the places $x_1$ and $x_2$ of a closed space and have inner states, with $H(N)=N(x_1)A+N(x_2)B$ for two matrices $A$ and $B$ that do not commute.

## How long is there time?

If all states come back, the first study could only say that there is time for a while. Now there is an exact answer. Call the universe **whole again** after the time $T$ if the motion through $T$ multiplies all states by one and the same number.

> **For every quantum universe.** Take any motion of its states without jumps. Nothing is assumed about the energies. Let the questions have a given finite number of "yes" states, fewer than the universe has independent states. Then the following two are the same ([Duration](Duration.lean) `exactly`):
> - The bare readings of almost every such question fix the time in every interval shorter than $T$.
> - The universe is not whole again after any time shorter than $T$.

> **No question does better.** If the universe is whole again after $T$, then no time at all fits the bare readings of any question over an interval as long as $T$ ([HowLong](HowLong.lean) `stops`).

> **Universes that are never whole again.** Let there be infinitely many states, and take any state that never changes and any length $T$. Almost every question sees the rest change, and its bare readings fix the time in every interval shorter than $T$ ([Duration](Duration.lean) `emerges`).

So there are three kinds of universe:

| The universe | Time from almost every question |
|---|---|
| One state never comes back | for ever, with the law |
| Every state comes back, but the whole is never exactly what it was | over every length one asks for |
| The whole is again what it was, first after $T$ | over every interval shorter than $T$, and over no interval as long as $T$ |

In the second case the length has to be chosen first. The theorem gives almost every question for each length, and does not say that one question will do for all lengths.

> **From the energies.** Only the differences between the energies of the universe matter ([Gaps](Gaps.lean) `whole_iff`). Let every state be a sum of states with a sharp energy. Then there are three cases (`energies`):
> - All energies are the same. Nothing ever changes.
> - All differences are whole multiples of one number $g$, and of no larger one. Almost every question tells the time over every interval shorter than $2\pi\hbar/g$, and the universe is whole again after exactly this time. This is Planck's constant divided by $g$.
> - There is no such number. Then there is time of every length.
>
> Two energies with the difference $d$ are enough for the time $2\pi\hbar/|d|$ (`least`).

## A closed universe of light

Here all states come back, and the length of time can be calculated.

Take a closed universe that expands evenly. It contains light and a finite number of fields that move like light (conformally coupled fields, such as light waves on a sphere). Count time with clocks made of light. The size $a$ then obeys $a''=-a$ in Einstein's theory. It starts at zero, grows, shrinks, and is zero again after the time $\pi$ ([Lifetime](Lifetime.lean) `span`). Each field swings a whole number $w_i$ of times as fast. The constraint is
$$\Big(\sum_i w_i\left(-\partial_i^2+\tfrac14x_i^2\right)+E\Big)\Psi=0,$$
with $w=-1$ for the size and $E$ for the energy of the other light. States that differ only by $a\to-a$, with the fields turned to the opposite point, are the same up to a sign. Either sign may be chosen.

> **Exactly one life** (`lifetime`).
> - There is exactly one energy operator.
> - The whole universe is again what it was after the time $\pi$, and not earlier.
> - In every state that never changes, almost every question with two or more "yes" states sees time, and its bare readings fix the time in every interval shorter than $\pi$.
> - No time fits the readings of any question over an interval as long as $\pi$.

> **There is such a state** if the lowest energies of the size and of the fields and $E$ add up to zero, for instance for the size and one field with $w=1$ and $E=0$ (`still`). For other contents this has to be checked.

> **With light as a quantum field.** The same holds with all the infinitely many waves of light, one sector for each way to give them numbers of quanta ([Shining](Shining.lean) `light`). On a round sphere each wave of light swings a whole number of times while the size swings once, so all of them fit into the same time.

> **Not every such universe has an unchanging state.** One exists only if the energy that is there when nothing swings and all waves are empty is a whole number, in the units of the constraint above (`fits`). One exists if in some sector the energies add up to zero when nothing swings (`still`). Conditions of this kind are known for closed universes. If there is no such state, the constraint has no solution, and the question about time does not arise.

So in this model the time that comes out of the questions lasts from the beginning to the end of the universe. The quantum theory was not told where the beginning and the end are. That the period is $\pi$ is a known property of the oscillator. The new part is that the questions supply exactly this much time and no more.

> **If two rates have an irrational ratio**, the universe is never whole again, and there is time over every length (`unequal`).

## Limits

- **The clocks decide.** A closed universe has separate energies with clocks made of light, and so time for a while. With steps in proportion to the volume a closed universe has time for ever (`even`), because then the beginning and the end lie infinitely far away. Multiplying the constraint by a function keeps the classical solutions, but gives another energy operator, other questions $E_t$ and another time. No choice is preferred here. If the energies of different points commute, the answer is the same for all smooth rates that are not the same everywhere, and only the even rates can give another one ([Uneven](Uneven.lean) `clocks`).
- **The question and the energy operator are inputs.** What the first study says about this holds here too. The results say what almost every question sees. They do not say which question is ours.
- **The time $t$ is not seen by the state.** The motion $e^{-iHt}$ does nothing to a state with $H\Psi=0$. This is often taken to mean that $t$ has no physical content. Here $t$ labels a family of questions, and the content is in the relations between them: how much they differ and how the rest changes from one to the next. Whoever does not accept questions that do not commute with $H$ as physical will not accept the result either. General relativity with dust is an exception. The questions there commute with all constraints, and the state of the geometry is another one at every dust time ([Genuine](Genuine.lean) `respects`, `seen`).
- **Finitely many places or an even expansion.** The universes with a positive cosmological constant have a finite number of places, or their space is continuous and expands evenly. Then the size reacts to the total energy only, and the gravity between single charges is left out. For places that act on each other only the sum of the constraints is used. For places that do not, all constraints hold, also for infinitely many places. What happens when the places are taken closer and closer together is not shown. The theorem for one constraint at every point has no such limit, but it assumes that the constraints and the symmetries of space exist as operators. For full quantum gravity nobody has shown this. It also shows that a state exists for one choice of the clocks, alone or together with one flow of space that stretches it. A state that obeys the constraints for all clocks and all flows is an assumption, in `Everywhere` and in `Uneven`. `Evened` and `Wherever` need only a state that obeys the constraint for the rates in question. The lengths of the solutions in `Lengths` are not the only possible ones. Another mean can give other weights to energies that go to zero from above and from below.
- **Uneven clocks.** The theorems of that section assume that small moves of space change each state only a little. Loop quantum gravity does not have this property. `Evened`, `Wherever` and `Neighbours` ask in addition for one set of states with an energy for all rates, which no motion leaves, and for clocks that all run forward. That the energies of a state stay bounded and do not gather where the rates have no slope has to be shown for each theory. It has not been shown for gravity. If energy is nowhere negative, a state of finite length can solve the constraint only without any energy, so the solutions meant here are those without a finite length. In general relativity the total energy density has both signs, so `Wherever` does not cover it. `Evened` and `Uneven` do not ask for a sign.
- **Even clocks** are not decided by that section. In some theories they bring everything back.
- **Left out.** For heavy fields with a direction the part of the equations with the slope of the time component is left out, and the gauge symmetry of their forces is not imposed. For light and charges one can solve the gauge condition first and keep only the two directions across each wave.
- **Short waves of matter.** For charged matter as a quantum field the number of its states of motion is finite. For light it is infinite.
- **Light fields.** A field with a mass that is not zero and lies below the bound is not covered. Fields without mass are covered.
- **The cosmological constant** has to be positive for the time of clocks that are carried along, except in a flat universe where matter at rest and light do not act on each other ([Slowing](Slowing.lean)). It is a fixed number here.
- **"Some state"**, not every state, is shown to go away for ever in the universes above the row with one constraint at every point. For the stretch it is every state without an unchanging part.
- **"Almost every"** is about all amounts but countably many along a direction. It is not a statement about chance over all questions at once, since there is no even way to choose among infinitely many.
- **States that never change** need not have a finite length in the universes with curved space or a cosmological constant, just as plane waves have none. That they exist is proved with the axiom of choice, so they are not written down. For the closed universe of light one is written down, for one constraint with a flow of space a whole space of them is given as limits, and for the vacuum it is part of the assumptions.
- **The choice of the energy operator** is not made. The theorems hold for each one that agrees with the constraint on smooth states. For the closed universe of light there is only one.

## Prior work

The parts of these proofs are well known, and so are most of the universes. The search was done with arXiv and Consensus. It cannot show that something has not been done before.

| Source | What it has | Relation |
|---|---|---|
| Marolf 1994, [arXiv:gr-qc/9409049](https://arxiv.org/abs/gr-qc/9409049), [arXiv:gr-qc/9404053](https://arxiv.org/abs/gr-qc/9404053) | The constraint of Bianchi IX as an operator, with a continuous spectrum at zero found by an approximation. Observables, and the recollapse. | The same universe. The energies are studied, but not what bare questions tell. |
| Pilati 1982, [DOI](https://doi.org/10.1103/physrevd.26.2645), and 1983, [DOI](https://doi.org/10.1103/physrevd.28.729); Henneaux, Pilati and Teitelboim 1982, [DOI](https://doi.org/10.1016/0370-2693(82)91019-x); Francisco and Pilati 1985, [DOI](https://doi.org/10.1103/physrevd.31.241); Klauder 2020, [DOI](https://doi.org/10.4236/jhepgc.2020.64044) | Quantum gravity at strong coupling, where each point of space evolves by itself, and its use near the beginning of the universe. | **The nearest work for places that do not act on each other.** The model is theirs, with all points of space. They solve for amplitudes. Nothing about questions that tell time is in the abstracts, which are all that was read of the first four. |
| Brown and Kuchař 1995, [arXiv:gr-qc/9409001](https://arxiv.org/abs/gr-qc/9409001); Kuchař and Romano 1995, [arXiv:gr-qc/9501005](https://arxiv.org/abs/gr-qc/9501005); Markopoulou 1996, [arXiv:gr-qc/9601038](https://arxiv.org/abs/gr-qc/9601038) | Dust as time in full general relativity. The energy densities of the geometry commute, and moves of space carry them along. The second and third paper find such densities without dust. | **`Uneven` starts from the form of the constraints in the first paper** (its equations 4.6, 4.7, 6.12 and 6.20). It says that the states depend on the dust time at every place. It does not ask whether they come back or what questions tell. |
| Klauder 2020, [Consensus](https://consensus.app/papers/details/w:68c4c4b9-a6ff-466d-8c21-b2186f2e15d4/?utm_source=claude_desktop); Niedermaier and Sedighi Jafari 2026, [arXiv:2611.14644](https://arxiv.org/abs/2611.14644) (preprint) | Quantum gravity with places that do not act on each other, with all points of space, and quantities that commute with all its constraints. | The same setting as `Uneven`, without the question whether states come back. Only the abstracts were read. |
| Weidmann 1967, [DOI](https://doi.org/10.1090/s0002-9904-1967-11781-6); Krishna and Stollmann 2013, [Consensus](https://consensus.app/papers/details/w:eb71d08c-ebda-46db-ae25-9974e507ac46/?utm_source=claude_desktop) | The virial theorem: in a state with a sharp energy, the change of the energy under a stretch of space is zero on average. Families of energy operators that grow with a parameter have no sharp energies on the whole. | **The nearest mathematics for `Evened` and `Climb`.** `vanishes` is a virial theorem for states that only come back, with small moves of space in place of the stretch. |
| Tamura and Katsura 2017, [Consensus](https://consensus.app/papers/details/w:78ecf527-e5f8-4155-a390-aa6b9939effe/?utm_source=claude_desktop); Das and others 2025, [Consensus](https://consensus.app/papers/details/w:e436f415-c0d0-4241-8fb7-c187469b8c34/?utm_source=claude_desktop) | Quantum systems on a line or in more dimensions with an energy density that is weighted differently from place to place. If the weight falls to zero at one point in a suitable way, there are no states with a sharp energy other than the lowest (first paper). Horizons can appear (second paper). | There the geometry of space is fixed, and rates above zero everywhere can still bring everything back. Here the geometry is moved along with the rates, and this makes the difference. |
| von Neumann 1939, [On infinite direct products](http://www.numdam.org/item/CM_1939__6__1_0/) | The product of infinitely many spaces of states. | The space used for infinitely many places. |
| Higuchi and Wald 1994, [arXiv:gr-qc/9407038](https://arxiv.org/abs/gr-qc/9407038); Wald 1993, [arXiv:gr-qc/9305024](https://arxiv.org/abs/gr-qc/9305024) | A closed universe with the size as the time. The dynamics can depend on the slicing. | The time is chosen first there. |
| Kleinschmidt, Koehn and Nicolai 2009, [arXiv:0907.3048](https://arxiv.org/abs/0907.3048); Lo Franco and Montani 2025, [arXiv:2504.00774](https://arxiv.org/abs/2504.00774) (preprint) | Waves near the beginning of a Mixmaster universe. | They study solutions there. This page does not (see the warning above). |
| Ali, Hassan and Husain 2018, [arXiv:1807.03864](https://arxiv.org/abs/1807.03864) | A universe with dust and $\Lambda$ in the time of the dust is an oscillator, for $\Lambda>0$ an inverted one. | The simplest case of a universe with $\Lambda>0$ in the time of clocks that are carried along. |
| Chakraborty, Chakravarty, Godet, Paul and Raju 2023, [arXiv:2303.16315](https://arxiv.org/abs/2303.16315) | Solutions of the full constraints for a closed universe with $\Lambda>0$ at large volume. | **The nearest work for late times.** It has all points of space. It does not ask whether questions tell time. |
| Feinberg and Peleg 1995, [arXiv:hep-th/9503073](https://arxiv.org/abs/hep-th/9503073); Kamiński and Pawłowski 2009, [arXiv:0912.0162](https://arxiv.org/abs/0912.0162) | The constraint can have many energy operators. | The reason why the theorems here hold for each of them. |
| Gielen and Menéndez-Pidal 2020, [arXiv:2005.05357](https://arxiv.org/abs/2005.05357), and 2022, [DOI](https://doi.org/10.1088/1361-6382/ac504f) | Different clocks give different quantum theories of the same universe. | Agrees with the first limit. |
| Chou, Ita and Soo 2013, [DOI](https://doi.org/10.1088/0264-9381/30/6/065013), and 2014, [DOI](https://doi.org/10.1016/j.aop.2014.01.017); Klauder 1999, [DOI](https://doi.org/10.1063/1.533059) | Gravity written with the affine group, which is the group of a motion and its stretch. | The same group for another purpose. |
| Giulini and Marolf 1999, [arXiv:gr-qc/9902045](https://arxiv.org/abs/gr-qc/9902045); Louko and Molgado 2005, [arXiv:gr-qc/0404100](https://arxiv.org/abs/gr-qc/0404100) | How to impose constraints that do not commute, and the factor that this needs. The second paper has the group of a motion and its stretch in an example. | **The condition in `Zoom` is theirs.** They get lengths of solutions from a mean over the group, where this mean is finite. Here there is a space of solutions for every such pair of motions, and what questions tell in them. Both were read in parts. |
| Alonso-Monsalve 2025, [arXiv:2512.03030](https://arxiv.org/abs/2512.03030) (preprint) | A changed mean over the group for cases where the mean is infinite, with positive lengths, for gravity in two dimensions with $\Lambda>0$ and closed universes. | **The nearest work for `Lengths`**, where the mean can be infinite too. Another group and another way. Only the abstract was read. |
| Narnhofer 2006, [DOI](https://doi.org/10.1007/978-3-7643-7434-1_15); Ouseph, Furuya, Lashkari and others 2024, [DOI](https://doi.org/10.1007/jhep01(2024)112); Gesteau 2024, [DOI](https://doi.org/10.1103/physrevd.110.106005) | Motions that stretch others, chaos, and time at horizons. | The mathematics behind `Stretched` and `Horizon`. |
| Chataignier, Höhn, Lock and Mele 2026, [DOI](https://doi.org/10.1088/1367-2630/ae46d0) | What one can say relative to a clock that repeats: quantities that do not repeat with it have a value only within one cycle of the clock. | **The nearest work for the closed universe.** The clock is given there. Here no clock is given, and the length of time comes from the whole universe. |
| Kiefer 1988, [DOI](https://doi.org/10.1103/physrevd.38.1761); Kiefer and Zeh 1995, [DOI](https://doi.org/10.1103/physrevd.51.4145); Lemos 1996, [DOI](https://doi.org/10.1063/1.531443); Pedram 2008, [DOI](https://doi.org/10.1016/j.physletb.2008.11.045) | Closed universes with a field or with radiation, their waves and their oscillators. | Models like the one of `Lifetime` are studied there. |
| Kung 1995, [DOI](https://doi.org/10.1007/bf02105672); Jalalzadeh 2022, [DOI](https://doi.org/10.1016/j.physletb.2022.137285); Ayala Oña 2026, [DOI](https://doi.org/10.3390/psf2026014010) | A closed universe with light or matter has a solution only for certain energies. The energy of the empty waves of light, made finite. A choice of fields for which it stays finite. | The condition `fits` is of this known kind. Here the energy of the empty waves is any given number. |
| Kotowski and Oszmaniec 2026, [DOI](https://doi.org/10.1103/crwj-qfw5) | Limits on how long closed quantum systems take to come back. | Such limits also bound the time in universes that come back nearly. The rule in `Duration` is about an exact return. |
| Mozota Frauca 2026, [DOI](https://doi.org/10.1007/s10838-025-09754-4) | Whether quantum cosmology says how old the universe is. | A related question about the known approaches. |

No paper found says that almost every bare question tells time in the curved, filled or fermionic universes above, or that the length of the time that questions tell is the time until the whole universe is again what it was. No priority is claimed.

## What Lean does not cover

- That places stop acting on each other near a beginning of time or far apart. `Separated`, `Regions` and `Allplaces` start from places that do not.
- The step from general relativity to the constraints. They are written down as they stand in textbooks, in the variables named in the files.
- That the constraints at all points and the symmetries of space exist as operators in a full theory. `Everywhere` takes them as given.
- That general relativity with dust has the form that `Uneven` starts from. This is taken from the paper of Brown and Kuchař. That dust at every place gives the condition `all` in `dust` is by hand: if $G(z)>0$ everywhere, every nonzero state is changed by some rates near each place.
- The two examples in the section on uneven clocks.
- That the constraint of the flow has the factor $e^{lt/2}$. `Zoom` takes it from the theory of constraints. It is the factor of the mean over the group with the measure that stays the same when each motion is reversed.
- That the vacuum and the symmetries of special relativity exist for a theory with interactions. `Horizon` takes them as given and builds them for one particle.
- The number for the smallest mass, and the masses of the known particles.
- That the constraint of light and charged matter has the form with the numbers $E_b$ and $z_{cb}$, and that each sector leads to finitely many others if the states of motion of the matter are finitely many.
- The names: size, field, fermion, light, charge, life.

## Files

| File | Contents |
|---|---|
| [Escapes.lean](Escapes.lean), [Flight.lean](Flight.lean), [Tracks.lean](Tracks.lean) | One path of states that runs away is enough. Free flight and its error. Five audited declarations, three, two. |
| [Walls.lean](Walls.lean), [Origin.lean](Origin.lean), [Curved.lean](Curved.lean), [Bianchi.lean](Bianchi.lean) | Curved universes. Four, four, two, five. |
| [Generate.lean](Generate.lean), [Byparts.lean](Byparts.lean), [Solved.lean](Solved.lean), [Founded.lean](Founded.lean) | The energy operator exists, and so do states that never change. Seven, four, six, four. |
| [Concur.lean](Concur.lean), [Chance.lean](Chance.lean) | One time for many questions. Almost all questions. Five, five. |
| [Drift.lean](Drift.lean), [Hubble.lean](Hubble.lean), [Observed.lean](Observed.lean) | A positive cosmological constant, with clocks that are carried along. Four, two, two. |
| [Slowing.lean](Slowing.lean) | A flat universe without a cosmological constant. Six. |
| [Rescale.lean](Rescale.lean), [Tame.lean](Tame.lean), [Mass.lean](Mass.lean), [Heavy.lean](Heavy.lean), [Residue.lean](Residue.lean), [Extent.lean](Extent.lean), [Massive.lean](Massive.lean) | Heavy fields that come to rest in a growing universe. Three, two, four, two, three, four, four. |
| [Laden.lean](Laden.lean), [Contents.lean](Contents.lean) | Heavy fields that act on each other. Two, three. |
| [Fermions.lean](Fermions.lean), [Particles.lean](Particles.lean) | Fermions. Six, four. |
| [Eachplace.lean](Eachplace.lean), [Separated.lean](Separated.lean), [Regions.lean](Regions.lean), [Room.lean](Room.lean) | Every place with its own constraint. Five, eight, two, one. |
| [Everyplace.lean](Everyplace.lean), [Allplaces.lean](Allplaces.lean) | The same for infinitely many places. Ten, six. |
| [Stretched.lean](Stretched.lean), [Everywhere.lean](Everywhere.lean), [Horizon.lean](Horizon.lean) | Time from a stretch. One constraint at every point. The vacuum beside a horizon. Eight, nine, five. |
| [Zoom.lean](Zoom.lean), [Lengths.lean](Lengths.lean) | One constraint of the energy with a flow of space that does not commute with it, and the space of solutions. Nine, seven. |
| [Charts.lean](Charts.lean), [Bump.lean](Bump.lean), [Slides.lean](Slides.lean) | Smooth moves of a space of any shape, built from pushes in one chart. Five, two, two. |
| [Uneven.lean](Uneven.lean) | Clocks at different rates, for places that do not act on each other, and general relativity with dust. Nine. |
| [Genuine.lean](Genuine.lean) | Almost all questions without an unchanging state, and questions about the geometry at a time of the dust. Six. |
| [Hilbert.lean](Hilbert.lean), [Climb.lean](Climb.lean), [Neighbours.lean](Neighbours.lean), [Wherever.lean](Wherever.lean) | The same for places that act on each other, with energy that is nowhere negative. One, two, three, two. |
| [Evened.lean](Evened.lean) | The same with energies of any sign. What comes back has no energy on average. Six. |
| [Sectors.lean](Sectors.lean), [Coupled.lean](Coupled.lean) | Quantum fields with infinitely many waves, without and with an interaction. Four, six. |
| [Tunes.lean](Tunes.lean), [HowLong.lean](HowLong.lean), [Duration.lean](Duration.lean), [Gaps.lean](Gaps.lean) | How long there is time. One, eight, five, three. |
| [Spans.lean](Spans.lean), [Packets.lean](Packets.lean), [Lifetime.lean](Lifetime.lean), [Shining.lean](Shining.lean) | The closed universe of light. Three, three, seven, seven. |
