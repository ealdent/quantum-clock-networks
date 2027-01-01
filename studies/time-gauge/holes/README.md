# Does a black hole bring its own time?

30 December 2026 · Research notes · Unreviewed, with Lean checks

**A black hole with two sides does. Its state does not change if time runs forwards on one side and backwards on the other, and it still contains a row of moments with a law. The state itself supplies the energy that drives them, and three natural demands leave no other. This own time is the time of the outside, multiplied by the temperature. The number of completely different moments is finite, and it is at most the exponential of the entropy. One side alone does not show this time. A black hole with one side, which is what a star leaves behind, contains a time together with its radiation, as long as it has more states than the radiation. After that the own time of the radiation runs backwards. An evaporating black hole is also a clock itself, for its whole life, if its quanta come out as the literature describes. What has come out shows the outside time, with an error that shrinks like one over the square root of the entropy. Inside a black hole the size of the sphere is a clock without any error, for every content whose energy depends only on this size. For every other content it is a clock with a small error, and a body at rest inside then shows the proper time of relativity. Every state without time answers questions about the content like a mixture of black holes, each with its own time, as far as it holds quick waves at the first size of the sphere. A clock inside is a record of the black hole it is in. With a good one no question about the sizes of space and the other contents shows that the state is a sum. No clock made of matter or light can be without error.**

- **What is used for two sides.** That a black hole has a finite number of states with different energies, and that the two sides are joined in the state that belongs to its temperature. Both are widely held and not proved for real black holes.
- **What is used for one side.** That hole and radiation have one state with one total energy, that the number of states of the hole is the exponential of its entropy, and that all states with the right energy have the same chance.
- **What is used for the hole as a clock.** That the quanta come out by chance, that the chances of the next one depend only on the hole as it is then, that the hole loses energy on average as Hawking's law says, and that each quantum takes about the energy that belongs to the temperature. This is how the literature describes the radiation.
- **What is used for the inside.** That gravity there has only two sizes, and the equation without time that relativity and quantum theory give for them in the simplest order.
- **More general.** The own time belongs to every pair of parts that are entangled, whether they have to do with gravity or not. It stands still only if all weights are equal.
- **Smooth spacetime.** If one treats spacetime as smooth, there are as many moments as one likes. The limit comes from the finite number of states.

See [Limits](#limits). The whole answer is on the page [Does time emerge from quantum clocks?](../VERDICT.md)

Part of [Which part of a quantum clock fixes the history?](../README.md)

## The setting

A pair of parts has a state $\Psi=\sum_k\sqrt{p_k}\,|k\rangle|k\rangle$. Every state of two parts can be written in this form. The numbers $p_k$ are the weights, and they add up to one.

The black hole has two outsides, a left and a right one, which are joined behind the horizon. Each side has the energies $E_k$. The state is a pair with the weights $p_k=e^{-\beta E_k}/Z(\beta)$, where $1/\beta$ is the temperature and $Z(\beta)=\sum_ke^{-\beta E_k}$. This is the usual state of a black hole with two sides (Israel 1976, Maldacena 2003).

## The results

### Every pair brings a time along

> **No energy is put in.** Let the left part move with the energy $-\ln p_k$ and the right part with the opposite one. Then the pair does not change ([Ownclock](Ownclock.lean) `unchanging`). So every state of two parts is an unchanging universe for an energy that it brings along.

> **When something moves.** The left part really moves relative to the right one exactly if the weights are not all equal (`moves`). The speed is the spread of the logarithms of the weights: after the time $t$, the state still has at least $1-\frac{t^2}2\sum_kp_k(\ln p_k-m)^2$ in common with itself (`pace`).

> **Any other time must respect the weights.** Let the two parts move in any way that leaves the pair unchanged. Then the movement of the left part never connects states with different weights (`respects`). So many energies are possible for one state: each state $k$ of the left part may have any energy, if the right part has the opposite one (`others`). If all weights are equal, every movement at all can be undone by the other part (`open_`). Such a state prefers no movement.

> **There is only one natural rule.** Suppose a rule turns the weight of a state into an energy. A smaller weight never gets a lower energy, and the energies of independent parts add up. Then the energy is $-T\ln p$ with one number $T\ge0$ ([Rulebook](Rulebook.lean) `only`). If $T>0$, the weights are those of heat at the temperature $T$ (`heat`).

### The black hole

> **It never changes as a whole.** If time runs forwards on the left and backwards on the right, the state stays exactly the same ([Twins](Twins.lean) `unchanging`).

> **Its own time is the time of the outside.** The movement that the pair brings along is the one by the energies $E_k$, up to a number. The own time is the outside time divided by $\beta$ (`own_time`).

> **It has many moments.** Two moments at a distance $t$ have $|Z(\beta+it)/Z(\beta)|^2$ in common (`overlap`). If all energies are different, then for every $K$ there are $K$ moments of which any two have at most about $(K-1)Z(2\beta)/Z(\beta)^2$ in common (`has`).

> **But not endlessly many.** There are at most $Z(\beta)^2/Z(2\beta)$ moments that are completely different (`moments`). No measurement on both sides finds the right one of more than $\dfrac{Z(\beta/2)^2}{s\,Z(\beta)}$ moments with a chance of at least $s$ (`told`). These numbers are exponentials of entropies of the black hole.

> **One side alone does not show this time.** Every question about one side has the same answer at every moment (`one_side`). This time is in the relation of the two sides. Clocks inside one side could still have a time among themselves, but in thermal equilibrium a crowd of them has none ([Thermal](../accord/Thermal.lean) `none`).

> **It has a middle and two directions.** Every question about both sides that has real numbers in the states of sharp energy has the same answer at the time $t$ before the middle and at the time $t$ after it (`mirror`). In the literature the inside of the black hole grows in both directions from the middle.

### Smooth spacetime

> **As many moments as one likes.** For the simplest theory of gravity, with two dimensions, the literature has $Z(\beta)=C\beta^{-3/2}e^{a/\beta}$ if spacetime is treated as smooth. Then what two moments have in common goes to zero with their distance ([Disk](Disk.lean) `is_common`, `fades`). So there is an endless row of moments (`unlimited`).

### Black holes with one side

A real black hole has one outside. It is a pair together with what it has radiated. The energy of the hole and the energy of the radiation add up to one fixed total energy $M$.

> **The pair never changes as a whole, and it contains a time.** This needs only the fixed total energy ([Shell](Shell.lean) `rest`). The radiation moves relative to the hole exactly if two different energies of the radiation occur in the state (`still`). The radiation alone shows nothing of it (`blind`).

> **The own time of the radiation is the outside time multiplied by Hawking's temperature.** Let all pairs of states with the total energy $M$ have the same chance, with any signs. For almost all choices of the signs the own movement of the radiation is the outside time multiplied by $1/(8\pi GM)$, with an error that is computed ([Radiates](Radiates.lean) `hole`). It is small as long as the hole has more states than the radiation, and the radiation has little energy compared with $M$. The two sides are not needed for this, and that the radiation is in the state of a temperature is not assumed. It comes out.

> **The temperature is the one at each stage.** The own time compares two energies of the radiation at the temperature that the hole has in between (`stage`). A black hole is never exactly in the state of one temperature (`never`).

> **After half of the entropy is gone the own time runs backwards.** Once the radiation has more states than the hole, a higher energy of the radiation means a lower own energy ([Halfway](Halfway.lean) `whole`, `turned`). When the hole is gone, there is no time between the two parts any more (`gone`). A time must then be looked for inside the radiation.

> **The quanta that come out are records in an order.** An unchanging state can contain the whole evaporation, and the quanta outside say which stage is earlier ([Outflow](Outflow.lean) `row`). Their number is of the order of the entropy that is lost (`records`). The own time that passes during the evaporation is the entropy that the hole loses, times a constant (`clock`, `life`).

> **For a hole that radiates into empty space there is a correction.** The barrier around the hole holds back part of the radiation. The own energy of a quantum is then its energy divided by the temperature plus a term between zero and $-\ln\Gamma$, where $\Gamma$ is the chance to get out (`barrier`).

[Worked](Worked.lean) has one example that meets all conditions at once. In it the turn comes when 29 percent of the energy has been radiated (`evaporation`).

### The hole itself is a clock

So far the time was in the relation between the hole and its radiation. Now what has come out is read as the hand of a clock, and this hand is put into the theorems for [real clocks](../ours/README.md). Only the outside is read. No second side is used, and nothing is said about the inside of the hole.

> **A hole with random emission shows the time.** Let what is expected outside grow at least at the rate $r$, and let the reading scatter around it by a mean square of at most $v$. Then the hand made from the reading points at the angle $\omega t$ up to $|\omega|\sqrt v/r$ ([Emission](Emission.lean) `Steady.shows`).

> **This holds for the whole life, although every quantum changes the hole.** A hole sends out $N$ quanta at random, and each takes the same share of its entropy. Each one makes the hole smaller and hotter, and the next one comes sooner on average. Read the life that remains on average. Its scatter is computed and not assumed ([Remaining](Remaining.lean) `Life.scatter`). The hand that goes round once in the average life then has an error of at most $8/\sqrt N$ at every time, up to the end (`hole`). The number of quanta is about the entropy of the hole divided by a small number.

> **Quanta with random energies.** Only what is usually said about Hawking's radiation is used: on average the hole loses the energy $k/E^2$ in a unit of time, and the quanta have random energies of about the temperature. The cube of the energy that is left then shows the time for the whole life. If the mean square of the energy of a quantum is $y$ times the temperature times its mean, the error of the hand is at most $2\pi\sqrt{9y/2S}$, where $S$ is the entropy at the beginning ([Hawking](Hawking.lean) `Hole.time`, `entropy`). For the light of a black body $y$ is about 3.8, and the error is at most about $26/\sqrt S$. The small errors in the average law add up during the life, but the hole can lose no more energy than it has, and this keeps their sum small. The very end of the hole, where nobody knows the laws, may be left out. It adds only a small known term.

> **It holds for any table of chances.** The states of the hole may contain its energy, spin and charge, and a list of everything that has come out. If a single quantum never takes more than the time $s$ from the average life $T$ that remains, and never adds to it, the error is at most $2\pi\sqrt{s/T}$ (`steps`, `error`). For every such table there is one pure state of hole and radiation with exactly these chances (`pure`, `possible`).

> **The hand is one fixed thing.** The time is not used to say what the hand is. If what is outside is read in the same way at all times, the hand is the same operator during the whole life ([Itself](Itself.lean) `fixed`). So the main result for [our universe](../ours/README.md) holds with the hole as the only clock: leave out the time, and what remains does not change and is divided into moments by the hole.

> **The same with one pure state.** If $8(K-1)<\sqrt N$, there is a universe without outside time in which nothing changes. Its state is an equal sum of $K$ moments that can be told apart perfectly and that are made from the hand of the hole alone. Each moves exactly to the next (`hole`, and in general [Itself](Itself.lean) `alone`).

> **It agrees with other clocks.** In the moments that other good clocks make, the hand of the hole shows the right moment up to its own error and the small errors of the others (`joins`).

> **Better than one over the square root is not possible for independent quanta.** Any hand that is made from what is outside then has at least the error $\frac3{4\sqrt N}$ at one of two nearby times ([Sharpest](Sharpest.lean) `limit`). For such quanta the hand used here has at most the error $\pi/\sqrt N$, so no hand is more than about four times better. So the limit comes from the chance in the emission. The energy of the hole alone would allow many more moments ([Shell](Shell.lean) `most`).

> **Order and law hold for the same moments.** The moments of the hole follow each other by an exact law. If two of them are at least $2w$ apart, and at least $w$ away from both ends, then more is outside in the later one, except for a small chance that is computed ([Fuller](Fuller.lean) `both`). So the law runs in the direction in which the radiation grows.

> **The own time of any pair is stable.** If the weights of a state are close to known ones, its own movement is close to the known one, with an exact bound ([Nearly](Nearly.lean) `nearly`).

### Inside, the size of the sphere is an exact clock

Behind the horizon of a black hole without rotation, space is a tube. Its cross-section is a sphere with the radius $b$, and lengths along the tube are multiplied by $a$. The sphere shrinks, and it has to. So its size is a natural clock. Put $c=a^2b$. In the pace in which the sphere shrinks evenly, the energy of this space is

$$-\frac{p_b\,p_c}\kappa-\kappa$$

where $\kappa$ is the length of the tube divided by $2G$. This energy has no lowest value, because the energy of space can be negative. The two variables and this energy are known ([arXiv:1803.05015](https://arxiv.org/abs/1803.05015)). With a charge, whose energy is $\kappa q^2/b^2$, the known inside $a^2=\frac{2m}b-1-\frac{q^2}{b^2}$ comes out if the whole energy is zero ([Insidehole](Insidehole.lean) `classical`).

Now let the inside have a quantum content with any states and the energy $h(b)$. The energy may depend on the size of the sphere, but not on $a$. This is so for things that are spread evenly along the tube and have a fixed energy for each length: electric and magnetic fields along the tube, strings along it, the energy of empty space. The theorems allow levels that pass into each other. They ask for an energy that is continuous in $b$ on the whole line. An energy like $\kappa q^2/b^2$ meets this after it is changed outside of the sizes that are looked at. The equation without time is then

$$\partial_b\,\partial_c\,\Psi=\kappa\,\bigl(\kappa-h(b)\bigr)\,\Psi$$

> **The size of the sphere is a time for every content whose energy does not depend on $a$, without any error.** Take *any* solution that fades for very large $c$ of both signs. Ask for the size $b$ of the sphere and for the momentum $k\ne0$ that belongs to $c$. For each $k$ the content has exactly one story, and the size $b$ leaves it exactly in the state that this story has at $b$. The story follows Schrödinger's equation in $b$, with a law that does not depend on the state. Nothing has to be large or weak for this (`moves`, `story`, `one_law_inside`, `from_size`). For each $k$ this is the equation itself after a Fourier transform in $c$. The proof shows that this step is allowed for every solution that fades.

> **It is the time in which the content changes by itself.** For $k=\kappa$ the law is Schrödinger's equation with the energy $h$ of the content, while the sphere shrinks evenly (`falls`).

This even pace is not the proper time. In one unit of it the proper time goes on by $1/a$. But the proper energy is $a\,h$, so the product is the same, and the content goes on as it does in its proper time. Every other $k>0$ is the same black hole with another unit of length along the tube. A negative $k$ belongs to a sphere that grows.

> **Such states exist.** Let the content have finitely many fixed levels, whose energies may depend on the size of the sphere. Then there are solutions that fade. Every part with $k>0$ is there, at every size of the sphere. If two levels have different energies at some size, the content is in another state at every other size near it ([Holepacket](Holepacket.lean) `there_are`, `not_empty`, `changes`, `two_levels`).

> **No time is preferred.** For every weight of the momenta $k$, all sizes of the sphere have the same weight in the state (`same_weight`).

> **The content has a last state.** If its energy stays finite where the sphere has the size zero, the content goes to one definite state there. This state still contains everything: all earlier ones can be computed from it (`last`). This leaves out electric and magnetic fields along the tube, whose energy grows without limit there. That nothing stops at the centre in these variables is known for the empty inside ([arXiv:1803.05015](https://arxiv.org/abs/1803.05015)).

**Why it is exact.** The equation is of first order in the momentum of $b$. In a universe with only one size the momentum appears squared, and then the size is a clock only approximately ([light](../light/README.md)). Here the two sizes together give one product $p_b\,p_c$. For a fixed $k$ this is a clock energy that takes all values, positive and negative.

> **A clock of matter or light is never exact.** Let the energy of a clock have a lowest value, as for all matter and light. If a mark is surely not shown during some interval of time, however short, then it is not shown at any time. So there is no state in which one mark is sure for a while and later another one that excludes it ([Neverexact](Neverexact.lean) `never_seen`, `never_exact`, `no_marks`). That an energy with a lowest value meets the condition of these theorems is proved for energies with levels (`has_floor`).

This second statement is known in several forms. It explains why the clocks of light in this study always have an error, and why it can be small but not zero.

The script solves the equation without time on a grid, for a content with two levels, without using the theorem ([inside.py](inside.py)). Only the state at the first size is put in. The last column is the classical inside.

| Size of the sphere | Chance of the second level, from the state without time | From Schrödinger's equation | Mean of $c$ | $2m-b$ |
|---|---|---|---|---|
| 1.325 | 0.78943 | 0.78943 | 0.676 | 0.675 |
| 1.050 | 0.61909 | 0.61909 | 0.953 | 0.950 |
| 0.775 | 0.06284 | 0.06284 | 1.230 | 1.225 |
| 0.500 | 0.83209 | 0.83209 | 1.504 | 1.500 |

The largest error is $9\cdot10^{-5}$ of the length of the state. It falls by a factor of 16 if the grid is twice as fine, so it comes from the grid.

**What this does not show.**

- **Space has only two sizes.** Waves of gravity and a rotation are left out. Near the centre of a real black hole they are expected to matter most.
- **Energies that depend on $a$ are not included.** Particles at rest and light that moves are of this kind. For them the clock has an error. This is the next section.
- **The known contents of this kind change little.** An energy that does not depend on $a$ means a pressure along the tube that is minus the density of the energy. Fields along the tube, strings along it and the energy of empty space keep their levels, so only the phases between the levels change. For levels that pass into each other, as in the script, Lean has the law but not that a fading solution exists.
- **The momentum $k$ is part of the question.** Without it the stories for different $k$ are mixed. They differ only in the pace, by the factor $\kappa/k$.
- **$c$ can be negative.** This is the space outside of the horizon. There $b$ is a radius and not a time. The equation does not separate the two.
- **An exact clock can be described away.** For a clock with exact marks one can choose a description in which the content stands still (the frame that freezes an ideal clock, [overview](../README.md)). What is exact here is the law for a fixed description, in which the content is what it is at each size.
- **The order of the factors is a choice.** With the usual rule, the wave operator for the two sizes, every pace gives the same equation. Other rules add terms that are smaller by a factor of about $1/\kappa$.

### Inside, every content follows Schrödinger's equation, and a body at rest shows the proper time

A body at rest in the tube has an inner energy $H$. In the pace in which the sphere shrinks evenly this counts as $H/a=H\sqrt{b/c}$. So the energy depends on both sizes of space, and the exact argument fails. Let $s=r-b$ be how far the sphere has shrunk from a first size $r$. For a content with any energy $h(s,c)$ the equation without time is

$$\partial_s\,\partial_c\,\Psi=-\kappa\,\bigl(\kappa-h(s,c)\bigr)\,\Psi$$

The known black holes are the paths $c=n+s$ with the mass $2m=r+n$. Let $\varphi(s,c)$ be the state that Schrödinger's equation gives for the content in the black hole that passes through the sizes $s$ and $c$.

> **Every content has a time inside.** Let the energy of the content be bounded for each pair of sizes, with two continuous slopes in $c$. It may have any levels that pass into each other. Take any smooth family of starting states, one for each mass. Then for every large $\kappa$ there is a solution $\Psi$ of the equation without time in which the sizes $s$ and $c$ leave the content in the state $\varphi(s,c)$. The mean square of the error over the sizes is at most $C/\kappa^2$, and $C$ does not depend on $\kappa$. The same holds at every single size of the sphere, if $\partial_c\Psi$ is used in place of $\Psi$ ([Timeinside](Timeinside.lean) `Within.time`).

> **A body at rest shows the proper time of relativity.** Let the content be a body at rest with the inner energy $H$, for example an atom or a clock. Left alone for the time $t$ it goes from $\xi$ to $y(t)$. Then, for the black holes whose path begins at the first size, the sizes of space leave it in the state $y(\tau)$, with
> $$\tau=\int_b^r\frac{db'}{\sqrt{\frac{2m}{b'}-1}},\qquad 2m=b+c$$
> This is the proper time that relativity gives for a body at rest inside a black hole with the mass $m$ ([Bodyinside](Bodyinside.lean) `shows_proper_time`, `known`). The proper time enters only through the energy $H/a$, which relativity gives. What the theorem adds is that the state without time follows the story of this energy. The sphere may shrink to the size zero. The first size lies behind the horizon.

> **The bound has no large exponential.** It is written out ([Anyinside](Anyinside.lean) `in_mean`, `at_each_size`, `size`). The energy appears in an exponent only as its slope divided by $\kappa-M$, where $M$ is its largest value. This is possible because the energy is self-adjoint, so the large terms cancel (`energy`).

The solution exists and is fixed by its values on two edges ([Twoedges](Twoedges.lean) `exactly_one`, `only_one`), and the stories are smooth in the mass ([Smoothstory](Smoothstory.lean) `there_is`).

A script solves the equation without time for a body with two levels that pass into each other. It uses Schrödinger's equation only on the two edges ([body.py](body.py)). The black hole has $2m=1.5$, $r=1$ and $\kappa=400$.

| Size of the sphere | Proper time of relativity | Chance of the second level, from the state without time | From the proper time |
|---|---|---|---|
| 0.70 | 0.3461 | 0.5795 | 0.5796 |
| 0.40 | 0.5752 | 0.9824 | 0.9825 |
| 0.10 | 0.7083 | 0.9606 | 0.9606 |

The error of the state is 0.059 for $\kappa=50$, 0.031 for 100, 0.016 for 200 and 0.008 for 400. So it falls like $1/\kappa$, as in the theorem. A grid that is twice as fine gives the same.

#### In every state, not only in chosen ones

The states above were built from the stories. Their values on the edges were chosen with the solution in hand, so one can say that the time was put in. The next theorem answers a part of this. Here the state is *any* solution of the equation without time, and nothing is asked of its edges. What remains is that the story is a part of the question. The sections after this one take the stories from the state.

Take a known black hole in which the sphere shrinks, with the momentum $\kappa/q$ that belongs to $c$. The number $q$ is the unit of length along the tube. Let $\varphi$ be the story of the content in it. At each size $s$ of the sphere ask one question: are the sizes of space in the wave of this black hole, and is the content at the place of the story that belongs to $s$? The amplitude for yes is

$$A(s)=\int\bigl\langle e^{i\kappa(c/q+qs)}\varphi(s,c),\,\Psi(s,c)\bigr\rangle\,dc$$

> **In every state each wave with a sharp unit $q$ carries the content along its own story.** For every solution $\Psi$ of the equation without time, every $q\ne0$ and every story that stays away from the edges, $A(s)$ is the same at every size of the sphere, up to an error of at most $CB/\kappa$. Here $B$ is the largest length of $\Psi$, and $C$ depends neither on $\kappa$ nor on $\Psi$. For $q>0$ and a body at rest the story is what the body does in the proper time of relativity, for the black hole with $2m=r+n/q^2$ ([Everyinside](Everyinside.lean) `kept`, `every`, `every_shows_proper_time`).

So the part of the state that lies along the story is the same at every size of the sphere. What else the state contains at those sizes can change, because new waves can enter through the edge $c=c_0$. The state stays in the story only if its values on that edge are also those of the story (`Anyinside.shows`). At the same sizes of space, different $q$ show different times. The state fixes only how much of each it contains.

For these contents the theorem does not prefer the sphere as the clock. It holds as well if $c$ labels the moments and the amplitude is taken over $s$, for solutions that can also be written with the slope in $s$ first ([Otherclock](Otherclock.lean) `kept_other`).

The script also solves the equation for one level of the body, with edges that contain waves with the three units $q$ asked for below, among others, and that do not fit each other. It gives the size of $A$ at four sizes of the sphere for $\kappa=200$. The last column asks for the story of a body with no energy, for comparison.

| Unit of length $q$ | $b=1$ | $0.7$ | $0.4$ | $0.1$ | Largest change of $A$ | The same for a body with no energy |
|---|---|---|---|---|---|---|
| 1.0 | 0.1858 | 0.1848 | 0.1838 | 0.1831 | 0.0030 | 0.257 |
| 0.7 | 0.1901 | 0.1901 | 0.1904 | 0.1908 | 0.0031 | 0.187 |
| $-0.8$ | 0.0336 | 0.0342 | 0.0347 | 0.0353 | 0.0017 | 0.037 |

For $\kappa=50$ the largest changes are 0.034, 0.012 and 0.006. For edges without quick waves $A$ is almost zero, and the theorem says nothing about such a state.

#### One state contains many black holes

An independent check raised the objection that the time above comes from the question and not from the state: the one who asks brings the wave and the story. So now the stories are read off from the state, and the questions are about the content alone.

Let the values of the state on the two near edges be a sum of quick waves with finitely many different units $q_1,\dots,q_k$ along the tube:

$$\Psi=\sum_i e^{i\kappa(c/q_i+q_is)}\,\xi_i(c-q_i^2s)\qquad\text{on the edges}$$

The units and the states $\xi_i(n)$ of the content are free. The number $n$ tells which black hole it is, by $2m=r+n/q_i^2$. So one state contains a whole family of black holes with different masses for each $i$. Each $\xi_i$ begins a story $\varphi_i$ that follows Schrödinger's equation, in each black hole from the place where its path enters the rectangle of sizes.

> **A state whose edges are a sum of quick waves is, for coarse questions, a mixture of black holes.** In the whole rectangle of sizes the state is the sum of the waves of these stories, with a mean square error of at most $C/\kappa^2$. Ask any question $A$ about the content, together with one range for each of the two sizes of space. Call both ranges together $S$. They stay the same while $\kappa$ grows. Then
> $$\int_S\langle\Psi,A\Psi\rangle=\sum_i\int_S\langle\varphi_i,A\varphi_i\rangle+\text{error},\qquad|\text{error}|\le\frac{C\,\lVert A\rVert}\kappa$$
> Such states exist for every $\kappa$ ([Mixedinside](Mixedinside.lean) `inside`).

So these questions are answered as if there were one of these black holes, with a weight for each, and as if the content in it had gone on by Schrödinger's equation. The weight is the square of the amplitude over the two sizes. The waves of different black holes turn against each other, and this averages out ([Mixedanswers](Mixedanswers.lean) `apart`). It is an average and not more: the state is still a sum, and very fine questions about the sizes of space show it. The section on the clock as a record says when they do. For given units the states fix the stories for large $\kappa$: two families of stories that are both close to the same states for arbitrarily large $\kappa$ are equal (`only_these`). At one fixed $\kappa$ a wave can be written with another unit and another amplitude. If the edges are such a sum only up to an error $\varepsilon$, the two errors become $C(\varepsilon^2+1/\kappa^2)$ and $C\lVert A\rVert(\varepsilon+1/\kappa)$ ([Mixedholes](Mixedholes.lean) `mixture`, [Mixedanswers](Mixedanswers.lean) `answers`). The chances for given ranges of the sizes follow (`given_sizes`).

For a body at rest each story is the proper time of its own black hole. This holds also if the space is filled with matter at rest that bends it:

> **Each space in the state has the time of relativity.** For every such question about the body the answer is the sum over the waves $i$ and the masses $n$, in which the body is in the state that it reaches in the proper time since the sphere had its largest size, in the space with the unit $q_i$ and the mass $n$ that goes through these sizes ([Mixeddust](Mixeddust.lean) `mixed_clocks`).

The whole state has no single time. At the same sizes of space the body has another age in each of the waves.

The script [mixed.py](mixed.py) solves the equation for a body with two levels and edges with the two units $q=1$ and $q=1.6$. It asks for the chance of the second level, given ranges of the sizes. For $\kappa=200$:

| Size of the sphere | $c$ | State without time | Mixture of both | Only the black holes with $q=1$ | Only those with $q=1.6$ |
|---|---|---|---|---|---|
| 0.70 to 0.85 | 0.9 to 1.5 | 0.3543 | 0.3550 | 0.2506 | 0.5823 |
| 0.40 to 0.55 | 0.9 to 1.5 | 0.8315 | 0.8322 | 0.8457 | 0.7807 |
| 0.15 to 0.30 | 1.2 to 1.9 | 0.8564 | 0.8566 | 0.9602 | 0.5701 |
| 0.65 to 0.80 | 0.5 to 1.0 | 0.6191 | 0.6192 | 0.5397 | 0.9237 |

The largest difference between the state and the mixture is 0.061 for $\kappa=25$, 0.0084 for 50, 0.0015 for 100 and 0.0007 for 200.

What this leaves open: there are finitely many units, they and the $\xi_i$ stay the same while $\kappa$ grows, and so do the ranges of the sizes. An independent check named the two weak points. The edges were chosen as quick waves, so the black holes were put in. And only coarse questions are answered as in a mixture. The next two sections are about these two points.

#### Every state, asked only for the sizes of space

Now $\Psi$ is *any* solution of the equation without time. Nothing is asked of its edges, and no story is brought along. At one size of the sphere one asks only for the other size $c$ of space, and for the momentum that belongs to it. Quantum theory does not allow both to be sharp, so $c$ is seen through a window of a width $\delta$. The possible momenta are then $\kappa/q=\pi k/(2\delta)$ for the whole numbers $k$. These are the answers of one question, and their chances add up to what the window sees of the state ([Alltones](Alltones.lean) `all_tones`, [Askedall](Askedall.lean) `all_at_place`).

The answer names one black hole. Place and unit $q$ fix the path $c=n+q^2s$ and the mass $2m=r+n/q^2$. And it leaves the content in one state $\chi_k(n,s)$.

> **What is left follows Schrödinger's equation.** For every state without time and for each answer, the content that is left at the size $r-s$ of the sphere is the one that the same answer leaves at the first size, moved on by Schrödinger's equation in the black hole that the answer names. The errors of all answers with $|q|\le Q$ together, each with the weight of its answer, are at most
> $$C\,N\Bigl(\delta^2+\frac1{(\kappa\delta^2)^2}\Bigr)$$
> Here $N$ is the largest weight of the state at one size of the sphere. $C$ depends on the content, on $Q$ and on the ranges, and not on $\kappa$, $\delta$ or the state. For $\delta=\kappa^{-1/3}$ this falls like $\kappa^{-2/3}$ ([Askedsizes](Askedsizes.lean) `one`, [Askedevery](Askedevery.lean) `every_state`, [Askedhole](Askedhole.lean) `every_answer`).

> **In every state without time, what the first size of the sphere shows as quick waves is a mixture of black holes, for a question about the content and for sizes of space seen through a window.** The chance that the answer to a question $B$ about the content is yes is the sum over the black holes. In each of them the content begins with what the answer leaves at the first size and follows Schrödinger's equation. The error is at most $\lVert B\rVert^2$ times $C\,N\,(\delta+1/(\kappa\delta^2))$ plus the chance of the answers that are left out ([Askedyes](Askedyes.lean) `every_question`).

> **In each of these black holes a body ages by the proper time of relativity** ([Askedbody](Askedbody.lean) `every_body`).

So the black holes need not be put into the state. What is used is the equation without time, the energy of the content, and a question about the sizes of space that is not too sharp. Two kinds of answers are left out. The first ones are those with $|q|>Q$. Most of them are black holes of the same family with a larger unit, and the content ages in them in the same way. They are left out because the bound grows quickly with $Q$. Only the answer with the momentum zero belongs to no black hole. The second kind is what comes in later through the edge of the smallest $c$.

**This can be much.** The theorem does not say that a state has quick waves at the first size. A review made states whose edges have none. Then 98 to 100 percent of what the window sees is left out, and the theorem says nothing about them. It also found that the difference of state and mixture stays at 0.03 to 0.06 if a wave with $q=1.82$ is added to the state below, because this wave is left out. For a universe with only one size there is no such gap ([cosmos](../cosmos/README.md)).

The script [asked.py](asked.py) takes a state that is made by hand. Its quick waves have units up to $Q$. Its first edge has a wave whose momentum changes from place to place, a second wave in the other direction and some slow waves, and the second edge does not fit the first one. It asks for the chance of the second level of a body that begins mostly in the first one. All answers with $|q|\le1.25$ are taken. The table shows the true errors. The proved bound falls only like $\kappa^{-1/3}$ for the mixture.

| $\kappa$ | Width of the window | Error of all answers together | Chance of the answers left out | Second level, from the state without time | From the mixture | If the body did not age |
|---|---|---|---|---|---|---|
| 50 | 0.353 | 0.122 | 0.017 | 0.7516 | 0.7392 | 0.0701 |
| 100 | 0.280 | 0.067 | 0.006 | 0.7513 | 0.7470 | 0.0710 |
| 200 | 0.222 | 0.048 | 0.0002 | 0.7513 | 0.7516 | 0.0715 |
| 400 | 0.176 | 0.030 | 0.0001 | 0.7512 | 0.7514 | 0.0716 |

The third column falls by a factor of 4.1 while $\kappa$ grows by 8. The factor $8^{2/3}$ of the theorem is 4.

#### A clock inside is a record of the black hole

The state is a sum of black holes and not a list of them. Does this ever show? The state here is again a sum of finitely many quick waves with positive units, and the questions may now be as fine as one likes. Take at each pair of sizes the difference between the answer of the state and the one of the mixture, without its sign, and add it up over all sizes. This number bounds the difference for every question about the sizes of space together with a question $A$ about the content: for every range, every weight and every set, also for one made of very many narrow strips. It bounds chances. If one first asks for a set that is itself very rare, and then for the chance within this set, the bound has to be divided by the chance of the set.

> **The sum shows only as far as the contents have something in common.** This number is at most $C\lVert A\rVert/\kappa$ plus the sum of $\int|\langle\varphi_i,A\varphi_j\rangle|$ over each two different black holes ([Finely](Finely.lean) `finely`).

> **And as far as they do, it shows.** For two black holes the number for the sizes of space alone is at least $\frac1G\int|\langle\varphi_0,\varphi_1\rangle|^2-C/\kappa$, where $G$ is the largest value of $|\langle\varphi_0,\varphi_1\rangle|$ ([Sumshows](Sumshows.lean) `sum_shows`). So without anything inside that tells the black holes apart, it does not go away, however large $\kappa$ is.

A clock tells them apart. The same two sizes of space belong to one black hole for each unit $q$, and the proper time since the first size is different in each of them: it is longer for the smaller mass ([Clockages](Clockages.lean) `ages_differ`). A clock that is carried along therefore has different readings. States of a good clock with different readings are at right angles, up to a small rest ([Clockbeside](Clockbeside.lean) `good_clock`).

> **With a good clock inside no such question shows the sum at later sizes.** Let the content be a body with any energy $H$ and a clock beside it with $d$ evenly spaced levels, which does not act on the body. At the first size of the sphere the clocks show the same in every black hole, so they have no record yet. Take the number for the sizes from any $s_0>0$ on. For every $\varepsilon>0$ there is a clock so good, and then a $\kappa_0$ so large, that for all $\kappa\ge\kappa_0$ it is at most $\varepsilon$, for every question $B$ about the body with $\lVert B\rVert\le1$. In each black hole of the mixture the body has the age that relativity gives ([Clockapart](Clockapart.lean) `no_sum_shows`).

So the black holes come apart because something in them keeps time. The script [record.py](record.py) solves the equation for two black holes in one state and asks only for the sizes of space. The strips in the last two columns are all the sizes at which both waves have the same sign.

| Levels of the clock | $\kappa$ | Difference of state and mixture, as a part of the whole | Chance of the strips, state | Chance of the strips, mixture |
|---|---|---|---|---|
| no clock | 50 | 0.628 | 0.794 | 0.490 |
| no clock | 200 | 0.632 | 0.816 | 0.500 |
| 2 | 200 | 0.463 | 0.670 | 0.500 |
| 4 | 200 | 0.177 | 0.502 | 0.500 |
| 8 | 200 | 0.104 | 0.480 | 0.500 |

Three limits belong to this. The clock must not be asked: a question to the clock and to the sizes together can still show the sum. Questions about the momenta of the sizes are not covered, because they compare the state at two different sizes. And the clock must be light against $\kappa$. The better the clock, the larger $\kappa$ has to be, because its energy must not change the black hole. With eight levels and $\kappa=100$ the difference is already 0.157 and not 0.104. How good the clock has to be depends on $s_0$: the closer to the first size, the better. That a clock on two ways at once is a record of its way is known for bodies in the field of the earth. Here it is proved for the black holes in one state without time.

#### A moving clock falls behind

Now the body moves along the tube with the momentum $P$, and it has inner levels with the masses $M_j$. Relativity gives it the energy $\sqrt{M_j^2+P^2/a^2}$. The clock shows the phase between two levels, divided by the difference of their masses.

> **The moving clock shows its own proper time.** In the states without time that were built from the stories it goes on by a rate that lies between $\sqrt{1-v^2}/a$ for the one mass and for the other, where $v$ is its speed. A clock at rest goes on by $1/a$. So the moving clock falls behind, by the factor that relativity gives ([Movinginside](Movinginside.lean) `shows_own_time`, `between`, `as_relativity`, `behind`).

For $\kappa=400$, the masses 3.2 and 3.0 and $P=4$, the script finds from the equation without time:

| Size of the sphere | Time shown by the moving clock | Its proper time, for the two masses | Proper time of a clock at rest |
|---|---|---|---|
| 0.70 | 0.1912 | 0.1878 and 0.1963 | 0.3461 |
| 0.40 | 0.3517 | 0.3474 and 0.3611 | 0.5752 |
| 0.10 | 0.4642 | 0.4604 and 0.4760 | 0.7083 |

So the states without time contain more than an order of events. A body at rest and a moving body in them show different times. The slowing itself is a property of the energy $\sqrt{M_j^2+P^2/a^2}$ that was put in. What the theorem adds is that the state follows the story of this energy.

#### The same space filled with matter

So far the matter was so light that the black hole did not notice it. Now let the tube be filled evenly with matter at rest. Its energy is $\kappa\mu/a$, and $\mu$ may be as large as $\mu<a$ allows. This matter bends the space. By the theory of relativity the sphere then still shrinks at the speed $t=\sqrt{2m/b-1}$ in proper time, but the tube is stretched differently (Kantowski and Sachs 1966):

$$b\,(1+t^2)=2m,\qquad a=\mu\,(1+t\arctan t)+q\,t,\qquad \tau=2m\Bigl(\arctan t+\frac t{1+t^2}\Bigr)$$

Here $\tau$ is the proper time since the sphere had its largest size $2m$. Without matter this moment is the horizon, and the space is the known inside. With matter there is no horizon: the stretch of the tube is $\mu$ at this moment, and the space goes on before it. So this is the space of Kantowski and Sachs with dust, and it is the inside of a black hole only without the dust. An earlier version of this page called it a black hole full of matter, which was wrong. For this path the equation for the phase of the two sizes of space (Hamilton and Jacobi) has an exact solution for each momentum $\kappa/q$, $\sigma=b\,\bigl(a\,t-\frac{a-\mu}t\bigr)$ ([Dustroad](Dustroad.lean) `phase_road`, `known`, `on_path`). In this matter there is a body with the inner energy $H$, for example an atom.

> **The time of relativity comes out also where the matter bends the space.** Take *any* solution of the equation without time, with any values on the edges. The part of it that lies along one wave, with the body in the state that it reaches in the proper time $\tau$, is the same at every size of the sphere, up to $CB/\kappa$ ([Heavyinside](Heavyinside.lean) `every_heavy`). For every large $\kappa$ there are states that contain the whole story at every size, up to $D/\kappa$ (`full`).

The weight of the story is its weight over the masses of the black hole, and it does not depend on $\kappa$ or on the size of the sphere (`weight`). The general theorem behind this allows any mean energy of the matter for which the phase is known, and any content with a bounded energy ([Heavyroad](Heavyroad.lean) `stays`, [Heavystates](Heavystates.lean) `there_are`).

The script [heavy.py](heavy.py) checks that the path solves Einstein's equations, and solves the equation without time for one level of the body, for $\mu=0.6$ and $q=0.8$, with edges that contain this wave among others and that do not fit each other. The size of the amplitude:

| $\kappa$ | $b=1$ | $0.85$ | $0.70$ | $0.55$ | Largest change | The same for a body with no energy |
|---|---|---|---|---|---|---|
| 50 | 0.1246 | 0.1225 | 0.1202 | 0.1231 | 0.0177 | 0.177 |
| 100 | 0.1244 | 0.1240 | 0.1237 | 0.1233 | 0.0038 | 0.167 |
| 200 | 0.1244 | 0.1242 | 0.1242 | 0.1243 | 0.0021 | 0.165 |

If one asks for the path of a black hole without matter in this state, the amplitude is zero to four digits.

#### How large the error is

$\kappa$ is the length of the tube divided by twice the square of the Planck length. For one metre of tube it is about $1.9\cdot10^{69}$ per metre. For a tube of one metre with one hydrogen atom in it, in a black hole with ten times the mass of the sun, while the sphere shrinks from 20 to 15 km, the error is about $5\cdot10^{-35}$. It grows with the square of the energy in the tube, and reaches one when the tube of one metre holds about $2\cdot10^{-10}$ kg. For a tube of the length $L$ with a fixed mass per metre the error grows like $L$. For more matter its mean energy has to be put into the path of the black hole, as in the last section. There is then room for up to about $7\cdot10^{26}$ kg for each metre at $a=1$, and only the part of the energy that differs from the mean counts for the error. These numbers were estimated by hand from the leading term of the bound.

### Every black hole that does not turn, with any charge

The theorems above are about Schwarzschild's black hole. They say much about one state as a whole. The general theorem of [the pages on the universe](../cosmos/README.md) asks a state about one history at a time, and it holds inside every black hole that does not turn. Let $X$ be the length of the tube and $Y$ the radius of the sphere. There can be a charge $Q$ and a cosmological constant $\Lambda$.

> **Time inside every black hole, in every state.** Take any state that obeys the equation without time where both sizes are positive, with any order of the factors. Take any mass $M$, and the history in which $Y$ falls while $X^2=\frac{2M}Y-1-\frac{Q^2}{Y^2}+\frac{\Lambda Y^2}3$ stays positive. Along this history the content follows Schrödinger's equation, and a body at rest in the tube gets older by $\int dY/X$, as relativity says ([Chargedhole](Chargedhole.lean) `inside_time`, `inside_age`). The error is at most $C/\sqrt\kappa$ times the neighbours of the answer, and a part that falls with a power of $1/\sqrt\kappa$.

> **Every history has a mass.** It does not change, and the radius moves as it does inside the black hole with this mass, inwards or outwards (`mass_kept`, `radius_moves`). If the radius moves, this is the inside of such a black hole. There are also histories in which the radius stands still and only the length changes. With a positive cosmological constant one of them is Nariai's space, which is not the inside of a black hole.

So every state can be asked about the inside of every black hole. Where the answer is not small, it follows Schrödinger's equation in the time of that inside. How large the answer is depends on the state. If it is almost zero, the theorem says nothing about this history. The mass $M$ belongs to the history and not to what is inside: the content is so light that it does not change the history. Nothing is left out here for slow waves, and the matter need not fade. The price is a larger error than in the theorems above, $1/\sqrt\kappa$ and not $1/\kappa$, and that only one history is asked for at a time.

### A clock inside a black hole, exactly

The theorems above compare the content with the two sizes of space. One can also leave the sizes alone and compare a clock in the tube with everything else in it.

> **If the energy of clock and rest together is sharp, the clock tells the time exactly.** A clock and a rest lie in the tube and do not act on each other. The values of the state on the two edges are given, with a sharp energy of both together. Then there is exactly one state with these values, and it has this sharp energy at all sizes of the tube. At every radius and every length the rest under the condition that the clock shows $b+u$ is the rest under the condition that it shows $b$, moved on by its own energy for the time $u$ ([Sharpinside](Sharpinside.lean) `stays_sharp`, `inside_exact`).

Nothing is approximated here. No history is chosen, and the theorem asks nothing of the size of the black hole or of the energy. There is such a state in which the rest goes from one answer to the opposite one while the clock makes its steps ([Instancehole](Instancehole.lean) `hole_changes`). The law does not get worse towards the centre, as far as this equation is right there. This is the argument of Page and Wootters, for the equation of the inside. That the energy is sharp is a condition on the edges. The time is one between the clock and the rest. Such a clock shows all its marks equally at every radius, so it does not say how far the sphere has shrunk.

The clock can also act on the matter. Any unitary steps can happen one after the other in this way, and two questions one after the other get the answers of quantum theory if the first answer is kept in a memory. This is exact too, if clock and matter together have the energy zero ([Readingsinside](Readingsinside.lean) `readings_inside`, and for the universe [Exactsteps](../cosmos/Exactsteps.lean)).

**What this does not show.**

- **Each theorem has its own questions.** For *every* state there are two theorems. One follows the part along one given wave (`every`). The other one asks for the sizes of space through a window, and leaves out what is not a quick wave at the first size (`every_question`). For questions about the sizes of space that are as fine as $1/\kappa$ the state must be a sum of finitely many quick waves, and it needs a clock inside that was set at the first size (`no_sum_shows`).
- **The weight of a black hole** is the square of the amplitude over the two sizes of space. Another natural weight, the flow through one size, differs by a factor. The theorems do not choose between them.
- **The energy $H/a$ is taken from relativity.** The theorem shows that the state without time then contains the right time. It does not derive this energy.
- **Everything is even along the tube.** A body is spread over the tube, and there are no waves of gravity and no rotation. Near the centre this is not expected to hold.
- **The energy is bounded** for each pair of sizes. In `Within.time` it is also smaller than $\kappa$.
- **Heavy matter is at rest and without pressure.** For other matter that changes the black hole the general theorem holds, but the phase must be found first. Near the moment of the largest sphere, before it, and at the size zero of the sphere the theorems for heavy matter say nothing.
- **There is no direction.** Nothing here says that the time runs towards the centre and not away from it.

## Numbers

[numerics.py](numerics.py) has a model of a black hole with 1500 energies. They are the energies of a random matrix, stretched to the density of the smooth formula with $a=2$. The temperature is $1/2$.

- At early times the sum over the energies follows the smooth formula, within 0.04.
- At late times the smooth formula falls below $10^{-10}$. The sum over the energies stays at 0.028 on average, and $Z(2\beta)/Z(\beta)^2$ is 0.027. So at most 37 moments are completely different.
- No measurement can tell more than 329 moments apart.

[lifetimes.py](lifetimes.py) solves the equation for the chances of a hole that changes with every quantum. For 300 quanta the error of the hand is at most 0.36 during the life, and the bound is 0.46. In a simulation with quanta of random energies the typical error of the time is about two lives divided by $\sqrt S$, and the bound is about four. For a black hole with the mass of the sun the bound is about $5\cdot10^{-38}$. This allows up to $2\cdot10^{37}$ moments in the life of $2\cdot10^{67}$ years. A single look at such a clock is still wrong by up to about $2\cdot10^{29}$ years, much longer than the age of our universe. So these holes are clocks, but useless ones for anything that happens now.

The unit of the own time is $\hbar/k_BT$. For a black hole with the mass of the sun this is about $1.2\cdot10^{-4}$ seconds.

## What this says about time

In the other studies the energy operator is given, and the time comes out. Here the state gives the energy as well. That a state brings a movement along has been known for a long time, and Connes and Rovelli proposed in 1994 that this movement is time. Two things are added here. The first is a reason for the rule: it is the only one that depends on the weight alone, is never lower for a smaller weight, and adds up for independent parts. The second is what the movement is good for in an unchanging universe: whether there are moments that can be told apart, and how many.

This fits with the [criterion for clocks](../accord/README.md), which says that a crowd of clocks in thermal equilibrium has no common time. One side of the black hole is in thermal equilibrium. The time is in the agreement of the two sides. A state with equal weights, which is the limit of infinite temperature, gives no energy and no time of its own. Then an energy must be put in again.

For the question whether time emerges from black holes this means: from a black hole with two sides, as the literature describes it, it does, by the same mathematics as from a pair of clocks. Gravity enters in one place only, the energies. That a quantum black hole has finitely many moments and a smooth one has endlessly many shows what the emergence costs.

## Limits

- **The state of the two sides is taken from the literature.** So are the finite number of energies and the smooth formula. For black holes in our universe none of this is proved.
- **The two sides are given.** What divides the universe into two parts is not derived here.
- **Equal chances.** The results on one side take all states with the right energy as equally likely. This describes a hole that is in balance with its radiation. That a hole which a star leaves behind gets there is not shown. For a hole that radiates into empty space the state is a different one (`barrier`).
- **Almost all signs.** What is shown for almost all states is shown for almost all signs of the amplitudes, with given sizes. Other random states are not covered.
- **The rule $-T\ln p$ with $T>0$** gives an energy that grows with the physical energy only for the part with fewer states. For the larger part it falls.
- **Order and law.** The stages of the evaporation in `row` have an exact order, but the law that is used there does not lead from one to the next. For the moments in `both` the law is exact, but the order is not. It holds only between moments that are far enough apart, up to a small chance, and not across the end of the stretch, which is joined to its beginning.
- **The chances of the quanta.** That the next quantum depends only on the hole as it is at that time is taken from the literature. It is not derived from a quantum theory of gravity. The states of the hole are finitely many. In `Hole.time` the hole has no spin and no charge, because then the law $k/E^2$ is a different one.
- **One hole is a poor clock.** Its error in time is large for all black holes that a star can leave behind.
- **The temperature** remains as one free number. It is the unit of time.
- **`has` needs energies that are all different.** Without a symmetry this is expected.
- **Finitely many states on each side.** For infinitely many the own movement still exists for ordinary matrices. In field theory, with the smooth horizon, more care is needed (Tomita and Takesaki).

## Prior work

| Source | What it has | Relation |
|---|---|---|
| Connes and Rovelli 1994, [arXiv:gr-qc/9406019](https://arxiv.org/abs/gr-qc/9406019) | Time as the movement that a state brings along. | The movement of `Ownclock`. |
| [Chua 2025](https://consensus.app/papers/details/w:838d1f57-2da7-4116-b147-aaef5a9403a5/?utm_source=claude_desktop) | The proposal may already use time where it speaks of equilibrium. | `unchanging` and `only` do not use equilibrium. They use weights and independent parts. |
| [Frembs 2023](https://consensus.app/papers/details/w:4e3108fe-fc04-44a4-bafa-1371e21aaa2c/?utm_source=claude_desktop); [Kishore K 2026](https://consensus.app/papers/details/w:3cb53b41-57af-40c6-ba97-3c4611e945fd/?utm_source=claude_desktop), preprint | What the movement says about entangled pairs, and an argument that it cannot be avoided. | Near `respects`. |
| [Sorce 2023](https://consensus.app/papers/details/w:198a5e81-8a61-4a74-b53b-cd19cf3eafe9/?utm_source=claude_desktop) | An introduction to this movement in field theory. | The infinite case. |
| Israel 1976; Maldacena 2003, [arXiv:hep-th/0106112](https://arxiv.org/abs/hep-th/0106112) | The state of the two sides. Late times show the finite number of states. | The setting of `Twins`. |
| [Miyaji 2025](https://consensus.app/papers/details/w:082aa279-ee55-42b5-9692-32ad6aef91da/?utm_source=claude_desktop); [Miyaji, Ruan and others 2025](https://consensus.app/papers/details/w:e1088711-dd05-4646-bba8-9d07402350e6/?utm_source=claude_desktop) | The time shift between the sides has a discrete and finite set of values in the simplest theory of gravity. Growing and shrinking holes are equally likely at late times. | The nearest work. It counts the states in the gravitational theory. `moments` and `told` give the bound for every pair, without gravity. |
| [Balasubramanian and others 2024](https://consensus.app/papers/details/w:19063fd1-b026-42a2-b7d3-c5df0f181bc8/?utm_source=claude_desktop) | The finite number of inner states counted in gravity. | Supports the finite number of energies. |
| [Leutheusser and Liu 2023](https://consensus.app/papers/details/w:140d2c59-614e-4953-a009-b9230b6e21ff/?utm_source=claude_desktop) | A sharp horizon and a time inside appear only for infinitely many degrees of freedom. | The same difference as between `moments` and `unlimited`. |
| [Del Campo and others 2017](https://consensus.app/papers/details/w:d2f7ab1f-c50f-464c-89e6-a89a6526fb20/?utm_source=claude_desktop) | $Z(\beta+it)/Z(\beta)$ as the overlap of the moving pair. | The formula of `overlap`. |
| Page 1993; [Page 2013](https://arxiv.org/abs/1301.4995) | How much of the entropy is in the radiation, and the turn after half of it. | `Halfway` has the same turn for the own time. |
| Goldstein, Lebowitz, Tumulka and Zanghì 2006; Popescu, Short and Winter 2006 | A small part of a typical state looks like heat. | The idea behind `Radiates`. |
| Parikh and Wilczek 2000, [arXiv:hep-th/9907001](https://arxiv.org/abs/hep-th/9907001) | The chance of a quantum follows the change of the entropy. | `chain`. |
| Wald 1975, Hawking 1976 | The chances of the quanta with a barrier. | The input of `barrier`. |
| Hawking 1975; Page 1976 | The random emission, its rate, and the life of the hole. | The input of `Remaining` and `Hawking`. |
| Salecker and Wigner 1958; Barrow 1996, [Phys. Rev. D 54, 6563](https://doi.org/10.1103/PhysRevD.54.6563) | Limits on the size and the running time of clocks, applied to a black hole. | They ask how good a clock of a given mass can be. Here the error of the hand made from the emission is computed. |
| Gambini, Porto and Pullin 2005, [arXiv:gr-qc/0501027](https://arxiv.org/abs/gr-qc/0501027) | The best possible clock is a black hole, read by its own oscillations. | Another hand, which is much finer. Here the hand is what comes out. |
| [Coppo, Pranzini and Verrucchi 2026](https://consensus.app/papers/details/w:f84f5497-044b-4576-af5b-57c76db7a170/?utm_source=claude_desktop), [arXiv:2601.07437](https://arxiv.org/abs/2601.07437), preprint | A quantum model of a black hole in an unchanging state with a test particle. The hole has all properties of a perfect clock for the particle. | Near `Itself`. There the clock is perfect and time is what belongs to the energy of the hole. In the parts that were read, the quanta are not the hand and no error is computed. |
| [Fragolino and Rastgoo 2026](https://consensus.app/papers/details/w:a416aa45-755c-4992-a19d-26d7e761fd10/?utm_source=claude_desktop) | The empty inside of a black hole contains an ideal clock. They read $c$ and follow the size of the sphere, and find that the area of the sphere has a smallest value. | The nearest work to `Insidehole`. Without a content the equation does not change if the two sizes are exchanged, so the size of the sphere as the clock is not new for the empty inside. New here is the content, which makes the size of the sphere the variable that must be the clock, and that every fading solution is treated. |
| Vilenkin 1989, [Phys. Rev. D 39, 1116](https://doi.org/10.1103/PhysRevD.39.1116) | A state without time as a sum of quick waves, with a kept current, and Schrödinger's equation for the rest on each of them, if the waves do not disturb each other. | The idea behind `every` and `inside`. Known from its abstract and from later papers that describe it ([arXiv:2209.04403](https://arxiv.org/abs/2209.04403), [arXiv:2005.05337](https://arxiv.org/abs/2005.05337)). They give no bound. |
| Massar and Parentani 1999, [arXiv:gr-qc/9812045](https://arxiv.org/abs/gr-qc/9812045) | Amplitudes for matter from the kept current, for general solutions of a universe with one size. The chances add up if growing and shrinking waves do not pass into each other. | The nearest work to `every`. |
| Halliwell 1989, [Phys. Rev. D 39, 2912](https://doi.org/10.1103/PhysRevD.39.2912); Kiefer, [arXiv:gr-qc/9312015](https://arxiv.org/abs/gr-qc/9312015); Chataignier, Kiefer and Tyagi 2025, [arXiv:2503.10752](https://arxiv.org/abs/2503.10752) | A sum of quick waves stays a sum. It becomes a mixture only if other parts of the system keep a record of the wave and are not asked. | The idea behind `no_sum_shows`. There the record is kept by many small waves. Here it is kept by a clock, and the bound is proved. |
| Halliwell and Thorwart 2002, [arXiv:gr-qc/0201070](https://arxiv.org/abs/gr-qc/0201070) | "Life in an energy eigenstate". In a state that never changes, the chances for regions are those of classical paths, weighted with the Wigner function of the state. That the paths do not disturb each other is assumed or comes from surroundings. Read up to section 6, the rest in a summary. | The same picture as `every_question`, for particles and without a bound. There is no content that ages on the paths. Records are named there as future work. |
| Lax 1957; Gérard, Markowich, Mauser and Poupaud 1997 | Quick waves of an equation move along the classical paths, for general equations and with measures in phase space. Cited from memory. | The mathematics behind `every_question`. A reader from this field will see it as a theorem of Egorov's kind with a content that is carried along. |
| Embacher 1996, [arXiv:gr-qc/9605019](https://arxiv.org/abs/gr-qc/9605019) | Quick waves along exact families of paths, several of them at once, with the kept current as the weight. | Near `inside` and `Heavyroad`. |
| Lax 1957 | A quick wave is carried along its paths, with an error like one over the large number. Cited from memory. | The mathematics of `mixture`. |
| Zych and others 2011, [arXiv:1105.4531](https://arxiv.org/abs/1105.4531); Pikovski and others 2015, [arXiv:1311.1095](https://arxiv.org/abs/1311.1095) | A clock on two ways at once in the field of the earth keeps a record of its way, because the proper times differ. | The idea of `Clockapart`. There the field is given. Here the clock is in several black holes in one state without time. |
| Foo and others 2022, [arXiv:2111.13315](https://arxiv.org/abs/2111.13315) | What a detector outside finds if a black hole has several masses at once. | A time is given there from outside. |
| Kantowski and Sachs 1966, [J. Math. Phys. 7, 443](https://doi.org/10.1063/1.1704952) | Spaces with two sizes that are filled with matter at rest. | The path in `Dustroad`. |
| Conradi 1995, [arXiv:gr-qc/9412049](https://arxiv.org/abs/gr-qc/9412049) | Exact solutions of the equation without time for the same space with matter at rest and with a cosmological constant, one for each mass of the hole. | The nearest work to `Dustroad`. The phase there belongs to a sharp mass, here to a sharp momentum. There is no body in the matter and no Schrödinger equation for one. |
| D'Ambrosio and Rovelli 2018, [arXiv:1803.05015](https://arxiv.org/abs/1803.05015) | The energy of the inside in two variables in which nothing stops at the centre. | The variables of `Insidehole`. There is no content. |
| [Hartnoll 2023](https://consensus.app/papers/details/w:55e15b3f-036e-4c31-a262-7d47268d9a80/?utm_source=claude_desktop) | Solutions of the equation without time for an inside with flat cross-sections, with a free choice of the clock. | The same kind of equation, without a content. |
| [Chiba, Matsui and Murata 2026](https://consensus.app/papers/details/w:68bbf725-f1fe-4624-8e5a-9e434b229011/?utm_source=claude_desktop) | The equation in the same two variables, solved for wave packets, also with the energy of empty space. | The energy there depends only on the size of the sphere, as here. |
| [Gielen and Ried 2025](https://consensus.app/papers/details/w:c0f5c81e-6e0c-4dcb-80ce-80a6a7092363/?utm_source=claude_desktop) | An exact Schrödinger equation for the inside and outside, in a time that belongs to the energy of empty space. | Another clock. |
| [arXiv:1802.01422](https://arxiv.org/abs/1802.01422), [arXiv:gr-qc/9604011](https://arxiv.org/abs/gr-qc/9604011), [arXiv:2205.09147](https://arxiv.org/abs/2205.09147); for a black hole with fields [arXiv:hep-th/9511147](https://arxiv.org/abs/hep-th/9511147) | Schrödinger's equation for matter from the equation without time, as a series in the strength of gravity. | The idea behind `Timeinside`. These works give no bound for the error. |
| [arXiv:1504.08156](https://arxiv.org/abs/1504.08156) | Bounds for the error of approximate solutions for a universe with one size. | Bounds of the same kind, without a content and not for the inside of a black hole. No work was found with a proved bound for matter inside. |
| Pauli 1933; Unruh and Wald 1989, [Phys. Rev. D 40, 2598](https://doi.org/10.1103/PhysRevD.40.2598); Hegerfeldt 1998, [arXiv:quant-ph/9809030](https://arxiv.org/abs/quant-ph/9809030) | No exact clock has an energy with a lowest value. With such an energy a particle either stays in one region for ever or spreads at once. | `Neverexact`. |
| Zurek 1982; Bekenstein and Mayo 2001 | The entropy that a hole loses and gives off. | Near `clock`. |

The parts are known. No paper was found that puts them together as a statement on when a pair has a time of its own and how many moments a measurement can find. The search cannot show that there is none. No priority is claimed.

## What Lean does not cover

- That the energy of the inside is $-p_bp_c/\kappa-\kappa$, and that a body at rest adds $H/a$. Both are the known ones. Lean has that the known inside follows from the first.
- That black holes have these states and energies, and the smooth formula.
- That every state of two parts can be written with weights $p_k$ on both sides at once. This is a textbook theorem (Schmidt). `Nearly` has the part that is used for one side.
- The numbers above.
- The names: black hole, side, temperature, time.

## Files

| File | Contents |
|---|---|
| [Ownclock.lean](Ownclock.lean) | The movement that every pair brings along, when it moves, and what other movements must respect. Twelve audited declarations. |
| [Rulebook.lean](Rulebook.lean) | The only rule from weights to energies. Two. |
| [Twins.lean](Twins.lean) | The black hole with two sides. Eleven. |
| [Disk.lean](Disk.lean) | The smooth formula. Four. |
| [Nearly.lean](Nearly.lean) | The own time of a pair is stable. Thirteen. |
| [Shell.lean](Shell.lean) | A pair with one total energy: when it has a time and how fine. Nine. |
| [Radiates.lean](Radiates.lean) | A hole and its radiation, with the hole larger. Twenty-two. |
| [Halfway.lean](Halfway.lean) | The whole evaporation, and the turn. Nine. |
| [Outflow.lean](Outflow.lean) | Quanta as records, the life of the hole in its own time, the barrier. Eleven. |
| [Worked.lean](Worked.lean) | An example that meets all conditions. Eleven. |
| [Emission.lean](Emission.lean) | A hand made from what has come out, and its error. Twenty-four. |
| [Leaving.lean](Leaving.lean) | Quanta that leave independently, with an example in one pure state. Sixteen. |
| [Sharpest.lean](Sharpest.lean) | How good any hand made from the emission can be. Eleven. |
| [Itself.lean](Itself.lean) | The hole in the theorems for real clocks, alone and with other clocks. Five. |
| [Fuller.lean](Fuller.lean) | Order and law for the same moments. Seven. |
| [Lifelong.lean](Lifelong.lean) | The number of moments as the square root of the entropy. Eight. |
| [Remaining.lean](Remaining.lean) | A hole that changes with every quantum, for its whole life. Seventeen. |
| [Hawking.lean](Hawking.lean) | The same for quanta with random energies and the average loss of Hawking's law. Nine. |
| [Insidehole.lean](Insidehole.lean) | The size of the sphere as an exact clock inside. Eighteen. |
| [Holepacket.lean](Holepacket.lean) | States of the inside to which this applies. Ninety-one. |
| [Anyinside.lean](Anyinside.lean) | The bound for the error, for every content of the inside. Fourteen. |
| [Twoedges.lean](Twoedges.lean) | The equation without time has exactly one solution for values on two edges. Twenty-one. |
| [Smoothstory.lean](Smoothstory.lean) | What a content does depends smoothly on the mass of the hole. Seventeen. |
| [Timeinside.lean](Timeinside.lean) | Every content has a time inside. Twenty. |
| [Bodyinside.lean](Bodyinside.lean) | A body at rest shows the proper time of relativity. Nine. |
| [Movinginside.lean](Movinginside.lean) | A moving clock inside falls behind, as relativity says. Twenty. |
| [Everyinside.lean](Everyinside.lean) | In every state without time each wave with a sharp unit carries the content along its own story. Twenty. |
| [Otherclock.lean](Otherclock.lean) | The same with the other size of space as the label. Four. |
| [Alltones.lean](Alltones.lean) | The squares of all tones of a window add up to the whole. Six. |
| [Askedsizes.lean](Askedsizes.lean) | One answer about the sizes of space, and what it leaves of the content. Twenty-four. |
| [Askedall.lean](Askedall.lean) | The chances of all answers add up. Eleven. |
| [Askedevery.lean](Askedevery.lean) | The bound for all answers together, for every state. Six. |
| [Askedhole.lean](Askedhole.lean) | This for every content inside of a black hole. Seven. |
| [Askedyes.lean](Askedyes.lean) | What a state shows as quick waves at the first size is a mixture of black holes for questions about the content. Nine. |
| [Askedbody.lean](Askedbody.lean) | In every state a body ages by the proper time of relativity. Seven. |
| [Finely.lean](Finely.lean) | How far very fine questions can show that the state is a sum. Thirteen. |
| [Sumshows.lean](Sumshows.lean) | Without a record they do show it. Four. |
| [Clockages.lean](Clockages.lean) | At the same sizes of space a clock has different ages in different black holes. Eight. |
| [Clockbeside.lean](Clockbeside.lean) | A body with a clock beside it. Thirty. |
| [Clockapart.lean](Clockapart.lean) | With a good clock inside no fine question shows the sum. Three. |
| [Mixedholes.lean](Mixedholes.lean) | A state with quick waves on its edges is the sum of the waves of its stories. Twelve. |
| [Mixedanswers.lean](Mixedanswers.lean) | Coarse questions about the content are answered as in a mixture. Fifteen. |
| [Mixedinside.lean](Mixedinside.lean) | This for every content inside of a black hole. Four. |
| [Mixeddust.lean](Mixeddust.lean) | This for a body in spaces that are filled with matter, with the proper time of each. Five. |
| [Heavyroad.lean](Heavyroad.lean) | The same for matter that changes the black hole, if the phase of the sizes is known. Eighteen. |
| [Heavystates.lean](Heavystates.lean) | States without time that carry such a story. Fourteen. |
| [Dustroad.lean](Dustroad.lean) | The exact path of the sizes of space with matter at rest. Sixty-seven. |
| [Heavyinside.lean](Heavyinside.lean) | In a space that is filled with matter a body shows the proper time of relativity. Eleven. |
| [Neverexact.lean](Neverexact.lean) | No clock whose energy has a lowest value is exact. Eight. |
| [Chargedhole.lean](Chargedhole.lean) | Time in every state inside every black hole that does not turn, with any charge. Twenty-two. |
| [Sharpinside.lean](Sharpinside.lean) | With a sharp total energy a clock inside tells the time exactly. Four reports. |
| [Readingsinside.lean](Readingsinside.lean) | Two questions one after the other inside a black hole. Two reports. |
| [Instancehole.lean](Instancehole.lean) | One state inside a black hole in which the rest goes from one answer to the opposite one. Six reports. |
| [check.py](check.py), [numerics.py](numerics.py), [lifetimes.py](lifetimes.py), [inside.py](inside.py), [body.py](body.py), [heavy.py](heavy.py), [mixed.py](mixed.py), [asked.py](asked.py), [record.py](record.py) | Examples with fractions, the model with random energies, the hole as a clock, the inside, bodies inside: at rest, moving, and in any state, a space that is filled with matter, a state that contains two black holes, any state asked for the sizes of space, and a clock as the record of the black hole. |
