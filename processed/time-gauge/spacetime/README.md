# Does spacetime follow from the pattern of interactions?

26 December 2026 · Research notes · Unreviewed, with Lean checks

**Yes, up to one number, under three conditions: some differences between readings count as later, the interactions cannot be divided, and the pattern is as symmetric as that permits.** The [relativity](../relativity/README.md) study put the movements of a spacetime into the timeless constraints and got points of spacetime out. Here no spacetime is put in. The input is a list of constraints with their commutators, and a note of which of them leave two quantum systems without interaction. Take such a pattern with at least four independent interactions. Then:

- **The light-speed limit follows.** "Later" has to be a light cone. There is one direction of time, and there is a largest speed, which is the same in all directions. The pattern leaves no choice of the cone except which side is the future.
- **The interactions decide whether there is a largest speed.** There is one exactly when no smaller set of interactions is kept to itself by the constraints without interaction. In Newton's mechanics there is such a set, the shifts in space. Newton's mechanics meets every other assumption.
- **Spacetime follows.** The constraints are the motions of a spacetime, with the commutators of relativity. The interactions single out one of its points, up to the point opposite to it. One number is left open. It is the curvature, so the spacetime is flat, de Sitter or anti-de Sitter.
- **The number of dimensions is read off, not predicted.** It is the number of independent interactions. Four interactions mean three dimensions of space and one of time. If in addition the readings differ by the observables of one quantum system, and "later" means positive, that system has two levels and three dimensions of space are the only possibility.
- **Such systems exist** for every curvature and every number of dimensions from four up. No finite one does: a largest speed needs infinitely many quantum states.

The three conditions are assumptions, and they carry much of the weight. Only spacetimes that look the same everywhere can come out, so this is not general relativity. See [Limits](#limits).

Part of [Which part of a quantum clock fixes the history?](../README.md)

## The input

A universe is made of clocks and two other parts. Its state obeys timeless constraints. A constraint is **idle** if the two parts do not interact in it, so that its operator is a sum of one term for each part. Two readings that differ by an idle constraint cannot be told apart. The **number of independent interactions**, $n$, is the number of independent constraints left when the idle ones are ignored. It is the number of independent ways in which readings can differ.

The commutator of an idle constraint with any other constraint is again a constraint. So each idle constraint changes the list of ways in which readings differ. These changes are the only thing used about the interactions.

The pattern is assumed to have these properties ([Speed](Speed.lean) `Weak`, `Whole`):

| Assumption | Meaning |
|---|---|
| The constraints contain their commutators, and the commutator of two idle ones is idle | The second part is automatic for operators on two parts ([Phase](Phase.lean) `closed`) |
| An idle constraint that affects no interaction is zero | Such constraints would play no role and can be dropped |
| **Some of the differences count as later** | Two later differences add up to a later one, and stretching keeps them later. Nothing but zero is both later and earlier. There is some room: around at least one later difference all others near it are later too. |
| **Idle constraints respect it** | What cannot be told apart is not put in a different order |
| **The interactions are one whole** | Idle constraints do not mix a smaller set of the interactions only among themselves |
| No idle constraint only stretches all differences by the same factor | There is a scale |
| **There are as many idle constraints as possible** | "Possible" is itself a result: at most $n(n-1)/2$ |

No distance, coordinate, speed, light or number of time directions appears in this list. For $n=4$ the last line says six idle constraints, which makes ten constraints in all.

In place of "one whole" one may ask that the set of later differences is closed, which means that the limit of later differences is later or zero. The theorems in [Arise](Arise.lean) are stated in this way (`Ordered`). The two conditions are equivalent up to the boundary of the set, by Result 2.

## Result 1. Later means a light cone

> With $n$ independent interactions there are at most $n(n-1)/2$ independent idle constraints ([Arise](Arise.lean) `most`).
>
> If there are that many and $n\ge4$, there are coordinates $t,x_1,\dots,x_{n-1}$ for the differences such that a difference is later exactly when
>
> $$t\ge0\quad\text{and}\quad x_1^2+\dots+x_{n-1}^2\le t^2 .$$
>
> The idle constraints are exactly the rotations and the changes of velocity of relativity (`coordinates`). Any other order that they respect is this one with past and future exchanged (`sole`).

This is for a closed set of later differences. Without that condition the boundary of the cone, $x^2=t^2$, may be later or not, and the rest is the same.

So a single direction of time comes out, and a bound on speed. Its value is a matter of units, as in ordinary relativity: with metres and seconds chosen it is a number $c$, and in the units above it is one. What is derived is that the bound exists, is larger than zero and is the same in all directions.

Other shapes are excluded by the count. A cone with corners has fewer motions, and an oval one is a round one in other coordinates.

**How the proof goes.**

1. *An order bounds things.* The differences between zero and a given later one form a bounded region ([Later](Later.lean) `Order.between`).
2. *Motions that keep a bounded region keep an inner product* ([Invariant](Invariant.lean) `inner`). The inner product is the average of products over the dual region. So the idle constraints that leave one later difference where it is are rotations of the other $n-1$ directions.
3. *Counting* ([Round](Round.lean) `most`, `spins`). A motion, with a stretch added, is determined by what it does to this one difference and by its rotation. That is $n+(n-1)(n-2)/2$ numbers. One of them is used up by the stretch, and $n(n-1)/2$ are left. If there are that many motions, every rotation is among them, combined with a stretch if necessary. Stretching keeps the order, so the rotation does too.
4. *The cone is round* (`round`). Quarter turns carry any direction of the other $n-1$ into any other. So only the size of $(x_1,\dots,x_{n-1})$ matters.
5. *What keeps a round cone* ([Light](Light.lean) `scaled`, `lorentz`). A motion that keeps the cone keeps the interval $t^2-x^2$ up to a stretch. The commutators leave no stretch, and the count leaves no gap.

## Result 2. When there is a largest speed

Newton's order, in which any later time counts whatever the distance, also has one direction of time. It has to be excluded by something, and the question is by what.

> Make all assumptions in the table except that the interactions are one whole, with at least $n(n-1)/2$ idle constraints. Then the interactions are one whole exactly when there are coordinates in which later means a light cone, up to its boundary ([Speed](Speed.lean) `finite_iff`).
>
> Newton's mechanics meets all these other assumptions, with the same number of idle constraints as relativity. Its interactions are not one whole (`newton`).

In Newton's mechanics the idle constraints that keep an event are the rotations and the changes of velocity. They turn a shift in space into other shifts in space and never into a shift in time. They do turn a shift in time into one with a shift in space. So the shifts in space are a set of interactions that is kept to itself. In relativity a change of velocity mixes a shift in space with a shift in time, and no such set exists.

So the question whether there is a largest speed has an answer in the pattern of interactions alone. **There is one if, seen from the idle constraints, the interactions cannot be divided.**

**How the proof goes.** Take the differences that are limits of later ones and also limits of earlier ones. They form a set that is closed under adding and stretching, and every idle constraint keeps it to itself (`edge_kept`). It is not everything (`edge_proper`). If the interactions are one whole, it can only be zero, and then Result 1 applies to the order with its limits. In the other direction, rotations and boosts carry any difference into every other direction (`mixes`).

## Result 3. All commutators follow

So far only the idle constraints are known, and their action on the interactions. The commutator of two constraints that both interact is not assumed to be anything in particular.

> For $n\ge4$ the interacting constraints $P_i$ can be chosen such that the idle constraints $L_{ij}$ turn them into each other exactly, and then
>
> $$[P_i,P_j]=\Lambda\,L_{ij}$$
>
> with one number $\Lambda$ for all of them ([Table](Table.lean) `Pattern.forced`).

This is the table of relativity: the Poincaré algebra for $\Lambda=0$ and the de Sitter and anti-de Sitter algebras otherwise. The proof uses the sum of the squares of the idle constraints. It has a different value on idle constraints than on interactions, which separates the two (`Pattern.square_see`, `Pattern.square_idle`). The choice of the $P_i$ needs four directions, as does the step from many possible numbers to one.

The table holds for any signs in $t^2-x^2$. The order is what selects one time.

## Result 4. The points of a spacetime

> Under the assumptions above and $n\ge4$ ([Arise](Arise.lean) `spacetime`), there are a number $\Lambda$ and an assignment of a motion to each constraint such that
>
> 1. the motions act on the points $(v,s)$ with $s^2-\Lambda\,(t^2-x^2)=1$, where $v=(t,x)$. This is a space with $n$ dimensions and the same curvature everywhere,
> 2. the motions have the commutators of the constraints, and different constraints are different motions,
> 3. they keep the interval of each difference,
> 4. every direction at every point is that of some constraint,
> 5. a constraint changes a reading in the way in which it moves the point $(0,1)$. So the idle constraints are exactly those that leave this point where it is,
> 6. the idle constraints leave no other point where it is, except the opposite one, $(0,-1)$.

The space is not an extra object. It is built out of the constraints and their commutators alone ([Place](Place.lean) `space`). In words: the two parts interact in a constraint exactly when it moves a certain event, and the ways in which readings differ are the ways in which this event can be moved. An event of this kind is a meeting of the two parts, as the examples below show.

This is the sense in which spacetime emerges here. A list of commutators, with a mark at those that contain an interaction, is a spacetime with a light cone and a marked event, described in other words.

## Result 5. Such systems exist

Assumptions that nothing can meet would prove anything, so this needs to be checked.

- **The pattern exists** for every $\Lambda$ and every $n$ ([Model](Model.lean) `pattern`).
- **Every such pattern is realized by two quantum systems** ([Phase](Phase.lean) `realized`, `every`). The first is a particle that can be anywhere in the spacetime. The second has two states, and the phase between them is the interval between the particle and one event. The constraints have the forced commutators. The parts do not interact in a constraint exactly when it keeps that event. The motions keep volume, which makes the constraints Hermitian on square-integrable functions. That last step is on paper.
- **A pair of two-level systems has the pattern of four dimensions, if constraints need not be Hermitian** ([Exchange](Exchange.lean) `exchange_comm`, `parts`, `faithful`). The two systems exchange one excitation. Nothing is exchanged in a constraint exactly when it keeps the event, and the constraint moves the event later exactly when the matrix of the exchange is positive. This holds for every curvature. The mathematics is that of Dirac's four-by-four matrices.

The first system in `realized` does live in the spacetime, so this example shows that the assumptions are consistent and not that spacetime comes from something unlike it. The second example has no space in it.

## Result 6. A largest speed needs infinitely many states

> If the constraints are Hermitian matrices of finite size, the assumptions cannot all hold ([Small](Small.lean) `finite`).

A change of velocity stretches the direction of a light ray: seen from a faster observer, the same flash has a different frequency. Finite Hermitian matrices have an inner product that all commutators respect, and nothing that respects an inner product stretches anything (`no_speed`).

This sets a limit for the [line](../line/README.md) study and others with parts of finite size. They can produce an order of readings, but not an exact light cone with all its symmetry.

## Result 7. When space has three dimensions

The number of dimensions is $n$, whatever $n$ is. Nothing in Results 1 to 5 prefers four. One further assumption does.

> Let the ways in which readings differ be the observables of a quantum system with $N\ge2$ levels, that is the Hermitian $N\times N$ matrices, and let later mean positive. If this is a light cone, then $N=2$ and space has three dimensions ([Four](Four.lean) `three`).

The Hermitian two-by-two matrices $t+x\sigma_x+y\sigma_y+z\sigma_z$ are positive exactly when $x^2+y^2+z^2\le t^2$ with $t\ge0$ (`positive`). For more levels the positive matrices have flat pieces in their boundary, and a light cone has none (`not_round`). This has been known for a long time and is the starting point of several programs that derive space from two-level systems. The exchange of an excitation in Result 5 is an example in which the assumption holds. What is not known is a reason why it should hold in general, so this is a condition for three dimensions and not a derivation.

## What this says about emergence

1. **Time.** The order of readings in one line, which the other studies in this folder found for a single interaction, becomes a light cone for four or more. The readings then have one time direction, but not one time.
2. **The light-speed limit is not an extra law.** Given an order, enough symmetry and four interactions, there is a largest speed exactly when the interactions cannot be divided.
3. **Dimension is a count.** It is the number of independent interactions of two systems, whatever that number is.
4. **What is not decided** is the curvature, and why there should be a "later", so much symmetry, or interactions that cannot be divided.

The relation to the main question: time does not emerge from quantum clocks without assumptions, and the other studies show how several attempts without them fail. What the constraints and the division into parts contain is a set of differences between readings. This study says what these can be under the three conditions. They can only be the differences between events of a relativistic spacetime.

## Limits

- **"Later" is assumed.** It is not derived that the differences have an order. If they have none, other sets of commutators fit, among them those of a space with no time or with two times. The [check](check.py) solves for the table with two times and finds the same single free number.
- **"One whole" is assumed.** It is a condition on the interactions and not on space or light. But a universe of Newton's kind violates it, and nothing here says why ours should not.
- **The symmetry is assumed.** "As many idle constraints as possible" means a spacetime that looks the same at all events and to all observers. Spacetimes with matter, waves or black holes have fewer symmetries and are not covered here. The [broken](../broken/README.md) study takes them up, with Einstein's equations.
- **The number four.** Results 1 to 4 need $n\ge4$. For $n=1$ see the [line](../line/README.md) study. The cases $n=2$ and $n=3$ are open here.
- **The curvature is one free number.** Only its sign has a meaning without a unit of length.
- **Quantum theory, clocks and the division into two parts are inputs**, as in the rest of the folder.
- **Everything is about commutators, and so about nearby readings.** Whether distant readings are different events is not covered. Points are told apart only up to the opposite one.
- **Two parts and one event.** Other pairs of systems may mark other events. How several pairs combine into one spacetime is not studied.
- **No direction of time.** Past and future can be exchanged in every statement, and nothing passes.
- **The mathematics is classical.** What Lie, Helmholtz, Wigner, Dirac, Bacry and Lévy-Leblond and others knew covers most of the steps. See below.

## Prior work

The papers were read as follows: *abstract* means that only the abstract was read, *search* that the statement is taken from a search result, and *memory* that nothing was fetched.

| Source | What it has | Relation |
|---|---|---|
| Bacry and Lévy-Leblond, "Possible kinematics" (1968), and Bacry and Nuyts (1986) (memory, and the review cited in the [relativity](../relativity/README.md) note) | All sets of commutators for shifts, rotations and changes of velocity in three dimensions of space, given rotations. | **The nearest classical result.** They assume rotations and three dimensions, and find the relativistic sets and their limits. Here rotations and the cone come from an order and a count, and the commutators from these. |
| Figueroa-O'Farrill and Prohazka, "Spatially isotropic homogeneous spacetimes", [arXiv:1809.01224](https://arxiv.org/abs/1809.01224) (abstract) | A classification of homogeneous spacetimes in any dimension whose space looks the same in all directions. | Contains the spacetimes of Result 4 among many others. An order and the count select them here. |
| Ignatowski 1910, Frank and Rothe 1911 (memory), and many later versions, such as Tan, [arXiv:2605.25159](https://arxiv.org/abs/2605.25159) (abstract) | The Lorentz transformations follow from homogeneity, isotropy and the relativity principle up to one constant, which experiment has to fix. | The same aim for the light-speed limit. They start with space, time and isotropy. Here the case of infinite speed is removed by a condition on the interactions (Result 2). |
| Helmholtz, Lie, Weyl and Cartan on the "problem of space" (memory) | Which groups of motions lead to a quadratic distance. | Steps 2 to 4 of Result 1 are of this kind. |
| Ito and Lourenço, [arXiv:1701.05801](https://arxiv.org/abs/1701.05801) (abstract) | "The only strictly convex homogeneous cones in $\mathbb R^n$ for $n\ge3$ are the 2-cones, also known as Lorentz cones", up to a change of coordinates. | A different condition that also selects the light cone. |
| Patricot, "A group theoretical approach to causal structures and positive energy on spacetimes", [arXiv:hep-th/0403040](https://arxiv.org/abs/hep-th/0403040) (abstract) | Causal structures as invariant convex cones in the algebra of symmetries, after Segal. | The same tool, an invariant cone, for given symmetry groups. |
| Hojman, Kuchař and Teitelboim 1976 (memory) | Dirac's commutators together with the geometric meaning of the variables lead to general relativity. | The analogous statement with gravity. There the geometry of slices is an input. |
| Favalli and Smerzi, [arXiv:2207.01005](https://arxiv.org/abs/2207.01005) (search), Favalli, "Quantum spacetime from constraints", [arXiv:2508.12698](https://arxiv.org/abs/2508.12698) (search), and Favalli, [arXiv:2512.08120](https://arxiv.org/abs/2512.08120) (abstract) | Time and space from entanglement in a closed quantum system with constraints on energy and momentum. The last has "a model of 3+1 dimensional, quantum spacetime emerging from entanglement". | **The nearest program.** From what was read, the constraints for each direction are put in, and the abstract says nothing about a light cone. |
| von Weizsäcker's theory of two-level alternatives (search and memory) | Three dimensions of space and Minkowski space from the symmetry of a two-level system. | The idea of Result 7 is his. |
| Müller and Masanes, [arXiv:1206.0630](https://arxiv.org/abs/1206.0630) (abstract) | If systems carry minimal information about directions and interact continuously, space has three dimensions and two such systems obey quantum theory. | A much stronger argument for three than Result 7, from other assumptions. |
| Wigner 1939 and Dirac 1935 (memory) | No finite unitary representations of the Lorentz group, and four-by-four matrices for de Sitter space. | Result 6 and the second example of Result 5. |

A limited search found no earlier statement that starts from the count of idle constraints between two systems and an order, and ends with the spacetime. The mathematics of each step has close relatives in print, and a specialist in kinematical algebras may find the combination unsurprising. No priority is claimed.

## What Lean does not cover

- The passage from commutators to finite moves and so from the space of Result 4 to the readings that are far apart.
- That the constraints in the first example of Result 5 are Hermitian operators in a suitable domain. Lean has the commutators, the condition for no interaction, and that the motions have trace zero, for polynomial functions.
- That the surfaces $s^2-\Lambda(t^2-x^2)=1$ have constant curvature, and their names. This is textbook geometry.
- That the sign of $\Lambda$ is all that matters without a unit of length.
- That patterns with two times exist for two quantum systems. The script has the table only.

## Files

| File | Contents |
|---|---|
| [Table.lean](Table.lean) | The commutators of the interacting constraints are forced up to one number. Seven audited declarations. |
| [Invariant.lean](Invariant.lean) | Moves that keep a bounded region keep an inner product. Four. |
| [Later.lean](Later.lean) | Orders on differences, motions that respect them, and coordinates for them. Imports `Invariant`. Six. |
| [Round.lean](Round.lean) | The count, and why it makes the cone round. Imports `Later`. Eight. |
| [Light.lean](Light.lean) | The motions that keep a round cone. Imports `Round` and `Table`. Six. |
| [Sole.lean](Sole.lean) | No other order is kept. Imports `Light`. Three. |
| [Place.lean](Place.lean) | The space made from the commutators. Imports `Table`. Five. |
| [Arise.lean](Arise.lean) | The assumptions and the main theorems. Imports `Sole` and `Place`. Six. |
| [Model.lean](Model.lean) | The assumptions can be met. Imports `Arise`. Five. |
| [Speed.lean](Speed.lean) | When the largest speed is finite, and Newton's mechanics as the example where it is not. Imports `Model`. Eight. |
| [Phase.lean](Phase.lean) | Every such pattern as two quantum systems. Imports `Model` and [Covariance](../relativity/Covariance.lean). Six. |
| [Small.lean](Small.lean) | Finite systems cannot meet them. Imports `Arise`. Two. |
| [Four.lean](Four.lean) | Two levels, positive matrices and three dimensions. Imports `Model`. Five. |
| [Exchange.lean](Exchange.lean) | Two parts with two levels that exchange an excitation. Imports `Four`. Seven. |
| [check.py](check.py) | Exact arithmetic, with no Lean result used. It solves for the unknown commutators in four and five dimensions and for three choices of signs, counts the motions that keep a light cone and those that keep positive matrices, and checks the space and the exchange for three curvatures. |
