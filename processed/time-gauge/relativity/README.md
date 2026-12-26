# Can relativity's constraints give one time?

26 December 2026 · Research notes · Unreviewed, with Lean checks

**No, for a space of three dimensions and a finite speed of light.** The [line](../line/README.md) study found that commuting timeless constraints put their readings in one line exactly when two systems interact in one independent way. With two or more ways, no steady rule orders the readings. The constraints of relativity do not commute, and that study left them open. They fall in the "two or more" row:

- **General relativity.** Two systems either do not interact in any constraint or interact in at least as many independent ways as space has dimensions, which is three. If the full set of commutators holds, the number is at least the dimension of spacetime, which is four. One is impossible.
- **What comes out instead.** When the constraints treat all coordinates alike and the number is the least possible, the readings that can be told apart are the points of spacetime, near any reading. The least that two interacting systems can show is where and when together, and not when alone.
- **Flat space and time.** One time for everything is possible exactly when the speed of light is infinite. In that case it is Newton's time and nothing else.
- **What is left of before and after.** Suppose the readings are points of flat space and time. A rule on which all observers agree can put two of them in order exactly when light, or something slower, could go from one to the other.

The mathematics behind each of these has close relatives in print, listed under [Prior work](#prior-work). What this study adds, as far as a limited search could tell, is the connection to timeless constraints and interacting parts, and the Lean proofs.

In this study the movements of spacetime are put into the constraints. The [spacetime](../spacetime/README.md) study asks whether they follow from the pattern of interactions.

Part of [Which part of a quantum clock fixes the history?](../README.md)

## What is counted

The setting is the one of the line study. A universe is made of clocks and two other parts. A constraint is **idle** if the two parts do not interact in it, so that its operator is a sum of one term for each part. The **number of independent interactions** is the number of independent constraints left when the idle ones are ignored.

Two readings that differ by an idle constraint cannot be told apart, because each part may be redescribed separately at each reading. So the idle constraints say which readings are the same place, and the number of independent interactions is the number of directions in which readings can be told apart. One direction is a line. Two or more contain a sheet, and a sheet has no steady order ([Line](../line/Line.lean) `no_sheet`).

One fact drives everything here. **The commutator of two idle constraints is idle**, because operators that act on the parts separately have a commutator that does so too (`separate_comm`). When the constraints commute this says nothing, and any number is possible. When they do not, it restricts which sets of constraints can be idle.

## Result 1. If all coordinates are on the same footing, the number is zero or at least n

General covariance means that there is a constraint for every way of moving the points of spacetime, that is for every vector field $X=(X_1,\dots,X_n)$, and that the commutator of two constraints is the constraint of the commutator.

> Then either the parts do not interact in any constraint, or there are at least $n$ independent interactions, where $n$ is the dimension of spacetime ([Covariance](Covariance.lean) `covariance`).
>
> If there are exactly $n$, there is one point of spacetime such that the parts do not interact in a constraint exactly when it leaves that point where it is (`event`).

The number $n$ is reached (`reached`). So a single independent interaction requires a spacetime with one dimension: time and no space (`time_alone`).

The second statement says what kind of thing a reading is. Constraints that keep a point make no difference that can be seen, and constraints that move it do. So near any reading the different readings are the different positions of that point. For $n\ge2$ no steady rule orders the points of $n$-dimensional space (`no_line`).

**How the proof goes.** Suppose finitely many independent constraints interact. If $X$ and $fX$ are both idle, and so are their commutators with every constraint, then every constraint multiplied by $(X f)^2$ is idle, where $Xf$ is the derivative of the function $f$ along $X$ ([Spacetime](Spacetime.lean) `square`). There are infinitely many functions and only finitely many constraints that interact, so such $f$ exist, and the functions $g$ for which all $gY$ are idle form a set that is not empty and is closed under multiplication by any function. If it is everything, all constraints are idle. If not, its members vanish together somewhere, and idle constraints must vanish there too, because otherwise they would carry the members out of the set (`vanish`). A vector that vanishes at a point satisfies $n$ independent conditions.

Operators may have additional numbers in their commutators, or any other terms in which the parts do not interact. The statement allows for both, so anomalies that are numbers do not change it.

## Result 2. General relativity on a slice of space

General relativity is usually written on a slice of space with $n=3$ dimensions. There is a constraint for each vector field $\xi$, which moves points within the slice, and one for each function $N$, which pushes the slice forward by the amount $N$. Dirac's commutators are

$$[\xi,\eta]=\text{movement},\qquad [\xi,N]=\text{push by }\xi N,\qquad [N,M]=\text{movement by }q\,(N\nabla M-M\nabla N),$$

with $q$ the inverse metric of the slice. The third contains the metric, which is itself a quantum variable, and whether it holds in a quantum theory is disputed. The first two do not contain it.

> Using only the first two, there is no interaction or there are at least $n$ independent ones (`relativity`). With three dimensions of space that is three.
>
> With the third as well, and a metric that is not zero at any point, there are at least $n+1$ (`relativity_full`). With three dimensions of space that is four. This number is reached by the constraints that keep one point of the slice and the slice at that point ([Slice](Slice.lean) `stay`).

So one independent interaction would require a slice with no dimensions (`no_space`). The first statement is the safer one. It does not depend on the disputed commutator, on the metric or on how the pushes are defined.

The third commutator accounts for the step from three to four. Without it, constraints could interact in the movements alone, and the readings would be places. With it, two pushes make a movement, so places cannot be told apart without times.

## Result 3. Flat space and time

Without gravity there are ten constraints. The state of two systems is unchanged when everything is shifted in time or space, rotated or set in motion. Here the statement needs no small neighbourhood and no calculus.

> Take the shifts, the rotations and the changes of velocity, with $\varepsilon=1/c^2$ and $c$ the speed of light. Some of these moves can change the reading while all readings have a steady order exactly when $\varepsilon=0$ ([Newton](Newton.lean) `one_time_iff`).
>
> For two quantum systems at a finite speed of light, a steady order of all readings means that no two readings can be told apart and every move acts on each system separately (`quantum`).

**The proof in three steps** ([Turn](Turn.lean)).

1. *A half-turn does nothing to a line.* A quarter-turn done four times is no turn. On a line, a symmetry that is nothing when done four times is nothing when done twice (`four`). So a half-turn leaves every reading where it is.
2. *What a half-turn reverses cannot be seen.* Shifts in space, rotations and changes of velocity are all reversed by some half-turn (`reversed`, `unseen`). So none of them changes a reading.
3. *At a finite speed of light, time is among them.* A shift in space, seen by a moving observer, is a shift in space and a shift in time (`B_S`). This is the relativity of simultaneity. Neither shift in space changes the reading, so the shift in time does not either, and nothing is left.

If the speed of light is infinite, step 3 fails and time is left. Two readings at the same Newtonian time are then the same reading (`only_time`).

It is not assumed that the order respects the symmetries. A steady order does so automatically, since there is only one of them (`respects`).

**Counting the ten** ([Flat](Flat.lean)). At a finite speed of light the number is never one, because the energy is the commutator of a change of velocity and a momentum (`never_one`). If the energy interacts, at least three constraints do (`three`), and three is reached (`light_plane`). In Newton's case one is possible, and it is the energy (`newton`).

Dirac's forms of dynamics from 1949 are the standard examples. They show what a reading is in each case:

| Dirac's form | Free of interaction | Interactions | A reading is |
|---|---|---|---|
| Front | The seven that keep a plane of light | 3 | A plane that moves with a ray of light |
| Instant | Momentum and rotation | 4 | A moment as judged by some observer, with that observer's velocity |
| Point | Rotation and velocity | 4 | A point of space and time |
| Newton's mechanics | All but the energy | 1 | A time |

**Rotations matter.** With one direction of space there are none, and one interaction is possible at a finite speed of light (`one_direction`). The reading then tells when a ray of light passes. So theories with one dimension of space, such as the JT model in the [jt](../jt/README.md) study, are not covered by the result about flat space.

## Result 4. What is left of before and after

If readings are points of space and time, they have no single order, but some pairs can still be before and after.

> Take rules for "p is before q" on which all observers agree, whatever their place, direction and velocity, and which never say both that p is before q and that q is before p. Such a rule can put two events in order exactly when they are at different times and
>
> $$\frac{(\text{distance})^2}{c^2}\le(\text{difference in time})^2$$
>
> ([Cone](Cone.lean) `order_iff`). Every two events at different times can be ordered exactly when the speed of light is infinite (`all_iff`).

The reason is a half-turn again. If two events are too far apart for light, some moving observer finds them at the same time (`same_for_some`). For that observer half a turn about the middle exchanges them (`same_time`). A rule on which all agree would then have to say both. In the other direction, "later, and near enough for light" is such a rule and is transitive (`agreed`, `before_trans`).

Here agreement of all observers is an assumption. It does not follow from steadiness as in Result 3.

## Result 5. Finite systems whose constraints do not commute

The line study had commuting constraints and two parts of finite size. The same count now decides for constraints that need not commute, provided the commutator of any two is again one of them ([Noncommuting](Noncommuting.lean) `Closed`).

> Near a reading, some steady rule finds a middle one of every three readings that differ, and some readings differ, exactly when the number of independent interactions is one (`line_iff`).

- With two or more there is no steady rule, whether or not the constraints commute and with no condition on their commutators (`two`).
- With exactly one, the interacting constraint can be chosen to commute with all the others (`central`), and no commutator interacts (`commutators_idle`).
- So if every constraint is a sum of commutators, the number is never one (`never_one`).

So for finite systems an interaction that is alone cannot be a commutator. In relativity the energy is one, of a change of velocity and a momentum, and in Newton's mechanics it is not. For infinite systems this simple reason is not enough. In `one_direction` the energy is a commutator and interacts alone. Results 1 to 3 need the size of the set of movements, or the rotations.

## What this says about emergence

The question of the study is whether time emerges from quantum clocks. For constraints like those of relativity:

1. **A single time does not emerge.** This is a proof that it is absent, within the assumptions below, and not a failure to find it.
2. **With all coordinates on the same footing, points of spacetime are the least that can.** If two systems interact at all, their readings differ in at least as many directions as spacetime has. If they differ in exactly that many, the readings are points of spacetime near any reading. Time cannot come out without space.
3. **A single time belongs to a world without a speed limit.** In flat space the universal time of Newton is what the constraints give when $1/c^2$ is zero, and only then. That there is no universal time is therefore not a defect of the clock approach. It is what relativity requires of it.
4. **Before and after survive where light can connect.** The order that replaces the line covers only some pairs of events.

An observer or a clock that passes through a line of readings still has a time along it. The line study applies to each such path. What does not exist is a steady rule that gives one time to all readings.

Nothing here makes time pass or gives it a direction. The rule of Result 4 can be reversed, and the reverse is just as good.

## Limits

- **Quantum gravity is not constructed.** The results say what holds in any theory whose constraints have these commutators. Whether such a theory exists with an interaction, and which commutators it has, is open.
- **The metric is treated as a given function.** In the third commutator of Result 2 it should be an operator. The bound $n$ does not use it. The bound $n+1$ does.
- **The parts are assumed.** Quantum theory, a clock apart from the two parts, and the division into parts are inputs. It is also assumed that the constraints on the two parts have the commutators of the theory by themselves. In general relativity the metric enters every constraint, so this separation is an idealization.
- **Infinitesimal movements.** Results 1 and 2 need a constraint for each vector field. Loop quantum gravity has finite movements within the slice and no operator for infinitesimal ones, and is not covered.
- **The region has coordinates.** Results 1 and 2 are proved for a region on which $n$ coordinates are defined everywhere, and for smooth functions without a condition at infinity. A closed universe is not of this kind. The theorem of Grabowski and Grabowska cited below covers it on paper.
- **"Readings are points" is a local statement in Results 1 and 2.** It concerns the constraints and so the readings near one another. Only Results 3 and 4 are about all readings at once.
- **Infinite systems.** Operators are maps on vector spaces of any size without a condition of continuity. Questions about domains of unbounded operators are left aside. Result 5 has parts of finite size.
- **The example in `reached` is algebraic.** Its constraints are operators with the right commutators, and they are not shown to be Hermitian.
- **Fields.** For a field cut into two regions, every constraint that moves the boundary interacts, so the number is infinite when the boundary is a surface. This agrees with the bounds. It is an argument and not a theorem here.
- **A time can be chosen by hand.** One may fix an observer, or sort readings by a rule that is not steady. The results say that nothing in the constraints singles such a choice out.

## Prior work

The papers were read as follows: *passage* means that the statement was read in the paper, *abstract* that only the abstract was read, *search* that the statement is taken from a search result, and *memory* that nothing was fetched.

| Source | What it has | Relation |
|---|---|---|
| Grabowski and Grabowska, "The Lie algebra of a Lie algebroid", [arXiv:math/0203053](https://arxiv.org/abs/math/0203053), Theorem 6 and Corollary 7, after Amemiya 1975 and Grabowski 1978 (passage) | A finite-codimensional subalgebra $K$ of an algebra of vector fields lies between $IL$ and $L_{\bar I}$ for an ideal $I$ of finite codimension. The maximal ones are the fields that vanish at a point. | **The mathematics of Result 1 follows from this.** The proof there has the same outline. The Lean proof is independent and elementary. |
| Chen and Mann, [arXiv:2003.07452](https://arxiv.org/abs/2003.07452) (abstract) | If the smooth movements of a manifold act on a line in a nontrivial way, the manifold has one dimension. | The global statement next to Results 1 and 2, for actions on a line, from the theory of groups. |
| Keister, "Forms of relativistic dynamics", [arXiv:nucl-th/9406032](https://arxiv.org/abs/nucl-th/9406032) (passage) | $[P_j,K_k]=i\delta_{jk}H$. "Since H is interaction dependent for non-trivial systems, either P, K, or some combination of them must also be interacting." Dirac's three forms of 1949. | **This is the argument of `never_one` in Flat.** The count of three and the link to an order of readings are added. |
| McRae, [arXiv:0707.2869](https://arxiv.org/abs/0707.2869), a review of Bacry and Lévy-Leblond, "Possible kinematics" (1968) (passage) | A table of possible kinematics. The limit of low speeds is described as "passing from relativistic to absolute time". In the table for one direction of space, $[K,P]$ is $H$ for Minkowski and zero for Newton's universes. | The division of kinematics into those with absolute time and those without is theirs. |
| Stein, "On relativity theory and openness of the future" (1991), as described by Clifton and Hogarth, [doi:10.1007/BF01089733](https://doi.org/10.1007/BF01089733) (search) | There is only one way to define an objective "becoming" on flat spacetime that respects its symmetries. | **Close to Result 4.** Stein assumes a reflexive and transitive relation. Here the relation is assumed to go one way only, and transitivity is not needed for the bound. Zeeman's theorem of 1964 on maps that preserve the causal order is also related (search). |
| de la Hamette, Galley, Höhn, Loveridge and Müller, [arXiv:2110.13824](https://arxiv.org/abs/2110.13824) (abstract) | Quantum reference frames "with non-trivial orientation isotropy groups can only resolve isotropy-group-invariant properties of other subsystems". | The same idea as readings that cannot be told apart, for general symmetry groups. |
| Thiemann, [arXiv:2207.08299](https://arxiv.org/abs/2207.08299) (abstract) | Dirac's commutators can be derived only if the metric is not degenerate, and a quantum version has to deal with this. | The condition on the metric in `relativity_full`, and why the bound without it is worth having. |
| Many-fingered time (memory, and the sources in the [line](../line/README.md) note) | It has long been known that general relativity has a time for each point of space and no preferred one. | Results 1 and 2 are a version of this with a count and a proof of absence. |
| Einstein's point-coincidence argument (memory) | What is physical about spacetime is the meeting of things. | Result 1 has the same content for quantum constraints: the idle ones are those that keep a meeting point. |

One extended search found no earlier statement that ties the number of interacting constraints to what kind of reading emerges. No priority is claimed.

## What Lean does not cover

- That solutions of the constraints with clocks are the states $U(g)^{-1}\varphi$, with $U$ the action of the moves on the two parts. Lean starts from the action. Whether $g$ or its inverse is used changes only which side the idle moves are on.
- That general relativity has Dirac's commutators. The script derives them from vector fields in spacetime for polynomial examples.
- The step from "the idle constraints keep a point" to "nearby readings are points", which is the usual passage from an algebra to a group.
- That a sheet of readings that differ exists near every reading in the infinite setting of Results 1 and 2. For finite systems this is `two`.
- The table of Dirac's forms, apart from the front form (`light_plane`) and Newton (`newton`, `line`). The script checks that the sets in the other two rows are closed and have the stated size.
- Everything said about closed universes, fields and loop quantum gravity.

## Files

| File | Contents |
|---|---|
| [Spacetime.lean](Spacetime.lean) | Closed sets of vector fields: at least $n$ are missing, and exactly $n$ means a point. Ten audited declarations. |
| [Slice.lean](Slice.lean) | Dirac's constraints on a slice: at least $n$, and $n+1$ with the third commutator. Imports `Spacetime`. Seven. |
| [Covariance.lean](Covariance.lean) | The same for operators on two parts, the case of smooth functions, an example that reaches $n$, and no order for points. Imports `Slice` and `Line`. Thirteen. |
| [Turn.lean](Turn.lean) | A line has no half-turns, and at a finite speed of light it has no readings. Imports `Line`. Ten. |
| [Newton.lean](Newton.lean) | The case without a speed limit, the exact condition, and two quantum systems. Imports `Turn`. Six. |
| [Cone.lean](Cone.lean) | Which events can be ordered. Imports `Turn`. Eight. |
| [Flat.lean](Flat.lean) | The ten constraints of flat space and the count, with one direction of space as a control. Eleven. |
| [Noncommuting.lean](Noncommuting.lean) | Finite systems whose constraints do not commute. Imports `Count`. Twelve. |
| [check.py](check.py) | Exact arithmetic, with no Lean result used: the commutators from five-by-five matrices, many closed sets of constraints at three speeds of light, a shift in time as four half-turns, events exchanged and not exchanged, Dirac's commutators from spacetime, and two pairs of qubits whose constraints do not commute. |
