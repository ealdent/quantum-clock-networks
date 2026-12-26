# What is left when the symmetry is broken?

26 December 2026 · Research notes · Unreviewed, with Lean checks

**A curved spacetime is left, but time is usually lost.** The [spacetime](../spacetime/README.md) study found that a very symmetric pattern of timeless constraints is a spacetime with a light cone. Real spacetime has matter and gravity in it and is not so symmetric. Here the symmetry is broken: what two constraints do together may now differ from reading to reading.

- **The spacetime survives any breaking of this kind.** It becomes curved. The laws that hold for every curved spacetime follow from the commutators, including the conservation law behind Einstein's equations.
- **Where the curvature leaves no symmetry, time stops.** Suppose that the rest of the universe interacts with the clocks in the same way at every reading and obeys all timeless constraints exactly. Then nothing in it depends on what the clocks read. This holds for a quantum system of any size. The surroundings of a mass are an example.
- **The exception is a wave at the speed of light.** For the smallest pair of quantum systems, the curvature is either symmetric or differs from it by such a wave. It then obeys Einstein's equations for empty space, apart from possible radiation along with the wave. An explicit universe of this kind exists, and in it time does pass.
- **The sign of the background curvature decides.** With positive curvature no wave is possible either. With zero curvature a wave is possible, but then the pair exchanges nothing. With negative curvature both can occur together.

So a strong form of the idea that time emerges from quantum clocks fails: exact timeless constraints for all movements, with interactions that are the same everywhere, leave no time in a universe with ordinary matter. One of these assumptions has to be given up. Either the interactions change from reading to reading, as fields do, or fewer constraints hold.

Part of [Which part of a quantum clock fixes the history?](../README.md)

## The input

As in the spacetime study, a universe is made of clocks and two other parts, and its state obeys timeless constraints. A constraint is **idle** if the two parts do not interact in it. There are $n$ independent interactions, and four of them mean three dimensions of space and one of time.

The clocks read one number for each constraint. For $n=4$ these are ten numbers. Four say where and when, and six say how the clocks are turned and how fast they move. Each constraint shifts the readings. The assumptions are:

| Assumption | Meaning |
|---|---|
| Commutators with idle constraints are those of the symmetric pattern | Clocks can be turned and set in motion as in relativity, and the interacting constraints turn along |
| **The commutator of two interacting constraints is some constraint, which may be a different one at each reading** | This is where the symmetry is broken. In the symmetric pattern it is $\Lambda L_{ij}$ with one number $\Lambda$ |
| Different constraints shift the readings differently | The clocks read enough |
| **The operators of the other parts are the same at each reading**, with the commutators of the symmetric pattern | Used from Result 2 on. The interaction does not know what the clocks read |

In Lean the readings enter through the functions of them ([Bend](Bend.lean) `Readings`).

## Result 1. A curved spacetime survives

> **There is one best choice.** An idle constraint can be added to each interacting one such that the commutators of the interacting ones become idle at every reading. There is exactly one way to do so ([Bend](Bend.lean) `settle`).
>
> **What is left is a curvature.** The numbers $R_{ijkm}$ that say which idle constraint $[P_i,P_j]$ is obey all identities of the curvature of a spacetime ([Curve](Curve.lean) `around`, `change`, `pairs`).
>
> **Einstein's combination is conserved.** $\sum_b\eta_b P_b\,(R_{ab}-\tfrac12 R\,g_{ab})=0$ (`conserved`).

The first statement is the principle of equivalence in this setting. Near any event the constraints look like those without gravity, and in only one way. The third is the reason why Einstein could put this combination equal to the energy and momentum of matter. Here it follows from the commutators alone.

This does not give Einstein's equations. Any curved spacetime fits. At one reading twenty numbers are free when $n=4$.

> **The symmetry cannot be broken evenly.** Suppose that $[P_i,P_j]=f\,L_{ij}$ with a number $f$ that may depend on the reading, and $n\ge3$. Then no constraint changes $f$ (`even`).

So a slightly broken pattern is not one with a slightly varying $\Lambda$. Some directions have to differ from others.

## Result 2. Without symmetry there is no time

Now ask that the state of the whole universe obeys all constraints.

> Let the rest of the universe be any quantum system, of finite or infinite size, with operators that are the same at each reading. If the curvature is generic, no constraint changes any amplitude of this system. What the clocks read says nothing about it ([Frozen](Frozen.lean) `frozen`).

*Generic* means this. The curvature turns each plane into a sum of planes, and in the symmetric pattern each plane is multiplied by $\Lambda$. The curvature is generic if it multiplies no plane and no sum of planes by $\Lambda$. It is enough that this holds at each reading of some region, and then the statement is about that region (`generic_of`). The region around a mass is an example. In the planes of an observer at rest, the curvature is above $\Lambda$ for some and below it for the others (`planes`, and the [check](check.py) for observers in motion).

**How the proof goes.** Compute the effect of $[P_i,P_j]$ on the state in two ways. From the clocks it is the curvature. From the other system it is $\Lambda L_{ij}$. The difference is an idle constraint that must do nothing to the state (`left`). If the curvature is generic, all idle constraints do nothing. But an idle constraint turns one interacting constraint into another, so these do nothing either.

The proof is short, and in the language of geometry it says that a constant section needs symmetry. What it means here is less familiar. In the approach of Page and Wootters a state that does not change contains change as a relation between clocks and the rest. This works for one constraint and one clock. If there is a constraint for every direction and every turn, it fails as soon as spacetime is curved in a general way.

## Result 3. What the smallest pair allows

The smallest pair of the spacetime study consists of two two-level systems that exchange one excitation ([Exchange](../spacetime/Exchange.lean)). For this pair the exceptions can be listed.

> Take a state of clocks and pair that obeys all constraints, and a reading at which it is not zero ([Timeless](Timeless.lean) `wave`). Then there is a light ray $k$ such that
>
> 1. the curvature at this reading is the symmetric one plus a wave that travels along $k$. The wave has two polarizations, as a gravitational wave has,
> 2. $R_{ab}=3\Lambda\,g_{ab}+\rho\,k_ak_b$ with one number $\rho$. These are Einstein's equations for empty space with the cosmological constant $3\Lambda$ if $\rho=0$. Otherwise there is radiation along $k$ in addition.

> If the states of the two parts are not orthogonal to each other at a reading, the curvature there is exactly the symmetric one (`whole`).

So nothing at rest and nothing slower than light can break the symmetry for this pair. A state of a two-level system points along a light ray, and the idle constraints that leave it alone are those of a wave along this ray.

Einstein's equations are not assumed. That they come out is known from supergravity for states of this kind. The sign of $\rho$ is not fixed, so radiation with negative energy is not excluded.

## Result 4. The sign of the curvature decides

For this result the readings are real, and functions have complex conjugates ([Sign](Sign.lean)).

| Background curvature $\Lambda$ | Can the symmetry be broken? | Lean |
|---|---|---|
| Positive, as in an expanding universe | No, at no reading where the state is not zero | `positive` |
| Zero | Yes, but where it is broken the excitation is never in the second part, so nothing is exchanged | `flat` |
| Negative | Yes, with exchange. The weights of the two parts have the ratio $4:|\Lambda|$ | `calm`, and Result 5 |

As far as is known, our universe has a positive cosmological constant and is not symmetric. So it has no state of this kind for this pair.

## Result 5. A universe with a wave in which time passes

Theorems about broken symmetry would be empty if it could not be broken. It can.

> There is a universe of clocks and the smallest pair with $\Lambda=-1$ in which ([Seen](Seen.lean) `wave_exists`)
>
> 1. all assumptions of the table hold,
> 2. a state obeys all timeless constraints, and at each reading the excitation has a nonzero weight in both parts,
> 3. the curvature is not the symmetric one,
> 4. it obeys Einstein's equations for empty space exactly.
>
> In this universe the state changes along the path of every observer in free fall, at every reading ([Kept](Kept.lean) `moves`).

Points 3 and 4 are proved at the readings in one frame, which exist at every place and time. The spacetime is a gravitational wave of constant strength that Kaigorodov found. In terms of a frame $e_k,e_n,e_x,e_y$ with two light rays $e_k$ and $e_n$, its only nonzero commutators are

$$[e_x,e_k]=\alpha\,e_k,\qquad [e_x,e_n]=(2-\alpha)\,e_n+\varepsilon\,e_k,\qquad [e_x,e_y]=e_y ,$$

with $\alpha=\tfrac52$. The number $\varepsilon$ is the strength of the wave. Without a wave the pair has four independent states that obey all constraints. With a wave of any strength one of them is left ([check](check.py)). For other values of $\alpha$ there is radiation as well, in the amount $\rho=(\alpha-\tfrac52)\,\varepsilon$ (`ricci_at`).

So time does not need the full symmetry. It needs a part of it.

## Result 6. Matter

What would it take to get Einstein's equations with ordinary matter? Suppose that matter has numbers $T_{ab}$ for its energy and momentum.

> If $T_{ab}$ is conserved and the curvature focuses light in proportion to the energy that the light meets, $R_{ab}k^ak^b=T_{ab}k^ak^b$ for every light ray $k$, then Einstein's equations hold in full,
>
> $$R_{ab}-\tfrac12R\,g_{ab}+c\,g_{ab}=T_{ab},$$
>
> with a number $c$ that no interacting constraint changes ([Source](Source.lean) `matter`).

This is the algebra of Jacobson's argument of 1995. The pattern of constraints supplies conservation and a cosmological constant. The condition on light has to come from elsewhere. Jacobson gets it from the entropy of horizons. By Result 2 it cannot come from exact timeless constraints with fixed interactions, because with ordinary matter these leave no time.

## Result 7. Losing an idle constraint

The symmetry could also be broken in another way: some of the idle constraints might not hold.

> If at most one independent idle constraint is lost, the others contain their commutators, and space has three or more dimensions, then none is lost ([Gap](Gap.lean) `gap`).

So this symmetry cannot be broken a little. With three dimensions of space, at least two of the six are lost or none. Four can be left, and those that keep a light ray are an example ([check](check.py)). This is the largest of the symmetries that Cohen and Glashow study as "very special relativity".

## What this says about emergence

1. **Spacetime does not depend on the symmetry.** Its existence, its light cones and the conservation law behind gravity need only the commutators with idle constraints. No quantum state is needed for this.
2. **Time as a relation in a timeless state does.** If all constraints hold exactly and the interactions are the same everywhere, such a state needs symmetry. General curvature removes it completely, for a system of any size.
3. **What can be kept is a wave.** It is the only kind of breaking that the smallest pair tolerates, and Einstein's equations come out for it.
4. **Where to look next.** In a universe with matter, the operators through which systems interact have to depend on the reading, or some constraints have to go. Known physics does both. Interactions are carried by fields, and a quantum field in curved spacetime obeys one equation at each point and not ten. How much time is then left is the subject of the [next study](../matter/README.md). In short, one constraint in place of the interacting ones is enough.

For the main question of this folder this is a negative result with an exception. A universe that is one exact timeless state, with a constraint for every movement of the clocks and fixed interactions, has time only if its spacetime keeps some symmetry.

## Limits

- **The pattern with idle constraints is assumed to survive** at every reading. Result 7 looks at the other case, and only at the count.
- **Results 2 to 5 assume that the interactions are the same at every reading.** If the operators may depend on it, they can compensate any curvature, and there is no restriction ([proof](../matter/Vary.lean)).
- **All constraints have to hold.** A theory with fewer constraints is not covered by Result 2. The [next study](../matter/README.md) is about this case.
- **Result 2 is about exact statements.** How slowly time stops if the curvature is weak is not studied. For systems with infinitely many states approximate solutions may exist.
- **Results 3 to 5 are for one pair of systems.** Larger pairs have more states, and other kinds of breaking are possible for them. By analogy with supergravity, charged black holes are among them if an electric field is added.
- **The matrices of the smallest pair are not Hermitian.** No finite system has Hermitian ones ([Small](../spacetime/Small.lean)). So the weights are not probabilities in the usual sense.
- **Einstein's equations are derived only for the smallest pair, and only without matter.** Result 6 needs a condition on light that is not derived.
- **Quantum theory, clocks and the division into parts are inputs**, as in the rest of the folder.
- **The metric is a function and not an operator.** Gravity itself is not a quantum system here.
- **The mathematics is mostly known.** Elie Cartan's geometry covers Result 1, and the theory of Killing spinors covers most of Results 3 to 5.

## Prior work

*Abstract* means that only the abstract was read, *search* that the statement is taken from a search result, and *memory* that nothing was fetched.

| Source | What it has | Relation |
|---|---|---|
| Cartan's geometry, Schur's lemma, the Bianchi identities (memory) | Curved spaces as deformed symmetric ones, and what their curvature obeys. | Result 1 is this in the language of constraints. |
| Gielen and Wise, "Lifting general relativity to observer space", [arXiv:1210.0019](https://arxiv.org/abs/1210.0019) (abstract) | General relativity on the space of observers, with conditions under which a spacetime can be reconstructed. | **The nearest work for Result 1.** Their observers are the readings here without the turns. |
| Kibble 1961, Hojman, Kuchař and Teitelboim 1976 (memory) | Gravity from making the symmetry depend on the place, and from the commutators of the constraints. | The same direction, with other inputs. |
| Leitner, "Imaginary Killing spinors in Lorentzian geometry", [arXiv:math/0302024](https://arxiv.org/abs/math/0302024) (abstract) | The geometries with such spinors, among them Brinkmann spaces, which contain waves. | **The nearest work for Results 3 and 4.** A timeless state of the smallest pair is a spinor of this kind. |
| Hirsch and Zhang, [arXiv:2512.14569](https://arxiv.org/abs/2512.14569) (abstract, and a search result for the waves) | When data with negative background curvature have such spinors, with waves as an example in higher dimensions. | In four dimensions their waves are trivial under conditions on the behaviour far away. The wave of Result 5 does not fade far away. |
| Bryant, [arXiv:math/0004073](https://arxiv.org/abs/math/0004073) (abstract) | Metrics with parallel spinors, and that these need not obey the equations for empty space. | The case $\Lambda=0$, and why $\rho$ can be nonzero. |
| Gibbons and Hull 1982, Tod 1983 (memory), and later classifications such as Gauntlett and others, [arXiv:hep-th/0209114](https://arxiv.org/abs/hep-th/0209114) (abstract) | All solutions of supergravity that keep some supersymmetry. Waves are one class. With an electric field there are black holes. | The same method, and the source of the remark on larger pairs. |
| Brinkmann 1925, Kaigorodov 1962, Siklos 1985 (memory) | The waves. | Result 5 adds the clocks and the pair. |
| Jacobson, [arXiv:gr-qc/9504004](https://arxiv.org/abs/gr-qc/9504004) and [arXiv:1505.04753](https://arxiv.org/abs/1505.04753) (abstracts) | Einstein's equations from the entropy of horizons, and from the entanglement of the vacuum. | Result 6 is the algebraic part of the first. |
| Cohen and Glashow, "Very special relativity", [arXiv:hep-ph/0601236](https://arxiv.org/abs/hep-ph/0601236) (abstract, and memory for the list of symmetries) | Physics with only a part of the symmetry of relativity. | They use the largest part, which Result 7 permits. |
| Favalli, [arXiv:2508.12698](https://arxiv.org/abs/2508.12698) (abstract) | Time and space from constraints on energy and momentum in one dimension of space, with wave equations for particles. | The nearest program. The abstract does not mention curvature. |

Two searches for work that connects timeless constraints of the Page and Wootters kind with a loss of symmetry, or that derives Einstein's equations from them, found none. That is weak evidence. Result 2 is a short step from the theory of holonomy, and a specialist would find it easily. No priority is claimed.

## What Lean does not cover

- That functions on an actual region of spacetime meet the assumptions, except in the example of Result 5. There the readings, the functions and the shifts are constructed ([Bundle](Bundle.lean), [Frame](Frame.lean), [Motion](Motion.lean), [Wave](Wave.lean)).
- That the surroundings of a mass are generic for observers in motion. Lean has the observer at rest, and the script has six in motion.
- The names of the spacetimes, that $\Lambda>0$ is an expanding universe, and that $\rho$ is radiation. This is textbook physics.
- That one state is left in Result 5, and that four idle constraints can be left in Result 7. The script counts them.

## Files

| File | Contents |
|---|---|
| [Bend.lean](Bend.lean) | Commutators that depend on the reading, and the one best choice of constraints. Imports [Table](../spacetime/Table.lean). Four audited declarations. |
| [Curve.lean](Curve.lean) | The curvature, its identities and conservation, and why the breaking cannot be even. Imports `Bend`. Five. |
| [Frozen.lean](Frozen.lean) | Without symmetry there is no time, for any system. Imports `Curve`. Four. |
| [Timeless.lean](Timeless.lean) | What the smallest pair allows. Imports `Curve` and [Exchange](../spacetime/Exchange.lean). Eight. |
| [Sign.lean](Sign.lean) | Positive, zero and negative background curvature. Imports `Timeless`. Four. |
| [Bundle.lean](Bundle.lean) | Readings of place, time, direction and speed, and their shifts. Three. |
| [Frame.lean](Frame.lean) | What all sets of readings have in common: directions seen from a reading, and the idle constraints. Imports `Bundle` and `Timeless`. Eight. |
| [Motion.lean](Motion.lean) | The shifts in a spacetime with a wave. Imports `Frame` and `Sign`. Three. |
| [Wave.lean](Wave.lean) | They meet all assumptions. Imports `Motion`. Four. |
| [Kept.lean](Kept.lean) | The state that obeys all constraints, and that it changes. Imports `Wave`. Three. |
| [Seen.lean](Seen.lean) | The curvature of the example, and the summary of Result 5. Imports `Kept`. Four. |
| [Source.lean](Source.lean) | Einstein's equations from the focusing of light. Imports `Timeless`. Two. |
| [Gap.lean](Gap.lean) | All idle constraints or at least two fewer. Imports [Model](../spacetime/Model.lean). Three. |
| [check.py](check.py) | Exact arithmetic, with no Lean result used. It computes the curvature of the wave from the commutators above, finds all states of the pair that survive, and tests the curvature around a mass and twelve random ones. |
