# Can time come back in a universe with matter?

26 December 2026 · Research notes · Unreviewed, with Lean checks

**Yes, if one constraint takes the place of the four with interaction. Letting the interactions vary is not enough.** The study of [broken symmetry](../broken/README.md) ended with a problem. If a timeless universe obeys one constraint for every movement of its clocks, and its parts interact in the same way at every reading, then the curvature that comes with matter stops time. Two ways out were left open. The interactions may vary from reading to reading, or fewer constraints may hold. Both are worked out here.

- **Interactions that vary freely make the constraints empty.** Every history then obeys them, so they say nothing. If only numbers vary, as they do for a charge in an electric field, nothing is gained and time still stops.
- **Fewer constraints work, and there is only one way to do it.** The six constraints without interaction can be kept in every curved spacetime. For the smallest pair of quantum systems, one more can join them if it has one equation for each amplitude and uses the shifts of the clocks. It is Dirac's equation, the one that the electron obeys. Its form is not chosen. It follows from the demand that it agrees with the other six.
- **This constraint singles out time.** If its two numbers fit together, as they do for the electron, it conserves a weight. Seen along a direction, this weight is positive for every state exactly if the direction leads to later events, slower than light. So the difference between time and space can be read off from the states.
- **There is an explicit universe with matter where all of this happens.** It expands, it is filled with matter, and Einstein's equations hold in it with ordinary attraction. All ten constraints together would stop it. With the six and the one, a pair of quantum systems keeps changing along the path of everything slower than light, and no weight is lost.
- **Varying interactions can save the ten constraints in this universe only at a price.** If their strength changes with cosmic time only, it has to follow the rate of expansion at every moment. The state known for this case gains weight everywhere, so the weights are not probabilities.

This is a positive answer in a restricted sense. It shows that time, as a relation between clocks and the rest of a timeless universe, is compatible with matter and gravity. It does not derive quantum theory, clocks or the division into parts, and most of the physics is known in other words. See [Limits](#limits).

Part of [Which part of a quantum clock fixes the history?](../README.md)

## The input

As in the study of [broken symmetry](../broken/README.md), a universe is made of clocks and two other parts, and its state obeys timeless constraints. The clocks read ten numbers. Four say where and when, and six say how the clocks are turned and how fast they move. Each constraint shifts the readings. A constraint is **idle** if the two parts do not interact in it. Six are idle and belong to the turns and changes of velocity. Four are interacting and belong to the shifts in space and time.

The readings form a curved spacetime. This was derived in the earlier study from the commutators with the idle constraints, and it is the starting point here.

The **smallest pair** consists of two two-level systems that share one excitation. Its state has four amplitudes, two for each place where the excitation can be.

| Question | What is allowed to change | Answer |
|---|---|---|
| Result 1 | The interactions vary from reading to reading. All ten constraints hold | Free variation: the constraints are empty. Varying numbers: time stops as before |
| Results 2 and 3 | The interactions are fixed. Fewer constraints hold | One can join the six idle ones. It conserves a weight and singles out time |
| Result 4 | Matter is added | Its equation of motion and Einstein's equations belong together |
| Result 5 | An expanding universe with matter | Time passes with the six idle constraints and the one. With all ten it stops |
| Result 6 | The same universe. All ten hold and their strength varies with cosmic time | The strength has to follow the expansion |

## Result 1. Interactions that vary

> **Free variation says nothing.** Give the other systems any state at each reading, $\psi=U v$ with an invertible $U$ that depends on the reading and a fixed $v$. Then there are interactions, one for every shift of the clocks, such that $\psi$ obeys all constraints. They agree with one another for every pair of shifts, whatever the curvature is ([Vary](Vary.lean) `anything`).

So "the constraints hold with some interactions" excludes nothing. The statement gains content only from a rule for how the interactions may vary. This resembles Kretschmann's objection of 1917 to Einstein, that any theory can be written in a form that holds in all coordinates.

> **Varying numbers change nothing.** Suppose that the operators are the same at each reading up to numbers $A_i$ that may vary, and that the curvature is generic. Then all amplitudes of the other systems change by the same factor. The ratio of two amplitudes is the same at every reading (`numbers`).

The numbers $A_i$ act like the potential of an electric and magnetic field. The theorem also says that such a field has to vanish wherever an amplitude does not. It holds for a quantum system of any size.

The variation that ordinary physics has comes from other quantum systems, such as a field. If that system is counted as part of the rest of the universe, the operators are fixed again, and the earlier theorem applies.

## Result 2. Which constraint can be kept

> Take a constraint on the smallest pair of the form
>
> $$\sum_k \eta_k\,M_k\,P_k\,\psi = N\psi ,$$
>
> where $P_k$ are the four shifts, $\eta_k=\pm1$ their signs, and $M_k$ and $N$ matrices of fixed numbers. It agrees with the six idle constraints exactly if, up to four numbers, it is
>
> $$\sum_k\eta_k\,\tilde\sigma_k P_k\,\omega=\mu\,\pi,\qquad \sum_k\eta_k\,\sigma_k P_k\,\pi=\nu\,\omega .$$
>
> Here $\omega$ and $\pi$ are the amplitudes of the two parts, $\sigma_k$ are the Pauli matrices with the identity as the first, and $\tilde\sigma_k$ are the same with the opposite sign for space. This holds for every curvature ([One](One.lean) `single`).

*Agrees* means that the constraint and an idle one can be applied in either order with the same result. This is Dirac's equation in a curved spacetime. The numbers $\mu$ and $\nu$ couple the two parts. In particle physics they are the mass.

So mass appears here as the strength of the interaction between two parts. Each part alone moves at the speed of light. This picture of the electron is due to Penrose, who calls the two parts zig and zag.

Two more facts support that this is the right replacement:

- **It is contained in the ten.** Every state that obeys all ten constraints obeys this one, with $\mu=-4$ and $\nu=-\Lambda$ (`contained`).
- **Nothing lies between.** One could try to keep the shifts in some directions and drop the others. The idle constraints turn every direction into every other, so with two or more dimensions of space one has to keep all or none (`none_or_all`).

The curvature does not enter the condition. What stops time with ten constraints is that two interacting ones have a commutator, which is the curvature. If there is only one, this commutator does not arise.

## Result 3. What the constraint says about time

> **A weight is conserved.** Let $J$ and $K$ be the flows of the excitation in the two parts. If $\alpha\mu+\beta\nu^*=0$, then $\alpha J+\beta K$ is conserved in every spacetime ([Flow](Flow.lean) `conserved`).
>
> **The weight is positive along time.** The weight of a part along a direction $v$ is positive for all its states exactly if $v$ leads to later events and is slower than light (`time`, `time_too`).

These two together are what a probability needs: a total that stays the same, and no negative values. A positive total needs $\alpha,\beta>0$, so $\mu$ and $-\nu^*$ must have the same phase. With $\mu=m$ and $\nu=-m$ this is so, and the total is $J+K$.

This fits an earlier result. The ten constraints force $\mu=-4$ and $\nu=-\Lambda$, so a weight that is positive in both parts fits them only for $\Lambda<0$ (`negative`). The study of broken symmetry found an exchange together with a wave only for this sign. The one constraint does not tie $\nu$ to $\Lambda$. It works in an expanding universe too.

> **The exchange has a limit.** The excitation passes from one part to the other at the rate $2\,\mathrm{Re}(\mu\,\omega^\dagger\pi)$ (`exchanged`). This is at most $|\mu|$ times the length of the whole flow $J+K$, measured by the interval of spacetime (`rate`).

Where the whole flow has the speed of light, its length is zero and nothing passes. So this change needs something slower than light and an interaction $\mu$. The length of the flow is what a clock carried along it would call the amount of its own time.

## Result 4. Matter and Einstein's equations

Let matter be described by one number $\varphi$ at each event, with a potential energy $u(\varphi)$. Its energy and momentum are

$$T_{ab}=P_a\varphi\,P_b\varphi-g_{ab}\Bigl(\tfrac12\sum_c\eta_c(P_c\varphi)^2-u\Bigr).$$

> **What matter loses.** In every spacetime $\sum_b\eta_bP_bT_{ab}=P_a\varphi\,(\square\varphi+u')$. Energy and momentum are conserved as far as $\varphi$ obeys its equation of motion $\square\varphi=-u'$ ([Energy](Energy.lean) `balance`).
>
> **Gravity moves matter.** If Einstein's equations hold with this $T_{ab}$, then $\varphi$ obeys its equation of motion wherever it changes (`moved`).
>
> **Matter gives gravity.** If $\varphi$ obeys its equation of motion and light is focused in proportion to the energy that it meets, then Einstein's equations hold in full, up to a cosmological constant (`einstein_holds`).

The first two are textbook facts, and the third is the algebra of Jacobson's argument. The point here is where they come from. The conservation law was derived from the commutators of the constraints. The condition on light is still an input.

## Result 5. A universe with matter in which time passes

> For every number $k$ there is a universe of clocks whose space is flat and expands at a rate $H$ with $H'=-kH^2$. In it
>
> 1. all assumptions about the readings hold ([Cosmos](Cosmos.lean) `curved`),
> 2. the matter number $\varphi$ grows at the rate $H$ and obeys its equation of motion, for $u=\frac{3-k}{2k}H^2$ and $k\neq0$ ([Filled](Filled.lean) `motion`),
> 3. Einstein's equations hold with this matter and without a cosmological term (`einstein_is`),
> 4. all ten constraints with fixed interactions would stop everything, for any quantum system, unless $k=1$ and $\Lambda=0$ (`stopped`).

The size of this universe grows as the power $1/k$ of time. For $k=\tfrac32$ the matter has no pressure, like dust. For $k=2$ its pressure is a third of its energy, like light. The energy is positive ([check](check.py)).

Now put the smallest pair in it.

> **Time passes.** With $\mu=m$ and $\nu=-m$, there is a state that obeys the six idle constraints and Dirac's equation at every reading ([Swing](Swing.lean) `seven`). In it
>
> 1. the shares of the two parts are $\cos^2\theta$ and $\sin^2\theta$, where $\theta$ turns at the rate $m$ in cosmic time, whatever the expansion does (`amounts`, `p_z6`, `p_z7`),
> 2. for $m\neq0$ the state changes along every direction slower than light, at every reading where it is not zero (`passes`),
> 3. the whole weight is conserved (`kept`).

So the same universe that ten constraints would freeze contains change once there is one. The change is relative. The state as a whole is a fixed solution. What changes is how the excitation is shared between the two parts at one reading of the clocks compared with another. The clocks include one with a hand that turns with cosmic time, and the share follows this hand.

## Result 6. Ten constraints whose strength varies

What if one insists on all ten? Let the interactions have the form they have for the smallest pair, with strengths $A$ and $B$ that change with cosmic time:

$$P_k\,\omega=A\,\sigma_k\pi,\qquad P_k\,\pi=B\,\tilde\sigma_k\omega .$$

> **The strength follows the expansion.** At every reading where the state is not zero, $4AB=H^2$ ([Tied](Tied.lean) `tied`).
>
> **This case exists.** For $A=B=\tfrac12H$ there is a state that obeys all ten ([Swing](Swing.lean) `ten`). In it the weight of each part grows at every place (`grows`).

So interactions that vary can compensate the curvature, but only if they are tuned to it at every moment. Here the interaction would have to know the rate of expansion. The conserved combination in this state is the difference of the two weights, which is not positive for all states. Such states are known in the theory of gravity as pseudo-Killing spinors of an expanding universe.

## What this says about emergence

1. **Which clock movements have a constraint decides whether there is time.** The constraints without interaction carry the geometry and can all be kept. For the interacting ones it is one equation that is compatible with a general spacetime, and not one for each direction.
2. **The one equation is fixed by the rest.** For the smallest pair it does not have to be guessed. The equation of the electron follows from the demand that a constraint agrees with the idle ones.
3. **The direction of time follows from it.** The pattern of interactions gave a light cone in the [spacetime](../spacetime/README.md) study. The states now give it again in another way, as the set of directions along which a weight is always positive.
4. **A general universe does not forbid this.** Neither matter nor expansion nor a cosmological constant enters the condition of Result 2. That Dirac's equation has solutions in a general spacetime with a slice for the initial data is a textbook theorem and is not proved here.
5. **What is lost in exchange is uniqueness.** Ten constraints leave a few numbers free. One leaves the whole state on a slice of space free. A universe of this kind needs initial data, as in ordinary physics.

For the main question of this folder: that time is a relation inside a timeless state is consistent with special relativity, with curvature and with matter, provided the interacting constraints reduce to one equation of the kind above. That is a proof of consistency with explicit examples. It is not a proof that time in our universe arises in this way.

## Limits

- **Uniqueness is proved for the smallest pair** and for constraints with one equation for each amplitude, fixed matrices and first shifts only. With other numbers of equations there are others, such as the twistor equation. Larger systems have other equations, such as Maxwell's. The four numbers in the theorem may also be zero, and then the equation is weaker than Dirac's.
- **The idle constraints are assumed to survive.** This is the principle that clocks can be turned and set in motion in the same way everywhere.
- **The pair does not act back on the universe.** Its own energy is not in Einstein's equations. The matter is a number at each event and not a quantum system. The state of Result 5 also has no energy on average, because it mixes positive and negative energies equally. The study of [a pair whose own energy curves the spacetime](../own/README.md) treats states with energy.
- **Gravity is not quantized.** The spacetime is given by the commutators, and the metric is a function. The [same study](../own/README.md) treats the size of the universe as a quantum quantity.
- **There is one pair and one excitation.** This is the setting of a single particle. Creation of pairs, which an expanding universe causes, is left out.
- **The weight along a direction is a density.** To call it a probability one has to sum it over a slice of space. The state here spreads evenly over infinite space, so its sum is infinite.
- **Result 6 is for strengths that depend on cosmic time only**, in this one universe.
- **The readings of the example contain extra numbers.** Nine numbers describe place and time where four would do. The others are the matter, the rate of expansion, a thinning factor, the hand of a clock and a size. They are functions of time that are listed separately so that every function in the proofs is a polynomial.
- **Quantum theory, clocks and the division into parts are inputs**, as in the rest of the folder.
- **The physics is mostly known.** Dirac's equation in curved spacetime goes back to Fock and Weyl, the expanding universes to Friedmann. What the study adds is the setting of timeless constraints, the comparison between one and ten, and the formal proofs.

## Prior work

*Abstract* means that only the abstract was read, *search* that the statement is taken from a search result, and *memory* that nothing was fetched.

| Source | What it has | Relation |
|---|---|---|
| Weyl 1929, Fock 1929 (memory) | Dirac's equation in curved spacetime. | The constraint of Result 2, obtained there by another route. |
| Wigner 1939, Bargmann and Wigner 1948 (memory) | Which equations for a particle respect the symmetry of flat spacetime. | Result 2 is a small case of this kind of theorem, with the symmetry of turns at each event. |
| Favalli, [arXiv:2508.12698](https://arxiv.org/abs/2508.12698) (abstract) | Schrödinger's, Klein and Gordon's and Dirac's equations from constraints on total energy and momentum, with quantum clocks and rods, in one dimension of space. | **The nearest work for Results 2 and 5.** The abstract does not mention curvature or matter. |
| Smith and Ahmadi, [arXiv:1904.12390](https://arxiv.org/abs/1904.12390) (abstract) | Quantum clocks that move through a curved spacetime, with time dilation as a relation between clocks. | The same view of time, with the spacetime given. |
| Skenderis and Townsend, [arXiv:hep-th/0602260](https://arxiv.org/abs/hep-th/0602260) and [arXiv:hep-th/0610253](https://arxiv.org/abs/hep-th/0610253) (abstracts) | All flat or closed expanding universes with a scalar field obey first-order equations that come from pseudo-Killing spinors. These obey an equation of Dirac's type with an anti-Hermitian mass. | **They have the state of Result 6.** That the strength is forced to be half the rate of expansion is probably implied there. |
| Düll, Schuller, Stritzelberger and Wolz, [arXiv:1611.08878](https://arxiv.org/abs/1611.08878) (abstract) | The equations of gravity computed from the equations of matter. For the matter of the standard model this gives general relativity. | **Goes much further than Result 4**, in the same direction. |
| Hojman, Kuchař and Teitelboim 1976 (search) | General relativity from the demand that constraints have the commutators of deformed slices of space. | The same direction for the constraints of gravity itself. |
| Jacobson, [arXiv:gr-qc/9504004](https://arxiv.org/abs/gr-qc/9504004) (abstract) | Einstein's equations from the entropy of horizons. | The source of the last step of Result 4. |
| Leitner, [arXiv:math/0302024](https://arxiv.org/abs/math/0302024) (abstract), and Carmona Jiménez, [arXiv:2605.07813](https://arxiv.org/abs/2605.07813) (abstract) | Spacetimes with imaginary Killing spinors, and spaces where the strength varies and a field like that of electricity is added. | The mathematics of ten constraints with strengths that vary. The second paper is about spaces without time. |
| Penrose, The Road to Reality (search) | The electron as two parts that move at the speed of light and turn into each other, at a rate set by the mass. | The picture under Result 2. |
| Kretschmann 1917 (memory) | That general covariance alone has no physical content. | Compare Result 1. |

Five searches were made for this study, and none found the comparison between ten constraints and one. That is weak evidence. A specialist in spinors would find most of these results easy. No priority is claimed.

## What Lean does not cover

- The names: that the one constraint is Dirac's equation, that $\mu$ is a mass, that the example is the expanding universe of the textbooks, and that $-2k$ in `einstein_is` stands for $-8\pi G$. The [check](check.py) computes the curvature again in the usual way and finds the usual sign.
- That solutions of the one constraint exist in a general spacetime.
- That $\cos^2\theta$ and $\sin^2\theta$ are the shares. Lean has the weights $s^2c_1^2$ and $s^2c_2^2$, with one factor $s$ for the thinning, and that the shifts turn the pair $(c_1,c_2)$ at the rate $m$.
- That the strengths of Result 6 are not possible in other forms, or in other universes.

## Files

| File | Contents |
|---|---|
| [Vary.lean](Vary.lean) | Interactions that vary from reading to reading. Imports [Frozen](../broken/Frozen.lean). Three audited declarations. |
| [One.lean](One.lean) | The one constraint that agrees with the idle ones in every spacetime. Imports [Frame](../broken/Frame.lean). Six. |
| [Flow.lean](Flow.lean) | What it conserves, the directions of time, and the limit on the exchange. Imports `One` and [Sign](../broken/Sign.lean). Eight. |
| [Energy.lean](Energy.lean) | Matter, its equation of motion and Einstein's equations. Imports [Source](../broken/Source.lean). Three. |
| [Expand.lean](Expand.lean) | The shifts of the readings in an expanding universe. Imports `Frame` and `Sign`. Four. |
| [Cosmos.lean](Cosmos.lean) | Its curvature, and that it meets all assumptions. Imports `Expand`. Seven. |
| [Filled.lean](Filled.lean) | Matter fills it, Einstein's equations hold, and ten constraints would stop it. Imports `Cosmos`, `Energy` and `Frozen`. Eight. |
| [Swing.lean](Swing.lean) | A state in which time passes, and one for ten constraints with varying strength. Imports `Cosmos` and `Flow`. Ten. |
| [Tied.lean](Tied.lean) | The strength has to follow the expansion. Imports `Swing`. Five. |
| [check.py](check.py) | Exact arithmetic, with no Lean result used. It finds all constraints that agree with the idle ones by solving linear equations, computes the curvature of the universe from the frame of an observer at rest, counts the states for ten constraints, and tests the state that swings. |
