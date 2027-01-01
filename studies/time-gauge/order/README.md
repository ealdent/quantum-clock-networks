# When do the readings of a clock have an order?

25 December 2026 · Research notes · Unreviewed, with Lean checks

**When the rest of the universe has parts that interact, and not otherwise.** Take a constraint that joins every pair of clock readings with equal weight, so that no reading is next to any other and no time appears in it. If the rest of the universe is one undivided system, or has parts that do not interact, no rule of any kind can put the readings in order. If two parts interact, the constraint alone says which reading lies between which, and one of its solutions alone puts the readings in order. Both directions are proved in Lean for two parts of any finite size and any energy operator.

Part of [Which part of a quantum clock fixes the history?](../README.md)

## Why this question

The [field](../field/README.md) study found entanglement that grows with the reading. The two rays it compares are different regions at each reading, cut from one unchanging state, and the clock's reading was the size of the region. So the growth may say something about regions and nothing about time. A better test has three requirements.

1. The parts are the same at every reading.
2. The states at different readings differ in every permitted description.
3. The order of the readings comes out. It is not put in by numbering them, and no time appears in the equation.

The [parts](../parts/README.md) study meets the first two. It takes the readings as numbered. This note is about the third.

## Setting

$K$ is a finite set of readings. They are names, and nothing says which comes first. A world gives one unitary $V_k$ for each reading, from the space of solutions to the system. The constraint contains only the blocks $B_{lk}=V_lV_k^{-1}$:

$$
\Psi_l=\frac1N\sum_{k}B_{lk}\Psi_k\quad\text{for every reading } l .
$$

Its solutions are exactly $\Psi_k=V_k\varphi$ with $\varphi$ arbitrary ([Rule](Rule.lean) `solutions`). Every pair of readings has a block of the same size, so the equation has no neighbours, no first reading and no parameter. A different constraint with the same solutions could join only some pairs of readings, and then its form alone could carry an order. This one is chosen because it adds nothing to the solutions and the dial.

A frame redescribes the system separately at each reading. The permitted frames form a group $H$, and here they are the unitaries that act on each part separately. Two worlds are the same when permitted frames carry one constraint to the other (`same_iff_blocks`).

**A rule** takes a world and returns a relation between readings, such as "$l$ is before $k$", or among three readings, such as "$j$ is between $i$ and $k$". Two things are asked of it. It gives the same answer in every permitted description, and it does not use the names of the readings. It may be any function at all, computable or not.

## Results

| Statement | Lean |
|---|---|
| **Undivided system.** If every frame is permitted, every rule treats all readings alike, for every constraint. | [Rule](Rule.lean) `undivided`, `undivided_between` |
| **The exact condition.** Some rule puts the readings of a world in order exactly when no renaming of the readings, except the identity, gives back the same world. | `orderable_iff` |
| **No interaction.** If $X=a\otimes1+1\otimes b$ and $V_k=e^{-it_kX}$, every renaming is a symmetry. No rule orders the readings or says which is in the middle, whatever the $t_k$ are. | [Emerge](Emerge.lean) `no_interaction_no_order` |
| **Interaction.** For Hermitian $X$ on two parts of any finite sizes: the parts interact exactly when there is a range $T>0$ in which one fixed rule, applied to the constraint, says that $j$ is between $i$ and $k$ just when $t_j$ is between $t_i$ and $t_k$. | `order_iff_interaction` |
| **Durations.** In such a range two pairs of readings are equally far apart exactly when their blocks have equal content. | `durations` |
| **Uniqueness.** Betweenness fixes the order up to reversal. With equal ticks in order it fixes time up to an origin, a unit and a direction. | [Rule](Rule.lean) `chronology`, `ticks` |
| **One solution is enough.** The parts interact exactly when there is a single solution, and a range $T>0$, in which the two parts are more entangled at one reading than at another just when its time is later. | [Emerge](Emerge.lean) `one_solution` |
| Without interaction no rule orders the readings of any solution. | `no_interaction_no_history` |

**The rule.** Write a block as a matrix with the first part's indices as rows and the second part's as columns. It has rank one exactly when the block acts on each part separately. The *content* of the block is the sum of the squared sizes of its two-by-two minors. Frames on the parts do not change it (`content_local`), and it depends only on $|t_i-t_j|$ (`gap_law`). The rule says that $j$ is between $i$ and $k$ when the contents of $B_{ij}$ and $B_{jk}$ are both smaller than that of $B_{ik}$. It does not mention $X$ or any time.

**Why it works.** The content is an analytic function of the separation, is zero at zero separation and is never negative. Such a function either stays zero or increases strictly for a while (`climbs`). If it stays zero, every block is a product, and the derivative of the minors at zero shows that $X$ is a sum of one term for each part (`quiet`).

**An example.** For two two-level parts with $X=c\,ZZ$ the content of a block is $16\sin^2(2ct)$. The rule is right for separations up to $\pi/4|c|$. The [script](check.py) shuffles six unevenly spaced readings, hides each behind a random frame on the parts, and recovers every betweenness and every equality of durations, in nine cases with three couplings.

## Direction

The theorem above gives the order up to reversal. For two two-level parts with $X=a\,XX+b\,YY+c\,ZZ$ the question of direction has an exact answer.

> On a dial of evenly spaced readings with short enough ticks, some rule gives the order together with its direction exactly when $a$, $b$ and $c$ are all different from zero ([Arrow](Arrow.lean) `direction_iff`).

- **When all three are nonzero** the rule is explicit. The imaginary part of Makhlin's first invariant of a block, with its sign turned, is $4\sin(4at)\sin(4bt)\sin(4ct)$ (`sense_law`). For separations below $\pi/4\max(|a|,|b|,|c|)$ its sign says which of two readings is later (`direction`).
- **When one is zero** a half turn of one part about one axis carries $X$ to $-X$ (`turned`). The world read backwards is the same world (`mirror`), and no rule can tell the ends of the dial apart.

So an Ising or XY coupling gives an order without a direction, and an exchange coupling gives both.

Two cautions. If a rule exists, so does the opposite rule. What is fixed is that the two ends can be told apart, and which end is called earlier remains a name. And the sign reverses if $i$ is replaced by $-i$ throughout the constraint, so the direction is relative to that choice.

One solution also tells its ends apart, whatever the coupling, because its entanglement is least at one end. In the theorem the solution starts as a product at time zero and the readings lie on one side of it. On the other side the entanglement grows away from it too.

## Interaction is necessary and not sufficient

Interaction gives an order here because the readings lie along one law $e^{-itX}$. Without that the readings can be related by interactions and have no order. Take three readings with $V_1=e^{-isXX}$, $V_2=e^{-isYY}$, $V_3=e^{-isZZ}$. A frame on the parts turns the axes round and carries the world to itself with the readings turned round, so no rule orders them ([Axes](Axes.lean) `no_order`). The script checks that all three pairs have equal content above zero when $\cos s=3/5$.

## What this says about emergence

- **What comes out.** The order of the readings, equality of durations and, for some interactions, a direction. They are facts about a constraint that contains no time, and they are the same in every description that respects the parts.
- **What it takes.** A set of readings, and a division of everything else into parts that interact. Take away the division or the interaction and nothing is left: from the solutions and the dial, a clock and one other system give no order, by any rule.
- **A way to see it.** In terms of the solutions, each reading is one way of dividing the same space of solutions into two parts. Two readings are the same place when the divisions agree. Interaction makes the division move from reading to reading, and the order is the order of places along its path. The parts are the same two systems throughout. What changes is how they sit in the space of solutions.
- **What does not come out.** Nothing here passes from one reading to the next. All readings are in the constraint together, and the result is an order among them. Whether an order of this kind is all there is to time is not a mathematical question that these theorems settle.

For the [JT clock](../jt/README.md) with a sharp gain, matter is still at fixed fractions, so a solution has the same matter vector at every reading up to a phase. `history_no_order` then applies: for any division that the JT frames respect, no rule orders the readings by the matter. This sentence is a written consequence.

## Limits

- **The worlds are chosen.** The interaction theorem is about constraints built from a law $e^{-itX}$. It shows that such a constraint remembers the order of the readings when the parts interact and has forgotten it completely when they do not. It does not show that a constraint must be of this kind, and the three-axis example is one that is not. Which constraints put their readings on a line is the question this leaves. The [line](../line/README.md) study answers it for commuting constraints.
- **The dial and the division are given.** Neither is derived. The [selection](../../../processed/clock-emergence/selection/README.md) study treats the choice of dial.
- **The range is finite.** $T$ exists and depends on $X$, with no general formula given. Beyond it the rule fails, since the content of a finite system comes back. For $c\,ZZ$ it returns to zero after a quarter turn, and two readings that far apart are the same place. Whether infinite parts give an unlimited range is not studied.
- **Exact values.** The rules compare exact numbers. How many readings can be ordered when the numbers are known to finite accuracy is not worked out.
- **Who can apply the rule.** The first rule reads the blocks of the constraint, which are properties of all solutions together. The second reads one solution, and needs many copies to estimate an entanglement. Neither is a procedure for an observer inside one copy.
- **Evenly spaced dials.** The direction theorem needs them. On an uneven dial a rule could use the pattern of gaps to tell the ends apart.
- **Two-level parts.** The direction theorem covers this coupling and no terms on the separate parts. Larger parts are open.
- **Finite dimensions, two parts, exact unitaries.**

## Prior work

- That a reference system induces its own division of the space of solutions into subsystems is from Ali Ahmad, Galley, Höhn, Lock and Smith, [arXiv:2103.01232](https://arxiv.org/abs/2103.01232). The picture of a reading as a division is an instance.
- The content of a block is Zanardi's operator entanglement, [arXiv:quant-ph/0010074](https://arxiv.org/abs/quant-ph/0010074), times $2D^2$ for parts of total dimension $D$. That paper has its invariance, its zero set and the value for $ZZ$. It does not discuss time or order. The [check of prior work](../prior/README.md) gives the derivation.
- Makhlin, [arXiv:quant-ph/0002045](https://arxiv.org/abs/quant-ph/0002045), gives the invariants of two-level pairs. The rule for direction uses the first. The product of three sines is equation 30 of Zhang, Vala, Sastry and Whaley, [arXiv:quant-ph/0209120](https://arxiv.org/abs/quant-ph/0209120), after a substitution.
- Briggs and Rost, Found. Phys. 31, 693 (2001), remark that without an interaction between a system and its clock the time dependence "can be transformed away". Marletto and Vedral, [arXiv:1610.04773](https://arxiv.org/abs/1610.04773), postulate that entanglement between two parts of the rest grows with time. Neither recovers an order.
- Bennett and coauthors, [arXiv:quant-ph/0107035](https://arxiv.org/abs/quant-ph/0107035), give the normal form $h_1\ge h_2\ge|h_3|$ with the sign of $h_3$ equal to that of the determinant of the coupling matrix. Their section VII gives the rate at which $H$ can simulate $-H$ using operations on the parts, $1-2h_3$ when the three sum to one. That is full rate exactly when $h_3=0$, the same condition as here. I read these passages and not the whole paper.
- The [chronology](../../../processed/clock-emergence/chronology/README.md) study orders snapshots of one system up to reversal from their overlaps. It needs one description to hold for all snapshots. The rules here allow a different frame at every reading.
- Page and Wootters, and the discussion in Höhn, Smith and Lock, [arXiv:1912.00033](https://arxiv.org/abs/1912.00033), are the source of the setting.

A wider [check](../prior/README.md) found the invariant and the method of ordering in print, and no earlier statement that the readings can be ordered exactly when the parts interact. No priority is claimed.

## Files

| File | Contents |
|---|---|
| [Rule.lean](Rule.lean) | Worlds, frames and rules for any group, the no-order theorems, the exact condition, uniqueness up to reversal, equal ticks, the constraint and its solutions. Fifteen audited declarations. |
| [Emerge.lean](Emerge.lean) | Two parts of any finite sizes: the content of a block, the interaction theorem, durations, one solution. Twenty-four audited declarations. |
| [Arrow.lean](Arrow.lean) | Two two-level parts: the product of three sines and the exact condition for a direction. Fourteen audited declarations. |
| [Axes.lean](Axes.lean) | Three readings joined by interactions with no order. Six audited declarations. |
| [check.py](check.py) | Exact arithmetic: the invariances and closed forms, the constraint for five readings, recovery of order, durations and direction from shuffled readings behind random frames, and the four negative cases. |

Each Lean file imports the one before it, in the order Rule, Emerge, Arrow, Axes. [verify.py](../verify.py) compiles them in that order.
