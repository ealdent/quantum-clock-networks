# Which timeless equations put their readings in a line?

25 December 2026 · Research notes · Unreviewed, with Lean checks

**Those with exactly one independent interaction.** Take any number of commuting timeless constraints on a universe made of clocks and two other parts. If no combination of them makes the two parts interact, all readings are the same place and there is nothing to order. If there is one independent interaction, the readings are in a line near every reading, and the constraints show the order. If there are two or more, no rule of any kind orders them, unless its answers flip under arbitrarily small changes of the readings.

**And a line of readings obeys Schrödinger's equation, under one further condition.** Suppose the readings are in a line and a reading halfway between two others divides the change between them into two equal changes. Then there is one energy operator and one number for each reading, and every solution changes with that number by Schrödinger's equation. The number is fixed up to a zero, a unit and a direction. Neither the numbers nor the equation is assumed.

Part of [Which part of a quantum clock fixes the history?](../README.md). It answers the question that the [order](../order/README.md) study left open.

## What is measured

The parts are the same two systems at every reading. A reading $x$ has a unitary $V_x$ from the space of solutions to the two parts, and the constraint contains only the changes $V_yV_x^{-1}$. Each part may be redescribed separately at each reading, so only one kind of fact about two readings has a meaning: how far the change between them is from anything the parts could do separately. Call it their **difference** $f(x,y)$. It is the content of the [order](../order/README.md) study, a sum of squared two-by-two minors. It is zero exactly when the change acts on each part separately, and no permitted redescription alters it ([Law](Law.lean) `gapOf_frames`).

A reading $y$ is **between** $x$ and $z$ when $x$ and $z$ differ from each other more than either differs from $y$. So three readings have a middle one unless the two largest of their three differences are equal.

## Result 1. If every three readings have a middle, all of them are in a line

Let the dial have no gaps (a connected space). Let a rule pick a middle one of every three different readings, and let it be **steady**: a small change of the readings does not alter the answer.

| Statement | Lean ([Line](Line.lean)) |
|---|---|
| The rule is the betweenness of a linear order. Before and after are open. | `Steady.line` |
| A middle reading has exactly two sides. | `Steady.sides` |
| $y$ is between $x$ and $z$ exactly when every connected set of readings that contains $x$ and $z$ contains $y$. | `Steady.route` |
| **Any two steady rules give the same order**, up to reversal. | `Steady.unique` |
| If a steady rule says which of two readings is later, "later" is transitive. This need not be assumed. | `later` |
| If the dial stays in one piece whichever reading is removed, there is no steady rule. | `no_rule` |
| So there is none on a plane, or on any dial that contains a sheet of readings that all differ. | `no_sheet` |

Nothing here is about quantum theory. It says two useful things about it. The order does not depend on which quantity is used to find it, provided the quantity works at all. And the only thing that can prevent an order is a tie.

A rule that is not steady can always be made up. One can sort the points of a plane by the first coordinate and then by the second. Its answers depend on equalities between real numbers, so no measurement of finite accuracy gives them.

## Result 2. The count decides

Take $r$ constraints, each with a clock of its own,

$$(P_a+X_a)\,\Psi=0,\qquad a=1,\dots,r,$$

with $X_a$ commuting Hermitian operators on the two parts. A reading is a list of numbers $k=(k_1,\dots,k_r)$, one for each clock, and the solutions are $\Psi_k=e^{-i(k_1X_1+\dots+k_rX_r)}\varphi$. Some combinations of the $X_a$ may be sums of one term for each part. The **number of independent interactions** is the number of independent combinations left when those are ignored.

> Near every reading, some steady rule finds a middle one of every three readings that differ, and some readings do differ, exactly when the number of independent interactions is one ([Count](Count.lean) `line_iff`).

- **None** (`none`). Every reading is a redescription of every other.
- **One** (`one`, `steady`). One number $u(k)$ orders the readings, and the differences show it. Readings with equal $u$ are the same place. It does not matter how many constraints there are.
- **Two or more** (`two`, `sheet`). Near every reading there is a sheet of readings that all differ. Result 1 then excludes every steady rule and not only the one used here.

What counts is interactions and not constraints. The three constraints with $ZZ$, $Z\otimes1$ and $1\otimes Z$ give a line. The two with $XX$ and $ZZ$ give none (`both_no_order`), although each of them alone does.

## Result 3. A line obeys Schrödinger's equation

Now let the constraint be arbitrary. No law, number or order is assumed. The conditions are ([Law](Law.lean) `Timeless`):

1. The dial has no gaps, and nearby readings are little different.
2. Different readings differ, and of any three one pair differs strictly most.
3. **Halves are equal.** If $y$ is as different from $x$ as from $z$, the change from $x$ to $y$ is the same as the change from $y$ to $z$.
4. The descriptions have been chosen without jumps, and the dial is short: every change is within a fixed distance of no change.

> Then there are a Hermitian operator $X$ that makes the two parts interact and a number $\tau_x$ for each reading, with
>
> $$V_y=e^{-i(\tau_y-\tau_x)X}\,V_x .$$
>
> The numbers are continuous and fill an interval, and $y$ is between $x$ and $z$ by the constraint exactly when $\tau_y$ is between $\tau_x$ and $\tau_z$ (`emerges`).

Along these numbers every solution satisfies $i\,\dfrac{d\Psi}{d\tau}=X\Psi$ (`equation`). Another choice of numbers and operator that gives the same small changes differs by a unit (`unit`). In the other direction, every $X$ that makes the parts interact satisfies all the conditions on a short enough stretch (`converse`).

**How the proof goes.** Condition 2 puts the readings in a line. By continuity there is a reading halfway between any two, and condition 3 says that the change to it is a square root of the whole change. Close to no change a square root is unique (`root`). Halving again and again fixes the change to a dense set of readings as powers of one operator, and continuity gives the rest (`cell`, `reach`). The number of a reading is the fraction of the whole change that has been made when it is reached.

**What condition 3 means.** It is the statement that no reading is special, made without mentioning a time. It fails when the law itself varies along the dial. The [script](check.py) has an example, eight steps by $XX$ followed by eight by $ZZ$. Its readings are in line, and its two halves are equally large and are different changes. Such a dial has an order and no single law. For a clock with a constraint of its own, it holds when nothing acts on the clock.

## What this says about emergence

Together with the order study this gives a definite answer for a definite class of universes: a clock or several, two other parts of finite size, and constraints that commute.

- **One independent interaction.** An order, equal durations, real numbers for the readings and Schrödinger's equation all come out of an equation that contains none of them. The order does not depend on the rule used to find it or on how the parts are described.
- **No interaction.** There is no time to find. All readings are one place.
- **Two or more.** There is no single time to find. This is a proof of absence and not a failure to find a rule. Each constraint whose operator makes the parts interact still has a line of its own.

So in this class "time emerges from quantum clocks" is neither simply true nor simply false. It is true exactly when the count is one.

**Relativity.** The constraints of general relativity do not commute, and there are infinitely many of them, so no theorem here covers them. The [relativity](../relativity/README.md) study does. There the count is never one: it is zero or at least the number of dimensions of space. So universal time is absent for the reason in Result 2. A single clock, which passes through one line of readings, still has a time of its own.

## Limits

- **What is still assumed.** Quantum theory with complex amplitudes, a clock distinguished from the rest, a dial without gaps, and the division of the rest into parts. None of these is derived.
- **Condition 3 is a real assumption.** It is where the constancy of the law comes from. The theorem shows what it is equivalent to. It does not say why nature should satisfy it.
- **The descriptions are chosen in Result 3.** Conditions 1 and 2 are the same in every permitted description. Conditions 3 and 4 hold in some descriptions and not in others, so the theorem says that the law is $e^{-i\tau X}$ once suitable descriptions exist.
- **Everything is local.** Results 2 and 3 are about readings near one another. In a finite system the differences come back at long range and ties appear. No bound for the range is given in general.
- **Commuting constraints.** The proof of the count here uses this. It has since been extended to constraints that do not commute, if they contain their commutators ([Noncommuting](../relativity/Noncommuting.lean) `line_iff`).
- **Two parts of finite size.** Two constraints that act on separate pairs of systems are covered by calling the first members one part and the second members the other.
- **No passage.** All readings are present together in the constraint. What comes out is an order with durations and a law, and not a movement along it.
- **Direction.** Nothing here tells the two directions apart. The [order](../order/README.md) study has the condition for that in the case of two two-level parts.

## Prior work

- Result 1 is close to a classical theorem. Eilenberg, "Ordered topological spaces", Amer. J. Math. 63 (1941) 39, gives the condition for a connected space to carry a continuous order, and Khan and Uyanık, [arXiv:2007.01952](https://arxiv.org/abs/2007.01952), review it and later work on such relations. The second quotes Birkhoff's review of the first: a connected space can be ordered if and only if its square without the diagonal "is not connected". I read that passage and not Eilenberg's paper, and `later` is probably known in some form. The version with a middle instead of a later one is proved here directly.
- That several gauge constraints lead to a many-fingered time is well known. Calcinari and Gielen, [arXiv:2407.03432](https://arxiv.org/abs/2407.03432), extend the Page and Wootters construction to many independent gauge symmetries. Anderson, [arXiv:1009.2157](https://arxiv.org/abs/1009.2157), reviews the problem of time in gravity. I read the abstracts only. Kuchař's and Isham's reviews of the problem of time were searched later for the [check of prior work](../prior/README.md). They describe many choices of time and do not count interactions. What seems to be added here is that interactions are what is to be counted, and that the count excludes every steady rule.
- That a continuous one-parameter group of unitaries has the form $e^{-itX}$ is Stone's theorem. Result 3 does not start from a group with a parameter. It obtains the parameter.
- Condition 3 reads $V_z=V_yV_x^{-1}V_y$. This is the midpoint relation of a group regarded as a symmetric space, which goes back to Loos. The mathematical core of Result 3 is classical where midpoints are unique: Lawson and Lim, as recalled in Lim's notes in RIMS Kôkyûroku 1632 (2009), obtain powers for halved exponents and one continuous curve through two points. Among unitaries the equation for a midpoint has several solutions, and only one of them lies near two readings that are close. Result 3 is likewise about readings near one another. Its use for a timeless constraint was not found.
- Page and Wootters, and the discussion in Höhn, Smith and Lock, [arXiv:1912.00033](https://arxiv.org/abs/1912.00033), are the source of the setting.

A wider [check](../prior/README.md) found no earlier statement of Result 2, and found Result 3 only as mathematics about midpoints, with no use of it for a constraint. No priority is claimed.

## What Lean does not cover

- The sentence that $\Psi_k$ solves the $r$ constraints. Lean starts from the unitaries $e^{-ik\cdot X}$.
- That what holds near the reading $k=0$ holds near every other. The change between two readings depends only on $k-l$ (`block`), so this is immediate.
- That descriptions as in condition 4 exist for a given constraint.
- What is said about relativity, for which see the [relativity](../relativity/README.md) study, and the reading of condition 3 as "nothing acts on the clock".

## Files

| File | Contents |
|---|---|
| [Line.lean](Line.lean) | Steady rules on a dial without gaps: the line, its uniqueness, the dials that have none. Fourteen audited declarations. |
| [Law.lean](Law.lean) | From equal halves to one law, for any real Banach algebra and then for two parts, with the converse. Imports `Line` and `Emerge`. Sixteen audited declarations. |
| [Count.lean](Count.lean) | Commuting constraints, the number of independent interactions, the exact condition and the example with two. Fourteen audited declarations. |
| [check.py](check.py) | Exact arithmetic with shuffled readings behind random frames: the line from three constraints with one interaction, the walk on which the middle changes when there are two, recovery of the numbers and all changes from differences alone, and four controls. |
