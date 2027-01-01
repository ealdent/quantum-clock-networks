# Does space come out of the questions as well?

29 December 2026 · Research notes · Unreviewed, with Lean checks

**[The study of questions](README.md) shows how one time comes out of a bare set of yes/no questions. In general relativity there is not one time. The clocks at different places can go on by different amounts. This page asks what a bare set of questions tells in that case.**

**The set tells more than the time. If its questions can be explained at all by a space with a clock at every place, then only one space and only one time at each place explain them, up to the zero point and the unit of each clock. Which places there are, which ones are near each other, and the time at each of them need not be put in. Nobody has to say that there is a space either: under one condition on the energies, the places can be built from the set. The same method gives flat spacetime with its light cones, its future and its number of dimensions. And one set cannot fit both pictures, so the questions decide between them.**

| What is assumed about the explanation | What the bare set fixes | Lean |
|---|---|---|
| There is a space with a clock at every place | the places, which ones are near each other, the time at every place up to its zero point and unit, the direction of time, the law | [Space](Space.lean) `emerges` |
| Time can go on in many directions, and any two of them have a smallest one above both | that there is a space, and all of the above | [Spots](Spots.lean) `arises` |
| There is a flat spacetime | the events up to a shift, a Lorentz transformation and a unit, the future, the number of dimensions | [Everywhen](Everywhen.lean) `emerges`, `dimension` |
| One of the last two, and nobody says which | which one it is, if a flat spacetime has two or more dimensions of space | [Everywhen](Everywhen.lean) `either` |

Read [Limits](#limits) before you use any row of this table.

## What is given

There is a space of states $J$ of the universe. There is a list of occasions. On each occasion one or more yes/no questions about the universe are asked. For each two occasions there is a number $D$ that says how much their questions differ. That is all. The occasions have no times, no places and no order, and the names on the list mean nothing.

An **account by times** gives each occasion a time ([Space](Space.lean) `Times`). The times may have many directions, so they are elements of a space $N$ of vectors. For each $n$ in $N$ there is a symmetry $V_n$ of the states that turns the questions at the time $t$ into those at $t+n$. For small steps the difference $D$ is in proportion to the size of the step, and a small difference means a small step.

An **account by a space** says in addition what the times are ([Space](Space.lean) `Account`). There is a space $X$, and each time is a function on $X$: what the clock at each place shows. Every such function in $N$ belongs to exactly one occasion. So there are occasions on which the clocks here have gone on and the clocks there have not. In general relativity this freedom is called many-fingered time.

Two conditions link the account to the questions.

- **The energy has a lowest value where clocks go forward.** Let the clocks go on at the rates $n(x)$. The energy that belongs to this motion has a lowest value if and only if $n(x)\ge0$ at every place. For this the energy at each place must be nowhere below some limit, and must be able to grow without limit.
- **The questions leave no freedom.** Only a number commutes with all of them ([Space](Space.lean) `Whole`).

## One space, and one time at every place

> **Space and time come out of the bare questions** ([Space](Space.lean) `emerges`). Let two accounts by a space fit the same bare set of questions. One has the space $X$ and the times $T_r$, the other one the space $Y$ and the times $T'_r$. Then there is a one-to-one map $\tau$ between $Y$ and $X$ that keeps which places are near each other, and
> $$T'_r(y)=b(y)+h(y)\,T_r(\tau(y)),\qquad h(y)>0,$$
> for every occasion $r$ and every place $y$. The two laws of motion do the same to every state, up to a number.

So the two accounts agree in everything but the zero point $b$ and the unit $h$ of the clock at each place, and these are matters of choice in any case. The sign of $h$ is fixed, so the direction of time is the same. If the times are the smooth functions on $X$ and on $Y$, then $\tau$ is smooth in both directions as well ([Whereabouts](Whereabouts.lean) `smooth`). The space may be closed or open. In an open space only times that differ in a bounded region are compared.

The proof has three steps, and each of them uses less than one would expect to need.

1. The differences $D$ for small steps fix the length of every step, and the lengths fix the times up to a shift and a turn, which is a linear map that keeps lengths ([Straight](Straight.lean) `one_time`). This is the theorem of Mazur and Ulam at work.
2. The turn cannot mix times in a wild way, because it must keep the motions whose energy has a lowest value. These are the motions in which no clock goes back.
3. A linear map of functions that keeps which functions are nowhere negative can only move the places and multiply by a positive function ([Whereabouts](Whereabouts.lean) `place`). This is a known theorem that goes back to Kaplansky.

> **Moves of space need not be put in** ([Space](Space.lean) `symmetries`). Let a symmetry of the states turn the bare set of questions into itself and keep how much they differ. Then it does three things and no more: it moves the places of space, it lets the clock at each place go on by some amount, and it changes the unit at each place.

General relativity has two kinds of constraints at every point: one for the clock there and one for moves of space. Here only the clocks are assumed. The moves of space that keep the set are found among its symmetries, and nothing else is.

## Nobody has to say that there is a space

In the theorem above the account says that there is a space, and the questions fix which one. One can ask for less. Let there be times with many directions, and nothing about what they are. Call a direction **upward** if the energy of its motion has a lowest value.

> **Space arises** ([Spots](Spots.lean) `arises`). Let any two directions have a smallest direction above both. Let there be one direction $e$ such that every other one is below some multiple of it, and nothing is above zero and below every small multiple of it. Then there is a closed space, built from the order of the directions alone. Every direction is a function on it, which says how fast the clock at every place goes on. A direction is upward if and only if no clock goes back. Any other account of this kind of the same questions gives the same space and the same times at every place, up to zero points and units.

A place is here a linear rule that gives each direction a number. The smallest direction above two gets the larger of their two numbers, and $e$ gets 1 ([Spots](Spots.lean) `IsSpot`). This construction of points from an order is known in mathematics (Yosida, Kakutani). What is new here is where the order comes from: from the energies of motions that a bare set of questions fixes.

The condition with "a smallest direction above both" is what makes places. It says that how far clocks go on here has nothing to do with how far they go on there. Then two motions can be joined by taking the later time at each place.

## Flat spacetime

In special relativity the clocks at different places are tied to each other. A question can be asked at every event of the spacetime, that is, it can be shifted by any time $t$ and any distance $x$. The energy of the motion along $(t,x)$ has a lowest value if and only if $(t,x)$ lies in the forward light cone, $|x|\le t$. This is the spectrum condition of quantum field theory.

> **Flat spacetime comes out of the bare questions** ([Everywhen](Everywhen.lean) `emerges`). If two flat spacetimes fit the same bare set of questions, then they are the same one. The events of the one go to the events of the other by a shift, a Lorentz transformation and one factor for the unit. The future goes to the future.

> **So does the number of dimensions** (`dimension`).

> **The questions decide between the two pictures** (`either`). No bare set fits both a flat spacetime with two or more dimensions of space and an account in which any two directions have a smallest one above both. In a light cone of this kind two events have no first common successor (`apart`).

With one dimension of space there is no conflict. The light cone $|x|\le t$ is then the same as $t-x\ge0$ and $t+x\ge0$, and this is a universe with two places and two clocks. This remark is by hand.

## Are there such universes?

The theorems above say that there is at most one account. Whether there is one depends on the questions.

> **Finitely many directions of time** ([Handful](Handful.lean) `made`). Take motions with finitely many directions and one question. Let the question change smoothly and in every direction, and let it come near to what it was only after a short step. Then the bare set of all its moved copies has an account by times.

This covers a flat spacetime and any finite number of places. The other conditions hold as well in the following examples, which are by hand.

- **One particle with a mass in flat spacetime.** The question is whether the particle is in one given smooth state in which it can have every momentum. The energy along $(t,x)$ is $t\sqrt{p^2+m^2}-x\cdot p$, which has a lowest value exactly in the forward cone. Copies of the question overlap if the step is small, and only a number commutes with all of them.
- **Infinitely many places.** Let $X$ be a closed space and $\Phi$ a random field on it, with a normal distribution, that has no jumps and can come near to every function without jumps. The states are the functions of $\Phi^2$ with a finite mean square. The energy at the place $x$ is $\Phi(x)^2$, so the clocks with rates $N$ multiply a state by $\exp(i\int N\Phi^2)$. The question is whether the state is the constant one. It differs from its copy moved by $N$ by
$$D^2=1-\prod_i\big(1+4\lambda_i^2\big)^{-1/2},$$
where the $\lambda_i$ are the eigenvalues of $\sqrt C\,N\sqrt C$ and $C$ is the correlation of $\Phi$. Let $p(N)^2=2\sum_i\lambda_i^2$ be the variance of $\int N\Phi^2$. Then $1-(1+2p^2)^{-1/2}\le D^2\le1-e^{-p^2}$, so $D$ is in proportion to $p$ for small steps and small only for small steps. All conditions of the first two theorems hold, with all functions without jumps as the times. The formula was compared with random samples in three cases with three eigenvalues each.

**General relativity with dust** has the form that the first theorem asks for, as far as it is known. Dust gives a time at every place. The energy of the geometry at different places commutes, as Brown and Kuchař showed for the classical theory. The moves of space carry the places along. The energy density of dust is nowhere negative. That of the geometry is its opposite, so it has a highest value where no clock goes back, in place of a lowest one. The theorem holds in this case too, with the sign of all times reversed in both accounts. Whether the energy density goes on without limit at every place, and whether there are questions with the property of small steps, has not been shown. Nobody has written these energies down as operators for the full theory.

## What this says about time

The first study showed that one time comes out of the questions. This left open whether it is a feature of how one line of questions was picked. A bare set that contains the questions for all rates of the clocks does not favor any line. It still fixes time, as one time at each place, together with the places. So in this setting time does not come out first with space added afterwards. Both are read from one set, and what tells them apart is the energy: the directions in which it has a lowest value are the directions of time, and the ways to split them are the places.

This is a statement about which descriptions fit. It does not say why the universe has questions of this kind.

Light connects the places of our universe, so the energies at different places do not commute there. What the bare questions fix in that case, also in a curved spacetime, is the subject of the [page on light](LIGHT.md).

## Limits

- **The account has to exist.** The theorems say that a bare set has at most one account. They do not say that every set has one. For finitely many directions `made` gives a condition for it. For infinitely many places there is the example above, and a quantum field with light on a [page of its own](LIGHT.md).
- **The set is large.** It holds a question for every setting of the clocks, not for one line of them. This is the counterpart of the many slices of spacetime in general relativity. A set for one line of settings tells one time and no places.
- **Energies at different places commute** in the account by a space, because the motions add up. This is so for dust and for places that do not act on each other. It is not so if light connects the places, and not for general relativity without dust, where the brackets of the constraints contain the metric. The theorems on this page say nothing there. [Another page](LIGHT.md) treats energies that do not commute, with less about units.
- **No distances.** The set fixes the places, which are near each other, and which functions are smooth. It does not fix how far two places are apart. In flat spacetime the light cones give the distances up to one unit.
- **Zero points and units** can be chosen at every place. The questions do not say that clocks at two places run at the same rate, and in general relativity they need not.
- **Small steps.** That the differences are in proportion to the size of the step, and equally well in all directions, is a real condition if there are infinitely many directions.
- **Smooth functions and the second theorem.** Of two smooth functions the larger one need not be smooth. `arises` therefore needs directions such as all functions without jumps. The first theorem needs less and covers smooth times.
- **Flat only.** `Everywhen` is about flat spacetime. A curved spacetime has no shifts, so the method does not apply to it. [Another method](LIGHT.md) does, and it uses curved moments in place of shifts.
- **The questions are an input**, as in the rest of the study.

## Prior work

The parts of these proofs are known. The search was done with Consensus and the web. It cannot show that something has not been done before.

| Source | What it has | Relation |
|---|---|---|
| Summers and White 2003, [arXiv:hep-th/0304179](https://arxiv.org/abs/hep-th/0304179); Buchholz, Dreyer, Florig and Summers 2000, [DOI](https://doi.org/10.1142/s0129055x00000174); Buchholz and Summers 2004, [Consensus](https://consensus.app/papers/details/w:c6c42849-e72f-4223-b6ce-b5f692fe2e87/?utm_source=claude_desktop) | Flat spacetime and its symmetries from the observables of regions and a vacuum state. The first paper derives a spacetime with three dimensions from such data. | **The nearest work for `Everywhen`.** They start from algebras and a state, and use symmetries that these define. Here there are only yes/no questions and how much they differ, and the light cone comes from the lowest energies. Only the abstracts were read. |
| Mohan and Thorlacius 2026, [arXiv:2606.10924](https://arxiv.org/abs/2606.10924) (preprint); Szabados 2024, [Consensus](https://consensus.app/papers/details/w:cfc93808-8dbc-4e4e-9b71-af75bc32030a/?utm_source=claude_desktop) | Spacetime from algebras of operators. Flat space from quantum systems with its symmetries. | Other starting points for the same aim. Only the abstracts were read. |
| Stoica 2022, [Consensus](https://consensus.app/papers/details/w:4665aa25-ab34-44d1-b001-bdb6f3733298/?utm_source=claude_desktop); Soulas, Franzmann and Di Biagio 2025, [arXiv:2512.07468](https://arxiv.org/abs/2512.07468) (preprint) | A space of states, an energy operator and a state do not fix one space of three dimensions. | **The nearest result in the other direction.** It does not conflict with this page. The set of questions is given here in addition, and it is what fixes the space. Passages of the first paper were read. |
| Cotler, Penington and Ranard 2019, [arXiv:1702.06142](https://arxiv.org/abs/1702.06142); Cao, Carroll and Michalakis 2017, [Consensus](https://consensus.app/papers/details/w:f33898ab-aedc-4c18-b39c-785e978adcb1/?utm_source=claude_desktop) | The energies of a system mostly fix how it divides into parts that act on their neighbors only. Space from how strongly parts are entangled. | Space as a pattern of parts. Time is given there. |
| Balachandran 2001, [DOI](https://doi.org/10.1007/s12043-001-0120-y) | A space from the quantities that commute with each other, by the theorem of Gelfand and Naimark. | **The nearest work for `Space`.** The quantities are given as functions there, with their products. Here neither functions nor products are given, only questions at unnamed times. Passages were read. |
| Anderson and Mercati 2013, [arXiv:1311.6541](https://arxiv.org/abs/1311.6541); Kouletsis 2008, [Consensus](https://consensus.app/papers/details/w:65b9af29-3164-4d81-98d8-6c72bb782bbf/?utm_source=claude_desktop) | Spacetime and its light speed from the brackets of the constraints, after Hojman, Kuchař and Teitelboim. | Space and its points are given there. Only the abstracts were read. |
| Paunković and Vojinović 2025, [Consensus](https://consensus.app/papers/details/w:97999e77-da13-4259-93d5-9461b9bc34fc/?utm_source=claude_desktop); Fullwood and Vedral 2025, [Consensus](https://consensus.app/papers/details/w:3eb2ac8d-01c9-41dc-bc95-b3b9bd756bc3/?utm_source=claude_desktop) | How to test in a laboratory that events form a spacetime. Space with three dimensions from measurements in succession. | Related aims. Only the abstracts were read. |
| Leung and Li 2013, [DOI](https://doi.org/10.4064/sm219-2-3); Mrčun 2005, [Consensus](https://consensus.app/papers/details/w:f2904fc0-1694-40fb-a6e6-f21cb24184ae/?utm_source=claude_desktop); Grabowski 2005, [Consensus](https://consensus.app/papers/details/w:9b110151-7e75-4f00-a7dc-4e0d7598cc50/?utm_source=claude_desktop) | Maps that keep the order or the products of functions come from maps of the space. | **The mathematics of `place` and `smooth`.** Nothing about it is new. |
| Yosida 1942, [Project Euclid](https://projecteuclid.org/journals/proceedings-of-the-imperial-academy/volume-17/issue-5/On-vector-lattice-with-a-unit/10.3792/pia/1195578821.pdf); overview in the [Encyclopedia of Mathematics](https://encyclopediaofmath.org/wiki/Yosida_representation_theorem) | Every order of the kind used in `arises` is an order of functions on a closed space. | **The mathematics of `Spots`.** |
| Nica 2012, [arXiv:1306.2380](https://arxiv.org/abs/1306.2380), after Väisälä 2003 | A short proof of the theorem of Mazur and Ulam. | The mathematics of `Straight`. |

No paper found gets a space and a time at every place from yes/no questions whose times and places are not given. No priority is claimed.

## What Lean does not cover

- The three examples in the section on whether there are such universes, and the remark on one dimension of space.
- That general relativity with dust has the form that `Space` starts from.
- The names: place, clock, energy, event, light. In Lean the energy is the rate at which a motion changes a state, and a lowest value is a lower bound for its mean in all states of length one that have such a rate.

## Files

| File | Contents |
|---|---|
| [Straight.lean](Straight.lean) | Two times with many directions that fit the same differences differ by a shift and a turn. Three audited declarations. |
| [Whereabouts.lean](Whereabouts.lean) | A linear map that keeps which functions are nowhere negative moves the places and multiplies by a positive function. Three. |
| [Space.lean](Space.lean) | A space and a time at every place from bare questions, and what leaves the set as it is. Five. |
| [Spots.lean](Spots.lean) | The places built from the order of the directions of time. Five. |
| [Everywhen.lean](Everywhen.lean) | Flat spacetime, its dimensions, and the choice between the two pictures. Five. |
| [Handful.lean](Handful.lean) | One smooth question is enough for an account with finitely many directions. Two. |
