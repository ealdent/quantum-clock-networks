# Does time come out of every state of a universe like ours?

1 January 2027 · Research notes · Unreviewed, with Lean checks

**Yes, if the size of space is the only heavy thing that changes, and if the energies of the content lie far below the Planck energy. Take general relativity for a universe that is the same at every place, filled with light, matter at rest and the energy of empty space, as ours is on large scales. Its quantum equation has no time in it. Every solution is exactly the sum of two parts. In one the universe expands, in the other it contracts. In each part the content changes by Schrödinger's equation, and a body at rest ages by the time that relativity gives it. Nothing more is asked of the solution. For a hydrogen atom from the time of the first atoms until today, in a universe of the size that we can see, the proved bound for the error is $4\cdot10^{-45}$.**

- **What is new compared with the earlier pages.** The size of the universe was a clock there too ([Anyuniverse](../light/Anyuniverse.lean)), but the bound was useless for a universe as large as ours. Here it is not. For the inside of a black hole there is a similar theorem ([Askedbody](../holes/Askedbody.lean)), but it needs a question about the sizes of space and leaves slow waves out. Here neither is needed.
- **With one condition at the size zero there is only one history.** If the state is zero where space has the size zero, the contents of both parts are one solution of Schrödinger's equation on the whole line of time, the expanding part at the time $\tau$ and the contracting part at $-\tau$. Whether this is one universe that passes through the size zero, or two that leave it in opposite directions of time, the theorem does not say.
- **More of gravity than the size.** The same is proved with weak waves of gravity, and for a space that is stretched differently in its three directions.
- **One equation for each place.** Relativity has an equation without time for each place. With finitely many places that do not act on each other, every state contains one time for each place, and no time that is common to all.
- **Any number of heavy things.** If other heavy things change beside the size, such as heavy fields, a state is no longer a sum of two quick waves. Then the statement is this: along *every* history that relativity allows, every state contains a content that changes by Schrödinger's equation in the time of this history. This holds for any metric on the space of the heavy variables, any shift and any order of the factors, as in the equations of relativity for finitely many places. And the answer to a question about a motion that relativity forbids falls faster than any power of $1/K$.
- **No history has to be chosen.** Ask a state about all starts in a region at once. Nearly all of what it says comes from starts at which the content follows Schrödinger's equation in the time of relativity. This holds for every state that obeys the equations of gravity at finitely many places, if its momenta are bounded and it is not much smaller in the region than around it.
- **Not every state contains time.** A state can also grow or shrink like an exponential and not swing. Where it does, no start tells time.
- **With one size and positive energy, every state does.** Let space have one size for all places, and let it contain empty space with a positive energy, light, matter at rest, and finitely many heavy fields that act on each other in any way. Then the state can have any smooth start at one size of space. The equation has exactly one state with this start, and nearly all of what it says in any bounded range of fields tells the time of clocks at rest, all the way through any range of sizes in which the energy is positive. Each history in the state has its own time, and nothing chooses one of them.
- **One time for all places, or one for each.** If space is cut into finitely many places and neighbours act on each other as in relativity, one equation for each place is too much: in a simple model no state obeys them all. One equation for all places together is enough for the theorem. Then there is one time for all places.
- **The amount of matter need not be known.** A state can be spread over universes with very different amounts of matter. Then each amount has a universe of its own and a time of its own, and questions that do not ask for the amount find a mixture of these.
- **What is put in.** That a body at rest has the energy that relativity says. So how fast each clock runs is not derived. What comes out is that a state without time contains the clock at all its ages, one for each size, in the right order and with the right distances.

Part of [Which part of a quantum clock fixes the history?](../README.md)

## The equation

Space has a size $a$, with $a=1$ today. The state $\Psi(a)$ gives the state of the content at each size. There is no time in it. The equation of Wheeler and DeWitt is

$$\Psi''+\bigl(K^2p(a)^2+2K\,h(a)\bigr)\Psi=0 .$$

- $p^2=\Omega_r+\Omega_m a+\Omega_k a^2+\Omega_\Lambda a^4$ is the right side of Friedmann's equation times $a^4$, for light, matter, curvature and the energy of empty space.
- $h$ is the energy of the content for conformal time, in units of $\hbar H_0$. Only the difference from the mean stands here, because the mean is in $p^2$. A body at rest with the inner energy $H$ has $h=aH$. Light has a constant $h=L$.
- $K=3Vc^2H_0/(4\pi G\hbar)$ is the action of the universe in units of $\hbar$. For the volume that we can see (a ball with the radius $c/H_0$) it is $(E_P/\hbar H_0)^2$ with the Planck energy $E_P$, about $7\cdot10^{121}$.

## What is proved

All statements hold between two sizes $0\le\alpha<\beta$ between which the universe does not stop, so $p>0$. If there is light, $\alpha$ may be zero. They hold for every solution $\Psi$ if $K$ is larger than a number that depends on the energies of the content and not on the state. The start can be any state with any slope, and for each there is a solution ([Everyuniverse](Everyuniverse.lean) `there_are`).

> **Two parts.** The state is exactly the sum of an expanding and a contracting part ([Onesize](Onesize.lean) `sum_is`). The difference of their weights is the same at every size, exactly ([Everysize](Everysize.lean) `kept_amount`).

> **Schrödinger's equation.** In the expanding part the content at every size is what Schrödinger's equation makes of the content at the first size. In the contracting part the same holds with the sizes in the opposite order. The error is at most a number times $1/K$, and the number does not depend on the state ([Everysize](Everysize.lean) `expands`, `contracts`, [Everyage](Everyage.lean) `every_state`).

> **The time is the one of relativity.** A body at rest has the age $\tau(a)=\int a\,da/p$ at the size $a$ ([Everyage](Everyage.lean) `body_ages`). Put the other way round, the size as a function of this age obeys Friedmann's equation ([Everyuniverse](Everyuniverse.lean) `relativity`). Light goes on by conformal time, so against the bodies it slows down like $1/a$, which is the redshift (`time_comes_out`, `redshift`).

> **A mixture.** Take $\int f(a)\,\|B\,\Psi(a)\|^2da$ as the answer to the question $B$ about the content, seen through the smooth window $f$. It is the sum of the answers of the expanding and of the contracting universe, where each size counts with the conformal time $1/p$ spent there, up to a number times $1/K$ ([Twohistories](Twohistories.lean) `mixture`).

This rule for answers is a choice. Massar and Parentani argue for another one, the kept current, in which the contracting part counts with a minus sign.

> **Any amount of matter.** Let the state be spread over finitely many amounts of matter and light that never change. The part with each amount is exactly a state without time of a universe with this amount. Questions that do not ask for the amount find no superposition, exactly. So their answers are those of a mixture over amounts and directions. The amounts count with different weights at different sizes, because $p$ depends on the amount. In each part the universe expands or contracts as Friedmann's equation says for its amount ([Amounts](Amounts.lean) `own_universe`, `any_amount`). At the same size a body is older in the universe that contains less (`older`).

> **A universe that only expands goes on doing so.** If the contracting part is zero at one size, it is at most of the order $1/K$ at all others ([Everysize](Everysize.lean) `goes_on`).

> **One state, one history.** Let the sizes reach down to zero, in a universe with some light. Let the state meet a condition $c\,\Psi(0)=d\,\Psi'(0)$ with real numbers $c$ and $d$. For $d=0$ the state is zero there, as DeWitt proposed in 1967. Then there is one solution $\varphi(t)$ of Schrödinger's equation for all times $t$ before and after zero, and the state contains nothing else. The expanding part has the content $\varphi(\tau(a))$ and the contracting part $\varphi(-\tau(a))$, up to a phase and an error of the order $1/K$. Here $\tau(a)$ is the time of relativity since the size zero. For every content there is such a state ([Onestory](Onestory.lean) `one_history`, `for_every`).

Without the condition the two parts of a state can have different contents that have nothing to do with each other. With it, a question about the content at one size finds the same body at two times, $\tau$ and $-\tau$. If a clock is part of the content, it tells the two apart.

There are three ways to read this. One universe contracts, passes the size zero and expands. Or two universes leave the size zero in opposite directions of time, as Boyle, Finn and Turok proposed. Or, if the history is its own mirror image, one half of it is described twice. The equation does not choose.

> **Weak waves of gravity.** Let any finite number of waves of gravity be part of the content, each with the energy $(P^2/a^2+n^2a^2\Gamma^2)/2$ that relativity gives it to the lowest order. Everything stays true. The content, now with the waves in it, follows Schrödinger's equation ([Weakwaves](Weakwaves.lean) `with_waves`). The expansion makes quanta of gravity, and the state without time contains this process.

> **A space stretched unevenly.** Let the three directions of space have different lengths. The equation without time then has three variables. For each momentum of the two new ones a body has the age that relativity gives it in such a space, where the expansion is faster ([Threesizes](Threesizes.lean) `uneven_space`, `relativity_uneven`, `drift`). At the same mean size it is younger than in an even space (`younger`).

> **One equation and one time for each place.** Let space have $N$ places, each with its own size, matter and content, and let the state obey one equation without time for each place. Every such state is a sum of $2^N$ parts, one for each choice of places that expand and places that contract. In each part the content is a function of $N$ times, one for each place, and follows Schrödinger's equation in each of them, up to about the sum of the errors of the places ([Manysizes](Manysizes.lean) `every_place`). Each of these times is the one that relativity gives to a body at rest at this place ([Owntimes](Owntimes.lean) `own_times`). If energies at different places do not disturb each other, such states exist for every start ([Manystates](Manystates.lean) `there_are_many`).

So a state without time does not contain one time for all of space. It does not say which moments at two places belong together. Relativity says something weaker: of two moments that a signal can connect, one is the earlier. In the model nothing goes from place to place, so no clock can be compared with one elsewhere.

## Every state, every history

So far the size is the only heavy thing that changes freely. Now let there be any number of heavy variables $q$: the size, heavy fields, the unevenness of space. They act on each other through any smooth potential $V(q)$. The equation without time is

$$\frac1{K^2}\sum_i\eta_i\,\partial_i^2\Psi=V(q)\,\Psi+\frac2K\,h(q)\,\Psi ,$$

where $\eta$ has the signs that relativity gives: the size counts with the other sign. A solution can now be a sum of very many quick waves. So the question is put differently. Take a history $q(s)$ of the heavy variables, and ask the state what the content is while the heavy variables go along this history. The question is put with a narrow wave packet that goes along the history. This is the method of Page and Wootters, with gravity itself as the clock.

> **Every state, every history.** For every solution $\Psi$ and every history that obeys Einstein's equations, the answer follows Schrödinger's equation with the energy that the content has on this history ([Everyhistory](Everyhistory.lean) `every_history`). The error is at most $C/\sqrt K$ times the neighbours of the answer, and a part that falls with any power of $1/\sqrt K$. The neighbours are the answers for packets displaced by about their own width of $1/\sqrt K$, in place or in motion. $C$ depends on the history and not on the state. For $N$ heavy variables the power has to be chosen large enough: for typical states it must be more than about $N/2$.

> **Only true histories.** Einstein's equations also say which expansion rate goes with which density. Ask a state about a history that breaks this rule. How much it breaks the rule, times the answer, is at most of the same small size ([Truehistory](Truehistory.lean) `only_true`, [Fieldtime](Fieldtime.lean) `only_friedmann`). This alone is weak: it only says that the answer is smaller than its neighbours. The next section has the strong form.

> **The time is the one of relativity.** For a universe with a size and any number of heavy fields, Friedmann's equation and the equation of Klein and Gordon hold along each such history, in the time of relativity, and a body at rest ages by this time ([Fieldtime](Fieldtime.lean) `friedmann`, `field`, `ages`).

> **There are such states.** If the potential and the energy of the content depend on the size alone, there is a state for every finite sum of waves in the fields as a start ([Somestates](Somestates.lean) `many_states`). For fields that act on each other in any way there is exactly one state for each smooth start ([Fieldexists](Fieldexists.lean) `every_start`).

## Any metric, any lapse, one equation for each place

In the last section the numbers $\eta$ are fixed. In relativity they are not. The metric on the space of the heavy variables depends on these variables, there is a shift, and the order of the factors is open. There is one such equation for each place. And nobody has to say how fast one goes ahead at each place: this is the lapse $N_x$, a free function of the heavy variables. Now all this is allowed. For each place $x$ let the equation be

$$\frac1{K^2}\sum_{ij}G_x^{ij}(q)\,\partial_i\partial_j\Psi+\frac{2i}K\sum_i b_x^i(q)\,\partial_i\Psi+\dots=V_x(q)\,\Psi+\frac2K\,h_x(q)\,\Psi .$$

The dots are the terms that depend on the order of the factors. All coefficients are smooth on some open set of the heavy variables, for example where space has a positive size. Nothing is assumed outside. The state only has to be continuous and to obey the equations near the history.

> **Every state, every history, every lapse.** Choose any lapses, as functions of the heavy variables, and any history that Hamilton's equations give for them. There is a packet along it, for every width at the start. What the state says about the content along this history follows Schrödinger's equation, in which the energy of each place counts with the lapse there, $\sum_x N_x h_x$. The error is as before ([Wholestory](Wholestory.lean) `places_time`, [Anytime](Anytime.lean) `any_time`, [Anygoes](Anygoes.lean) `goes_exist`, `usual_time`).

> **Each place has its own age.** If the energies of the places are fixed and do not disturb each other, the content at the place $x$ gets older by $\int N_x\,ds$. This is the time that relativity gives to a body at rest there ([Anylapse](Anylapse.lean) `ages`).

> **The choice of the lapse does not matter.** If the rule of the next point holds, another lapse gives the same history at another pace, and the state says the same about the content after the same piece of the history ([Anylapse](Anylapse.lean) `other_lapse`, `same_age`). This is proved for one equation. For many places it is only proved that the theorem holds for every choice.

> **Only true histories, at every order.** Hamilton's function $\mathcal H_x$ has to be zero at each place. Ask a state about a place and a motion for which it has another value $E$. Then the answer is at most $C_n/(|E|\sqrt K)^n$ times the weight of the state near this place, for every $n$ that the smoothness allows. The number $C_n$ grows with $n$ ([Anytrue](Anytrue.lean) `any_true`).

> **Only whole histories.** Suppose $\mathcal H_x$ is not zero at one place and at one moment of a history. Then the answer is small at *all* moments of this history ([Wholestory](Wholestory.lean) `whole_story`). This matters because space is cut into finitely many places here. Then Hamilton's equations do not always keep all the rules true. The state leaves out the histories for which they do not.

The last point can also be read as a warning. If only few histories keep all the rules true, a state that obeys all the equations has little to say. That there are such states is shown where the places do not act on each other. Where they do, there may be none (`Nojoint`).

> **States that obey all equations, if the places do not act on each other.** Let the equation of each place depend only on one heavy variable of this place. Then products of solutions, with any amplitudes that can also entangle the places, obey the equations of all places at once, and there are such states for every start ([Placestates](Placestates.lean) `product_state`, `exists_states`). For plane waves everything can be estimated. The answer along the history is not zero, and the error is at most $C/\sqrt K$ times *this answer*, with the age $\int N_x\,ds$ at each place (`places_example`, `two_places`).

> **When the error is small against the answer.** Let the states be bounded near the history, by a number that does not depend on $K$. Let them be one quick wave near the start of the history, with the slope and the bend of the packet and with a content that is not small. Then the answer is not zero, and the error is at most $C/\sqrt K$ times this answer along the whole history. This holds for any metric, any lapse and one equation for each of finitely many places that act on each other ([Contained](Contained.lean) `contained`, `contained_places`). Only the start has to be checked, and the equation does the rest.

**What the error is compared with.** The bound contains the neighbours of the answer and the weight of the state near the history. If the state contains the history, they are about as large as the answer, and the relative error is of the order $1/\sqrt K$ (`usual_time_part`). If it does not, the answer is almost zero, and the theorem is true and says nothing. The square of the answer is not a probability. It can only be compared with other answers of the same state.

**What is put in by hand.** The packet turns with the classical action of gravity. So the parameter $s$ of the history is put in with the packet, as the marks of the clock are in the method of Page and Wootters. What is derived is that the content changes with it by Schrödinger's equation. That a body at rest has the energy $N_x$ times its own energy comes from relativity. And the content does not act back on the history in this order of $1/K$.

## The equations of gravity at every place

The theorem above is about any equations. Here are the ones of general relativity. Space has finitely many places. The heavy variables are the six numbers $g_{ab}$ of the metric of space at each place. At each place there is Hamilton's rule

$$\frac1{\sqrt g}\Bigl(\pi^{ab}\pi_{ab}-\tfrac12\pi^2\Bigr)-\sqrt g\,(R-2\Lambda)+\frac EK=0$$

and three rules for the momentum. $R$ is the curvature of space and $E$ the energy of the content. In the quantum equation each $\pi$ becomes a slope with the factor $-i/K$.

> **Time in every state of gravity.** Let a state obey all these equations wherever space has a positive metric. Choose any lapse $N$ and any shift $S$, as functions of the metric, and any history that Hamilton's equations give for them. If $R$ and the rules for the momentum are those of relativity, these are the equations of Arnowitt, Deser and Misner for a space without the content. Along it the content follows Schrödinger's equation with the energy $\sum N E+\sum S P$, in the coordinate time that belongs to $N$ and $S$ ([Gravitytime](Gravitytime.lean) `gravity_time`, `gravity_ham`). A content at the place $x$ with a fixed energy and no momentum gets older by $\int N_x\,dt$ (`gravity_ages`). If there is no shift, this is the time that relativity gives to a body at rest at $x$. If one of the rules is broken at one place and at one moment, the answer is small at all moments.

DeWitt's metric is written out and put into the theorem ([Placegravity](Placegravity.lean) `six_form`, `place_fine`, `place_ham`). It is negative in the direction of the size and positive in directions of the shape (`two_signs`). For a space that is the same in all directions, the rule is Friedmann's equation (`friedmann`).

On finitely many places the curvature has to be made from differences between neighbours, and there are many ways to do it. The theorem holds for each of them, because $R$ can be any smooth function of the metrics at all places. So it does not use that $R$ is a curvature. One way is written out in full ([Latticegravity](Latticegravity.lean)). The Christoffel symbols, the curvature and the momentum rules are made from differences between the two neighbours in each direction. They obey all conditions of the theorem (`curv_smooth`, `laws_smooth`). For a smooth metric on space they become the curvature and the momentum rules of general relativity when the distance between the places goes to zero (`curv_limit`, `push_limit`). This is a limit of the equations, not of the theorem on time.

**Places that act on each other.** With this curvature each place pulls on its neighbours. Then a rule that is true at one moment need not stay true, because space is cut into places. So is there any history on which all rules stay true?

> **Yes: a space that is the same at all places.** It can stretch along its three axes by any solution of the equations for one place. The forces between the places then add up to zero, and the rules of all places are true at every moment ([Evenspace](Evenspace.lean) `even_moves`, `even_rule`, [Allrules](Allrules.lean) `stretch_moves`, `stays`). Every state that obeys all equations of the lattice contains time along such a history, and bodies at rest get older by the time of relativity (`stretch_time`). Examples are Kasner's universe, which stretches at three different rates, and a universe that grows at a constant rate because of a cosmological constant (`kasner`, `growing`).

It is not shown that a state other than zero obeys all equations of such a lattice, and there may be none ([see below](#if-the-places-act-on-each-other)). In these examples all bodies get older at the same pace. If the lapse is different at different places, space bends, and for this lattice it is not shown that the rules stay true.

## Nearly all of every state

The theorems above ask about one history that somebody has chosen. If the state has almost no answer there, they are true and say nothing. And they leave a doubt: could it be that a state contains time only in a few places, and something else everywhere else?

To answer this, ask the state about all starts at once. A start is a place and a momentum of the heavy variables, for gravity the metric of space and its momentum at every place. Take a grid of starts, with the distance $1/\sqrt K$ between the places and $\pi/(2RK)$ between the momenta, where $R$ is the size of the packets. From each start goes one history. Weigh each start by the square of the answer that the state gives there. All momenta and all places together then have the weight of the whole state, $\int\|\Psi\|^2$, up to two fixed factors. This is Parseval's equation ([Manytones](Manytones.lean) `all_momenta`, `all_starts`, `nothing_missed`).

Four things can happen at a start.

- It is **good**. It breaks no rule of Hamilton and of the momentum at any place by more than $\delta$. The history of Arnowitt, Deser and Misner that starts there goes on for the time $T$. And what the state says about the content along this history follows Schrödinger's equation with the energy $\sum NE+\sum SP$, with the relative error $\eta$ at all moments.
- It **leaves**. Its history does not last for the time $T$ in a given bounded region $k$. It may run into a singularity, or its momentum may grow beyond a bound that you choose.
- It is **fast**. Its momentum is larger than a number $\rho$ that you choose, as large as you like.
- It is none of the three.

> **For any length of time, nearly all starts of every state of gravity are good, or leave, or are fast.** Choose any lapse and any shift. Take a closed and bounded set $k_0$ of positive metrics at finitely many places, and a larger one, $k$, in which the histories are followed. Choose the time $T$, as long as you like, the amount $\delta$, the number $\rho$, a share $\varepsilon$, and at the end the error $\eta$. Then for all large $K$, and for every state that obeys all the equations at all places: of all starts of the grid with metrics in $k_0$, those that are none of the three weigh together at most $\varepsilon$ times the state near $k$ ([Mostgravity](Mostgravity.lean) `gravity_every`).

Nothing is asked of the state besides the equations. If its momenta are bounded, the fast starts are also few. Let $P$ be a bound for the momenta of gravity in the state, in the mean over the region. Then of all starts, with momenta of any size, those that are neither good nor leave weigh together at most $\varepsilon$ times the state near $k$ (`gravity_always`).

The good starts and those that leave have together at least the weight $c_0$ times the state on a set $Q$ a little inside $k_0$, less $\varepsilon$ times the state near $k$. The number $c_0>0$ does not depend on the state, on $T$ or on the other choices. For a short time nothing leaves: for each $P$ and $\varepsilon$ there is a time $T>0$ such that nearly all of every state is good (`gravity_follow`).

> **The share of the good starts.** Let a state obey all the equations, with momenta of at most $P$ in the mean, and let the whole of it near $k_0$ be at most $\Lambda$ times the whole of it on $Q$. For any $P$, $\Lambda$ and $\varepsilon$ there is a time $T>0$ with this property. For any error $\eta$ and all large $K$, the starts with metrics in $k_0$ that are not good weigh together at most $\varepsilon$ times what the good starts weigh ([Mostgravity](Mostgravity.lean) `gravity_share`). For any time $T$ the same is true with the starts that leave set apart (`gravity_share_always`).

**The condition with $\Lambda$ cannot be left out.** The equations also have solutions that grow or shrink like $e^{K\kappa\cdot q}$ and do not swing. Their momenta are bounded too. Ask such a state about the starts in a region. In the test below none of them is good, for any $K$. The theorem is still true for it, because its weight in the region is tiny against its weight at the rim. So it is not true that every state without time contains time. It is true where the state swings. Hartle, Hawking and Hertog ask for the same when they look for the universes in a state.

No history is given in these theorems, and no wave of a special form is assumed. $K$ is the action of gravity in units of $\hbar$. The same is proved for any equations with one equation for each place ([Mostgood](Mostgood.lean) `most_every`, `most_always`, `most_follow`), with the error written out:

$$E\,\frac{P^2+1/K}{\rho^2}+E\,\frac{(1+\rho^2)^2}{\delta^2K}+\frac{D}{\lambda^2}$$

is the share of the starts with a momentum above $\rho$, with a rule broken by more than $\delta$, or with a relative error above $\lambda/\sqrt K$ (`places_good`). $E$ and $D$ do not depend on the state.

If the set of starts is given, no bound for the momenta is needed, and the time $T$ can be as long as the histories last ([Mostgravity](Mostgravity.lean) `gravity_few`). Near every history that relativity allows, the set can be a whole ball (`gravity_near`).

**Why it works.** The error along a history can be bounded by what the state says at its start alone ([Fromstart](Fromstart.lean) `from_start`), with one number for all histories of the region ([Allneighbours](Allneighbours.lean) `neighbours_move`, [Familypackets](Familypackets.lean) `flows_starts`). The squares of these bounds can be added up over the grid, and by Parseval's equation the sum is at most a number times the whole of the state. So the squares of all errors together are at most $D/K$ times the whole ([Mostof](Mostof.lean) `sum_errors`). The starts with large momenta weigh little because the slopes of the state are bounded. The starts that break a rule weigh little because the state obeys the equation ([Wholeweight](Wholeweight.lean) `fast_share`, `off_share`).

**What the share is, and what it is not.**

- It is a share of $\int\|\Psi\|^2$ over the metrics near the region. If the state has almost all of its weight elsewhere, nothing follows for the small part in the region. In the test below such a region has larger relative errors.
- It is not a probability. The integral depends on the variables that are used for the metric, and a history counts as often as it passes places of the grid. The next paragraph counts each history once.
- A bound for the momenta does not follow from the equations of many places, because DeWitt's metric then has many minus signs. Without one, nothing is said about how much of a state is fast. With one size for all places [it follows](#one-size-and-fields-that-act-on-each-other).
- Nothing is said about how much of a state leaves. The $K$ that is needed depends on $T$.
- No number is given for $E$, $D$, $c_0$ or for the size of $K$ that is needed, and not how they grow with the number of places. So nothing follows yet for a given universe.
- If the places act on each other, there may be no states other than zero that obey the equations of all places. The [section on such places](#if-the-places-act-on-each-other) has more.

**States for which all of this is met.** If the places do not act on each other, such states can be written down. For any finite number of places, any smooth lapse, any closed and bounded set $k_0$ of positive metrics that contains a ball, and bodies with any levels of energy there are a time $T>0$ and a number $v>0$, and for every large $K$ a state that obeys the equations of Hamilton at all places. In every grid its good starts weigh together at least $v$. The starts with metrics in $k_0$ that are not good weigh together at most one hundredth of this ([Mostexample](Mostexample.lean) `example_follow`). Any other share can be chosen in place of one hundredth, and there can be a curvature that depends on the volume at the place (`sites_follow`). Nothing is assumed about these states. The size of space at each place is a wave that runs in one direction. The rules of the momentum are left out.

**Each history counted once.** Take only the starts on a surface on which one of the heavy variables is constant, for example one size of space. Let each start count with the speed at which its history crosses the surface, times the square of what the state says there. This is how Halliwell and Thorwart weigh histories.

> **The flow of the histories is the flow of the state.** Add up these numbers over all starts of the grid on the surface, with a minus sign for the histories that cross it backward. The sum is the flow of the state through the surface, $\sum_jG_{oj}K^{-1}\mathrm{Im}\langle\Psi,\partial_j\Psi\rangle+b_o\|\Psi\|^2$, averaged over a layer of the thickness $1/\sqrt K$, with an error of the order $1/\sqrt K$. This holds for every state with continuous slopes ([Crossings](Crossings.lean) `flow_surface`).

If the factors stand in the order $\partial_iG_{ij}\partial_j$, this flow is what the equation without time keeps: its slopes add up to zero at every point (`flow_kept`). So this way to count comes from the equation. To call the result the share of a history is still a choice. Along each history the weight stays the same up to $1/\sqrt K$ (`sizes_kept`). The histories on the surface along which the content does not follow Schrödinger's equation with the relative error $\lambda/\sqrt K$ carry together at most $C/\lambda^2$ times the weight of the state in the layer, up to a power of $1/K$ ([Onceeach](Onceeach.lean) `once_each`).

Two limits remain. The flow has a sign: a state that expands and contracts in equal parts has the flow zero, and the number of its histories is not zero. And the weight in the layer is not always bounded by the flow: a state that moves along the surface has a layer and no flow.

## If the places act on each other

In all of this the state has to obey an equation at each place. In relativity neighbours act on each other. Are there states then that obey the equations of all places?

**On a lattice with one equation for each place: none.** Take the simplest model that has both. Each place $x$ has a size $a_x$ and a field $f_x$. A field stores energy in its differences between neighbours, and by relativity this energy counts with the factor $e^{4a_x}$ in the equation of the place $x$:

$$\frac1{K^2}\Bigl(-\frac{\partial^2}{\partial a_x^2}+\frac{\partial^2}{\partial f_x^2}\Bigr)\Psi=\Bigl(U_x(a_x,f_x)+e^{4a_x}\sum_{y}(f_x-f_y)^2\Bigr)\Psi+\frac2KE_x\Psi$$

where $y$ runs over the neighbours of $x$.

> **No state is left.** If a continuous state obeys the equations of two neighbours, it is zero. The other places do not matter. $U_x$ can be any continuous function, and the energies $E_x$ and $E_y$ of the content only have to be continuous and to commute ([Nojoint](Nojoint.lean) `no_joint_weak`, `no_joint_gravity_weak`). Also in a region as small as one likes, the state is zero near each point with equal fields and different sizes (`no_joint_near`).

The reason is short. Use the equations of two neighbours $x$ and $y$ in one order and in the other. The two results must be equal, and this leaves a third equation. With $w_x=e^{4a_x}$ it is

$$(w_y-w_x)\Psi+2(f_x-f_y)\Bigl(w_y\frac{\partial}{\partial f_x}+w_x\frac{\partial}{\partial f_y}\Bigr)\Psi=0.$$

Go along the line $f_x=g+w_ys$, $f_y=g+w_xs$. The equation says that $s\,\|\Psi\|^2$ does not change on it. At $s=0$ it is zero. So it is zero everywhere.

**This says something about the lattice and not about space.** In space without a smallest distance this third equation is the rule for the momentum (Moncrief and Teitelboim), which a state has to obey anyway. So nothing is lost there. On a lattice it is a new condition, and the state has nothing left to obey it with. That the rules of relativity no longer fit together on a lattice is known. Lang and Schander computed by how much. The misfit goes to zero with the distance between the places. Whether there is a quantum theory of space without a smallest distance in which all equations fit together is not known.

**The factor of the size matters.** If the energy of the differences does not depend on the sizes, there are infinitely many states of two places that obey both equations ([Jointstates](Jointstates.lean) `joint_solves`, `there_are`). [jointstates.py](jointstates.py) counts in exact arithmetic how many numbers can be chosen freely in such a state, up to a given order in the variables:

| Two places with a size and a field each | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| Without the factor | 1 | 4 | 8 | 12 | 16 | 20 |
| With $e^{4a_x}$, as in relativity | 0 | 0 | 1 | 1 | 1 | 5 |
| With $e^{2a_1+2a_2}$ in both equations | 1 | 3 | 5 | 7 | 9 | 13 |

The numbers that are left in the second row at higher orders come from stopping the count at the order eight. By `Nojoint` nothing is left in the end. Three places in a row with one field each have no state either, also without the factor.

**Do equations for each place and neighbours that act on each other exclude each other?** No. There is a kind of world, without gravity, where they fit together. Each place has matter and a clock. There are finitely many events. Each happens at some places, for example at two neighbours, and does a unitary step to the matter there, and the clock at a place counts the events there. The steps are free, but steps without a common place have to commute. The energy of a place is half the sum of the squares of the errors of its steps, so the equation without time of this place says that each event there does its step.

> **Time at each place.** For each start of the matter there is a state that obeys the equations of all places, and on the settings of the clocks that fit together it is the only one. Every answer about the matter at a place depends only on what the clock at this place shows. The other clocks can show anything that fits. News from one place comes to another only through events, one after the other ([Manyclocks](Manyclocks.lean) `there_is`, `one_history`, `time_of_place`, `clock_alone`, `cone`). If the energies of all places are only nearly zero, the state follows the steps nearly (`near_history`).

In an example with four places in a row the place 2 learns the bit of the place 0, which is not its neighbour, between the marks 1 and 2 of its own clock, whatever the other clocks show. The clocks at the two ends can each be ahead of the other ([Instanceclocks](Instanceclocks.lean) `news`, `settings`).

This is no answer to `Nojoint`. The equations fit together because each energy is a sum of squares and because it is given which of two events at a common place comes first. All equations together then say the same as one (`single`). The energies of relativity have both signs, and no such order is given. The states are those that Breuckmann and Terhal used for quantum computers.

**One equation for all places is enough for time.** Choose a lapse $N_x$ and a shift once, and ask only that the sum $\sum_xN_x\cdot(\text{equation of }x)$ is true, with the rules for the momentum added with the shift. This is less than before, and every state that obeys all equations obeys this one too ([Onelapse](Onelapse.lean) `obeyed_one`). The places can act on each other in any way, for example with the curvature of `Latticegravity`.

> **Every state of the one equation tells time.** Choose $T$, $\rho$, $\varepsilon$ and then $\eta$, as above. For all large $K$ and every state that obeys the one equation: of all starts with metrics in $k_0$ and momenta of at most $\rho$, those at which the content does not follow Schrödinger's equation with the energy $\sum NE+\sum SP$, and whose histories do not leave, weigh together at most $\varepsilon$ times the state near $k$ (`one_every`). If the momenta of the state are bounded and it is not much smaller in the region than around it, the starts that fail weigh at most $\varepsilon$ times what the good ones weigh (`one_share`). The histories are those of Arnowitt, Deser and Misner for this lapse and this shift (`same_motion`).

Here only the sum of the rules has to be zero. At a single place Hamilton's rule can have any value. If the lapse is one everywhere, this value is, up to the sign, the energy of matter without pressure that rests there. So this is relativity with dust, and the time is the one that clocks carried by the dust show. Husain and Pawlowski use this time. In Hořava's theory, where the lapse depends on the time only, Mukohyama found the same dust as a constant that can be chosen. Two things are different here: the amount of dust is not fixed and can also be negative, and the rules for the momentum need not be true one by one. That this is relativity with dust is a way to read the equation and not a theorem here.

This one equation has many states. Near every point there is a state for each start that is given by a series of powers, and each wave $e^{iKk\cdot q}$ is such a start ([Beginnings](Beginnings.lean) `begins`, `begins_wave`). The coefficients of the equation must be given by series of powers too. This is the theorem of Cauchy and Kovalevskaya from 1875, now checked in Lean for this equation. One thing is added: the region in which the state exists is the same for every $K$. In the usual proof it could get smaller when $K$ grows. For two places of the model above everything that is asked is true ([Twoplaces](Twoplaces.lean) `states`, `waves`). So with two such places one equation for each place leaves no state, and one equation for both leaves a state for each start. For the lattice of relativity this step is not done in Lean: its coefficients have quotients and roots.

> **A state has one lapse only.** Let there be two places of the model above. If a state obeys the one equation for two fixed lapses that are not multiples of each other, it is zero ([Twolapses](Twolapses.lean) `one_lapse`).

**What follows for time.** If neighbours act on each other and space is a lattice, a state cannot give each place a time of its own in this model. It can give one time to all places together, for a lapse that is chosen. Another lapse is another theory with other states. In relativity before quantum theory all lapses describe the same spacetime, and a lattice loses this.

## One size, and fields that act on each other

In the theorems on nearly all of a state two conditions were left: bounded momenta, and a state that is not much smaller in the region than around it. Both can be proved from the equation if space has one size for all places and the energy of what it contains is positive.

Let space have the size $e^a$, and let it contain what our universe contains. There is empty space with the energy $\Lambda>0$, an amount $L$ of light and an amount $D$ of matter at rest, both zero or more. Space can have the curvature $k$. And there are fields with finitely many values $f=(f_1,\dots,f_n)$, which can be as heavy as gravity itself. In each volume they have the energy $U(f)$, where $\Lambda$ is the least value of $U$, and they have the energy $Q(f)\ge0$ in their differences from place to place. $U$ and $Q$ can be any smooth functions, so the fields can act on each other in any way. Other matter has the energy $h(a)$, which may change with the size. The equation without time is

$$\frac1{K^2}\Bigl(-\frac{\partial^2}{\partial a^2}+\sum_x\frac{\partial^2}{\partial f_x^2}\Bigr)\Psi=\Bigl(e^{6a}\,U(f)+e^{4a}\bigl(Q(f)-k\bigr)+e^{3a}D+e^{2a}L\Bigr)\Psi+\frac2K\,e^{3a}h(a)\,\Psi .$$

For an ordinary field with the mass $\mu$ on a lattice, $U=\Lambda+\mu^2\sum_xf_x^2$ and $Q=\sum_x\sum_y(f_x-f_y)^2$ with the neighbours $y$ of $x$. Weak waves of gravity enter in the same form, with $Q=\sum_jj^2f_j^2$. So do the two numbers that say how unevenly space is stretched.

> **Every state tells time, all the way.** Choose a range of sizes, as large as you like, a larger range around it, and one size $a_0$. If $k>0$, the larger range has to begin above the size at which $e^{2a}\Lambda=k$. Choose any start at $a_0$: the state $e^{iKS}\varphi$ and its slope $iK\,e^{iKS}\varphi_1$ in $a$, where $S$, $\varphi$ and $\varphi_1$ are any smooth functions of the fields that do not change with $K$, and $\varphi$ and $\varphi_1$ are not both zero everywhere. Nothing is asked of them at large fields. Choose a share $\varepsilon$, a step of time $\tau$ and an error $\eta$, as small as you like, and how much Hamilton's rule may be broken, $\delta$, below a bound that is given. Then the following holds for all large $K$. Exactly one state with this start obeys the equation at all sizes. Ask it about all starts of a fine grid with sizes in the range and fields up to a bound. The state is not zero in this region, and the good starts in it weigh together at least a fixed part of it. All others in the same region weigh together at most $\varepsilon$ times what the good ones weigh ([Anystart](Anystart.lean) `every_start_tells_time`).
>
> A start is good if three things are true. A history of this universe begins there and obeys Hamilton's equations. It goes on until space reaches one end of the larger range and moves out of it, after a time $t$. And what the state says about the other matter along this history obeys Schrödinger's equation with the energy $h$, in the time of clocks at rest, from the start until less than one step $\tau$ before the end ([Allthrough](Allthrough.lean) `Lives`). The time $t$ is at least some $t_0>0$ that does not depend on $\tau$, on $\eta$ or on $K$. It does depend on the start of the state and on $\varepsilon$. The error is measured against the weight of the same start (`lives_weight`).

How large $K$ has to be depends on the start, but only through three numbers. They say how much of the start lies at larger fields compared with smaller ones, and how large its momenta are. For all states with the same three numbers the same $K$ is enough ([Likeours](Likeours.lean) `time_in_every_state`, [Fieldwide](Fieldwide.lean) `Bounded`). So starts whose shape changes with $K$ are covered too, such as narrow packets or many waves with momenta up to the order $K$, if the three numbers stay bounded. Starts with different $S$ can be added, as long as the sum keeps a fixed share of its parts at small fields for all large $K$ ([Anystart](Anystart.lean) `sum_bounded`).

> **The histories are those of Friedmann.** With $H$ the rate at which space grows, in the time of clocks at rest, along each of them
> $$H^2=\frac{\sum_xp_x^2}{e^{6a}}+U(f)+\frac{Q(f)-k}{e^{2a}}+\frac{D+d}{e^{3a}}+\frac{L}{e^{4a}} .$$
> Here $d$ is how much Hamilton's rule is broken at the start. It acts like a small amount of matter at rest, and it never changes ([Likeours](Likeours.lean) `friedmann_ours`).

So nothing is asked of the state at other sizes beyond the equation, no history is chosen, and the time is no longer limited by hand: each start is followed as long as its history lasts in the range. The same holds for any other positive potential whose slope in the size is at most a multiple of itself ([Allthrough](Allthrough.lean) `every_state`).

> **One state for each start.** Choose the state and its slope in $a$ at one size $a_0$, as any two functions of the fields with $2n+2$ orders of slopes. For every $K>0$ exactly one state with this start obeys the equation at all sizes ([Fieldexists](Fieldexists.lean) `every_start`, `only_one`). If the start is zero for fields larger than $R_0$, the state is zero for fields larger than $R_0+|a-a_0|$ (`stays_inside`). For this the potential need not be positive.

That a linear wave equation has exactly one solution for each start is a theorem from textbooks. It was not in the library of Lean for an equation of this kind, so it is proved here: first as a sum of plane waves in a large box ([Fieldwaves](Fieldwaves.lean), [Fieldtones](Fieldtones.lean)), then for all fields, by the energy estimate.

**Does time need a special state?** This is how it is usually told. Butterfield and Isham describe in 1999 the main idea of this approach as: "time should only emerge in the context of some special states that are approximate semiclassical solutions to the Wheeler-DeWitt equation". Anastopoulos wrote in September 2026 that "a generic solution of the Wheeler–DeWitt equation is instead a superposition", and that time "appears only for states with a well-defined WKB phase, and the formalism offers no explanation for why the physical state of the universe should belong to this class". Both texts allow sums of such states, where each part has a phase and a time of its own. That a state is such a sum is assumed there. For the universes of this section it is proved: if the momenta of the start are at most of the order $K$, and the start is not mainly at large fields, then nearly all of what the state says in a bounded range of fields is said along histories with time.

The main objection of both texts is another one, and it is not answered by this. The state does not have one time for all of its histories, and nothing chooses one of them. What a clock in the other matter can do about it comes next. The theorem is about what a state says if it is asked with packets, so it puts in this way to ask.

**One law in the reading of a clock.** Each history has a time of its own. But the other matter can contain a clock. Then one can ask what the rest of it is when the clock shows a given mark, without saying at which moment of a history. This is the rule of Page and Wootters, and it is put in. What the answers do is derived. Let the clock have $m$ evenly spaced levels, $\omega$ apart, and let it not act on the rest, whose energy is $g$. The energies do not change with the size, as for matter at rest.

> **The mark is the only time in the law.** Take any state of the theorem above and any part of its good histories, those in which space grows and those in which it shrinks. Follow each of them as long as you like before it leaves the range. Ask any question about the rest at the mark $b$, and add up the answers over all moments of all these histories. If the mark is moved on by $u$, the sum changes as Schrödinger's equation of the rest alone says for the time $u$. The error is at most what the clock shows at the ends of the histories at marks between $b$ and $b+u$, and a multiple of $\eta$ ([Clockinside](Clockinside.lean) `alone`, `one_time`).

So for such questions no history has to be chosen, and all histories agree on one time. There is a mark at which the clock shows at least the $m$-th part of all (`some_all`).

**When the clock tells nothing.** The law is of use only if the clock is tied to the size of space. It has to show the marks in question inside the histories and not at their ends. This is a property of the state. If only one level of the clock is there at the start, only this level is there at all sizes, and the clock shows every mark equally at every place ([Nohistory](Nohistory.lean) `start_free`). Then the sum does not change with the mark at all. At each single place, without any history, the state at the mark $b$ changes with $b$ by Schrödinger's equation of the rest and by what flows in from neighbouring sizes and fields (`mark_law`, `balance`). This is exact, for every $K$. That the flow through the border of a whole region is small is not proved.

**Does the clock make a step within a history?** Yes. The least time $t_0$ of the good histories can be chosen before the other matter.

> **One least time for every clock.** Take a start of the rest at one size. For each allowed error there is a time $t_0>0$ that every good history lasts, whatever the number of levels of the clock, its rate and the energy of the rest. So for every number of steps there are clocks that make so many steps within every good history ([Longclock](Longclock.lean) `every_clock`, `many_steps`).

In the equation the energy of the other matter has the factor $K^{-1}$. For large $K$ it changes neither the bound for the energy of the state ([Longwide](Longwide.lean) `wide`) nor the histories ([Longway](Longway.lean) `same_histories`). But how large $K$ has to be depends on the clock: for a finer clock the energies have to lie further below the Planck energy. Nothing is shown for one fixed $K$ and all clocks.

**A clock that was set.** Let the clock show zero at one size of space $a_0$, for all fields, in the state and in its slope. This is a condition on the start of the state and is put in by hand. The rest at this size can be anything smooth.

> **The clock shows the time since the start of a history near this size.** Take the one state with this start, and look at the starts of histories with sizes within $d$ of $a_0$. Nearly all of what the state says there comes from good histories on which the clock shows the mark $s$ at the time $s$ after the start. The rest is then the rest of the start, moved on by its own energy for the time $s$. The clock shows another mark only as strongly as it cannot tell it from $s$ ([Clockset](Clockset.lean) `clock_tells`). For a history of a given length this is as small as one likes, if the clock has enough levels (`tells_apart`). A clock with few levels, or a slow one, shows all marks at all moments of a short history and tells nothing ([Nomark](Nomark.lean) `one_shown`, `all_marks`).

The equation of the universe is used for one step, which brings the clock from the size $a_0$ to the starts near it. A question about the other matter that finds nothing at the size $a_0$ finds at most the share $C\,d^2$ of the state within the distance $d$ of this size, and $C$ does not depend on $K$ ([Soonafter](Soonafter.lean) `hardly`).

> **The same before and after, along whole histories.** Follow each of these histories in both directions, until the size comes to one end of the range and to the other. Together this is one solution of the equations of relativity. Space grows all the time in it or shrinks all the time. The clock shows the mark $s$ at each moment $s$ of it, at the moments before the size $a_0$ and at those after it ([Clockbothways](Clockbothways.lean) `clock_both`). Each size in the range belongs to exactly one moment, and Friedmann's equation says how the size changes with the moment (`across_size`). So along each history a mark of the clock and a size of space belong together. The mark zero is the moment at which the size is $a_0$, up to the time $d/\ell$. Here $\ell$ is the least speed of the size, and it depends only on the range, the potential and $\delta$ ([Zeromark](Zeromark.lean) `zero_mark`). So the mark is the time since space had the size $a_0$, or before it.

No history is longer than a time that depends only on the range and the potential (`across_time`). So a clock can be chosen that shows no mark twice along a history.

> **One time for many histories.** Take any finitely many histories on which a clock was set at the start, and ask each at the moments $0,\sigma,2\sigma,\dots$, $N$ of them. All have to last that long, and the clock has to tell marks apart that differ by $\sigma$ or more. Add up the answers at one mark over all moments of all these histories. The sum is what the rests at the starts answer, each moved on by its own energy for the time that the mark says ([Samemark](Samemark.lean) `same_mark`). This time is the same for all histories, and no moment of a history is named. The clock shows each of these marks with nearly the whole weight, so the sum is not small (`not_empty`).

**All of this in one theorem.** The equation of the universe has no time in it. The start is given at one size $a_0$, where a clock shows zero beside any other matter.

> **One time, before and after, with as many steps as one likes.** There is a time $t_0>0$ that depends on the start, the range and the allowed errors $\delta$ and $\varepsilon$, and on no clock. Take any number of steps $N$ of any length $\sigma$ with $N\sigma\le t_0$, and any error $e$. Then there is a clock for which the following is true, whatever the energy of the rest is, close enough to the size $a_0$ and for all large $K$. Exactly one state has this start. Nearly all of what it says near the size $a_0$, for fields up to a bound, comes from whole histories of space that last at least $N$ steps on both sides of this size. On each of them the clock shows at each moment how long ago space had the size $a_0$, or how long it takes until then. Ask each history at the moments $k\,\sigma$, $|k|<N$, for the rest when the clock shows the mark $i\,\sigma$, $|i|<N$, and add up the answers. The sum is the answer of the rest at the start of the history, moved on by its own energy for the time $i\,\sigma$. This holds for each of these histories alone and for any of them together. At each of these marks the sum for the question that always gets the answer yes is at least the part $1-e$ of the weight, so the sums are not small. All errors are at most $e$ ([Clockticks](Clockticks.lean) `ticks`).

So in this part of the state the question "what is the rest when the clock shows $b$" names no history, and its answer follows one law in $b$. It need not name a moment either. With a clock that repeats itself only after the longest time of a history, the answers can be added over all moments of each history, from one end of the range to the other, and the marks can be as far away as the histories go ([Wholesum](Wholesum.lean) `ticks_whole`). This is so for histories in which space grows and for those in which it shrinks. Two histories at the same mark can have different sizes and fields: the mark is the time since each of them had the size $a_0$. The theorem is not empty: [Instanceticks](Instanceticks.lean) `some_start` writes down one universe and one start in numbers for which all conditions hold. With a clock of one level the sum would be the same at every mark ([Tickslimits](Tickslimits.lean) `one_level`). The clock has to be chosen before one says how close to $a_0$ the starts are. A clock that shows zero at one moment of a history does not show zero at another moment that it can tell from the first (`not_twice`).

"Nearly all" means this. The good starts have at least a fixed part of the weight near $a_0$, and all other starts together have at most the share $\varepsilon$ of the weight of the good ones. Only starts near the size $a_0$ are counted. Each history that crosses the range has a place there. But it is not shown that a start at another size on the same history gives the same answers. How large $K$ has to be, and how close to $a_0$ the starts have to be, depends on the clock. More steps are shorter steps. In the proof the time $t_0$ gets smaller if $\varepsilon$ does (`lasting_small`). The clock is ideal: its levels have equal distances, and in this theorem it does not act on the rest. That it is set at the size $a_0$ is put in, and so is the way of asking with packets.

A field of heavy particles at rest has such levels. If $k$ of them are there, they have the energy $k\,\omega$. Such a field is a clock if the number of particles is not sharp, and the clock has one level if the number is sharp.

**Does the clock have to be set by somebody?** Not for the time between the clock and the rest. It is enough that both together have a sharp energy.

> **With a sharp total energy the clock tells the time at every place, exactly.** Take any smooth potential, also a negative one as in a closed universe, and any $K\ne0$. Let clock and rest together have a sharp energy at one size of space, in the state and in its slope. Then they have it at all sizes and for all fields. At every place the rest under the condition that the clock shows $b+u$ is the rest under the condition that it shows $b$, moved on by its own energy for the time $u$ ([Sharptotal](Sharptotal.lean) `stays_sharp`, `sharp_time`).

Nothing is approximated here. No history, no packet, no large universe and no clock that was set is needed. This is the argument of Page and Wootters of 1983, for an equation that contains the size of space. There are such states in which the rest goes from one answer to the opposite one while the clock makes its steps (`two_change`). The energy of the other matter may depend on the size, as for light, if it does not mix the different energies of clock and rest. The rest can be all other matter. The same law holds inside a black hole, with its two sizes of space ([Sharpinside](../holes/Sharpinside.lean) `inside_exact`).

In such a state the clock shows all marks equally at every size (`all_equal`). So it says nothing about the age of the universe. For that the total energy must not be sharp, as in the theorem above, and then the state at one size decides which mark belongs to this size. This is what has to be put in. If the energy is not sharp, the state is a sum of parts with sharp energies. The exact law holds for each part. For the sum one more term comes in ([Nohistory](Nohistory.lean) `mark_law`), and along whole histories the theorem above says when it is small.

**And if the energy is only nearly sharp?** Then the law holds nearly. Take any state of the universe, and the state of clock and rest at any one place of sizes and fields. Let $\Delta=\|(H-E)\Psi\|/\|\Psi\|$ be the spread of their energy $H$ there, around any value $E$. Move the mark of the clock by the time $u$, and the rest by its own energy for the same time. Over all marks of the clock the answers differ from the law by at most the part $2\,|u|\,\Delta$ ([Nearsharp](Nearsharp.lean) `near_law`, `near_answers`). So at each place of each state the clock tells the time of the rest for times that are short against $1/\Delta$. No history and no large $K$ is needed for this, and nothing is asked of the state. For a clock that was set, $\Delta$ is large and this says little. There the histories do the work.

**Can something happen step by step?** In the theorems above the clock does not act on the rest. Here it does. At each mark $i\sigma$ it does one unitary step to the other matter, and the steps can be chosen freely.

> **Any sequence of steps.** Take the universe and the start of the joined theorem, with a clock that shows zero at the size $a_0$ beside any other matter. Choose any number of steps of any length that fit into the time $t_0$, any error $e$, and any unitary steps. Then there is a clock, and one energy of clock and matter that does not change, for which the following is true. Ask for the matter when the clock shows the mark $i\sigma$, and add up the answers over the histories. The sum is the answer of the matter at the start, after the first $i$ steps, done in their order, up to the part $e$ of the weight ([Drivensteps](Drivensteps.lean) `steps`).

The idea is the one of Feynman's quantum computer with a clock (1985). The energy is made for the steps and is not the energy of a known clock. It may not depend on the size of space here. The proof is a change of variables: one unitary of clock and matter, the same at all places, turns a clock that does nothing into one that does the steps. So the estimates for the universe are those of the joined theorem, and the steps are tied to the same moments of each history.

**Can one ask twice?** This is an old objection to time from a clock (Kuchař 1992). If one asks a first question when the clock shows one mark and a second one when it shows a later mark, and uses the rule for one question twice, the answer is wrong. A known reply is that the first answer has to be kept somewhere. It is written into a memory, the memory is a part of the matter, and one asks only once, later, what the memories show (Giovannetti, Lloyd and Maccone 2015). This works here too.

> **Two questions one after the other.** Two memories are blank at the start. At one step the answer to a first question is written into the first memory, and at a later step the answer to a second question into the second one. Any steps can come before, between and after. Then ask once, at a later mark, what the memories show. They show $a$ and $b$ with the weight that quantum theory gives for these two questions in this order, $\|P_b\,U_2\,P_a\,U_1z\|^2$, where $U_1$ and $U_2$ are the steps before and between. Before the second step they show the first answer alone, and before the first step they are blank. Here $z$ is the matter at the start of a history, and what is true of the matter at the size $a_0$ for all fields is true of $z$ ([Tworeadings](Tworeadings.lean) `two_readings`).

An example shows that this is not empty and that the first question makes a difference. The matter has two states and starts in their sum. The second question asks whether it is in the sum or in the difference. Alone it gets the answer "sum" for sure. If the first question asks before in which of the two states the matter is, and its answer is written down, the second question gets the answer "sum" with the chance one half. The one half is proved for a history in the state of a universe that is written down in numbers, up to an error that is as small as one likes ([Instancetwo](Instancetwo.lean) `without_first`, [Universetwo](Universetwo.lean) `met`).

> **The same without an error, at every size of space.** Let the clock not be set, and let clock and matter together have the energy zero at one size. Then both statements are exact at every size and for all fields, for every $K\ne0$ and every smooth potential ([Exactsteps](Exactsteps.lean) `exact_steps`, `exact_readings`). They are exact inside a black hole too ([Readingsinside](../holes/Readingsinside.lean) `readings_inside`).

In the exact version the state of clock and matter at each place is one that contains all steps at once. Feynman and Kitaev used such states for quantum computers. The matter in it changes from place to place as in a universe without clock and matter. So the sizes of space and the content do not act on each other there, and the clock says nothing about the size of space. In the first version it shows how long ago space had the size $a_0$, and the error is as small as one likes if the clock is fine enough and $K$ large enough.

This answers one part of Kuchař's objection, the wrong chance for two questions, if the first answer is written down. Another part stays: the question what the clock shows does not commute with the equation without time. What is put in by hand is the clock, the memories and the energy that writes. That a written answer counts as an answer is the usual assumption. If the first answer is not written down anywhere, nothing is said about it.

**The reading in numbers.** [clockinside.py](clockinside.py) solves the equation for one size, one field, a clock with eight levels and a rest with two, and adds the answers over histories of 8 to 12 moments. The mark is moved by one step of the clock, $0.25$. Everything is a part of what is asked, for growing and shrinking histories together.

| State at the start, $K=600$ | Distance from the law | What the theorem allows, without the error of the histories | Distance if the rest is taken to stand still |
|---|---:|---:|---:|
| The clock shows $0$ at the size $a_0$ | 0.010 | 0.025 | 0.73 |
| A clock with one level | 0.042 | 0.40 | 0 |
| A random state | 0.21 | 0.47 | 0.23 |

In the last row $K$ is 300. In the first row the clock tells the time: at the marks $-0.25$, $-0.125$, $0.125$ and $0.25$ the rest has moved by $-0.248$, $-0.125$, $0.127$ and $0.251$ since the mark $0$ ($K=1000$). In the other two it tells nothing or next to nothing, and the law is true because what it allows is large. The distance in the first row does not go to zero with $K$. It comes from the ends of the histories. Without them it falls about as $1/K$. The error of the histories, measured along each of them, is about 0.04. The general bound $4\eta(1+2\eta)N$ of the theorem is larger than what is asked at these $K$.

**Are different histories in one state different answers?** Yes, if they begin a fixed distance apart. In quantum theory the chances of two answers add if the answers exclude each other. Two packets never do so exactly, but nearly.

> **The chances add.** Take any state and any finitely many starts, $N$ of them, each two of which differ by at least $d$ in the values of the heavy variables and their momenta together. Ask which of them it is. The part of the state that all these answers account for together is the sum of the parts for each answer alone, up to the share $\sigma\approx NC/(\sqrt K\,d)$. After the answer "this one", the same question gets the same answer, and every other start gets an answer of at most the share $C/(\sqrt K\,d)$. The number $C$ does not depend on the state ([Separately](Separately.lean) `starts_add`). For finitely many histories with different starts the same holds at each later moment, for all large $K$ (`histories_add`).

Neighbours on the fine grid of the main theorem lie closer together than this, so the sum over the whole grid is a sum of weights and not of chances that exclude each other. It becomes one if the grid is thinned out. All this is about questions at one moment. If one asks at several moments, or later asks something that does not tell the histories apart, the chances need not add unless something keeps a record of the history, and nothing is proved about this here. The part of a state is measured by the integral of $\|\Psi\|^2$ over the heavy variables, which depends on how they are written.

**Why no state gets out of hand.** Look at the sum

$$\mathcal E(a)=\int\Bigl(\frac{\|\Psi_a\|^2+\sum_x\|\Psi_x\|^2}{K^2}+\langle\Psi,(V+\tfrac2KE)\Psi\rangle\Bigr)df$$

over all fields at one size, where $V$ is the potential and $E=e^{3a}h$. From one size to another it changes at most by a factor that does not depend on $K$ ([Fieldenergy](Fieldenergy.lean)). A state that grows like $e^{K\kappa a}$ would break this. The same argument for the slopes of the state bounds its momenta ([Fieldslopes](Fieldslopes.lean)), and nothing runs faster through the fields than the size itself. So it does not matter what the state does at very large fields ([Fieldwide](Fieldwide.lean) `wide`). This is the usual way to control a wave equation, with the size in the place of the time. It needs a potential that is positive.

**Why no history stops on the way.** Friedmann's equation holds along each of them ([Everyfield](Everyfield.lean) `friedmann`). Because the energy is positive, space grows at all moments or shrinks at all moments, with a least speed (`never_still`, [Fieldhistories](Fieldhistories.lean) `short`). So the size itself is a clock that never runs backward along a history. The fields and the momenta stay bounded, and the history comes to an end of the range in a bounded time (`reaches`).

**In numbers.** [fieldflow.py](fieldflow.py) solves the equation for one field and for two fields that act on each other, in floating point. From a state of packets, of random waves, or of a wave that starts at rest, the energy $\mathcal E$ changes by a factor of about three over sizes that differ by $0.4$ in $a$, for $K$ from 25 to 400 (the proof allows eleven). The ratio of the whole state to its part in the inner half of the sizes stays near five, and the momenta stay bounded. In a closed space at sizes where the potential is negative, the same ratio grows from 9 to $2\cdot10^9$ between $K=25$ and $K=200$, with bounded momenta. So the condition that the potential is positive is needed. With a content that has two levels, the starts that are not good have the share $0.22$, $0.10$ and $0.02$ for $K=100$, $200$ and $400$ (packets; $\delta=0.6$, $\eta=0.1$, the time $0.1$, a sample of places). If the content is frozen, or if the time runs 1.6 times as fast, at least $0.95$ of the weight fails.

**What this does not cover.**

- One size for all places is an approximation. The fields act on the size of the whole and not on the shape of space from place to place. If each place has a size of its own, the equation has one minus sign for each of them, and a state can no longer be bounded in this way.
- A start that grows with the field like $e^{Kcf}$, with $K$ in the exponent, is not covered. Such a state obeys the equation and does not swing. Only starts in which $K$ stands in the phase are, and sums of them.
- If $k>0$, the small sizes are left out, and with them the turning point of a closed universe.
- The number of fields is finite. Nothing is said about finer and finer lattices.
- How large $K$ has to be is not computed. It depends on the start, on the universe, on the range, on $\varepsilon$, $\delta$, $\tau$, $\eta$ and on the number of fields. The factors in the proof grow like a power of the ratio of the largest to the smallest size.
- The energy $h$ of the other matter is bounded. The energy of the fields is not.
- One order of the factors is used, the one without first slopes. Of the equations of relativity only the one for the whole of space is asked for, and no rules for the momentum at the places.
- Histories with space that grows and with space that shrinks both count, and nothing prefers one of them.

## A complete example with a different age at each place

If the curvature term is left out, or depends only on the metric at its own place, the places do not act on each other. Near a singularity gravity is believed to become like this (Belinski, Khalatnikov and Lifshitz). The momentum rules are left out as well. Then the states can be written down, and nothing has to be assumed about them.

> **Each body gets older by the lapse of its own place.** Take finitely many places with a body at each, which has finitely many levels of any energies. Let space at each place stretch as in Kasner's universe, with its own rates, its own start and its own lapse $\nu_x$. Let the bodies start in any common state $f$, which may entangle them. Then for every large $K$ there is a state that obeys the equation of gravity at every place, and its content along this history starts as $f$ and has changed after the time $t$ by $\prod_x\exp(-i\,\nu_xt\,H_x)$. The error is at most $C/\sqrt K$ times the content itself ([Ownages](Ownages.lean) `paces_age`).

So two bodies that are entangled in one state without time get older by different amounts, and each amount is the one that relativity gives for its place. The same is proved for space that grows at a constant rate because of a cosmological constant (`growing_age`) and for every lapse that is a smooth function of the metrics (`story_age`). The states are made in [Localgravity](Localgravity.lean) (`state_obeys`, `there_are`). They depend on three of the six numbers of the metric at each place, and the order of the factors is chosen so that the equations can be solved.

Each equation has slopes only in the variables of its own place, so that they agree with each other is easy here. Nothing follows from this for places that act on each other.

## Three remarks

A state has one answer for each history, each with its own content, and the theorem does not say how likely a history is. And the error is no longer about $(E/E_P)^2$ but about $E/E_P$ while the universe grows by a factor of about three, where $E$ is how far apart the energies of the body are. For a hydrogen atom this is about $10^{-27}$. The first power cannot be avoided for a state that lies a little beside the history.

Other things that could have mattered do not. The size and its momentum do not commute, so the equation can be written in several orders. Other orders change the energy of the content only by a number that is the same for all its states and is of the order $1/K$ ([Everyuniverse](Everyuniverse.lean) `any_order`). And an energy that is the same for all states of the content can be counted in $p^2$ or in $h$ (`regroup`).

## In numbers

[everysize.py](everysize.py) solves the equation for a body with two levels and a wave of light, for a strongly mixed start, and compares both parts with Schrödinger's equation.

| $K$ | cosmic time | no ageing | conformal time |
|---|---|---|---|
| 100 | 0.225 | 0.95 | 1.56 |
| 200 | 0.122 | 1.00 | 1.50 |
| 400 | 0.064 | 1.02 | 1.47 |
| 800 | 0.033 | 1.04 | 1.45 |

These are the largest errors of the expanding part if the body is given this age. Only the time of relativity fits better and better. The error times $K$ stays about the same for every start.

For our universe no wave can be computed, but the error has a simple leading term. It is about $(E/E_P)^2$, where $E$ is how far apart the energies of the body are and $E_P$ is the Planck energy. This term is in Massar and Parentani 1998, equation (73). The script puts numbers into the proved formula, in floating point.

| Body, from $a=1/1100$ to today | Leading term | Proved bound |
|---|---|---|
| Hydrogen atom, 13.6 eV | $1.3\cdot10^{-54}$ | $4.4\cdot10^{-45}$ |
| A gram of matter with an energy known to 1 joule | $2.8\cdot10^{-19}$ | $9.4\cdot10^{-10}$ |
| Energy at which the error is one percent | 0.1 Planck energies, two micrograms | $3\cdot10^{3}$ joules |

[onestory.py](onestory.py) puts a clock with fifteen levels beside a body with two levels and lets the state be zero at the size zero. It adds the answers of the two parts, as `mixture` allows, and asks what the body does when the clock shows a given time ($K=12000$). The start of the body is chosen so that its history is not its own mirror image.

| The clock shows | How often | Body, in the state without time | Body, by Schrödinger's equation at this time | Body, if the two parts have different contents |
|---|---|---|---|---|
| −0.712 | 0.03 | 0.984 | 0.976 | 0.314 |
| −0.356 | 0.15 | 0.965 | 0.973 | 0.098 |
| 0 | 0.13 | 0.778 | 0.782 | 0.364 |
| 0.356 | 0.15 | 0.490 | 0.480 | 0.488 |
| 0.712 | 0.03 | 0.227 | 0.185 | 0.226 |

The numbers are the chance of one answer of the body. The third and the fourth column differ by at most 0.043, because such a clock is not perfectly sharp. The last column belongs to a state that does not meet the condition. For our universe from the size zero until today the proved bound for a body at rest with energies as far apart as in a hydrogen atom is $2\cdot10^{-43}$. Such a body is only thought of: there were no atoms near the size zero.

[gravity.py](gravity.py) tests the waves of gravity and the uneven space. For a wave with the wave number 2 and twelve levels beside a body with two levels, the error times $K$ goes to a limit, 58 in the expanding and 47 in the contracting part. If the energy of the wave is kept as it was at the start, the error does not get smaller. The classical wave says that the expansion makes 0.2952 quanta out of none, and Schrödinger's equation gives 0.2954. For the uneven space the error times $K$ stays between 1.1 and 1.4. With the age of an even space the error stays at 0.2. Einstein's equations, solved without the formulas of the theorem, give the same size and the same stretching to all digits.

[mostof.py](mostof.py) tests "most of every state". It solves the equation for two heavy variables and a content with two levels, follows starts drawn from the whole grid, and adds up what they weigh. $D$ is $K$ times the sum of the squared errors, over the sum of the weights.

| State | $D$ for $K=50$ to $400$ | Share with an error above $1/\sqrt K$ | above $2/\sqrt K$ |
|---|---|---|---|
| random | 0.53 to 0.62 | 0.13 to 0.16 | at most 0.007 |
| one quick wave | 0.44 to 0.54 | 0.11 to 0.16 | at most 0.006 |
| a narrow beam | 0.41 to 0.49 | 0.07 to 0.10 | at most 0.003 |
| waves that almost cancel | 0.45 to 0.53 | 0.08 to 0.13 | at most 0.008 |
| the worst that was found ($K=50$, $100$) | 0.66 to 0.71 | 0.17 to 0.23 | at most 0.011 |

The number does not grow with $K$, as the theorem says. If the content is kept as it was at the start, or if time goes 1.6 times as fast, or if the metric has the wrong sign, nearly all starts fail, and $D$ grows in proportion to $K$. In a region that the state avoids, $D$ measured with the weight of this region alone grows too, from 2 to 5.

[growing.py](growing.py) compares states that swing with one that grows. There is one heavy variable and a content with two levels. The time is 0.3 and the allowed error is 0.1. The table gives the share of the weight of all starts in the region that are not good.

| State | $K=50$ | 100 | 200 | 400 | 800 |
|---|---|---|---|---|---|
| random, it swings | 0.43 | 0.16 | 0.026 | 0.003 | 0.001 |
| a standing wave at a turning point | 0.49 | 0.18 | 0.041 | 0.005 | 0.001 |
| it grows, with momenta of about 0.6 | 1.000 | 1.000 | 1.000 | 1.000 | not computed |

The weight of the growing state in the region is $10^{-15}$ of its weight around it at $K=50$, and $10^{-104}$ at $K=400$.

[packets.py](packets.py) solves the equation for two, three and four heavy variables with random states, and asks along many histories.

| Heavy variables | $K$ | Error, in parts of the answer |
|---|---|---|
| 2 | 50 | 0.19 |
| 2 | 400 | 0.04 |
| 3 | 50 | 0.21 |
| 3 | 400 | 0.022 |
| 3 | 1600 | 0.019 |
| 4 | 50 | 0.31 |
| 4 | 400 | 0.028 |

Other rules for the content do not fit. With three heavy variables and $K=1600$ the error is 0.86 if the content does not change, 0.23 if it changes by conformal time, and 0.73 if the energy has the wrong sign. If the question is asked with a momentum that is wrong by 0.1, 0.2 or 0.3 ($K=400$), the answer shrinks to 0.26, 0.005 and 0.000004 of its size. A narrow beam that does not contain the history gives no useful bound, as it must be.

One wave of 100 hertz with about one quantum is far inside the bound: its energy is spread over $10^{-41}$ Planck energies. All waves of gravity of our universe together are not. If they are random, their energy is spread over far more than one Planck energy.

The square of the energy is a real effect. More energy makes the universe expand faster, so it has another age at the same size. This is why the amount of matter has to be treated by itself. For everything whose amount never changes this is done, and then the spread of the amount has no limit.

## Why it works

1. The two parts are defined by $\Psi$ and its slope. Each passes a little into the other, and what passes over carries the phase $2K\sigma$ with $\sigma'=p$.
2. This phase turns very quickly, so what passes over averages out. Integration by parts makes this exact and gives the error $1/K$ ([Branchtime](Branchtime.lean) `near`).
3. For this the weight of both parts has to stay bounded. The simple bound contains the exponential of the energy. For one atom over the age of the universe that would be $e^{10^{34}}$, which no $K$ can make up for. But the energy of the state in the direction of the size changes only by the slopes of $p$ and $h$. The bound that follows from this does not contain the energy of the content ([Sizeweight](Sizeweight.lean) `weight_le`).

## What this does not show

- **Gravity is cut down.** In the main theorems it is only the size of space. Waves of gravity are weak and do not act on each other, and there are finitely many of them with finitely many quanta each. What is left out by this is larger than the error of the theorem, about $1/\sqrt K$ by counting powers. There are no clumps.
- **The places do not act on each other in `every_place`.** That theorem describes places so large that no signal passes between them, larger than the part of space that can be seen from one point. Five of the six numbers that say how space is stretched at each place are left out, and so are the equations for the momentum at each place. If a fixed volume is cut into $N$ places, the bound grows like $N^2/K$, so nothing follows for infinitely many places. The energies at different places must not disturb each other. In `places_time` the places can act on each other in any way, but then there may be no state other than zero that obeys all equations (`Nojoint`). With one equation for all places this does not happen, but then there is one time for all of them and not one for each. Nothing is said about more and more places.
- **With one heavy variable the result is no surprise.** Each state is a sum of two quick waves there, and what had to be proved is the bound. With more heavy variables the answer along a history is asked for, and the theorem does not choose the history. That waves go along classical paths and have no weight where Hamilton's function is not zero is well known in the theory of wave equations. New is at most the form with a content, with any state and with all numbers bounded.
- **Long histories in a chaotic universe.** The packet spreads, and the number $C$ then grows quickly with the length of the history.
- **The condition at the size zero is put in.** The equation does not ask for it. A condition that acts on the content would change the content there. And all this holds for the order of the factors in which the equation has no term with $\Psi'$. Most other orders have such a term, and it is singular at the size zero. Whether general relativity can be used at all at such small sizes is not known.
- **A universe that stops and turns around is left out at the turn.**
- **Not everything is spread freely.** The energies of what is watched have to lie in a band far below the Planck energy. For real matter, whose energies have no upper limit, this is a condition on the state. Only amounts that never change can be spread without limit, and only finitely many of them are treated. That matter turns into light, as in stars, is not covered for the universe as a whole.
- **If one of the two parts is very weak, the bound says little about it,** because the error is compared with both together.
- **The volume matters.** The error goes like one over the volume of space. For a universe the size of a room nothing would follow.
- **No arrow.** Nothing prefers the expanding part, and the theorem treats both alike. Also in the one history of `one_history` nothing says which end is the earlier one. Questions that see the size as sharply as $1/K$ could find both together. In our universe this is far below the Planck length.
- **The clock rate is put in** with the energy of the content.
- The content has bounded energies.

## Prior work

That time comes out of this equation in some limit is old. What was not found in print is a proof with a bound for every state, or a bound that is small for a universe like ours. No priority is claimed.

| Source | What it has | Relation |
|---|---|---|
| Banks 1985; Halliwell and Hawking 1985, [Phys. Rev. D 31, 1777](https://doi.org/10.1103/PhysRevD.31.1777) | Schrödinger's equation for matter from the equation without time, if the state is one quick wave. | The idea behind all of this. The quick wave is chosen there. Halliwell and Hawking have the waves of gravity with the energy used in `Weakwaves`. |
| Vilenkin 1989, [Phys. Rev. D 39, 1116](https://doi.org/10.1103/PhysRevD.39.1116) | The expanding and the contracting part, and the kept current between them. | `kept_amount` is this current, with the content in it. Known from its abstract and from later papers. |
| Massar and Parentani 1999, [arXiv:gr-qc/9812045](https://arxiv.org/abs/gr-qc/9812045) | The same equation with matter, written exactly as a pair of equations for an expanding and a contracting part, for every level of the matter with its own momentum. So each energy has its own expansion. They state that no narrow packet is needed once the passing between the parts is neglected. This passing is estimated to be exponentially small. They argue for the kept current as the rule for chances. | The nearest work. The split and the idea of `Amounts` are there. New here is a proved bound, with the narrow band of energies asked of the content and not of the state, the number in it, and the mixture for questions. |
| Massar and Parentani 1998, [arXiv:gr-qc/9706008](https://arxiv.org/abs/gr-qc/9706008) | The exact pair of equations, the kept current, and the leading error $(E/E_P)^2$. | The leading term in the table above. |
| [Mostafazadeh 1998](https://consensus.app/papers/details/w:cb99e16e-bf43-4b5f-8709-cebf3f04d7d1/?utm_source=claude_desktop) | The equation for one size and a massive field as an exact equation for two parts. Read in the abstract only. | Near `Onesize`. |
| Halliwell 1989, [Phys. Rev. D 39, 2912](https://doi.org/10.1103/PhysRevD.39.2912); Kiefer, [arXiv:gr-qc/9312015](https://arxiv.org/abs/gr-qc/9312015) | The two parts become a mixture if many small waves keep a record and are not asked. | Near `mixture`. Here no record is needed, because the question does not see the size as sharply as $1/K$. For sharper questions a record is needed there and here. |
| [Gielen and Menéndez-Pidal 2020](https://consensus.app/papers/details/w:743e71ed-c700-4439-b49d-b3a18d4645da/?utm_source=claude_desktop), [2022](https://consensus.app/papers/details/w:a4315ede-c069-498d-af65-ba8b5b64912a/?utm_source=claude_desktop) | Different clocks in one universe give different quantum theories, above all near the beginning. | Here the size is used. At the size zero a condition is put in. |
| [Rotondo and Nambu 2019](https://consensus.app/papers/details/w:9f3d9680-8514-44ee-a7b7-f195d1287abb/?utm_source=claude_desktop) | The time of a clock made of matter in such a universe is cosmic time, if the two parts do not disturb each other. | Near `body_ages`. They ask how the size changes in the time of the clock. A second paper ([arXiv:1901.02767](https://arxiv.org/abs/1901.02767), read in full) asks a state at the mark of a clock made of matter, with one size and no other fields. They find Schrödinger's equation with a further term that couples the levels of the clock, and that a single level tells no time. `mark_law` is of this kind. They give no error bound and no law for many histories together. |
| DeWitt 1967, *Phys. Rev.* 160, 1113 | The condition that the state is zero at the size zero. Cited from memory. | The condition of `one_history` for $d=0$. |
| Lemos 1996, [arXiv:gr-qc/9511082](https://arxiv.org/abs/gr-qc/9511082) | For a universe of light: the conditions $c\,\Psi=d\,\Psi'$ are those under which nothing is lost at the size zero. | The conditions of `one_history`. |
| Gryb and Thébault 2018, [arXiv:1801.05789](https://arxiv.org/abs/1801.05789); Gielen and Menéndez-Pidal, [arXiv:2005.05357](https://arxiv.org/abs/2005.05357), [arXiv:2109.02660](https://arxiv.org/abs/2109.02660) | If a fluid gives the time, such a condition turns the contraction into an expansion. Read in parts. | The same turn. Here no fluid is the clock, and the history of a content is followed. |
| Boyle, Finn and Turok 2018, [arXiv:1803.08928](https://arxiv.org/abs/1803.08928) | The universe before the size zero is the mirror image of the one after it. Read in parts. | One of the readings of `one_history`. |
| Tomonaga 1946; Schwinger 1948 | The equation of a field with one time for each place. Cited from memory. | The equations that come out in `every_place`. |
| Pilati 1982; Teitelboim 1982; Husain 1988 (cited from memory); Salopek 1998, [arXiv:gr-qc/9802025](https://arxiv.org/abs/gr-qc/9802025) | Gravity without any action between places. The equation at each point is the one of a homogeneous universe, and solutions are products over the points. | The model of `every_place`, which also has a content with its own law at each place. |
| Lapchinsky and Rubakov 1979; Banks 1985; Giulini and Kiefer 1995, [arXiv:gr-qc/9409014](https://arxiv.org/abs/gr-qc/9409014) | The equation with one time for each place, from the equation without time, for one chosen quick wave. The first two from memory, the last from its abstract. | Here it holds for every state, with a bound, but only if the places do not act on each other. |
| Brown and Kuchař 1995, [arXiv:gr-qc/9409001](https://arxiv.org/abs/gr-qc/9409001); Calcinari and Gielen 2025, [arXiv:2407.03432](https://arxiv.org/abs/2407.03432) | Exact equations with many times, if a time is put in at each place, by dust or by other clocks. Abstracts. | Here the size of each place is its clock. |
| Kiefer, Müller-Hill and Vaz 2006, [arXiv:gr-qc/0512047](https://arxiv.org/abs/gr-qc/0512047); Kiefer and Schmitz 2019, [arXiv:1904.13220](https://arxiv.org/abs/1904.13220); Cafaro and Soltani 2026, [arXiv:2603.04995](https://arxiv.org/abs/2603.04995) | A cloud of dust as shells that do not act on each other. Each shell is like a universe of its own. | An exact example of places that do not act on each other. |
| Gielen and Turok 2016, [arXiv:1510.00699](https://arxiv.org/abs/1510.00699) | A universe with light passes through the size zero. The equation is solved exactly and goes on around zero through complex sizes. They reject the condition that the state is zero. Small waves on top are treated step by step. | Another way through the size zero. There is no content with a clock whose history is followed. |
| Piazza and Vareilles 2025, [arXiv:2505.08703](https://arxiv.org/abs/2505.08703) | A universe with light turns around near the size zero, in the time of a test clock. The later sections were read in a summary. | The same physical picture. It is computed for wave packets, without a bound. |
| [arXiv:1504.08156](https://arxiv.org/abs/1504.08156) | Bounds for the error of approximate solutions for a universe with one size. | The same kind of bound, without a content that changes. |
| Shvedov 2001, [arXiv:hep-th/0111265](https://arxiv.org/abs/hep-th/0111265) | Packets for equations without time, one or many. A packet has a length other than zero only if its middle obeys the rules, and its shape follows an equation like Schrödinger's. Read in part. | The nearest work to `places_time` together with `any_true`. There the packets are the states, the rules must fit together, and there are no bounds and no separate content. |
| Hartle, Hawking and Hertog 2008, [arXiv:0803.1663](https://arxiv.org/abs/0803.1663) | A state without time describes a universe with time only where its phase changes fast against its size. Abstract. | The condition that the state swings. It is put in as a rule there. Here the size of what fails is bounded, and one number $\Lambda$ says when that is little. |
| Halliwell and Thorwart 2002, [arXiv:gr-qc/0201070](https://arxiv.org/abs/gr-qc/0201070) | How likely it is that a state without time enters a region or crosses a surface: the classical formula with the Wigner function, for oscillators with the squared answers of packets. Read in part. | The same way to weigh the starts, and in `flow_surface` the same flow. There are no bounds there and no content that changes. |
| Liu, Ralston, Runborg and Tanushev 2013, [arXiv:1304.1291](https://arxiv.org/abs/1304.1291) | Sums of packets for an equation without time (Helmholtz), with a proved error. Read in part. | There one solution is built from a source. Here every solution is asked. |
| Stiepan and Teufel 2012, [arXiv:1201.4608](https://arxiv.org/abs/1201.4608) | Averages over all starts follow the classical paths, and the content turns along them, with a proved error, for an equation with a time. The theorem was read. | The nearest proved statement to `places_most`, with a time in the equation. |
| Zworski, *Semiclassical Analysis*, chapter 5; Fermanian Kammerer and Gérard; Lasser and Teufel 2005 | For $K\to\infty$ the weight of a solution lies where Hamilton's function is zero and is carried along the histories. Cited from memory. | The limit of `places_most`. New here is at most the form at finite $K$, with one number for all states, and the use for gravity. |
| Spohn and Teufel, [arXiv:math-ph/0104024](https://arxiv.org/abs/math-ph/0104024); Panati, Spohn and Teufel, [arXiv:math-ph/0201055](https://arxiv.org/abs/math-ph/0201055) | Heavy and light variables with proved errors for every start, for an equation with a time. Known from the abstracts. | The same kind of statement with a time in the equation. |
| Hagedorn and Joye, [arXiv:math-ph/0005006](https://arxiv.org/abs/math-ph/0005006), and Hagedorn 1980 to 1985 | Packets along classical paths, with bounds, for Schrödinger's equation. Known from abstracts and from memory. | The packets of `goes_exist`. |
| Gérard, Markowich, Mauser and Poupaud 1997; Dencker 1982 | Quick waves with an inner content: where they can be, and how the content changes along the paths. Cited from memory. | The nearest mathematics to `any_time` and `any_true`, in the limit and without a content energy of this kind. |
| Kiefer and Singh 1991, *Phys. Rev. D* 44, 1067; Halliwell 1987, *Phys. Rev. D* 36, 3626 | Schrödinger's equation with $\sum_xN_xh_x$ for one chosen quick wave; packets and Wigner functions in quantum cosmology. Cited from memory. | The equation of `places_time`. Here the state is any solution. |
| Bahr and Dittrich 2009, [arXiv:0905.1670](https://arxiv.org/abs/0905.1670); Gambini and Pullin 2002, [arXiv:gr-qc/0108062](https://arxiv.org/abs/gr-qc/0108062) | On a lattice the equations of the places are in general not kept true in time; one way out fixes the lapse. Abstracts. | The reason for `whole_story`. |
| Dolby 2004, [arXiv:gr-qc/0406034](https://arxiv.org/abs/gr-qc/0406034); Gambini, Porto, Pullin and Torterolo 2009, [arXiv:0809.4235](https://arxiv.org/abs/0809.4235); Giovannetti, Lloyd and Maccone 2015, [arXiv:1504.04215](https://arxiv.org/abs/1504.04215); Höhn, Smith and Lock 2021, [arXiv:1912.00033](https://arxiv.org/abs/1912.00033) | What a system is when a clock shows a time, as an equation of motion, also for two readings one after the other. Exact for ideal clocks that do not act on the system. Read in parts, the third and the last only in parts of some sections. | Gravity is a motive there and not a quantum variable in a worked example. Here the size of space and the fields are, with an error bound. For two readings the idea of Giovannetti, Lloyd and Maccone is used, that the first answer is kept in a memory ([Tworeadings](Tworeadings.lean)). |
| Hausmann, Schmidhuber and Castro-Ruiz 2025, [arXiv:2308.10967](https://arxiv.org/abs/2308.10967); Boette and Rossignoli 2018, [arXiv:1806.00956](https://arxiv.org/abs/1806.00956); Churilov 2026, [arXiv:2608.05748](https://arxiv.org/abs/2608.05748); Feynman 1985; Kitaev, Shen and Vyalyi 2002 | A measurement that the clock sets off, as a term in the equation without time. For a clock without exact marks the order of events can then become unsharp, and a discrete time restores it. A state that contains any unitary steps of a finite clock. The last two have such states for quantum computers. Churilov proves that such a law holds nearly if the energy is nearly zero. The first and third were read in parts, and the last two are cited from what is generally known. | No gravity in them. Here the same kind of energy and state stands in the equation of a universe whose size and fields are quantum variables. The steps are done at marks that the clock tells apart, as in a discrete time. |
| Butterfield and Isham 1999, [arXiv:gr-qc/9901024](https://arxiv.org/abs/gr-qc/9901024) | Time emerges only in special states, as a part of an approximation. Section 5.4 was read. | They allow sums of such states, each part with its own time. In a universe with one size and positive energy it is proved that a state is such a sum, up to a small part ([Anystart](Anystart.lean), [Likeours](Likeours.lean)). |
| Anastopoulos 2026, [arXiv:2609.22890](https://arxiv.org/abs/2609.22890) | Lecture notes on the problem of time. A generic state is a superposition of branches, and then no time is singled out. Section 6.2.2 was read. | The same. Each branch keeps a time of its own, and none is chosen. |
| Dias and Figueira 1991, [Ann. Inst. H. Poincaré A 54, 17](https://www.numdam.org/item/AIHPA_1991__54_1_17_0/) | The equation for a closed universe with one size and one field, with the field in the place of the time: for given data there is exactly one solution. Abstract and theorems read. | There the field is the variable along which the state is followed, here the size. |
| Bär, Ginoux and Pfäffle 2007, [arXiv:0806.1036](https://arxiv.org/abs/0806.1036) | Linear wave equations on curved spacetimes: for smooth data there is exactly one solution, and nothing runs faster than light. Textbook. Abstract. | The general theorem. For the equation of this section it is proved in [Fieldexists](Fieldexists.lean). |
| Moncrief and Teitelboim 1972, [Phys. Rev. D 6, 966](https://doi.org/10.1103/PhysRevD.6.966) | If Hamilton's rule holds at every place and for every choice of the slices, the rules for the momentum follow. Abstract. | The reason why nothing is lost in space without a smallest distance. |
| Breuckmann and Terhal 2014, [arXiv:1311.6101](https://arxiv.org/abs/1311.6101); Markopoulou 1999, [arXiv:hep-th/9904009](https://arxiv.org/abs/hep-th/9904009) | A quantum computation as one state, with a clock for each place: the energies, the settings of the clocks that fit, the single state for each start, and a unitary map that removes the steps. The first two sections were read. Markopoulou has an order of events with unitary steps between them. Only the summary was read. | The states of `Manyclocks`. Added there: that the answers at a place depend on its own clock alone, when news arrives, the nearly exact version, and that all this is checked in Lean. |
| Lang and Schander 2023, [arXiv:2305.10097](https://arxiv.org/abs/2305.10097) | The rules of relativity on a lattice, before quantum theory. They no longer fit together, and the misfit is proportional to the distance of the places. The result and the conclusion were read. | The same misfit. `Nojoint` shows what it does to the states in a simple model. |
| Husain and Pawlowski 2011, [arXiv:1108.1145](https://arxiv.org/abs/1108.1145) | Relativity with dust, in the time of the dust: the energy is the sum of Hamilton's rule over all places. Abstract. | The reading of `Onelapse` for the lapse one. |
| Mukohyama 2009, [arXiv:0905.3563](https://arxiv.org/abs/0905.3563) | If there is no rule of Hamilton at each place but only one for all, something like dust appears as a constant of integration. Abstract. | The same, in another theory of gravity. |
| Montesinos, Rovelli and Thiemann 1999, [arXiv:gr-qc/9901073](https://arxiv.org/abs/gr-qc/9901073) | A small model with two equations of Hamilton that fit together as in relativity, and its states. Abstract. | The equations can be made to fit, with few variables and no neighbours. |
| Chua and Callender 2021, [arXiv:2303.14854](https://arxiv.org/abs/2303.14854) | The charge that such derivations put time in with the quick wave. Abstract. | See "What is put in by hand". |
| Olver 1974, *Asymptotics and Special Functions* | Bounds for the error of quick waves, for single equations. Cited from memory. | The mathematics of `near`. |

## Files

| File | Contents |
|---|---|
| [Branches.lean](Branches.lean) | Two parts that go on with opposite times and pass into each other. The difference of their weights is kept. Seven reports |
| [Branchtime.lean](Branchtime.lean) | What passes over averages out, so each part follows Schrödinger's equation up to $1/K$. Seven reports |
| [Onesize.lean](Onesize.lean) | The equation without time, and its exact split into an expanding and a contracting part. Five reports |
| [Sizeweight.lean](Sizeweight.lean) | The weight of both parts stays bounded, without the energy of the content in the bound. Six reports |
| [Everysize.lean](Everysize.lean) | Every state: both parts follow Schrödinger's equation, with the number in the error written out. Sixteen reports |
| [Twohistories.lean](Twohistories.lean) | Every state is a mixture of both for questions about the content. Nine reports |
| [Everyuniverse.lean](Everyuniverse.lean) | The ages of bodies and light, Friedmann's equation, the redshift, other orders of the factors, existence of solutions. Ten reports |
| [Everyage.lean](Everyage.lean) | The same for a universe with light, matter, curvature and the energy of empty space, with all conditions checked. Thirteen reports |
| [Amounts.lean](Amounts.lean) | States that are spread over many amounts of matter. Four reports |
| [Onestory.lean](Onestory.lean) | A condition at the size zero joins both parts to one history for all times. Eight reports |
| [Anycontent.lean](Anycontent.lean) | Any content whose energy depends smoothly on the size, and amounts of any kind. Six reports |
| [Weakwaves.lean](Weakwaves.lean) | Weak waves of gravity as part of the content. Five reports |
| [Threesizes.lean](Threesizes.lean) | A space that is stretched differently in its three directions. Fifteen reports |
| [Manysizes.lean](Manysizes.lean) | One equation without time for each place gives one time for each place. Thirteen reports |
| [Manystates.lean](Manystates.lean) | Such states exist for every start, and so do the contents with many times. Twelve reports |
| [Owntimes.lean](Owntimes.lean) | The time of each place is the one of relativity. Three reports |
| [Manyheavy.lean](Manyheavy.lean) | A state without time with any number of heavy variables, looked at with a wave that changes. Twelve reports |
| [Movingwave.lean](Movingwave.lean) | A wave packet that moves along a path, and what it does not follow. Twenty-nine reports |
| [Goodwave.lean](Goodwave.lean) | The packet is narrow, so what it does not follow is small. Eleven reports |
| [Manyorders.lean](Manyorders.lean) | Slopes of every order in many variables. Seven reports |
| [Widths.lean](Widths.lean) | The width of a packet along a history exists for all times. Seventeen reports |
| [Historywave.lean](Historywave.lean) | Histories of the heavy variables, their packets, and the answer of a state. Nineteen reports |
| [Everyhistory.lean](Everyhistory.lean) | Every state follows Schrödinger's equation along every history. Twenty reports |
| [Truehistory.lean](Truehistory.lean) | A state contains almost nothing of histories that relativity forbids. Twelve reports |
| [Fieldtime.lean](Fieldtime.lean) | The time of relativity, Friedmann's equation and heavy fields along every history. Eight reports |
| [Somestates.lean](Somestates.lean) | There are many such states. Five reports |
| [Anywidths.lean](Anywidths.lean) | The width of a packet under any Hamilton function exists for all times. Eight reports |
| [Anylaw.lean](Anylaw.lean) | The equation without time with any metric, shift and order of the factors. Definitions only, zero reports |
| [Strongweak.lean](Strongweak.lean) | The usual equation gives the weak one, and coefficients on an open set are enough. Twenty-nine reports |
| [Anywave.lean](Anywave.lean) | The packet in this equation. Three reports |
| [Anypart.lean](Anypart.lean) | What a quantity that changes along the history adds near it. Seventeen reports |
| [Anyhistory.lean](Anyhistory.lean) | Hamilton's function, histories, and the equations of a packet. Six reports |
| [Anyorders.lean](Anyorders.lean) | The first three orders of Hamilton's function near a history. Nine reports |
| [Anyevolution.lean](Anyevolution.lean) | The packet as a wave one looks with. Seventeen reports |
| [Anytime.lean](Anytime.lean) | Every state follows Schrödinger's equation along every history, for any metric. Seventeen reports |
| [Anyfront.lean](Anyfront.lean) | The packet times distances, put into the equation. Ten reports |
| [Anytrue.lean](Anytrue.lean) | The answer about a forbidden motion falls faster than any power. Twenty-six reports |
| [Anygoes.lean](Anygoes.lean) | There is a packet along every history, and the theorem for the usual equation. Twenty-four reports |
| [Anylapse.lean](Anylapse.lean) | Any lapse, one equation for each place, and the age at each place. Twenty-eight reports |
| [Wholestory.lean](Wholestory.lean) | A state that obeys all equations contains only whole histories. Four reports |
| [Placestates.lean](Placestates.lean) | States that obey the equations of all places, and an example in which the error is small against the answer. Sixty-four reports |
| [Placegravity.lean](Placegravity.lean) | The equations of gravity at finitely many places, with DeWitt's metric. Fifty reports |
| [Gravitytime.lean](Gravitytime.lean) | Time in every state that obeys the equations of gravity at every place. Eight reports |
| [Latticegravity.lean](Latticegravity.lean) | The curvature and the momentum rules made from differences between neighbours, and their limit. Fifty-seven reports |
| [Evenspace.lean](Evenspace.lean) | A space that is the same at all places is a history of gravity on such a lattice. Twenty-three reports |
| [Allrules.lean](Allrules.lean) | Universes that stretch unevenly, with all rules true at all times, and the theorem on time for them. Twenty-two reports |
| [Manystarts.lean](Manystarts.lean) | A family of histories with their packets, and the packet at the start. One report |
| [Familypackets.lean](Familypackets.lean) | Histories and packets that depend continuously on the start, for every closed and bounded set of starts. Forty-six reports |
| [Manytones.lean](Manytones.lean) | What a state says at all starts of a grid, added up. Parseval's equation for many variables. Thirty-seven reports |
| [Wholeweight.lean](Wholeweight.lean) | Starts with large momenta and starts that break a rule weigh little. Forty-eight reports |
| [Allneighbours.lean](Allneighbours.lean) | How the answers beside a history change, with one number for all histories of a family. Fifty-four reports |
| [Fromstart.lean](Fromstart.lean) | The error along a history, from what the state says at its start. Five reports |
| [Mostof.lean](Mostof.lean) | The errors of all starts together, and the share of the starts that fail. Eight reports |
| [Moststates.lean](Moststates.lean) | The same for one equation at each place and any lapse. Eight reports |
| [Mostgood.lean](Mostgood.lean) | Nearly all of a state follows Schrödinger's equation, for all starts of a grid, for any length of time and with no history given. Fifteen reports |
| [Mostgravity.lean](Mostgravity.lean) | The same for the equations of gravity. Twelve reports |
| [Mostexample.lean](Mostexample.lean) | States for which all hypotheses are met, and the good starts carry at least 99% of the weight that is told. Thirteen reports |
| [Clockinside.lean](Clockinside.lean) | A clock in the other matter: for all good histories together the rest follows one law in the reading of the clock, up to what the clock shows at their ends. Twenty reports |
| [Longclock.lean](Longclock.lean) | One least time of the histories for every clock, so that a clock can make as many steps as one likes within every good history. Seventeen reports |
| [Longenough.lean](Longenough.lean) | The theorem on every smooth start, with the least time chosen before the energy of the other matter. Five reports |
| [Longway.lean](Longway.lean) | The bound for the momenta of the good starts without the other matter, and that the histories do not depend on it. Seven reports |
| [Longwide.lean](Longwide.lean) | The bound for the energy of a state from size to size without the other matter. Six reports |
| [Clockticks.lean](Clockticks.lean) | **One time for nearly all of the state near one size, before and after, with as many steps of the clock as one likes.** Eleven reports |
| [Nearclock.lean](Nearclock.lean) | The theorem on whole histories with the least time chosen before the clock. Thirteen reports |
| [Thinslab.lean](Thinslab.lean) | How much of a state lies in a thin range of sizes, without the other matter. Four reports |
| [Fastnear.lean](Fastnear.lean) | How little of a state near one size belongs to large momenta. Fifteen reports |
| [Sharptotal.lean](Sharptotal.lean) | **If clock and rest together have a sharp energy, the clock tells the time at every place, exactly, without any history.** Ten reports |
| [Nearsharp.lean](Nearsharp.lean) | If the energy of clock and rest is nearly sharp, the clock tells the time nearly, at every place of every state. Nine reports |
| [Wholesum.lean](Wholesum.lean) | The joined theorem with the answers added over all moments of each history. Eight reports |
| [Instanceticks.lean](Instanceticks.lean) | One universe and one start in numbers for which the joined theorem says something. Five reports |
| [Tickslimits.lean](Tickslimits.lean) | What the joined theorem does not say: a clock with one level, a clock that repeats itself, and how the least time depends on the errors. Eight reports |
| [Evenclock.lean](Evenclock.lean) | A clock whose steps fit the marks at which one asks. Fifteen reports |
| [Clockacts.lean](Clockacts.lean) | One energy of clock and matter that does a given step at each mark. Fourteen reports |
| [Statecarried.lean](Statecarried.lean) | A fixed unitary of the content takes states to states. Thirteen reports |
| [Drivensteps.lean](Drivensteps.lean) | **Any sequence of steps happens in order in a state without time.** Nine reports |
| [Twomemories.lean](Twomemories.lean) | Two questions, and two memories that keep the answers. Twenty-eight reports |
| [Tworeadings.lean](Tworeadings.lean) | **Two questions one after the other get the answers of quantum theory, in a state without time.** Nine reports |
| [Exactsteps.lean](Exactsteps.lean) | **The same without an error at every size of space, if the energy of clock and matter is zero.** Fourteen reports |
| [Instancetwo.lean](Instancetwo.lean) | Two questions that do not commute, with a step between them, in numbers. Twenty-five reports |
| [Universetwo.lean](Universetwo.lean) | One universe in which the first question changes the answer to the second one. Four reports |
| [Clockset.lean](Clockset.lean) | A clock that shows zero at one size of space tells how long ago space had this size, in nearly all of the state near this size. Thirteen reports |
| [Clockbothways.lean](Clockbothways.lean) | The same along whole histories, before and after this size, and the size that belongs to each moment. Ten reports |
| [Wholehistory.lean](Wholehistory.lean) | The two halves of a history are one solution of the equations of relativity, from one end of the range of sizes to the other. Twelve reports |
| [Backwards.lean](Backwards.lean) | A history followed back in time, and what it means that a start tells time in this direction. Fourteen reports |
| [Anydirection.lean](Anydirection.lean) | Nearly all of each state tells time in both directions, with the same starts and weights. Four reports |
| [Anywindow.lean](Anywindow.lean) | The theorem on most starts, for each window that is small enough. Two reports |
| [Clockback.lean](Clockback.lean) | What a clock that was set shows along a history that is followed back. Six reports |
| [Zeromark.lean](Zeromark.lean) | The mark zero of the clock is the moment at which space has the size at which the clock was set, up to an error that is as small as one likes. Six reports |
| [Nomark.lean](Nomark.lean) | Clocks that are set and still tell nothing: one level, or too slow for the history. Five reports |
| [Samemark.lean](Samemark.lean) | At one mark of such a clock all histories together answer as their starts do, each moved on for the same time. Five reports |
| [Soonafter.lean](Soonafter.lean) | What a question that finds nothing at one size can find near this size, for every size. Twelve reports |
| [Nearsize.lean](Nearsize.lean) | The same for a thin range of sizes as a whole. Seven reports |
| [Nearstarts.lean](Nearstarts.lean) | The same for the starts of histories in this range. Twelve reports |
| [Smallwindow.lean](Smallwindow.lean) | The theorem on every state, with a bound on how far from a start the state is asked. Four reports |
| [Nohistory.lean](Nohistory.lean) | The same at one place without a history, and states in which the clock tells nothing. Nineteen reports |
| [Separately.lean](Separately.lean) | Different histories in one state exclude each other, and their chances add, for every state. Sixteen reports |
| [Separatepackets.lean](Separatepackets.lean) | What two packets with different starts have in common. Fifty-one reports |
| [Separateanswers.lean](Separateanswers.lean) | When the chances of several answers add. Fourteen reports |
| [Separatehistories.lean](Separatehistories.lean) | Two different histories of one law stay apart. Five reports |
| [Anystart.lean](Anystart.lean) | For such a universe each smooth start at one size belongs to exactly one state, and nearly all of what this state says tells time. Seven reports |
| [Likeours.lean](Likeours.lean) | One size, light, matter, empty space, curvature and fields that act on each other: every state tells time all the way through a range of sizes. Six reports |
| [Allthrough.lean](Allthrough.lean) | The same for any positive potential. Nine reports |
| [Everyfield.lean](Everyfield.lean) | The equation of this universe, Friedmann's equation, and a size that never stands still. Fourteen reports |
| [Fieldenergy.lean](Fieldenergy.lean) | The energy of a state changes from size to size by a bounded factor, and large fields stay empty. Twenty-four reports |
| [Fieldslopes.lean](Fieldslopes.lean) | The same for the slopes of the state, which bounds its momenta. Ten reports |
| [Fieldbalance.lean](Fieldbalance.lean) | The state between two sizes bounds the state at all sizes. Seventeen reports |
| [Fieldflow.lean](Fieldflow.lean) | The three together, for the equation without time. Eighteen reports |
| [Fieldlocal.lean](Fieldlocal.lean) | The energy of a state in a ball of fields, from one size to another. Nineteen reports |
| [Fieldheld.lean](Fieldheld.lean) | The balance of the energy in such a ball. Twenty reports |
| [Fieldwide.lean](Fieldwide.lean) | The whole of a state is bounded by a part of it, also if it is not zero for large fields. Nine reports |
| [Fieldwaves.lean](Fieldwaves.lean) | A wave equation in a box, with any smooth source that depends on the state, solved by a sum of plane waves. Sixty-six reports |
| [Fieldtones.lean](Fieldtones.lean) | From the box to a region of any size. Twenty-seven reports |
| [Fieldexists.lean](Fieldexists.lean) | Each smooth start at one size belongs to exactly one state. Forty reports |
| [Fieldhistories.lean](Fieldhistories.lean) | A history stops only at an end of the range of sizes, after a bounded time. Twenty-two reports |
| [Wholeway.lean](Wholeway.lean) | Nearly all of a state is followed until just before each history leaves a region. Eight reports |
| [Fieldway.lean](Fieldway.lean) | The same for this universe, from the bound on the state. Five reports |
| [Manyclocks.lean](Manyclocks.lean) | **A clock at each place, neighbours that act on each other, one equation for each place: one state for each start, and each clock tells the time of its place.** Without gravity. Thirty-three reports |
| [Instanceclocks.lean](Instanceclocks.lean) | Four places in a row: when the news arrives. Eleven reports |
| [Nojoint.lean](Nojoint.lean) | If neighbours act on each other with the factor of relativity, no state obeys the equations of both. Seventy-nine reports |
| [Twolapses.lean](Twolapses.lean) | With two such places a state belongs to one lapse only. Six reports |
| [Jointstates.lean](Jointstates.lean) | States of two places that act on each other without this factor. Thirteen reports |
| [Seriessize.lean](Seriessize.lean) | Series of powers in several variables, and a size in which slopes and factors $K$ count alike. Forty-one reports |
| [Seriesstep.lean](Seriesstep.lean) | A series that solves an equation of second order, with a radius that does not depend on $K$. Eighteen reports |
| [Seriesvalue.lean](Seriesvalue.lean) | The function that a series gives, and its slopes. Thirty-eight reports |
| [Seriesequation.lean](Seriesequation.lean) | From the equation for a series to the one for a function. Fourteen reports |
| [Seriesexp.lean](Seriesexp.lean) | The series of exponentials and waves. Fifteen reports |
| [Beginnings.lean](Beginnings.lean) | One equation for all places has a state for each start near every point, in a region that does not depend on $K$. Thirty-two reports |
| [Twoplaces.lean](Twoplaces.lean) | This for two places that act on each other. Five reports |
| [Onelapse.lean](Onelapse.lean) | One equation for all places: every state of it tells time. Twelve reports |
| [Crossings.lean](Crossings.lean) | The flow of a state through a surface is the flow of its histories, and few of them fail. Fifty reports |
| [Onceeach.lean](Onceeach.lean) | The same with histories and packets that are made and not assumed. One report |
| [Localgravity.lean](Localgravity.lean) | States that obey the equation of gravity at every place, if the places do not act on each other. One hundred and twenty-five reports |
| [Ownages.lean](Ownages.lean) | In such states the body at each place gets older by the lapse of its place, with nothing assumed about a history or a state. Thirty-six reports |
| [Contained.lean](Contained.lean) | States that contain a history, with an error that is small against the answer. Forty-nine reports |
| [jointstates.py](jointstates.py) | How many numbers are free in a state that obeys the equations of several places. Exact arithmetic |
| [fieldflow.py](fieldflow.py) | States of a universe with one size and one or two fields: their energy, their momenta, and the share of the starts that fail |
| [clockinside.py](clockinside.py) | What the rest is when the clock shows a mark, added over all histories, for a clock that is set, a clock with one level and a random state. Floating point |
| [growing.py](growing.py) | The share of the starts that fail, for states that swing and for one that grows. Floating point |
| [mostof.py](mostof.py) | Which share of a state follows Schrödinger's equation, computed for five kinds of states and three wrong laws. Floating point |
| [packets.py](packets.py) | The answers along many histories, computed for random states with two to four heavy variables. Floating point |
| [gravity.py](gravity.py) | The waves of gravity and the uneven space, computed and compared with Einstein's equations. Floating point |
| [onestory.py](onestory.py) | A clock and a body in such a state, computed and compared with one history. Floating point |
| [everysize.py](everysize.py) | The equation solved on a computer, and the numbers for our universe. Floating point |
