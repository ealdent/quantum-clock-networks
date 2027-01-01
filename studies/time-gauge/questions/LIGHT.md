# Does a spacetime with light come out of the questions?

29 December 2026 · Research notes · Unreviewed, with Lean checks

**[The page on places](PLACES.md) shows that a bare set of yes/no questions fixes space and the time at every place, if the energies at different places do not disturb each other. In our universe they do, because light connects the places. This page drops that condition. It also drops two others: spacetime may be curved, and nothing is assumed about how much two questions differ.**

**Only one thing is used: one occasion is later than another one if the energies allow to go on from the one to the other. If any spacetime with light explains this order, then only one does. For a free quantum field in flat space, with three dimensions or any other number, the spacetime that comes out is the one of special relativity with its light. If the field has a mass, the bare questions also fix how long it takes from one occasion to another one, counted in ticks of a clock that the mass drives. Lean checks this. What it takes from textbooks are facts about the waves and the vacuum of a free field.**

| What is assumed | What the bare questions fix | Lean |
|---|---|---|
| Some spacetime explains the order, and in it time can go on near one event alone | all events, which ones are near each other, and which can influence which | [Upward](Upward.lean) `emerges` |
| The same, and a second account has separate places without light | the first account has separate places as well, so the questions tell whether there is light | [Upward](Upward.lean) `either` |
| Every place has its own clock, and the energy at one place may depend on the clocks at others | the places, and the times at each of them up to their names | [Upward](Upward.lean) `clocks` |
| The questions are those about a quantum field without mass on a line | the flat spacetime with its light, and no other account | [Beams](Beams.lean) `only` |
| The questions are those about a free quantum field in flat space with any number of dimensions, with a mass or with two or more dimensions | the same | [Plain](Plain.lean) `only` |
| Such a field in a space with curvature, and time may have a beginning and an end | the spacetime of the field, and no other account | [Ripples](Ripples.lean) `only` |
| The field has a mass, and the universe may grow or shrink | also how long it takes between any two occasions at every place, in units of the mass | [Plain](Plain.lean) `lasts` |

Read [Limits](#limits) before you use any row of this table.

## What is given

There is a space of states $J$ and a list of occasions. On each occasion the same list of questions is asked, and each question is an operator on the states. The occasions have no times, no places and no order.

> **When is an occasion later?** ([Upward](Upward.lean) `Later`) The occasion $b$ is later than $a$ if there is a way of occasions from $a$ to $b$, and motions of the states that turn the questions on $a$ into those on every occasion on the way, such that the energy of the motion stays above some limit all the way.

The energy of a motion is the rate at which it changes a state, as always in quantum theory. The motions need not commute, they need not repeat, and their energies may be different on every part of the way. So "later" is a fact about the bare questions, and nobody has to say what time is.

There is a second way to say it that needs no motions. It is used [below](#a-field-in-our-own-spacetime) for fields in more dimensions.

An **account** of the questions by a spacetime $M$ gives every occasion a moment of $M$ ([Upward](Upward.lean) `Account`). A moment is a time at every place. It may be curved, which means that it is earlier here and later there. One occasion must be later than another one, in the sense above, if and only if its moment is nowhere earlier.

The moments of $M$ must have some common properties ([Layers](Layers.lean) `Moments`). The main ones are these.

- Two events on one moment do not influence each other.
- Two moments differ in a bounded part of the spacetime only. Space itself may be open and without end.
- If one event cannot influence another one, some moment passes between them.
- **Time can go on near one event alone** (`Nudges`). For each moment and each event after it, there is a second moment that is later somewhere, but only among events that can influence this event. This is so if there is light. It is also so if there are finitely many places.

## One spacetime

> **Spacetime comes out of the bare questions, also if it is curved** ([Upward](Upward.lean) `emerges`). If two spacetimes fit the same bare questions, there is a one-to-one map between their events. It takes near events to near events, both ways. It keeps which event can influence which. It takes the moment of every occasion in the one to the moment of the same occasion in the other.

The energies enter through the order of the occasions only. What is left is a theorem about spacetime itself ([Layers](Layers.lean) `same`): two spacetimes whose moments have the same order are the same. The proof is short. Suppose that the order would let one event $p$ of the first spacetime belong to two events $w$ and $x$ of the second one, and some moment passes between $w$ and $x$. From this moment on, let time go on near $x$ alone. In the first spacetime this step reaches some event $y$ other than $p$, and there is a moment that comes after $p$ and not after $y$. In the second spacetime this moment comes after $x$, so it comes after the whole step. But then it comes after $y$ in the first spacetime, which is a contradiction.

For ordinary spacetimes with two or more dimensions of space, a map that keeps which event can influence which also keeps the lengths, up to one factor at every event. This is a known theorem of Hawking, King, McCarthy and Malament. So the bare questions fix the curved geometry, up to the unit of time at each event.

> **Which spacetimes have such moments?** ([Even](Even.lean) `moments`, `nudges`) Take any space whose bounded closed parts are compact: the usual space without end, a sphere, any curved space without edges. Let it stay as it is, or let it expand evenly, with or without a beginning and an end. The moments that are less steep than light have all the properties above. If two such universes fit the same bare questions, a map takes the light of the one to the light of the other ([Upward](Upward.lean) `universes`).

> **Symmetries need not be put in** ([Upward](Upward.lean) `symmetries`). A symmetry of the states that turns the set of questions into itself is a motion of the spacetime that keeps nearness and influence.

## Light or separate places

Suppose that what happens at one place never influences another one. Then of two events that influence a third one, one always influences the other. With light and two places this is false ([Even](Even.lean) `light`).

> **The questions tell which case holds** ([Upward](Upward.lean) `either`). If a set of questions fits a spacetime with separate places, then every other account with the properties above has separate places as well.

> **Separate places whose energies do not commute** ([Upward](Upward.lean) `clocks`). Let every place have its own clock, and let there be an occasion for every setting of the clocks. The energy at one place may depend on what the clocks at other places show. Then the bare questions fix the places, which ones are near each other, and the times at each of them, up to other names for the times in the same order.

[Places](PLACES.md) needed energies that commute. This theorem does not. It says less about the units of the clocks.

## A quantum field with light

The theorems above say that there is at most one account. For a real field one has to show that there is one. This was done for the field without mass on a line. It is the simplest quantum field with light: every wave moves to the left or to the right with the speed of light. The field has infinitely many degrees of freedom, and its energies at different places do not commute.

A moment is a smooth curve $T(x)$ that is less steep than light and that is zero far away. The questions on a moment ask how the field changes along the moment and across it, with smooth weights on the places. On every moment the same questions are asked, with the same weights. The operators $W(h)$ of the questions obey the usual relation

$$W(h)\,W(k)=e^{i\sigma(h,k)}\,W(h+k),\qquad \sigma(h,k)=\kappa\Big(\int h_2\,k_2'-\int h_1\,k_1'\Big),\qquad \kappa>0,$$

where $h_1$ and $h_2$ are the weights on the rays that move to the left and to the right. Nothing else about the field is used in Lean.

> **The energies say what is later** ([Beams](Beams.lean) `ahead`). If the questions on the moment $S$ can be moved to those on the moment $T$ with an energy that has a lowest value all the way, then $T$ is at no place earlier than $S$. The way may lead over any moments.

> **Only the flat spacetime fits** ([Beams](Beams.lean) `only`). Take the times and the places away from all questions. Every spacetime that explains the bare questions, with the properties above, is the flat spacetime with its light.

### Why `ahead` holds

1. Asking a question also kicks the field: it adds a wave that does not fluctuate. A kick that is $n$ times as strong adds $n^2$ times the energy. If the energy of all states has a lowest value, the energy of the added wave without quantum theory cannot be negative ([Kicks](Kicks.lean) `positive`, `forward`).
2. That energy is the square of the slope of the wave, weighted with how far the moment goes on at each place. The slope of a wave that is zero far away on both sides has the mean value zero. So one only learns that the weight is not negative for such slopes. This is enough ([Weights](Weights.lean) `Energy.whole`). If the weight were negative near one point, one could make a wave there and pay for its mean value far away with a wide and flat wave.
3. So at every time on the way, no light ray is met at an earlier point than before. Nothing has to be assumed about how the moments on the way depend on the time ([Passing](Passing.lean) `forward`).

### What is taken from the literature

`only` assumes one property of the field, called `steer` in Lean: from every moment to a later one, the questions can be moved with an energy that has a lowest value. This follows from known results in three steps, by hand.

1. Write $u_T(x)=x+T(x)$ and $v_T(x)=x-T(x)$. These say which rays pass the moment $T$. For $S\le T$ take the moments $c_s=S+\lambda(s)(T-S)$, where $\lambda$ goes smoothly from 0 to 1 and is constant outside. Every $c_s$ is less steep than light.
2. The change from $u_S$ to $u_{c_s}$ is a smooth change of the names of the left-moving rays, and the same holds for the right-moving ones. In the vacuum representation of the field, smooth changes of this kind are given by motions of the states (Goodman and Wallach 1985). The states on which they act smoothly are the set $D$, and the questions do not lead out of it.
3. The energy of the motion is the energy density of the field with a smooth weight that is nowhere negative. It has a lowest value, by Theorem 4.1 of Fewster and Hollands 2005. The limit depends on the weight in such a way that one limit holds all the way.

On a circle in place of a line the theorem fails. After the time that light needs for one turn, the field without mass is what it was before. The bare questions are then the same on two occasions, and the order of the occasions says nothing.

## A field in our own spacetime

With more than one dimension of space the definition of "later" above is too strict. A free field cannot be moved between curved moments by motions of its states (Torre and Varadarajan 1999), and its energy density on one moment has no lowest value (Fewster 2012). But one need not move the states. It is enough to look at the energy that a question *adds* to a state.

Ask a question $q$ on one occasion of the way, and ask the same question a little later on the way. The two resulting states differ slightly in their phase. The rate at which this phase grows is the energy of the state after the question minus the energy before it:

$$\text{energy added by } q \text{ to } x=\operatorname{Im}\frac{d}{dt}\Big|_{t=s}\langle E_{c(s)}(q)\,x,\;E_{c(t)}(q)\,x\rangle .$$

> **When is an occasion later, without motions?** ([Drawn](Drawn.lean) `After`) The occasion $b$ is later than $a$ if there is a way of occasions from $a$ to $b$ on which no question draws energy without limit. For every state $x$ out of a set that comes near to all states there is a limit $m$, and every question adds at least the energy $m$ to $x$.

No energy operator is needed, and nothing is said about how the states change. Everything can be read from the questions. For questions that keep the length of the states, the first definition implies this one ([Drawn](Drawn.lean) `weaker`). All theorems on bare questions above hold for it in the same way ([Drawn](Drawn.lean) `emerges`).

> **A free field fits only its own spacetime** ([Plain](Plain.lean) `only`). Take the questions about a free quantum field in flat space with any number of dimensions, on all smooth moments, and take the times and the places away. Call one occasion later than another one if no question draws energy without limit on some way between them. Then every spacetime that explains the bare questions is the flat spacetime with its light.

> **The same with curvature** ([Ripples](Ripples.lean) `only`). Space may have any curvature, and time may run over a stretch with a beginning and an end. It is assumed that the waves of the field have the properties listed below, and that smooth moments come near to all moments. The second is known for every smooth curved space (Azagra and others 2007). For flat space it is proven here ([Soft](Soft.lean) `fine`).

### Why it holds

1. **Going back is noticed.** Suppose that no question draws energy without limit. A question that asks for the field with the weight $n\chi$ adds the energy $n^2\rho+n\kappa$ to a state. Here $\rho$ is the energy of the added wave without quantum theory. So $\rho\ge0$ ([Drawn](Drawn.lean) `both`, `forward`).
2. This wave is zero on the moment, and there it changes at a rate in proportion to $\chi$. So its energy is a mean of the rates at which the places go on, with the weight $\chi^2$ times a positive factor. As $\chi$ is free, no place goes back ([Advance](Advance.lean) `Goes.rises`, `forward`, `ahead`).
3. Nothing is assumed about how the moments on the way depend on the time. That they change at a rate has to be proven from the answers. The waves at a place tell the times from each other, so in a short time no place gets far ([Advance](Advance.lean) `Goes.close`). At each event there are two waves whose rates do not keep step. Out of them one makes a sum that has its lowest value on the moment itself. Its rate is zero there, so the square of the change is small against the time.
4. **Going on is allowed.** Let no place go back on a way. A question adds a wave to the vacuum, or to a state that comes from it by finitely many waves. This adds the energy $\rho\ge0$ of the wave, and further terms that are at most in proportion to $\sqrt\rho$. So there is a limit to the energy that any question can draw ([Vacuum](Vacuum.lean) `flows`, `allows`). This holds in any number of dimensions, although the energy density itself has no lowest value. The reason is that the state is held fixed and only the questions vary.

### What is taken from textbooks

- `Waves` in [Ripples](Ripples.lean): the waves of the field that start in a bounded part of space are smooth, they may start with any value and any rate, a question adds the wave that the commutators give, and the waves at a place tell its times from each other. The last point holds in flat space for a field with a mass, and without a mass if space has two or more dimensions. The reason is that waves die out. It also holds in a flat universe that is filled with radiation, back to its beginning, for a field without mass.
- `Rest` in [Vacuum](Vacuum.lean): in the vacuum the answers have a normal distribution, and waves lead from it to near every state.
- `Carries` in [Vacuum](Vacuum.lean), along the way $c_s=S+\lambda(s)(T-S)$ for $S\le T$: how fast a wave with fixed data changes is given by the energy that it carries through the moment. With the slope $\nabla T$ and the rate $N\ge0$ at which a place goes on, this energy is

$$\int N\,\Big(|D\varphi|^2+(1-|\nabla T|^2)\,\dot\varphi^{\,2}+M^2\varphi^2\Big),$$

where $D\varphi$ is the slope of the wave along the moment. It is a sum of squares, because a moment is less steep than light. The script [waves.py](waves.py) checks this formula exactly for examples with two dimensions of space.

These properties were checked by hand for the cases that are named here. For other universes they have to be checked first.

**Where it fails.** On a sphere that stays as it is, a field without mass swings with the whole numbers $1,2,3,\dots$ only. After one full turn it is what it was. The bare questions are then the same on two occasions, and no question tells the later one from the earlier one. If a closed universe is filled with radiation, it ends after half a turn, so this does not happen there.

## How long it takes

Which event can influence which does not say how much time passes. A field with a mass knows this, because it is a clock itself: a wave that is at rest and even in space swings $M$ times, in the unit of angle, in each unit of time that a clock at rest shows.

Let a universe have the light of flat space, and let $a(t,x)$ say how much time passes at the event $(t,x)$. It may grow or shrink, and at different rates from place to place. Now take a second account of the same bare questions, by another universe of this kind with other moments, another mass $M'$ and other lengths of time $a'$. In both accounts the questions ask for the value of the field, with the same weights on the places.

> **The times are the same** ([Tally](Tally.lean) `shift`). The time at every place in the second account is the time in the first one, plus one number that is the same for all places and occasions.

> **The mass ticks equally often** ([Plain](Plain.lean) `lasts`, [Tally](Tally.lean) `ticks`). For any two occasions with the moments $T$ and $U$, and at every place $x$,
>
> $$\int_{T(x)}^{U(x)}M\,a(t,x)\,dt=\int_{T'(x)}^{U'(x)}M'\,a'(t,x)\,dt .$$

So the bare questions fix the order of the events and also the length of time between them. A universe that expands is told from one that does not. The unit is the mass, and no other unit can come out of the questions, since $M$ and $a$ enter only through their product.

The proof of `shift` uses light in both accounts. Between two times at one place there is room for light to go to a second place and back. The two accounts agree on what light can reach, so they agree on the time that this takes.

## Which question is the same question later

All this compares the same question on two occasions. Which question on one occasion is the same as which one on another occasion? Nature does not say so. Up to here the question was for the value of the field at the same place. One can choose otherwise.

- **The unit of the field.** One may multiply the field by any positive factor $f$ that changes smoothly with the time and the place, and always ask for the value of $f\varphi$.
- **The places.** One may name the places by observers who move, and ask every one of them for the value of the field where they are when the moment comes.

> **What is later does not depend on the unit** ([Named](Named.lean) `scaled`, `order`). The questions about $f\varphi$ have all that the theorems on waves use. So the occasions have the same order as before, and the same spacetime is the only account ([Named](Named.lean) `accounts`).

> **It does not depend on the places** ([Observers](Observers.lean) `clocks`, `crosses`, `order`). Let no observer be faster than light, and let there be one at every place at all times. Then every observer meets every moment, and all of them agree on which moment is later. The questions with the names of the observers put the occasions in the same order as before.

> **Not faster than light** ([Observers](Observers.lean) `drift`). Let the names of the places move at the speed $v$. The energy that a question adds at a place is not negative for all waves if and only if $v$ is at most the speed of light.

So one need not say that observers are slower than light. If the names of the places move faster, the energy that a question adds takes negative values, and then the questions give no order of time.

The questions about the change of the field can be chosen freely as well. For every factor there is a choice for which the energy that a question adds is a sum of squares ([Named](Named.lean) `squares`, `partner`). What does depend on the choice is whether the states have a motion that goes with the time ([Named](Named.lean) `moves`). This is known for fields in universes that change ([Cortez, Mena Marugán and Velhinho 2007](https://arxiv.org/abs/gr-qc/0702117)). That the order of time does not depend on the choice was not found in print, after two short searches. The [closed universe with a big bang](BANG.md#which-question-is-the-same-question-later) is an example.

## Two particles

This example is by hand. Two places have one particle each, with the energies $h_1=p_1^2$ and $h_2=p_2^2+f(x_1,x_2)$, where $f\ge0$ is smooth and bounded. The two energies do not commute. Let the clocks go on by first moving the second particle by $T_2$ and then the first one by $T_1$. The questions are whether the pair is in one of some given smooth states. For clocks with the rates $N_1$ and $N_2$ the energy has a lowest value exactly if both rates are not negative, because a momentum can be as large as one likes and $f$ is bounded. So `clocks` applies, and the bare questions tell that there are two places and how the times at each of them follow each other.

## What this says about time

In relativity there is no one time, and there is no one way to go on from now to later. What all observers agree on is which event can influence which. This page shows that this order is contained in a bare set of quantum questions, together with the events themselves. The only thing that tells later from earlier is that the energy has a lowest value in one direction and not in the other. For the field on a line no spacetime is needed to say so: the field, the questions and the energies are enough.

For a field with a mass the questions contain more than this order. They also say how much time passes. So for a free field with a mass, three things can be read from the bare questions: what is before and after, which events can influence each other, and how long it takes.

The field is still built with a space in mind, because someone who knows the spacetime writes down which questions belong to one occasion. The result says that this knowledge can be thrown away and found again. It does not say why a universe has questions of this kind.

## Limits

- **Free fields only.** The fields in the examples have no forces between their waves. For fields with forces the energy that a question adds has more terms. If the energy of the force has a lowest value, one would expect the same result. This is not proven. In our spacetime no field with forces has been built with full rigour so far. Time and law do come out for one theory with such forces, [gravitational waves with both polarizations](../polarized/README.md) around an axis.
- **The account has to exist** in the theorems of [Upward](Upward.lean) and in `emerges`. In the theorems called `only` it is shown to exist, with facts about the field from textbooks.
- **Sharp moments.** The questions are asked on one sharp moment. For free fields this makes sense. For fields with forces in our spacetime it may not.
- **One spacetime.** The occasions all belong to one spacetime, curved or not. In a full theory of quantum gravity there may be no single one. For universes that are filled with gravitational waves around an axis there is one, and its clocks are made of the geometry. See [empty space](GRAVITY.md). There is also one for a closed universe with a big bang. See [the big bang](BANG.md).
- **Units need a mass.** From the order alone, the time at each event can be measured in any unit. `lasts` removes this for a field with a mass, in universes with the light of flat space, if both accounts ask for the value of the field with the same weights on the places. The field without mass on a line does not have lengths of its own: it looks the same after the left-moving and the right-moving rays are renamed in any smooth way.
- **General curved spacetimes.** The theorem `same` holds for every spacetime whose moments have the listed properties. That they have them is proven for universes that stay as they are or expand evenly. For others it is expected and not proven.
- **All moments.** The set has an occasion for every smooth moment, or for enough of them to come near to all.
- **Other choices of the same question** are not covered, for example ones that mix places far from each other. For the names given by observers it is assumed that what they find has the same textbook facts as the field.
- **The questions and the energies are an input**, as in the rest of the study.

## Prior work

The search was done with Consensus and the web. It cannot show that something has not been done before.

| Source | What it has | Relation |
|---|---|---|
| Malament 1977, [ADS](https://ui.adsabs.harvard.edu/abs/1977JMP....18.1399M/abstract); Martin and Panangaden 2006, [DOI](https://doi.org/10.1007/s00220-006-0066-5); Braun 2026, [arXiv:2507.01907](https://arxiv.org/abs/2507.01907) | Which event can influence which fixes a spacetime up to one factor at every event. | **Used here for the lengths.** The events are given there. Here they are not. |
| Bahrami Seif Abad and Sharifzadeh 2022, [Consensus](https://consensus.app/papers/details/w:c5ae2ee9-d93b-4564-8cb7-6310d1dc2ea3/?utm_source=claude_desktop) | Maps that keep influence belong to maps that keep the order of certain systems of sets in the spacetime. | **The nearest work for `same`.** Only the abstract was read. |
| Lange and Peteranderl 2026, [DOI](https://doi.org/10.1088/1361-6382/aea8c3); Takahashi 2026, [arXiv:2611.37519](https://arxiv.org/abs/2611.37519) (preprint) | The set of all moments of a spacetime, with a distance between moments. | The same set, without the question what its order tells. Only the abstracts were read. |
| Van Engelen and van Rooij 2018, [DOI](https://doi.org/10.1007/s11117-018-0560-y); Cabello Sánchez 2008, [DOI](https://doi.org/10.1007/s11117-007-2114-6), after Kaplansky; Leung and Tang 2016, [DOI](https://doi.org/10.4064/dm737-11-2015) | The order of the functions without jumps on a space fixes the space. | **The mathematics of `clocks`.** Passages of the first paper were read. Nothing about this part is new. |
| Aubin-Frankowski and Gaubert 2025, [DOI](https://doi.org/10.1142/s0219199725500762) | Maps that keep the order of the functions with a bounded slope, if they also keep steps by a constant. The authors know of no result without the second condition. | **The nearest work for `cuts` in [Even](Even.lean).** That theorem does not need the second condition, but it asks for a slope below the bound and for functions that agree far away. Passages were read. |
| Torre and Varadarajan 1998, [DOI](https://doi.org/10.1103/physrevd.58.064007), and 1999, [arXiv:hep-th/9811222](https://arxiv.org/abs/hep-th/9811222) | Free fields can be moved between curved moments on a circle with time, and cannot in more dimensions. | Why motions of the states do not work in our spacetime, and why `After` is needed. Passages of the first paper were read. |
| Goodman and Wallach 1985, [Consensus](https://consensus.app/papers/details/w:9635d8c9-da40-4bcf-9b85-fbce836d7c41/?utm_source=claude_desktop); Fewster and Hollands 2005, [arXiv:math-ph/0412028](https://arxiv.org/abs/math-ph/0412028) | Smooth changes of the rays are motions of the states. The energy density with a smooth weight has a lowest value. | **The property `steer`.** |
| Fewster 2012, [arXiv:1208.5399](https://arxiv.org/abs/1208.5399) | With more than two dimensions of spacetime there is no such limit for the energy density on one moment. | A second reason for `After`. |
| Höhn, Russo and Smith 2024, [DOI](https://doi.org/10.1103/physrevd.109.105011); Giddings and Perkins 2025, [arXiv:2507.13351](https://arxiv.org/abs/2507.13351) (preprint) | Quantum fields with a time at every place. | The spacetime is given there. Only the abstracts were read. |
| Saravani, Aslanbeigi and Kempf 2016, [arXiv:1510.02725](https://arxiv.org/abs/1510.02725); Perche and Martín-Martínez 2022, [arXiv:2111.12724](https://arxiv.org/abs/2111.12724) | How strongly a free field at two events is correlated fixes the distances of the spacetime, not only its light. The second paper gets this from the readings of detectors. | **The nearest work for `lasts`.** The events are given there, and the lengths come from the correlations. Here the occasions have no times and no order at first, and the lengths come from how a wave with a mass swings. Passages were read. |
| Bannier 1994; Keyl 1998; Buchholz, Dreyer, Florig and Summers 1998, [arXiv:math-ph/9805026](https://arxiv.org/abs/math-ph/9805026); Summers and White 2003, [arXiv:hep-th/0304179](https://arxiv.org/abs/hep-th/0304179); Raasakka 2017, [arXiv:1605.03942](https://arxiv.org/abs/1605.03942) | A spacetime or its symmetries from the observables of a field. The observables come in sets, one for each region or laboratory. Summers and White get flat spacetime with two dimensions of space from a state and such sets. | **The same aim by another way.** There the regions are given as names and the vacuum supplies the geometry. Here only a list of questions on each occasion is given, and the order comes from the energy that they add. The introductions of the last three were read, and the first two are known from citations only. |
| Azagra, Ferrera, López-Mesas and Rangel 2007, [arXiv:math/0602051](https://arxiv.org/abs/math/0602051) | In every smooth curved space, a function with a bounded slope has a smooth one near it that is hardly steeper. | Used for smooth moments in curved spaces. For flat space there is a direct proof in [Soft](Soft.lean). Only the abstract was read. |
| Surya, [Consensus](https://consensus.app/papers/details/w:1e66d8c8-7753-47c2-969c-3ac25380cdd6/?utm_source=claude_desktop) | Overview of the theory in which spacetime is a set of events with an order. | The order is the starting point there. Here it comes from energies. |

No paper found gets a spacetime from the order of its moments alone, or from questions whose times and places are not given, or uses the energy that questions add to put occasions in order. For the last point only a web search was done. No priority is claimed.

## What Lean does not cover

- The property `steer` of the field on a line, and that operators with the stated relation exist. Both are known.
- The facts about the waves and the vacuum of a free field that are listed under [What is taken from textbooks](#what-is-taken-from-textbooks). They are conditions of the theorems there.
- The step from influence to lengths, which is the theorem of Hawking, King, McCarthy and Malament.
- The section on two particles, and the remarks on the circle, the sphere and the universe filled with radiation.
- The names: event, moment, light, energy, field.

## Files

| File | Contents |
|---|---|
| [Layers.lean](Layers.lean) | Two spacetimes whose moments have the same order are the same. Six audited declarations. |
| [Even.lean](Even.lean) | Universes that stay as they are or expand evenly have such moments. Five. |
| [Independent.lean](Independent.lean) | Separate places without light, also without number. Five. |
| [Upward.lean](Upward.lean) | The order of the occasions from the energies, and what the bare questions fix. Six. |
| [Kicks.lean](Kicks.lean) | A lowest energy means that no wave has a negative energy without quantum theory. Three. |
| [Weights.lean](Weights.lean) | An energy that is not negative for waves is not negative at any place. Three. |
| [Passing.lean](Passing.lean) | The rays of a field pass every point in one direction only. Four. |
| [Rounded.lean](Rounded.lean) | Smooth moments come near to all moments. Two. |
| [Beams.lean](Beams.lean) | The quantum field without mass on a line, and its only spacetime. Four. |
| [Drawn.lean](Drawn.lean) | The order from the energy that questions add, without motions of the states. Four. |
| [Vacuum.lean](Vacuum.lean) | A field near its vacuum allows to go on: no question draws energy without limit. Two. |
| [Advance.lean](Advance.lean) | For any family of moments: if no question draws energy without limit, no place goes back in time. Four. |
| [Ripples.lean](Ripples.lean) | A free field in any space fits only its own spacetime. Three. |
| [Soft.lean](Soft.lean) | Smooth moments come near to all moments, in flat space with any number of dimensions. Three. |
| [Tally.lean](Tally.lean) | A mass ticks equally often in all accounts. Three. |
| [Plain.lean](Plain.lean) | The free field in flat space: its spacetime, and how long it takes. Three. |
| [Named.lean](Named.lean) | Another unit for the field at each time: the order of time stays the same, and at most one unit allows a motion of the states. Six. |
| [Observers.lean](Observers.lean) | Places that are named by moving observers: the order of time stays the same, and the names cannot be faster than light. Four. |
| [waves.py](waves.py) | The energy that a wave carries through a curved moment, in exact arithmetic. |
