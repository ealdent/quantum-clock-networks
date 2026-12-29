# Does a spacetime with light come out of the questions?

29 December 2026 · Research notes · Unreviewed, with Lean checks

**[The page on places](PLACES.md) shows that a bare set of yes/no questions fixes space and the time at every place, if the energies at different places do not disturb each other. In our universe they do, because light connects the places. This page drops that condition. It also drops two others: spacetime may be curved, and nothing is assumed about how much two questions differ.**

**Only one thing is used: one occasion is later than another one if the questions can be moved from the one to the other with an energy that has a lowest value. If any spacetime with light explains this order, then only one does. For a real quantum field with light on a line, the spacetime that comes out is the flat spacetime of special relativity with one dimension of space. Lean checks this, except for one property of the field that is taken from the literature.**

| What is assumed | What the bare questions fix | Lean |
|---|---|---|
| Some spacetime explains the order, and in it time can go on near one event alone | all events, which ones are near each other, and which can influence which | [Upward](Upward.lean) `emerges` |
| The same, and a second account has separate places without light | the first account has separate places as well, so the questions tell whether there is light | [Upward](Upward.lean) `either` |
| Every place has its own clock, and the energy at one place may depend on the clocks at others | the places, and the times at each of them up to their names | [Upward](Upward.lean) `clocks` |
| The questions are those about a quantum field without mass on a line | the flat spacetime with its light, and no other account | [Beams](Beams.lean) `only` |

Read [Limits](#limits) before you use any row of this table.

## What is given

There is a space of states $J$ and a list of occasions. On each occasion the same list of questions is asked, and each question is an operator on the states. The occasions have no times, no places and no order.

> **When is an occasion later?** ([Upward](Upward.lean) `Later`) The occasion $b$ is later than $a$ if there is a way of occasions from $a$ to $b$, and motions of the states that turn the questions on $a$ into those on every occasion on the way, such that the energy of the motion stays above some limit all the way.

The energy of a motion is the rate at which it changes a state, as always in quantum theory. The motions need not commute, they need not repeat, and their energies may be different on every part of the way. So "later" is a fact about the bare questions, and nobody has to say what time is.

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

## Two particles

This example is by hand. Two places have one particle each, with the energies $h_1=p_1^2$ and $h_2=p_2^2+f(x_1,x_2)$, where $f\ge0$ is smooth and bounded. The two energies do not commute. Let the clocks go on by first moving the second particle by $T_2$ and then the first one by $T_1$. The questions are whether the pair is in one of some given smooth states. For clocks with the rates $N_1$ and $N_2$ the energy has a lowest value exactly if both rates are not negative, because a momentum can be as large as one likes and $f$ is bounded. So `clocks` applies, and the bare questions tell that there are two places and how the times at each of them follow each other.

## What this says about time

In relativity there is no one time, and there is no one way to go on from now to later. What all observers agree on is which event can influence which. This page shows that this order is contained in a bare set of quantum questions, together with the events themselves. The only thing that tells later from earlier is that the energy has a lowest value in one direction and not in the other. For the field on a line no spacetime is needed to say so: the field, the questions and the energies are enough.

The field is still built with a space in mind, because someone who knows the spacetime writes down which questions belong to one occasion. The result says that this knowledge can be thrown away and found again. It does not say why a universe has questions of this kind.

## Limits

- **Real fields in two dimensions of spacetime only.** With more dimensions a free field cannot be moved between curved moments by motions of its states (Torre and Varadarajan 1999). The general theorems do not depend on the dimension. But `Later` has to be weakened before a field in our spacetime can fit them. One would have to ask the questions during a short time in place of on one sharp moment. This is open.
- **The account has to exist** in all theorems but `only`. There it is shown to exist, with the property `steer` from the literature.
- **One spacetime.** The occasions all belong to one spacetime, curved or not. In a full theory of quantum gravity there may be no single one.
- **No units.** The time at each event can be measured in any unit. The field without mass on a line does not have lengths of its own either: it looks the same after the left-moving and the right-moving rays are renamed in any smooth way.
- **General curved spacetimes.** The theorem `same` holds for every spacetime whose moments have the listed properties. That they have them is proven for universes that stay as they are or expand evenly. For others it is expected and not proven.
- **All moments.** The set has an occasion for every smooth moment, or for enough of them to come near to all.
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
| Torre and Varadarajan 1998, [DOI](https://doi.org/10.1103/physrevd.58.064007), and 1999, [arXiv:hep-th/9811222](https://arxiv.org/abs/hep-th/9811222) | Free fields can be moved between curved moments on a circle with time, and cannot in more dimensions. | Why the example has two dimensions, and the main limit. Passages of the first paper were read. |
| Goodman and Wallach 1985, [Consensus](https://consensus.app/papers/details/w:9635d8c9-da40-4bcf-9b85-fbce836d7c41/?utm_source=claude_desktop); Fewster and Hollands 2005, [arXiv:math-ph/0412028](https://arxiv.org/abs/math-ph/0412028) | Smooth changes of the rays are motions of the states. The energy density with a smooth weight has a lowest value. | **The property `steer`.** |
| Fewster 2012, [arXiv:1208.5399](https://arxiv.org/abs/1208.5399) | With more than two dimensions of spacetime there is no such limit for the energy density on one moment. | A second reason for the main limit. |
| Höhn, Russo and Smith 2024, [DOI](https://doi.org/10.1103/physrevd.109.105011); Giddings and Perkins 2025, [arXiv:2507.13351](https://arxiv.org/abs/2507.13351) (preprint) | Quantum fields with a time at every place. | The spacetime is given there. Only the abstracts were read. |
| Surya, [Consensus](https://consensus.app/papers/details/w:1e66d8c8-7753-47c2-969c-3ac25380cdd6/?utm_source=claude_desktop) | Overview of the theory in which spacetime is a set of events with an order. | The order is the starting point there. Here it comes from energies. |

No paper found gets a spacetime from the order of its moments alone, or from questions whose times and places are not given. No priority is claimed.

## What Lean does not cover

- The property `steer` of the field, and that operators with the stated relation exist. Both are known.
- The step from influence to lengths, which is the theorem of Hawking, King, McCarthy and Malament.
- The section on two particles, and the remark on the circle.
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
