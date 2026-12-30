# A quantum theory of gravitational waves that act on each other

**Gravitational waves act on each other, because gravity acts on everything, and also on itself. The studies of empty space here left this out so far. This page has a quantum theory with this property, for waves around an axis that may have both polarizations and any strength. Korotkin and Samtleben wrote down its rules in 1997. One thing remained open: whether the rules give a quantum theory at all, that is, whether no probability comes out negative. A paper of 2020 still says that this has not been shown. Here it is proved in Lean. So the theory exists. It has a space of states, an energy that is never negative, and one state that never changes, which is empty space. In this state almost every question about the waves tells the time and the law of motion. The geometry on the axis is a quantum quantity. Its lengths are positive, in a set of states that comes near to every state. Even in empty space it has no sharp value, and so a watch that rests on the axis has no sharp rate. Time comes out sharp here, and events do not. The geometry at an event is an operator only if one looks at it through a haze in time, and this haze has a smallest width. At distances that are large compared with it, the limit set by light comes back.**

Lean checks the theorems. The rules, and what they have to do with general relativity, are taken from the literature. The waves are the same all around the axis and along it. This symmetry is assumed from the start. This is not quantum gravity in full.

## The waves

There is no matter. The geometry is

$$ds^2=\frac1f\Big(e^{\gamma}(-d\tau^2+d\rho^2)+\rho^2d\varphi^2\Big)+f\,(dz+A\,d\varphi)^2 .$$

$\rho$ is the distance from the axis, $\varphi$ the angle around it, and $z$ goes along it. $f$ says how long a step along the axis is, and $A$ says how much the space is twisted around it. All three functions $f$, $\gamma$ and $A$ depend on $\tau$ and $\rho$ only. If there is no twist, the wave has one polarization. Then $\log f$ obeys a linear equation, and one wave goes through another one as if it were not there. That is the case of the study of [empty space](../questions/GRAVITY.md). With the second polarization there is twist, and the equations are no longer linear.

What happens on the axis fixes everything else. There, put $f$ and the twist $\chi$, which comes from $A$ by $\partial_\rho A=\rho\,\partial_\tau\chi/f^2$, into one matrix:

$$M(\tau)=\frac1f\begin{pmatrix}1&\chi\\ \chi&f^2+\chi^2\end{pmatrix}.$$

It is real and symmetric, its determinant is one, and all its lengths are positive. In flat space it is the unit matrix at all times. Any smooth matrix of this kind belongs to exactly one solution of Einstein's equations. (Korotkin and Samtleben use another spacetime, the dual one, in which $M$ itself is the geometry of the two directions of symmetry.) The script [axis.py](axis.py) computes Einstein's equations around the axis from this, for random waves with twist, in exact arithmetic.

> **The first entry of $M$ is the square of the rate of a watch.** A watch that rests on the axis shows the time $s$ with $(ds/d\tau)^2=1/f=M^{11}$.

## The rules

In the quantum theory $M^{ab}(\tau)=\sum_c T_+^{ac}(\tau)\,T_-^{bc}(\tau)$. The operators $T_+$ make waves and $T_-$ take them away. $T_+^{ab}(z)$ depends on a complex number $z$. Its imaginary part is, with the sign turned around, the instant at which the wave passes the axis, and its real part says how long that takes. In the formula for $M^{ab}(\tau)$ this number is $i\tau$. In empty space $T_-^{ab}$ gives $1$ if $a=b$ and $0$ if not. The rule for taking away is, with $s=y+z$,

$$T_-^{ab}(y)\,T_+^{cd}(z)=\frac{s(s-1)\,T_+^{cd}T_-^{ab}+s\,T_+^{ad}T_-^{cb}+\delta_{bd}\sum_m\big((s-1)\,T_+^{cm}T_-^{am}+T_+^{am}T_-^{cm}\big)}{s^2-1}.$$

The unit of time is $4G\hbar$, where $G$ is Newton's constant for each unit of length along the axis, and the speed of light is one. For one metre of the axis this is about $3.5\cdot10^{-78}$ seconds.

> **The rule is consistent** ([Entries](Entries.lean) `meet_comm`; [Relations](Relations.lean) `exchange`, `order`, `off`, `determinant`; [Glide](Glide.lean) `adjoint`). The overlap of two states comes out the same from both sides. The waves that are made obey a rule of the same kind, the two mixed entries agree on empty space, and the quantum form of the determinant is one. $T_-^{ab}(\bar z)$ is the adjoint of $T_+^{ab}(z)$.

The rule needs care. The formula in the letter of 1997 has $s^2$ in the place of $s^2-1$. With it there is a state with the squared length $-230253019/107495424$ ([check.py](check.py)), so that formula gives no quantum theory. The longer paper of the same authors has an extra factor that repairs this.

## No negative probabilities

> **No state has a negative length** ([Nearby](Nearby.lean) `nonneg`). Take any combination of states that are made from empty space by the operators $T_+^{ab}(z)$ with $\mathrm{Re}\,z>\tfrac12$, any number of them, at any points. Its squared length is zero or positive.

This is the step that was missing. The bound is sharp: a single wave with $z=\tfrac14$ has the squared length $-1$.

The proof has three parts.

1. **A simpler theory with two kinds of letters** ([Squares](Squares.lean) `nonneg`). Its states are words made of letters "along" and "across". Take a flow that makes every word with a letter across grow at a steady rate and also turns letters. What this flow adds to the overlap of two states is again an overlap, of states with one letter across fewer. If those have no negative length, the squared length never falls along the flow. Far back along the flow every combination is as good as nothing, so its squared length starts from zero and is never negative ([Outgrow](Outgrow.lean) `nowhere`). In this way one adds one letter across after the other.
2. **A larger space without negative lengths.** Every two waves also contribute a factor $s/(s-1)$ or its inverse. A table of such factors is a table of overlaps itself, because $\log\frac{s}{s-1}=\frac1s+\frac1{2s^2}+\dots$, and sums, products, limits and exponentials of tables of overlaps are tables of overlaps. This gives a space that is made of the simpler theory and these factors, and no length is negative there ([Weave](Weave.lean) `overlap_kind`).
3. **The theory sits inside** ([Match](Match.lean), [Conjugate](Conjugate.lean) `made_pos`, [Reduced](Reduced.lean)). Some states of the larger space behave under the operators $T_\pm^{11}$ and $T_\pm^{12}$ exactly as the states made by $T_+^{22}$ do. So the overlaps agree. If all waves pass the axis at different instants, every state can be written with these. The other cases are limits.

States with the length zero are left out. What remains is completed to a Hilbert space.

## Time

> **Time and energy** ([Glide](Glide.lean) `time_add`; [Evolve](Evolve.lean) `moves`, `energy_pos`). To wait means to move all waves by the same time. This is a unitary motion. It obeys Schrödinger's equation, and the energy is not negative in any state made from finitely many waves.

> **Only empty space never changes** ([Emergent](Emergent.lean) `alone`, `gone`). Every other state changes. A state that has nothing in common with empty space never comes back close to what it was.

> **Time comes out of the state that never changes** ([Emergent](Emergent.lean) `emerges`). Let the universe be in this state. Take a question about the waves with finitely many "yes" states, two or more. As near to it as one likes there is one that tells time and law: the rest of the universe that it sees changes, the bare set of its readings, without numbers and order, fits one time only, up to the zero point, the unit and the direction, and it fixes the law of motion.

This is the theorem of the study of [questions](../questions/README.md). What is new is that it holds for gravitational waves that act on each other, and that no clock, no matter and no approximation is used.

> **A clock with one hand** ([Reads](Reads.lean) `reads`). Let $\psi(\tau)$ be the state with one wave of the first polarization that is moved by the time $\tau$. Then
>
> $$t-s=\mathrm{Im}\,\frac{1}{\langle\psi(s),\psi(t)\rangle-1} .$$

So one overlap gives the time between two instants, with its sign.

## The geometry on the axis

> **It is a geometry in every state** ([Metric](Metric.lean) `shape_real`, `shape_symm`, `shape_pos`). The mean values of $M^{ab}(\tau)$ are real and symmetric, and every direction has a positive length. This holds at every instant, in a set of states that comes near to every state. So lengths on the axis never vanish or change their sign.

> **Empty space is flat, and every state becomes flat** ([Metric](Metric.lean) `flat`, [Pulse](Pulse.lean) `calm`). In empty space the mean of $M$ is the unit matrix at all times. In all other states of the set it comes near to the unit matrix, times the squared length of the state, long before and long after.

> **What a passing wave does** ([Pulse](Pulse.lean) `wave`). Add one wave of the second polarization with the width $x>1$ to empty space. Then the mean of the twist entry at the time $\tau$ is
>
> $$M^{12}(\tau)=\frac{x-1}{(x-1)^2+\tau^2}+\frac{x+1}{(x+1)^2+\tau^2},$$
>
> before it is divided by the squared length $1+2x/(4x^2-1)$ of the state.

Without quantum theory there would be $x$ in the place of $x-1$ and $x+1$.

> **Averaged over a short time it is an operator** ([Averages](Averages.lean) `average_inner`, `average_symmetric`, `average_pos`, `average_time`). Average $M^{ab}(\tau)$ over a bell curve in time, as narrow as one likes. The result is a symmetric operator, defined on a set of states that comes near to every state. All lengths are positive, and time carries these operators along.

> **A watch has no sharp rate, not even in empty space** ([Watch](Watch.lean) `runs`, `even`, `restless`, `uneven`). The mean of the square of its rate is positive in every state of the set. In empty space it is one at all times. But averaged over a bell curve it is not sharp there: the mean of its square is larger than the square of its mean. The same holds for all entries of $M$.

## No sharp events

Without quantum theory the axis fixes the geometry everywhere. The geometry at the distance $\rho$ and the time $\tau$ depends on $M$ between the times $\tau-\rho$ and $\tau+\rho$ only. These are the instants that light can link to the event from both sides. For weak waves it is an average of $M$ over these instants, with the weight

$$r(t)=\frac{1}{\pi\sqrt{\rho^2-(t-\tau)^2}} .$$

This weight has two sharp ends. The question is whether the quantum theory has an operator for such an average.

> **No average with sharp ends is an operator** ([Cuts](Cuts.lean) `no_sharp_ends`; [Torn](Torn.lean) `torn`; [Unowned](Unowned.lean) `no_closed`, `no_operator`; [Events](Events.lean) `no_cut`, `no_sharp_event`). Average an entry of $M$ over time with a weight that vanishes on some stretch of time. Applied to empty space the result is not a state, unless the weight is zero. If the weight is positive, the averages of the rate of the watch have mean values in all states of the set, but these are the mean values of no operator, and there is no closed square root of them. This stays true if one asks only about states whose high energies are damped as much as one likes.

So no operator belongs to the average for a sharp event.

> **The smallest haze is half a unit** ([Grain](Grain.lean) `one_wave`, `spread`, `too_fine`). Average $M^{ab}$ over the haze $\frac{\varepsilon}{\pi((t-\tau)^2+\varepsilon^2)}$ of the width $\varepsilon$. If $\varepsilon>\tfrac12$, then empty space becomes the state with one wave, $T_+^{ab}(\varepsilon-i\tau)$ on empty space. The spread of the rate of the watch, squared, is
>
> $$\frac{1}{2\varepsilon-1},$$
>
> and that of the twist is $2\varepsilon/(4\varepsilon^2-1)$. If $\varepsilon\le\tfrac12$, the result is not a state.

Half a unit is $2G\hbar$. In a theory of free waves the spread would be $1/(2\varepsilon)$, and every haze would do, however thin. The difference is that the waves act on each other: the fluctuations of the geometry grow exponentially with the energy, and only a wide enough haze damps them.

> **Behind a wider haze the geometry at an event is an operator** ([Grasp](Grasp.lean) `smear_symmetric`; [Veil](Veil.lean) `veil_soft`, `too_thin`; [Events](Events.lean) `geometry`, `no_event`). Blur the weight of an event with a haze of the width $\varepsilon$. For $\varepsilon>\tfrac12$ the average of $M$ is a symmetric operator, defined on a set of states that comes near to every state. For $\varepsilon<\tfrac12$ there is none.

> **What it is like there** ([Outwards](Outwards.lean) `event_flat`, `event_lengths`, `event_time`, `event_spread`; [Wavefield](Wavefield.lean) `field_waves`). In empty space the geometry at the events is flat on average. All lengths are positive. To wait moves the events in time. The mean values $F(\rho,\tau)$ obey the equation of waves on a cylinder in every state,
>
> $$F_{\tau\tau}=F_{\rho\rho}+\frac{F_\rho}{\rho},$$
>
> and near the axis they go over into the geometry there. The spread in empty space is at most the one on the axis, so it goes to zero for a wide haze.

## Not even with more complicated recipes

One can ask whether another recipe helps. For strong waves the geometry at an event is not an average of $M$. It also has products of $M$ at two instants, at three, and so on.

> **Nothing that the watch shows during a stretch of time is a state of its own** ([Nothing](Nothing.lean) `nothing`; [Slit](Slit.lean) `around`; [Rungs](Rungs.lean) `all_numbers`; [Crest](Crest.lean) `metric_crest`). Take products of $M^{11}$ at up to $N$ instants, average them with any weights that can be integrated, and add up. Sharp instants are allowed. There is one condition: in some stretch of time, however short, there is no instant. Apply this to empty space. If the result is a state, then it is empty space times a number.

So a recipe that uses the watch only between $\tau-\rho$ and $\tau+\rho$ gives nothing but a number, or it gives no state at all.

The proof goes like this. Suppose there is such a state $\Psi$. Its overlaps with waves $T_+^{11}$ at the points $y$ are functions of these points. The recipe says what they are to the right of the line $\mathrm{Re}\,y=1$. That $\Psi$ is a state says that they have no poles as far as $\mathrm{Re}\,y>\tfrac12$. Through the stretch without instants one can go around the line to the left side. Together this gives a bounded function on the whole plane, and such a function is constant. Because waves act on each other, waves can be placed in a row at $y$, $y+1$, and so on. Such a row takes part in the overlaps like a single wave with a factor $m$ in front, and this rules out everything but a number for products of any length.

## Light

> **At large distances the limit set by light comes back** ([Glow](Glow.lean) `dark`, `bright`; [Arcs](Arcs.lean) `arc_square`). Take two events at the distances $\rho_1$ and $\rho_2$ from the axis, both behind a haze $\varepsilon>\tfrac12$. Let $C$ be the mean value in empty space of the commutator of the geometry at both. If no light can go from one to the other, that is if $m=|\tau_1-\tau_2|+\rho_2<\rho_1$, then
>
> $$|C|\le\frac{4\,\varepsilon\,m}{(\rho_1^2-m^2)^{3/2}} .$$
>
> If the second event is so late that $\sqrt{\rho_1^2+(2\varepsilon+1)^2}+\rho_2\le\tau_2-\tau_1$, then
>
> $$|C|\ge\frac{1}{\tau_2-\tau_1+\rho_2} .$$

Make all distances and times larger by a factor, and keep the haze. Then the first number gets smaller like the square of the factor, and the second one only like the factor. For events ten, a hundred and a thousand units away, the script [numerics.py](numerics.py) finds for one example that the part outside is $8\cdot10^{-3}$, $8\cdot10^{-4}$ and $8\cdot10^{-5}$ of the part inside. So whether light can go from one event to another is a sharp question only for events that are far apart. The part outside comes from the haze. Free waves behind the same haze have one of about the same size. The difference is that for free waves the haze may be as thin as one likes, and then nothing is left outside.

## The waves act on each other

> **Two waves of the same kind can be made in either order** ([Interact](Interact.lean) `alike`). **A wave of the first and one of the second polarization cannot** (`act`, `price`). The two results differ for all widths and all instants, even if the waves pass the axis at times that are far apart.

In a theory of free waves there would be no difference.

> **The theory is one whole** ([Indivisible](Indivisible.lean) `number`). A map that commutes with all operators $T_+$ and $T_-$ is a number. So the theory does not split into parts that do not know of each other.

## Energy has a limit

Seen from far away, the energy of the waves takes a piece out of the full angle around the axis. For each unit of length of the axis it is $\frac{1}{4G}(1-e^{-\gamma_\infty/2})$. In the quantum theory $\gamma_\infty/2$ is the energy $E$ of the motion above, in the unit used here.

> **Energy is positive and has a limit** ([Deficit](Deficit.lean) `lost_nonneg`, `lost_bounded`, `lost_zero`). In every state the mean of $1-e^{-E}$ is not negative and is less than one. It is zero only in empty space.

So the angle that is missing is never the full angle, in any state.

## What it says about time

A state of a universe with nothing but gravity in it, in which nothing changes, contains time and the law of motion, also if the waves act on each other. Before, this study had it only for waves that do not. One could think that this was the reason, because free waves are clocks that do not disturb each other. It is not the reason.

Two things have to be kept apart. The time $\tau$ is what the questions tell. It is the same for all of them and it has sharp values in the sense of the theorem. The time that a watch on the axis shows is a property of the geometry, and like all of the geometry it has no sharp value. In empty space the square of its rate is one on average, and not exactly. When a wave passes, the average changes, too.

The same holds for the events. In this theory a sharp instant of $\tau$ has a meaning, and "the geometry at this distance and this instant" has none, if it is found from the axis by the recipe for weak waves. It gets one behind a haze of at least $2G\hbar$ for each unit of length. So time comes first here, and the events come out of it only roughly. The roughness is far too small to be seen, about $10^{-78}$ seconds for one metre of the axis.

## Limits

- **The symmetry is put in before the quantum theory.** Waves without symmetry are open.
- **The rules are an input.** They belong to Korotkin and Samtleben. That their classical limit is general relativity is their result. The script [check.py](check.py) tests it to first order. Other quantum theories with the same classical limit are not excluded.
- **Events only by the recipe for weak waves.** The weight $r$ is exact for weak waves. For strong ones the geometry at an event depends on $M$ in a more complicated way. For products of $M^{11}$ of any length it is proved that no state comes out. For products with the other entries this is open. A recipe with infinitely many terms is not covered, and neither is an operator that gives empty space back times a number.
- **The number one half belongs to this haze.** Behind a haze with the form of a bell curve there are operators for every width. The price is a spread that grows like the exponential of $1/(4\varepsilon^2)$ for thin ones. What does not depend on the form is that sharp ends never work. For an event away from the axis the case $\varepsilon=\tfrac12$ is not decided.
- **Light only on average.** `dark` and `bright` are about the mean value of the commutator in empty space, not about the commutator as an operator.
- **No spacetime from the questions.** For [free waves](../questions/GRAVITY.md) the bare questions fix the events and the light as well. This is not shown here. The theorem gives time and law.
- **Averages.** At one sharp instant $M$ has mean values but is not an operator. The averages over a haze or a bell curve are symmetric operators. Whether they have only one self-adjoint form is not shown.
- **Which states.** That lengths are positive is proved for the states that are damped by more than $\tfrac32$ units, `Deep (3 / 2)`. They come near to every state.
- **Two times.** $\tau$ is not the time on a watch, and it is not the time of somebody far away, for whom the clocks run differently by $e^{\gamma_\infty/2}$.
- **The questions are an input**, as in the rest of the study. "Almost every" means that the others can be changed by as little as one likes to get such a question.
- **Where the unit comes from.** The factor 4 in $4G\hbar$ was worked out here with the case of one polarization. The factors in the letter do not fit together: with its number $\tfrac12$ in the formula for $\gamma$, in the place of $\tfrac14$, Einstein's equations fail ([axis.py](axis.py)). No theorem depends on this, and those on the energy hold for every unit.

## Prior work

The search was done on the web and with Consensus. It cannot show that something has not been done before.

| Source | What it has | Relation |
|---|---|---|
| Korotkin and Samtleben 1997, [arXiv:gr-qc/9705013](https://arxiv.org/abs/gr-qc/9705013) | The rules, empty space, the states made from it, $M$ on the axis, and the generator of time. | **The theory is theirs.** It was read in full. That lengths are positive is not discussed. |
| Korotkin and Samtleben 1998, [arXiv:hep-th/9710210](https://arxiv.org/abs/hep-th/9710210) | The same with the extra factor. "[U]nitarity of this representation is not obvious, so eventually one might have to face states of negative norm; this remains to be investigated." | **The open question that `nonneg` answers.** Remark 8.1 there says that a consistent quantum theory leads to a problem "where the contour itself (i.e. the real line) spreads out". This is the nearest earlier hint of the smallest haze. Large parts were read. |
| Peraza, Paternain and Reisenberger 2020, [arXiv:1906.04856](https://arxiv.org/abs/1906.04856) | The symmetry of the quantum theory. "[I]t has not yet been demonstrated that the inner product is positive definite on the proposed representation space." If it is, and if $M$ is symmetric, then $M$ is real and no length is negative. Without quantum theory, $M$ on the stretch from $\tau-\rho$ to $\tau+\rho$ fixes the geometry at the event. For the quantum theory they assume, "somewhat arbitrarily", that $M$ can be averaged with all smooth weights that fall off fast. | **The nearest work for `shape_real`.** Here both conditions are proved, and lengths are strictly positive. `no_sharp_ends` shows that the assumption about the averages does not hold in this theory, because smooth weights may have sharp ends. Large parts were read. |
| Fuchs and Reisenberger 2017, [arXiv:1704.06992](https://arxiv.org/abs/1704.06992) | The same remark: a representation was proposed, "but unitarity was not demonstrated". | Parts were read. |
| Niedermaier and Samtleben 2000, [arXiv:hep-th/9912111](https://arxiv.org/abs/hep-th/9912111) | A conjecture for matrix elements in a related theory. | Parts were read. |
| Runov 2021, [arXiv:2010.09967](https://arxiv.org/abs/2010.09967) | Determinants of these operators. | Parts were read. |
| Ashtekar and Pierri 1996, [arXiv:gr-qc/9606085](https://arxiv.org/abs/gr-qc/9606085) | The quantum theory for one polarization, with the energy between $0$ and $1/4G$. | **`Deficit` extends this to both.** The unit is from there. Parts were read. |
| Ashtekar and Varadarajan 1994, [Consensus](https://consensus.app/papers/details/w:c899eba9-5b98-49ad-a809-2982d9c0431e/?utm_source=claude_desktop) | Without quantum theory: the energy is not negative, zero only in flat space, and has a limit. | The same statement as in `Deficit`, without quantum theory. Known from the abstract. |
| Barbero, Mena Marugán and Villaseñor 2004, [Consensus](https://consensus.app/papers/details/w:28acd53c-2c6a-4219-a24d-e84dd0a97243/?utm_source=claude_desktop) | The case with both polarizations as an expansion in weak waves. It cannot be made finite in the usual sense. | The theory here does not use such an expansion. Known from the abstract. |
| Barbero, Mena Marugán and Villaseñor 2003, [Consensus](https://consensus.app/papers/details/w:dda81807-34b4-45c7-beb8-96ea7e2251a4/?utm_source=claude_desktop), and 2004, [Consensus](https://consensus.app/papers/details/w:307be58d-d578-40f6-8214-c62c276344e7/?utm_source=claude_desktop) | Light in the case with one polarization: the cone is smeared near the scale of $G\hbar$ and comes back at large distances. | **The nearest work for `Glow`.** Here both polarizations are there, and the geometry is seen behind a haze. Known from the abstracts. |
| Fainberg and Soloviev 1992, [Consensus](https://consensus.app/papers/details/w:c43c4d0a-b1fe-408c-ab4c-e44724f5d0de/?utm_source=claude_desktop); Brüning and Nagamachi 2004, [Consensus](https://consensus.app/papers/details/w:3fab1acd-d414-4b6a-b213-946bb5df03b6/?utm_source=claude_desktop); Soloviev 2009, [Consensus](https://consensus.app/papers/details/w:f8122c3d-f218-41c3-a77c-a19d5e0863a4/?utm_source=claude_desktop) | Quantum fields whose fluctuations grow exponentially with the energy, so that they cannot be averaged over regions with ends, and a smallest length. | The general kind of theory to which $M$ belongs. That this theory of gravity is one of them was not found there. Known from the abstracts. |
| Hossenfelder 2013, [Consensus](https://consensus.app/papers/details/w:39762398-a4e1-42dd-9b6d-8e45762b3d7f/?utm_source=claude_desktop) | A review of smallest lengths in quantum gravity. | Most of them are put in or argued for. Here the width follows from the rules. Known from the abstract. |

The tools are standard: the products of tables of overlaps (Schur), and overlaps like those of Bose particles that act on each other at contact (Lieb and Liniger, and the quantum inverse scattering method). No paper was found that proves that lengths are positive in this theory, or that it has no operators for averages with sharp ends. No priority is claimed.

## What Lean does not cover

- That the rules come from general relativity, and what $M$, $f$, $\chi$ and $\gamma$ are in it. The script [axis.py](axis.py) checks the formulas above for random waves, up to the fourth order around the axis.
- That the rule goes over into the classical one. [check.py](check.py) does this to first order.
- That $\gamma_\infty/2$ is the energy $E$ in the quantum theory. `Deficit` is about $1-e^{-rE}$ for any $r>0$.
- That the weight $r$ gives the geometry at an event for weak waves. `Wavefield` shows that the averages obey the equation of waves and have the right values on the axis.
- That the symmetric operators in `Averages` have a self-adjoint form. Because they are positive, a theorem of Friedrichs gives one.
- The names: wave, watch, geometry, empty space.

## Files

| File | Contents |
|---|---|
| [Outgrow.lean](Outgrow.lean), [Swaps.lean](Swaps.lean), [Ledger.lean](Ledger.lean), [Mirror.lean](Mirror.lean), [Squares.lean](Squares.lean) | The simpler theory with letters along and across, the flow, its balance, and that no length is negative. Seven, eighteen, eight, fourteen, fourteen audited declarations. |
| [Kernels.lean](Kernels.lean), [Weave.lean](Weave.lean) | Tables of overlaps, and the larger space without negative lengths. Eighteen, eight. |
| [Entries.lean](Entries.lean), [Reorder.lean](Reorder.lean), [Relations.lean](Relations.lean) | The theory with all entries of the matrix: taking away, the order of the waves, the mixed entries and the determinant. Fifteen, nineteen, nineteen. |
| [Poles.lean](Poles.lean), [Column.lean](Column.lean) | States made of the last entry only, and fractions with given poles. Seven, eleven. |
| [Fused.lean](Fused.lean), [Pile.lean](Pile.lean), [Stage.lean](Stage.lean), [Choices.lean](Choices.lean) | States of the larger space that behave in the same way. Twenty-one, twenty-one, twenty-eight, nineteen. |
| [Match.lean](Match.lean), [Conjugate.lean](Conjugate.lean), [Reduced.lean](Reduced.lean), [Nearby.lean](Nearby.lean) | The two theories compared, and that no state has a negative length. Sixteen, thirty-six, five, fifteen. |
| [Shift.lean](Shift.lean), [Faraway.lean](Faraway.lean), [Halfplane.lean](Halfplane.lean), [Rates.lean](Rates.lean) | Moving all waves together: far away, smoothly, and at a rate. Seventeen, eight, nine, two. |
| [Glide.lean](Glide.lean), [Evolve.lean](Evolve.lean), [Emergent.lean](Emergent.lean) | The Hilbert space, time, the energy, and time from the state that never changes. Nineteen, ten, eight. |
| [Symmetric.lean](Symmetric.lean), [Faithful.lean](Faithful.lean), [Metric.lean](Metric.lean) | The matrix on the axis, and that it is a geometry in every state. Seven, twelve, twenty-two. |
| [Pulse.lean](Pulse.lean) | Flat long before and long after, and what one wave does in between. Fourteen. |
| [Interact.lean](Interact.lean), [Reads.lean](Reads.lean), [Indivisible.lean](Indivisible.lean) | The two polarizations act on each other, time from one overlap, and one whole. Seven, two, two. |
| [Window.lean](Window.lean), [Meek.lean](Meek.lean), [Observe.lean](Observe.lean), [Averages.lean](Averages.lean) | Bell curves, and the averages as operators. Seven, eight, nine, fourteen. |
| [Watch.lean](Watch.lean) | A watch on the axis. Nine. |
| [Deficit.lean](Deficit.lean) | The energy far away. Seven. |
| [Ends.lean](Ends.lean), [Blur.lean](Blur.lean), [Lone.lean](Lone.lean) | Averages with sharp ends: the functions of a complex point that belong to them, a general statement about families with a pole, and states with one wave at any point. Thirteen, ten, twenty. |
| [Cuts.lean](Cuts.lean), [Torn.lean](Torn.lean), [Unowned.lean](Unowned.lean) | No average of the geometry with sharp ends is an operator. Five, thirty-one, two. |
| [Rim.lean](Rim.lean), [Drum.lean](Drum.lean) | The weight that belongs to an event at a distance from the axis, and that averages with it obey the equation of waves on a cylinder. Eight, six. |
| [Haze.lean](Haze.lean), [Grain.lean](Grain.lean), [Grasp.lean](Grasp.lean) | A haze over time, the smallest width that gives an operator in empty space, and that every wider one gives an operator. Fourteen, seven, fourteen. |
| [Veil.lean](Veil.lean), [Events.lean](Events.lean) | Weights behind a haze, and the geometry at events. Ten, twenty-two. |
| [Outwards.lean](Outwards.lean), [Wavefield.lean](Wavefield.lean) | What the geometry at events is like: flat on average in empty space, positive lengths, how uncertain it is, and the equation of waves. Eight, nine. |
| [Slit.lean](Slit.lean), [Rungs.lean](Rungs.lean), [Crest.lean](Crest.lean), [Nothing.lean](Nothing.lean) | Recipes with any number of instants: around the line, waves in a row, products of the rate of the watch, and that nothing but empty space comes out. Four, fourteen, eighteen, sixteen. |
| [Arcs.lean](Arcs.lean), [Glow.lean](Glow.lean) | The average of a pole over a ring, and light at large distances. Nine, fifteen. |
| [check.py](check.py) | The rules and the results for many states in exact arithmetic, and the state of negative length for the formula as printed. |
| [axis.py](axis.py) | What the matrix means: Einstein's equations around the axis for waves with both polarizations, in exact arithmetic. |
| [numerics.py](numerics.py) | The haze, the ring and light, with floating-point numbers. |
