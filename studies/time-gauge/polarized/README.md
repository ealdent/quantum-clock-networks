# A quantum theory of gravitational waves that act on each other

**Gravitational waves act on each other, because gravity acts on everything, and also on itself. The studies of empty space here left this out so far. This page has a quantum theory with this property, for waves around an axis that may have both polarizations and any strength. Korotkin and Samtleben wrote down its rules in 1997. One thing remained open: whether the rules give a quantum theory at all, that is, whether no probability comes out negative. A paper of 2020 still says that this has not been shown. Lean proves positivity on the specified word domain for one sign of the longer paper’s deformation parameter. The relation to the physical model depends on that convention. It has a space of states, an energy that is never negative, and one state that never changes, which is empty space. In this state almost every question about the waves tells the time and the law of motion. The geometry on the axis is a quantum quantity. Its lengths are positive, in a set of states that comes near to every state. Even in empty space it has no sharp value, and so a watch that rests on the axis has no sharp rate. Time comes out sharp here, and events do not. Take any quantity that is a sum of products of the geometry on the axis at any instants. It draws on every stretch of time, however short the stretch is. If it leaves one out, it is a plain number and says nothing about the state. So the geometry at an event can only be seen through a haze in time that has no ends. If the haze has the simplest form, it has to be wider than half a unit, for every recipe. Far above this scale nothing of it is left. There the geometry of empty space is sharp and flat at all events, and the limit set by light comes back. A curved spacetime comes out in the same way. Many waves together make a state in which the geometry on the axis is sharp and curved at large scales. It is a pulse that is known from general relativity. The geometry away from the axis comes out as well: it is the least value of averages of the geometry on the axis, and products of these averages at any events are sharp. The rate of clocks away from the axis comes out too: it is the limit of determinants of such averages, which are sharp as well. The states fix exactly one metric in four dimensions, and it solves Einstein's equations for empty space. There are also states with both polarizations whose geometry is sharp at large scales. They, too, fix exactly one spacetime, with the lengths, the rate of clocks and the energy. It is written down here for all events, and it solves Einstein's equations. Quantum clocks can be put into this quantum geometry. At large scales each one moves by the proper time of that spacetime, and the clocks compared with each other, without any time from outside, fix the whole spacetime. This holds for waves with any number of pulses. If the geometry is in an even superposition of two spacetimes, there is a clock that shows no time at all. At last the time parameter itself is removed. The waves and the clocks have one total energy, and there are states in which this energy has a sharp value, up to an error as small as one likes. So nothing changes in them. Still, the joint readings of the clocks are the proper times of a spacetime that solves Einstein's equations. Each reading belongs to a moment of this spacetime, no moment is special, and the geometry at other places is that of this moment. For any finite number of different spacetimes there is one total energy with one such state for each of them, and the readings of finitely many clocks tell which one it is. In the last step the clocks have weight and bend the spacetime. The form of the total energy is then no longer chosen freely. It is the one that Einstein's equation gives for the whole. There is still a state in which nothing changes and in which the clocks show the times of the spacetime that they and the waves bend together. For waves with one polarization inside a mirror the heavy clocks may also be between the waves. This needs a quantum theory with matter, which is set up here on a finite number of rings. In it the weight of the clocks changes what one clock shows compared with another, and this can be read from the clocks in a state in which nothing changes. Clocks with weight also set limits. No two moments can be told apart with certainty if they are closer than a smallest step, and a single quantum of a wave stops a clock after a time that can be computed.**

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

The rule needs care. The formula in the 1997 preprint of the letter has $s^2$ in the place of $s^2-1$. With it there is a state with the squared length $-230253019/107495424$ ([check.py](check.py)), so that formula gives no quantum theory. The published letter differs again. The [equation comparison](../../../DISCOVERIES.md#which-two-polarization-representation-has-a-positive-inner-product) specifies the sign and shift under which the longer paper agrees with the recurrence used here.

## No negative probabilities

> **No state has a negative length** ([Nearby](Nearby.lean) `nonneg`). Take any combination of states that are made from empty space by the operators $T_+^{ab}(z)$ with $\mathrm{Re}\,z>\tfrac12$, any number of them, at any points. Its squared length is zero or positive.

For this recurrence the bound is sharp: a single wave with $z=\tfrac14$ has the squared length $-1$.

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

## Every observable needs all of time

One can ask whether another recipe helps. For strong waves the geometry at an event is not an average of $M$. If one expands it in the strength of the waves, it has products of $M$ at two instants, at three, and so on. So take any recipe of this kind: products of all entries of $M$ at any numbers of instants, averaged over the instants with any weights that can be integrated, and added up. Sharp instants are allowed. There may be infinitely many terms if their weights fall fast enough.

> **An observable that leaves out a stretch of time is a number** ([Vacant](Vacant.lean) `number`; [Everytime](Everytime.lean) `average`, `real_average`). Let there be a stretch of time, however short, that has no instant of the recipe in it. Let the recipe give an operator with an adjoint on the damped states. Then the operator multiplies every state by the same number. For averages of $M$ with real weights the adjoint need not be assumed.

So every observable of this kind draws on every stretch of time, unless it is the same number in all states. A recipe for the geometry at an event uses the times between $\tau-\rho$ and $\tau+\rho$ only, so it gives no observable. A recipe that uses only what happened up to now gives none either.

This comes from the waves acting on each other. With one polarization they do not, and $M^{11}$ is the exponential of a free field. Its fluctuations grow with the energy $E$ like $e^{2\sqrt{cE}}$, where $c$ is a number. This is slow enough for averages over a stretch of time to exist, if the weight is smooth enough. With both polarizations they grow like $e^{E}$, and that is too fast. ([numerics.py](numerics.py) has the numbers. The case with one polarization is not checked in Lean.)

> **It does not work for empty space alone** ([Silent](Silent.lean) `silent`). Apply such a recipe and its adjoint to empty space. If the results are states, then they are empty space times a number.

For products of $M^{11}$ alone nothing about the adjoint is needed ([Nothing](Nothing.lean) `nothing`).

> **Half a unit is the limit for every recipe** ([Reversed](Reversed.lean) `exact`; [Silent](Silent.lean) `silent_haze`; [Behind](Behind.lean) `behind`, `behind_finite`, `through_haze`). Take a recipe with finitely many terms that leaves out a stretch of time. Move it in time as a whole and average over this with the haze of the width $\varepsilon$. If $\varepsilon>\tfrac12$, then it and its adjoint make states out of empty space, whatever the recipe is. If $\varepsilon<\tfrac12$, they do so only if the first one is empty space times a number.

So the smallest haze that was found for averages of $M$ is the same for products of any length. How strong the waves are does not matter.

> **Any smooth haze will do** ([Bells](Bells.lean) `bell`, `tuned`). Average the recipe with a bell curve in the place of this haze. Then it makes a state out of empty space, for bell curves of any width. The same holds for every weight that is a smooth function of complex times in a strip wider than half a unit and dies out there.

What counts is that the haze has no ends. A haze with ends, however wide, leaves out a stretch of time again, and the first two theorems apply.

The proof rests on one law ([Handing](Handing.lean) `law`). When $M$ passes a wave at the point $z$, then, with $s=z+i\tau$,

$$M^{ab}(\tau)\,T_+^{cd}(z)=\frac{s}{s^2-1}\Big((s-1)\,T_+^{cd}M^{ab}+T_+^{ad}M^{cb}+T_+^{bd}M^{ac}\Big).$$

It gives all matrix elements of all products, for every number of instants ([Twosided](Twosided.lean) `between`; [Wakes](Wakes.lean) `mean`, `genuine`). They have poles at $s=\pm1$ and nowhere else. Suppose a recipe with a gap makes a state $\Psi$ out of empty space, and its adjoint does, too. The overlaps of $\Psi$ with waves are functions of the points of these waves. The recipe says what they are away from the two lines $\mathrm{Re}\,z=\pm1$. That $\Psi$ is a state says that they go on smoothly to the left of the first line, as far as $\tfrac12$. The adjoint says the same for the second line. Through the stretch without instants the function can go around both lines ([Strip](Strip.lean) `around`). So it is a bounded function on the whole plane, and such a function is constant. A haze of the width $\varepsilon$ moves the points by $\varepsilon$, and for $\varepsilon<\tfrac12$ the argument still works. For $\varepsilon>\tfrac12$ the state can be written down. All its waves are at the points $\varepsilon-it$, and its length stays bounded wherever the instants $t$ are ([Upright](Upright.lean) `Lined.length`).

## Large scales

> **At large scales empty space is sharp and flat** ([Large](Large.lean) `large`; [Scattered](Scattered.lean) `split`). Take any recipe with finitely many terms whose instants prefer no value, for example weights with a density. Keep the haze, wider than half a unit, and stretch all instants by the factor $a$. For large $a$ the state that the recipe makes out of empty space goes over into empty space times a number. The number is the value of the recipe in flat space.

A state that is empty space times a number has no spread. So in empty space the uncertainty of the geometry at an event goes to zero for events at large distances, and the haze is as good as a point there. This holds with all products, not only for weak waves. The reason is that waves that are far apart do not see each other.

## A curved spacetime from many waves

Empty space is flat. So the last theorem does not show that curvature comes out of the quantum theory, too. This needs a state with many waves. Take waves of the kind $T_+^{11}$ at points $\zeta_1,\zeta_2,\dots$ with $\zeta_k=\xi_k+i\theta_k$, and an amount $\nu_k$ for each. Choose a scale $c$, and put $\nu_k c$ waves at the point $c\,\zeta_k$. So the waves get more and slower as the scale grows.

> **The mean is known exactly** ([Gathered](Gathered.lean) `crest_damped`, `metric_row`). For waves at any points $z_1,\dots,z_n$ of this kind the mean of $M^{11}$ at the instant $\tau$ is
>
> $$M^{11}(\tau)=\prod_{j}\left|\frac{z_j+i\tau}{z_j+i\tau-1}\right|^2 ,$$
>
> and the mean of the twist entry $M^{12}$ is zero.

> **At large scales it is sharp, and it is a curved spacetime** ([Weber](Weber.lean) `pulse`, `bump`). Average $M^{11}(c\tau)$ with a smooth weight in $\tau$, for example a bell curve. For large $c$ the state that this makes out of the many waves goes over into the same state times a number. The number is the average of
>
> $$e^{h(\tau)},\qquad h(\tau)=\sum_k\frac{2\,\nu_k\,\xi_k}{\xi_k^2+(\tau+\theta_k)^2}.$$

> **The twist goes to zero** ([Crossed](Crossed.lean) `no_twist`). In the same way $M^{12}$ makes a state whose length goes to zero.

> **Every observable built from the metric is sharp** ([Fleet](Fleet.lean) `spacetime`). Take a product of any number of entries of the metric at the instants $c\,t_1,\dots,c\,t_n$, each entry between two dampings $e^{-rH}$ with a fixed $r>\tfrac12$. Multiply it by a weight and add up over the entries and over a label on which the weight and the instants may depend in any way, for example the instants themselves. The weight can be any function that can be integrated. For large $c$ this observable multiplies the state by a number, up to a rest that is small compared with the state. The number is what one gets if $M$ is replaced by the classical metric
>
> $$\begin{pmatrix}e^{h(\tau)}&0\\0&e^{-h(\tau)}\end{pmatrix},$$
>
> times $e^{-2rE}$ for each entry.

> **The energy is sharp, too** ([Fleet](Fleet.lean) `damp_number`). The damping $e^{-kH}$ multiplies the state by $e^{-kE}$, up to a rest that gets small. Here
>
> $$E=\sum_{j,k}\operatorname{Re}\frac{\nu_j\,\nu_k}{(\zeta_j+\bar\zeta_k)^2},$$
>
> which is the energy of the classical wave, $\tfrac14\int(\dot h^2+h'^2)\rho\,d\rho$, in the units used here.

So the state behaves like one classical spacetime for all these observables at once. The proof uses little about the state ([Firm](Firm.lean) `Solid`, `meets`, [Weighed](Weighed.lean) `weighed`). Each single operator that takes waves away has to act as a number, up to a rest that gets small. All products of such operators have to stay bounded, and a damping may cost only a fixed factor. Then every product of the metric has the value that follows from these numbers. For the many waves the bounds come from an induction over the waves ([Coherent](Coherent.lean) `small_all`, [Words](Words.lean) `words_bounded`). They hold for any strength of the waves.

The function $h$ is not a constant, so this spacetime is not flat. For one point it is the pulse that Weber and Wheeler studied in 1957 as an exact solution of Einstein's equations: a wave that comes in, passes the axis and goes out again. It can be as strong as one likes, because $\nu_k$ can be any positive number. Nothing is expanded in the strength of the waves. The spread is of the size $1/\sqrt c$, where $c$ is the scale in units of $4G\hbar$ for each unit of length of the axis. So the pulse is a state of a theory in which both polarizations fluctuate and act on each other, and at large scales nothing of this can be seen.

## The spacetime away from the axis

The geometry at an event at the distance $\rho$ from the axis and the time $\tau$ depends on $M$ between $\tau-\rho$ and $\tau+\rho$. For strong waves it is not an average of $M$. But it is the least value of averages. Take a vector $v$. A *trial* is a function $p$ on the unit disc with values in the vectors. It is analytic, and $p(0)=v$. The trial gives the average

$$Q_p(\rho,\tau)=\frac1{2\pi}\int_0^{2\pi}\sum_{a,b}\overline{p_a(e^{i\theta})}\,p_b(e^{i\theta})\,M^{ab}(\tau+\rho\cos\theta)\,d\theta .$$

> **The least value** ([Least](Least.lean) `least`, `reached`). Suppose that on the circle $M=Y^*gY$, where $g$ is a positive matrix that does not depend on $\theta$, and $Y$ is an analytic matrix with an analytic inverse and with $Y(0)=1$. Then the least value of $Q_p$ over all trials is $v^*g\,v$, and one trial reaches it.

The matrix $g$ is the geometry at the event. For the pulse this is proved:

> **The pulse at every event** ([Pulses](Pulses.lean) `least_height`, `height_waves`, `height_axis`). The least value is $|v_1|^2e^{H}+|v_2|^2e^{-H}$ with
>
> $$H(\rho,\tau)=\sum_k\operatorname{Re}\frac{2\,\nu_k}{\sqrt{(\zeta_k+i\tau)^2+\rho^2}} .$$
>
> This function is $h(\tau)$ on the axis, and it obeys $\partial_\tau^2H=\partial_\rho^2H+\tfrac1\rho\partial_\rho H$, which is Einstein's equation for this metric.

For both polarizations the script [offaxis.py](offaxis.py) finds the least values for one example with a strong twist. The matrix has the determinant one, it goes over into $M$ on the axis, and it solves Einstein's equations for both polarizations, $\partial_\rho(\rho\,g^{-1}\partial_\rho g)=\partial_\tau(\rho\,g^{-1}\partial_\tau g)$, up to an error of a few parts in a million. These equations are not linear, while each $Q_p$ is.

This matters for the quantum theory. There $M$ is a matrix of operators that do not commute, and it is not clear in which order the products of $M$ in the geometry at an event have to stand. The averages $Q_p$ have no products. So they have a definite meaning, and the theorem about observables applies to them.

> **All products of lengths at events are sharp** ([Offaxis](Offaxis.lean) `geometry`). Take the state of many waves and any number of events at the distances $c\rho_i>0$ and the times $c\tau_i$, with a vector $v_i$ at each. Observe the length of each vector with the best trial, with the operators in any order. For large $c$ the product of these observables multiplies the state by the product of the lengths in the curved spacetime, times $e^{-2rE}$ for each length, up to a rest that is small compared with the state.

So all lengths along the axis and around it come out, at all events at once, and not only on the axis. The theorem `events` says the same for every state with a definite geometry on the axis in the sense of `Solid`, with one or both polarizations and for all trials. A state with both polarizations follows below.

### The state fixes the spacetime

In `geometry` the best trial is put in, and it depends on the spacetime. This is not necessary.

> **The least mean value** ([Readoff](Readoff.lean) `read_off`). Take the state with many waves and nothing else. For each trial take the mean value of $Q_p(c\rho,c\tau)$ in this state, between two dampings and divided by the mean value of the damping alone. For large $c$ the least of these numbers over all trials goes to the length $|v_1|^2e^{H}+|v_2|^2e^{-H}$ in the curved spacetime.

So the rule that finds the geometry gets the state, the event and the vector, and knows nothing of the answer.

### The rate of clocks

One number is still missing. A watch that rests at the distance $\rho$ shows the time $s$ with $(ds/d\tau)^2=e^{\gamma+H}$, and a step outwards has the length $e^{(\gamma+H)/2}d\rho$. The function $\gamma$ can be found from averages as well, but not from one of them. Take the averages

$$\frac1{2\pi}\int_0^{2\pi}e^{i(k-j)\theta}\,M^{ab}(\tau+\rho\cos\theta)\,d\theta ,\qquad 0\le j,k<N .$$

They form a matrix with $2N$ rows. Let $D_N(\rho,\tau)$ be its determinant.

> **The strong limit theorem** ([Rising](Rising.lean) `strong`). Let the weight on the circle be $|e^{f}|^2$ with $f(z)=\sum_{m\ge1}f_mz^m$, where the coefficients can be approached by sums of geometric series. The determinants of the averages of $e^{i(k-j)\theta}$ with this weight rise with $N$, and their limit is $\exp\sum_m m|f_m|^2$.

This is a theorem of Szegő. The proof here uses only least values. One more row multiplies the determinant by the least average of $|p|^2$ over all polynomials $p$ with $p(\alpha)=1$ ([Minors](Minors.lean) `one_more`, `one_least`). This holds for each point $\alpha$ of the disc. With $\alpha=0$ it tells how the determinant grows. With another $\alpha$ it tells how it changes if $e^f$ gets one more factor $1-\bar\alpha z$. All limits of these least values are known ([Pointed](Pointed.lean) `point_bound`, `point_reached`), and such factors are enough to get near to every $f$ in question.

> **The function $\gamma$ of the pulse** ([Clockrate](Clockrate.lean) `gamma_space`, `gamma_time`, `gamma_axis`, `gamma_far`, `gamma_series`). There is a finite sum over pairs of waves that obeys Einstein's equations for the rate of clocks,
>
> $$\partial_\rho\gamma=\tfrac\rho2\big((\partial_\tau H)^2+(\partial_\rho H)^2\big),\qquad \partial_\tau\gamma=\rho\,\partial_\tau H\,\partial_\rho H ,$$
>
> and is zero on the axis. It equals $\sum_m m\beta_m^2$, where $H+\sum_m2\beta_m\cos m\theta$ is the logarithm of $M^{11}(\tau+\rho\cos\theta)$. For $\rho\to\infty$ it goes to $2E$, where $E$ is the energy of the state at large scales.

> **The rate of clocks comes out of the quantum theory** ([Recovered](Recovered.lean) `clock_rate`, [Determinants](Determinants.lean) `determinant_many`). In the quantum theory $D_N$ is a sum of products of averages, and the operators in each product may stand in any order. At each event $D_N$ is sharp in the state of many waves for large $c$. Its value is a number $d_N$ times the damping. The numbers $d_N$ rise with $N$ and go to $e^{2\gamma}$.

With this every part of the metric at every event is found from the quantum theory. What comes out can be compared with general relativity without going through the literature. The Ricci tensor of a metric in four dimensions is defined in Lean by the usual formula with partial derivatives, and computed for

$$ds^2=e^{H}\big(e^{\gamma}(-d\tau^2+d\rho^2)+\rho^2d\varphi^2\big)+e^{-H}dz^2 .$$

> **It solves Einstein's equations** ([Curvature](Curvature.lean) `empty`, `pulse_empty`). If $H$ is a cylinder wave and $\gamma$ obeys the two equations above, then all components of the Ricci tensor are zero for $\rho>0$. The $H$ and $\gamma$ of the pulse are such functions.

> **One spacetime** ([Delivered](Delivered.lean) `one_spacetime`). The states with many waves fix exactly one pair of functions $H$ and $\gamma$: the least mean values are $|v_1|^2e^{H}+|v_2|^2e^{-H}$, the determinants go to $e^{2\gamma}$, and $\gamma$ is zero on the axis. The metric with this pair solves Einstein's equations for empty space, and far away $\gamma$ goes to $2E$.

For both polarizations the script [offaxis.py](offaxis.py) computes the determinants for the example with a strong twist. They rise in the same way, 16 blocks of rows are enough for five digits, and the limit obeys Einstein's equations for $\gamma$ up to $3\cdot10^{-7}$.

## Waves that turn

So far the states at large scales have one polarization. States with both polarizations, whose directions of stretching turn while the wave passes, need a new idea, because then the waves really act on each other. There is a family of such states on which all operators act in a way that can be written down exactly.

Take the complex directions $u=(1,i)/\sqrt2$ and $\bar u=(1,-i)/\sqrt2$. A wave of the kind $T_+^{uu}$ turns in one sense. Put $N$ of them in a row at the points $z_j=a+2j$ and call this state $E_N$.

> **The exact action on a row** ([Evenly](Evenly.lean) `turning_known`, `link`). For every $N$, every $a$ and every point $y$ with real part above $\tfrac12$, with $s_j=y+z_j$,
>
> $$T_-^{uu}(y)E_N=0,\qquad T_-^{u\bar u}(y)E_N=\prod_{j<N}\frac{s_j}{s_j-1}\,E_N,\qquad T_-^{\bar uu}(y)E_N=\prod_{j<N}\frac{s_j}{s_j+1}\,E_N,$$
>
> $$T_-^{\bar u\bar u}(y)E_N=\frac{2N}{s_N-1}\prod_{j<N}\frac{s_j}{s_j-1}\;T_+^{u\bar u}(z_{N-1})E_{N-1}.$$

The last line is the surprising one. The state on the right does not depend on the point $y$. The proof uses that the metric at a mirrored point is symmetric.

> **Different numbers of waves are orthogonal** ([Spin](Spin.lean) `charge_symm`, `charge_turning`, `band_apart`). The generator of rotations about the axis is symmetric, and $E_N$ has the value $2N$.

> **All words of operators are bounded** ([Held](Held.lean) `held`). Take any number $n$ of operators that take waves away, at any points with real part at least one. Applied to $E_N$ they give at most a constant times the length of $E_N$. The constant depends on $n$ and on the largest allowed ratio $N/a$, and on nothing else, if $a$ is large enough.

From these rows one gets a state with a definite geometry. Take $\alpha,\nu>0$ and a scale $c$, put $a=c\,\alpha$, and add up the normalized $E_N$ for the $\lceil\sqrt c\,\rceil$ numbers $N$ after $\nu c$. Call the sum $S_c$. Write $\beta=\alpha+2\nu$ and $\Delta=\sqrt{\beta^2-\alpha^2}$.

> **At large scales the geometry of this state is sharp** ([Turns](Turns.lean) `turned_solid`). In the limit of large $c$ every operator $T_-^{ab}(ic\tau+\rho)$ only multiplies $S_c$ by a number, up to a rest that is small compared with $S_c$.

> **The metric on the axis** ([Twisted](Twisted.lean) `shaped_tones`, `shape_det`). From these numbers one gets
>
> $$M(\tau)=\frac{1}{\sqrt{(\alpha^2+\tau^2)(\beta^2+\tau^2)}}\begin{pmatrix}\beta^2+\tau^2+\beta\Delta&\tau\Delta\\ \tau\Delta&\beta^2+\tau^2-\beta\Delta\end{pmatrix},\qquad\det M=1.$$

> **The directions turn** (`shape_axes`, `shape_apart`). The direction in which lengths are stretched most has the angle $\psi$ with $\tan2\psi=\tau/\beta$. It turns by a right angle in all while the wave passes. The matrices $M(\tau)$ and $M(\tau')$ commute only for $\tau=\tau'$. So no choice of directions makes this a wave with one polarization.

> **Products of lengths at events are sharp in this state** (`twisted_events`), for any events away from the axis, any trials and any order.

### Away from the axis

The metric at an event away from the axis is a least value, as for one polarization. For this state it can be written down. For each event let $u$ and $v$ be the larger solutions of

$$(u-\rho^2)(u-\tau^2)=\alpha^2u,\qquad(v-\rho^2)(v-\tau^2)=\beta^2v .$$

> **The metric with both polarizations** ([Whirl](Whirl.lean) `whirl_cut`, `event_least`, [Surds](Surds.lean) `event_surds`). The least value of the averages is the length in the metric with the determinant one and the entries
>
> $$g_{11}=\sqrt{\frac vu}+\sqrt{\frac{(v-u)(v-\tau^2)}{uv-\rho^2\tau^2}},\qquad g_{12}=\tau\sqrt{\frac{(v-u)(u-\rho^2)}{u\,(uv-\rho^2\tau^2)}},\qquad g_{22}=\sqrt{\frac vu}-\sqrt{\frac{(v-u)(v-\tau^2)}{uv-\rho^2\tau^2}} .$$
>
> Products of these lengths at any events are sharp in the quantum state ([Whirl](Whirl.lean) `whirl_events`).

> **Einstein's equations follow from the least value** ([Obeys](Obeys.lean) `potential_time`, `potential_space`). Take matrices of any size, and any metric on the axis for which the least value comes from a splitting that depends smoothly on the event. Then there is a matrix $K$ of potentials with
>
> $$g\,\partial_\tau K=\partial_\rho g,\qquad\rho\,g\,\partial_\rho K+g\,K=\rho\,\partial_\tau g .$$
>
> For the metric above this is so ([Derived](Derived.lean) `place_potential`).

Together the two equations say $\partial_\rho(\rho\,g^{-1}\partial_\rho g)=\partial_\tau(\rho\,g^{-1}\partial_\tau g)$. This is Einstein's equation for waves with both polarizations around an axis. The first column of $\rho K$ has the function $A$, which ties the angle to the length along the axis.

> **The rate of clocks** ([Tempo](Tempo.lean) `tempo`, `time_equation`, `space_equation`, [Entire](Entire.lean) `tempo_rate`). The function
>
> $$\gamma=\frac14\log\frac{u\,(v-\rho^2)\,(uv-\rho^2\tau^2)^2}{v\,(u-\rho^2)\,(u^2-\rho^2\tau^2)(v^2-\rho^2\tau^2)}$$
>
> obeys the two equations that general relativity asks for with this metric.

With $H=\log g_{11}$ these three functions make a metric in four dimensions,

$$ds^2=e^{H}\big(e^{\gamma}(-d\tau^2+d\rho^2)+\rho^2d\varphi^2\big)+e^{-H}(dz+A\,d\varphi)^2 .$$

> **It solves Einstein's equations** ([Swirl](Swirl.lean) `empty`, [Crosswise](Crosswise.lean) `First.empty`, [Entire](Entire.lean) `vacuum`). The Ricci tensor, computed from its definition with partial derivatives, is zero at every event away from the axis. This holds for every $\alpha,\nu>0$, so for waves of any strength.

> **The energy** ([Priced](Priced.lean) `turned_energy`, `worth_all`). The energy of the quantum state is sharp, too. The damping $e^{-kH}$ multiplies it by $e^{-kE}$, up to a rest that gets small. Here
>
> $$E=\tfrac14\log\frac{\alpha+2\nu}{\alpha} .$$
>
> Every positive energy occurs.

> **The two ends of the spacetime** ([Brinks](Brinks.lean) `event_axis`, `tempo_axis`, `tempo_far`). On the axis the metric is the matrix $M(\tau)$ of the quantum state, and $\gamma$ is zero there. For $\rho\to\infty$ the function $\gamma$ goes to $2E$.

The last statement joins two results that were found in different ways. The number $E$ is what the damping does to the quantum state. The limit of $\gamma$ belongs to the solution of Einstein's equations, and it says how much of the full angle is missing far away. The two fit, as they do for one polarization.

### The clocks of the turning waves

The function $\gamma$ above was found from Einstein's equations. It also comes out of the quantum theory, by the same determinants $D_N$ as for one polarization. Now their matrix does not split into two parts, and the limit theorem for one weight is not enough. There is still an exact formula.

Put $s=\tau+\rho\cos\theta$ and $w(\theta)=\sqrt{(\beta^2+s^2)/(\alpha^2+s^2)}$. In the complex directions $u$ and $\bar u$ both entries of $M(s)$ on the diagonal are $w$, and the entries next to it are $w$ times a function with two simple poles. Let $D_N(w)$ be the determinant with $N$ rows of the averages of $e^{i(k-j)\theta}\,w$.

> **An exact formula for every number of rows** ([Bothways](Bothways.lean) `pair_det`, [Lumped](Lumped.lean) `classical_turned`). For every $N\ge1$,
>
> $$D_N=D_N(w)\;D_N(1/w)\;\det\big(1+k\,G_NK_N\big),$$
>
> where $G_N$ and $K_N$ are matrices with only two rows, and $k$ is a number.

> **The limit is the rate of clocks** (`rate_limit`). Let $a$ and $b$ be the points in the unit disc at which $\alpha^2+s^2$ and $\beta^2+s^2$ are zero as functions of $e^{i\theta}$. The first two factors go to $e^{2F}$, where $F$ is the sum in the limit theorem for $w$ ([Halved](Halved.lean) `bow_energy`). The third one goes to a square, and together
>
> $$\lim_{N\to\infty}D_N=e^{2F}\left(\frac{(1+|a|^2)(1-|b|^2)}{1-|a|^2|b|^2}\right)^2=e^{2\gamma}.$$

> **The rate of clocks comes out of the quantum theory** ([Rated](Rated.lean) `determinant_sharp`, `clock_rate`). In every state with a definite geometry the determinants are sharp, for every order of the operators in their products. In the state with both polarizations the one with $2N$ rows multiplies the state by $D_N$ times the damping, up to a rest that gets small.

> **One spacetime with both polarizations** ([Regained](Regained.lean) `one_spacetime`). Ask the states for three things. How do they react to a damping? What is the least number that the operators for a length have on them, if one takes all trials with the same vector in the middle? To which numbers do the determinants go? A family of states can give only one answer: one energy $E$ and one set of functions $H$, $\chi$ and $\gamma$ away from the axis. The states with both polarizations do give one. The function $A$ follows from $H$ and $\chi$ up to a constant number, which only shifts $z$. The metric in four dimensions made of these functions has the Ricci tensor zero. On the axis $\gamma$ is zero, and far away it is $2E$.

So here a spacetime in which two polarizations act on each other comes out of a quantum state. The questions that find it are the same for every state, and none of them contains Einstein's equations.

## Quantum clocks in the geometry

So far "the rate of clocks" was a property of the metric, and no clock was there. Now put clocks in. A clock is a quantum system with finitely many energies $\varepsilon$. It rests at the distance $\rho$ from the axis. Its energy counts in the time that passes at its place. So in general relativity its state turns by $e^{-i\varepsilon s}$, where $s$ is the proper time, with $ds/d\tau=\sqrt{-g_{\tau\tau}}=e^{(H+\gamma)/2}$. In the quantum theory the rate $ds/d\tau$ has to be an operator of the geometry, and the clock moves by $\varepsilon$ times this operator. What the clock then does is a question to the theory.

**The operator.** It must not contain the answer. So it is built from the quantum metric alone, by one rule for all states. Take the determinant of averages of $M$ with $2N$ rows, which has the limit $e^{2\gamma}$, and one with $2N+1$ rows. The larger one has the limit $e^{H+2\gamma}$ ([Corner](Corner.lean) `corner_from`). Let $D$ and $D'$ be the operators, and let $e^{-E}$ be the damping by one unit. Then

$$R=B^\dagger B,\qquad B=|D'|^{1/4}\,|D|^{-1/8}\,|e^{-E}|^{-b(N+1)/2}$$

The last factor removes the dampings that stand between the operators in $D$ and $D'$. The powers of operators without bounds are taken so that large and small values are cut off at $\Lambda$ and $1/\Lambda$. $R$ is bounded, self-adjoint and never negative, for every $N$, $\Lambda$ and scale ([Clocks](Clocks.lean) `rate_self`, `rate_pos`).

**The states.** The theorems hold for all states that show a definite geometry in the sense of `Known` in [Clocks](Clocks.lean): the determinants are sharp and have the limits above. This is proved for the states with both polarizations, which have two numbers, and for the states with many waves of one kind ([Definite](Definite.lean) `turned_known`, `train_known`). These can have any finite number of pulses, each with its own strength, width and instant. So their spacetimes form a family with no bound on the number of parameters.

> **The operator has the rate of general relativity as its value** (`rate_sharp`, `pace_limit`, [Chosen](Chosen.lean) `rate_true`). For each scale of the wave one can take one $N$ and one $\Lambda$ so that $R$, applied to the state, multiplies it by $\sqrt{-g_{\tau\tau}}$, up to a rest that gets small when the scale grows. Here $g$ is the metric from above that solves Einstein's equations.

> **Quantum clocks show the proper time** ([Proper](Proper.lean) `clocks_show`, [Chosen](Chosen.lean) `clocks_turned`, `clocks_pulses`). Take any finite number of clocks at any places away from the axis, in any state together, also with entanglement between them. Let the geometry be in one of these states. Let everything move by the operators $\varepsilon_jR$ until the time $T$, in many small steps. At large scales the result is the same geometry as before, and next to it clocks of which each has moved by its own law for its own proper time $s_j(T)=\int_0^T\sqrt{-g_{\tau\tau}(\tau,\rho_j)}\,d\tau$. The clocks do not become entangled with the geometry.

So what two clocks show is related as in general relativity, and one can state this without $\tau$: what one shows is a function of what the other one shows (`compare`). How much do these relations say?

> **The clocks compared with each other fix the spacetime** ([Readings](Readings.lean) `pulses_fix`, `relations_fix`). Take two spacetimes with any number of pulses, and match the moments of the first one with moments of the second one in any way at all. If every clock at rest shows the same at the matched moments, the metric is the same at all events, and the match changes nothing. The same holds for two spacetimes with both polarizations.

The proof uses the two ends of space ([Readings](Readings.lean) `relations_same`). Far from the axis the rate is $e^E$ at all times, and this makes the match a change of the unit of time. On the axis the wave is gone after a long time, and this makes the unit the same. So the clocks give $h$, the height on the axis, for $T\ge0$. For the pulses $h$ is analytic, so it is known at all times, also before the clocks started. And $h$ gives $H$ and $\gamma$ at every event. So no time from outside is needed: the time $\tau$, the metric and the energy of the wave can be read from what the clocks show when one compares them.

### A superposition of spacetimes

The operator $R$ is the same for all states. So the law for the clocks also holds if the geometry is not in one of these states but in a superposition.

> **Different spacetimes belong to orthogonal states** ([Superposed](Superposed.lean) `apart`, `spacetimes_apart`). At large scales the overlap of two of these states goes to zero if some clock at rest tells their spacetimes apart. For any two different spacetimes of the two families there is such a clock (`told_pulses`, `told_turned`, and [Unlike](Unlike.lean) `told_kinds` for one of each family).

> **Time in a superposition of spacetimes** (`superposed`, `clocks_alone`, [Chosen](Chosen.lean) `superposed_true`). In each part of the superposition the clocks move by the proper times of that part. The clocks and the geometry are then entangled. The clocks alone are in a mixture, in which each spacetime has its probability and its own proper times.

> **There is a clock that shows no time** (`undecided`, [Chosen](Chosen.lean) `loses_pulses`, `loses_turned`, [Unlike](Unlike.lean) `loses_kinds`). Take two different spacetimes, from one of the families or one from each. There is a place $\rho$, a time $T$ and a clock with two energies such that the following holds. If the geometry is in the superposition with the probabilities $p$ and $1-p$, the part of the state of the clock that tells the time has the size $|2p-1|/2$. For $p=1$ and for $p=0$ this is $\tfrac12$, the most that a clock with two energies can have. For $p=\tfrac12$ it is zero.

One of the two can be empty space. So a clock in a superposition of a wave and no wave can lose its time in this way.

In this theory, then, time is a property of the state of the geometry. If the state gives one spacetime, a quantum clock shows its proper time. If it gives two, the clock has no time of its own until one also asks which spacetime it is in.

### A state without a time

Up to here the state of the clocks was given for each $T$, and $T$ is the time of the theory and no quantity that a clock shows. If time is only how clocks go together, one has to be able to leave $T$ out. This is done here in three steps.

**The clocks.** Each clock has $K$ energies with equal distances. Then it has a dial with $K$ marks and a hand that goes around once in the proper time $P$ ([Dials](Dials.lean)). A joint reading is one mark for each clock. What can be observed is how probable each joint reading is.

**First step: no record of the moment.** Take the state of the geometry and the clocks at a finite number of moments $T_i$, and form the superposition of all of them with amplitudes $w_i$. Nothing in it says which moment is which.

> **The joint readings lie on the curve of proper times** ([Untimed](Untimed.lean) `relations`). With as good as full probability the clocks show together $(s_1(T),s_2(T),\dots)$ for some $T\ge0$, up to an error $\delta$ that one can choose. Here $s_j$ is the proper time in the metric that solves Einstein's equations. The readings for the moment $T_i$ have the probability $|w_i|^2$, if they are more than $2\delta$ away from those of the other moments.

> **Two clocks are enough** (`two_clocks`, `tells_turned`, `tells_pulses`, [Unlike](Unlike.lean) `tells_kinds`). Take any two different spacetimes of the two families. There are two places and a joint reading of two clocks there that occurs in the first spacetime and never in the second one, not even nearly.

This does not need the same moments in both, and it does not need to know them.

**Second step: a law without a time, and a state that it leaves unchanged.** The operators $R$ at a later time are the operators at the start, carried along by the motion of the waves ([Covariant](Covariant.lean) `rate_carried`). So one can let the waves move and use the operators at the start only. Then the law is one unitary map $D$ for the geometry and all clocks. It is the same map in each step, and no time occurs in it ([Stationary](Stationary.lean) `steps_walk`, `law_evolve`). Let $\Psi_0$ be a state of the geometry with all hands at the start, and

$$\Psi=\frac{1}{\sqrt{q+1}}\sum_{i=0}^{q}D^i\,\Psi_0 .$$

> **A state that does not change, and clocks that show the time of general relativity** ([Stationary](Stationary.lean) `timeless`, `timeless_turned`, `timeless_pulses`). For every $q$ the state obeys $\|D\Psi-\Psi\|\le 2/\sqrt{q+1}$. At large scales its length is as near to one as one likes, and the joint readings of its clocks lie on the curve $s_j(T)=\int_0^T\sqrt{-g_{\tau\tau}(\tau,\rho_j)}\,d\tau$ with a probability as near to one as one likes. The metric $g$ has the Ricci tensor zero.

> **Two unchanging states of the same law** (`differ_turned`, `differ_pulses`, [Unlike](Unlike.lean) `differ_kinds`). Take any two different spacetimes of the two families. There are two places such that one map $D$ leaves both states unchanged in the sense above, and a joint reading of the two clocks has the probability $1/(q+1)$ in the first state, as each of its moments has, and as good as zero in the second one.

So the difference between the two spacetimes is in how the clocks go together, in states in which nothing moves.

**Third step: one total energy.** The law $D$ is a product of small steps, and $\Psi$ holds a finite number of moments. Both can be avoided. Let $c$ be the scale of the waves, and count the time in units of $c$. Then the total energy is

$$E_{\rm tot}=c\,E+\sum_j\varepsilon_j\,R(\rho_j).$$

Here $E$ is the energy of the waves, $\varepsilon_j$ the energy of the clock $j$, and $R(\rho_j)$ the operator for the rate at its place. Values of $R$ above a high bound $Q$ are replaced by $Q$. This sum drives one motion of the whole that runs on for all times without steps ([Joined](Joined.lean) `join`, `join_energy`, [Total](Total.lean) `whole_energy`). In this motion the clocks show the proper times (`whole_near`).

> **Nothing changes, and the clocks show the time of general relativity** ([Total](Total.lean) `rests_all`). Take any finite number of spacetimes of the two families, any finite number of clocks at rest, and any finite number of further places $\sigma_i$. Choose errors $\kappa,\eta,\delta>0$ and a length $\tau$. Then there is one operator $E_{\rm tot}$ for all these spacetimes, and for each of them a state $\Phi$ of length one with the following properties.
>
> 1. **The total energy has a sharp value.** There is a number $e$ with $\|E_{\rm tot}\Phi-e\,\Phi\|\le\kappa$. So after any time $s$ the state is the same as before up to a phase, with an error of at most $\kappa s$.
> 2. **The clocks show one and the same moment.** Each joint reading $d$ belongs to a moment $T(d)\ge0$. With a probability of at least $1-\eta$ every clock $j$ shows the proper time $\int_0^{T(d)}\sqrt{-g_{\tau\tau}(\tau,\rho_j)}\,d\tau$, up to $\delta$.
> 3. **No moment is special.** The probability that $T(d)$ lies in a given stretch of the length $2\tau$ is at most $\eta$, whichever stretch it is.
> 4. **The geometry is that of the moment that the clocks show.** Let $\Phi_d$ be the part of $\Phi$ with the reading $d$. Then $\sum_d\|R(\sigma_i)\Phi_d-\sqrt{-g_{\tau\tau}(T(d),\sigma_i)}\,\Phi_d\|^2\le\eta$ at every further place $\sigma_i$.
>
> The metric $g$ is the one of the spacetime, and its Ricci tensor is zero.

> **The clocks tell which spacetime it is** ([Resting](Resting.lean) `rests_apart`). Let the spacetimes be different. Then for any errors there are finitely many places for clocks such that the following holds as well. In the state for one spacetime the joint reading is that of a moment of this spacetime, and of no moment of any of the others, with a probability of at least $1-\eta$. Two readings count as the same if they differ by at most $\delta$ on every clock.

So the whole history of a curved spacetime is in one state without a time, and one finds it by asking the clocks. One operator has such a state for each of many spacetimes, and which one it is can also be found by asking the clocks. No one has to say when they are read.

That finitely many clocks are enough comes from general relativity ([Distinct](Distinct.lean) `finite_meets`, `enough`). Compare the moments of two spacetimes by what all clocks at rest show. The clocks far away fix the ratio of two matched moments. If all clocks agreed at infinitely many moments of a finite time, the watches on the axis would have the same rate at all moments, because this rate is an analytic function of the time. And the rate on the axis fixes the spacetime (`ridge_fix`).

Two general facts are behind the state itself, and neither is about gravity. Every long history contains states in which nothing changes. If a question has a small answer at most moments of the history, there is such a state in which it has a small answer as well ([Stilled](Stilled.lean) `still_part`). To see this, one splits the history into its tones ([Sifted](Sifted.lean) `sift`). And in such a state no moment can be special, because the motion moves the hands on while the state stays the same ([Impartial](Impartial.lean) `impartial`).

In the usual way to a quantum theory of gravity the law of motion turns into an equation of the form $(E_{\rm tot}-e)\Phi=0$ with $e=0$, the equation of Wheeler and DeWitt. That no time occurs in it is known as the problem of time. The states here obey an equation of this form up to the error $\kappa$, and the time is found in them. The form of their total energy was put in by hand, and so was its value $e$. The next section takes both from Einstein's equation.

The idea of time in a state that does not change is from Page and Wootters. What is added here is that the geometry is part of the quantum state, that the clocks are driven by it, and that the relations between them are those of a solution of Einstein's equations.

That a spacetime of one family is never one of the other ([Unlike](Unlike.lean) `kinds`) follows from the metric on the axis. Its logarithm has a derivative with double poles for the pulses and with simple poles for the states with both polarizations.

### Clocks that bend the spacetime

Up to here the clocks had no weight. But a clock has energy, and energy bends spacetime. So a clock changes the time that it is there to show, and also the time that the other clocks show. One could fear that no common time is left then. This section finds out what is left. The part of the full angle that a clock takes out of the space around the axis is $4G$ times its energy for each unit of length of the axis. All weights below are counted in this way, so that the weight one would take the full angle.

**General relativity first.** Let any clocks rest around the axis, at any distances and with any weights $m_j$, while waves with one polarization pass them. Einstein's equations with this matter are worked out from the definition of the curvature ([Lapse](Lapse.lean)). Let $r_j$ be the rate of the clock $j$, let $E$ be the energy of the waves, and let $u$ be the part of the full angle that is left outside of all clocks and waves. The time is counted there. In Lean the weights are spread smoothly over the distances, and the sums are integrals.

> **The total energy is linear in the weights** ([Burden](Burden.lean) `light_falls`, `total`). A flash of light that goes outwards gets slower at each clock by the weight of the clock times its rate, and nowhere else. Therefore
>
> $$u=e^{-E}-\sum_j m_j\,r_j .$$
>
> This holds for clocks of any weight, not only for light ones.

> **There is a highest weight** (`limit`): $\sum_jm_jr_j<e^{-E}$. The clocks can never take all of the angle that the waves leave.

> **A law for what the clocks show** (`shown`). Let the clock $j$ show the time $s_j$ while the time $T$ passes outside. Let $F$ be the area that a piece of the axis of the length one sweeps meanwhile. Then $F-\sum_jm_js_j=u\,T$, whatever the waves do in between.

**A smallest step of time.** In the quantum theory the angle that is left becomes an operator. For clocks on the axis with the weight $a$ and at the distances $\rho_j$ with the weights $\varepsilon_j$ it is

$$U=e^{-E/2}\Big(1-a-\sum_j\varepsilon_jR(\rho_j)\Big)e^{-E/2}.$$

The factor $e^{-E}$ is split into two halves to make $U$ symmetric. The total energy is $1-U$ in units of $1/4G$, and it drives the waves and all clocks together. All values of $U$ lie between zero and one, if the clocks leave room (`left_part`). Therefore nothing can change fast.

> **The smallest step** ([Smallest](Smallest.lean) `finest`, `counted`, `reached`). Take any state of the waves and the clocks. If two moments can be told apart with certainty, by any measurement on the whole, they are at least $\pi$ apart in units of $4G\hbar$. If $n+1$ moments in a row can be told apart in this way, each from the next one, at least the time $n\pi$ has passed. A clock on the axis in empty space reaches this limit if it has the two weights zero and one.

For one metre of the axis the step is about $10^{-77}$ seconds. For a longer piece it is shorter. That an energy with an upper limit gives such a step is known, also for waves with one polarization and without clocks. What is added here is that clocks with weight do not break the limit.

**One wave stops a clock.** Put a clock with two weights on the axis, and let $\Delta$ be their difference. Each weight makes a space of its own, and the waves move differently in the two.

> **In a sharp geometry the clock runs as it should** ([Weighing](Weighing.lean) `runs`). For the states above, which show a definite spacetime, the clock shows the time $e^{-E}T$, whatever it weighs. It does not become entangled with the waves.

> **With a single quantum of a wave it stops** (`stops`, `lasts`). Let the wave have the width $\xi=(k+3)/2$ in time, with $k=0,1,2,\dots$ The part of the state of the clock that tells the time has at most the size $\tfrac12$. After the time $T$ its size is at most $2\xi/(T|\Delta|)$, and at least $\tfrac12\big(1-(T\Delta/2\xi)^2\big)$. So the clock runs for about the time $2\xi/|\Delta|$ and then stops.

The wave finds out which of its two weights the clock has. This is computed for all weights, without an expansion in $G$. For a light clock the time is long, because $\Delta$ is small. In a sharp geometry there is no such limit: `runs` holds for any time $T$, if the scale of the waves is large enough.

**The whole without a time, with weights.** Now take the state in which nothing changes again. Let the rest masses on the axis leave the part $q$ of the full angle. The space near the axis is then a cone. In the metric $\gamma$ becomes $\gamma-2\log q$, and everything else stays.

> **The bent metric** ([Coned](Coned.lean) `bent_empty`, `near_axis`, `far_away`, `pace_is`). It solves Einstein's equations for empty space away from the axis, for the spacetimes of both families. The part $q$ of the angle is left near the axis, and the part $q\,e^{-E}$ far away. Every clock runs faster by the factor $1/q$ against the time $\tau$ of the wave.

The factor is the same for all clocks. So the clocks compared with each other do not show the rest mass. It shows in the angle, and in how much time passes on the clocks while the wave goes by.

The total energy of the whole is given by the part $u$ of the angle that is left in the end, outside of everything. Let $\nu$ be the weight of the rest masses far away. The clocks have energies above their rest masses. Let $c$ be the scale of the waves, let $A/c$ be what these energies take near the axis, and $f/c$ what they take far away. Then Einstein's equation for the whole is

$$e^{-E}\Big(q-\frac Ac\Big)=u+\nu+\frac fc,\qquad A=\sum_{\rm axis}\varepsilon_j+\sum_{\rm at\ \rho_j}\varepsilon_jR(\rho_j).$$

The energy of the waves, the rates and the energies of the clocks are operators in it. The equation is used in the form that says the same with logarithms:

$$c\,\Big(E-\log\big(q-\tfrac Ac\big)+\log\big(u+\nu+\tfrac fc\big)\Big)\Phi=0 .$$

The left side drives a motion ([Loaded](Loaded.lean) `law`, `law_energy`). A state solves the equation if this motion leaves it as it is.

> **Clocks that bend space, in a whole without a time** ([Coned](Coned.lean) `bends`, [Borne](Borne.lean) `borne`). Take any finite number of spacetimes of the two families, each with a rest mass on the axis that leaves a part $q$ of the angle. Let $u$ be given, less than $q\,e^{-E}$ for each of them. Put any finite number of clocks on the axis, at distances from it and far away, at least one. Choose errors $\kappa,\eta,\delta>0$ and a length $\tau$. Then there are clocks and a scale such that for each of the spacetimes there is a rest mass far away with $|\nu-(q\,e^{-E}-u)|\le\eta$ and a state $\Phi$ of length one with the following properties.
>
> 1. **Einstein's equation for the whole holds.** The motion above changes $\Phi$ by at most $\kappa s$ after any $s$. There is no phase and no free number any more.
> 2. **The clocks show one and the same moment of the bent spacetime.** With a probability of at least $1-\eta$ all clocks show their times for one moment $T(d)$, up to $\delta$. At a distance this is the proper time of the bent metric. On the axis the rate is $1/q$, and far away it is $e^{E}/q$.
> 3. **No moment is special.** This is as in the section before.
> 4. **The geometry is that of the moment that the clocks show.** At any finite number of further places the rate of time is $\sqrt{-g_{\tau\tau}}$ of the bent metric at the moment $T(d)$, in the same sense as before.

What does this add? In the section before, the form of the total energy was written down, and its value came out as some number $e$. Now the form is that of Einstein's equation for the waves, the rest masses and the clocks, and its value is given in advance. The rest masses may be large. They bend the space, and the clocks run as this bent space tells them to. The number $e$ is gone. It is taken up by the rest mass far away, and this rest mass is, up to a small error, the one that Einstein's equation asks for.

To see that the rest mass comes out right, one uses that the equation itself fixes $e^{-E}$ in every state that solves it ([Borne](Borne.lean) `value`). The state also has this factor sharp, because the history has it. So the two numbers have to agree (`balanced`).

### Heavy clocks between the waves

In `bends` the large weights are on the axis or far away. A weight on the axis changes the rates of all clocks by the same factor, so the clocks compared with each other do not show it. This section puts heavy clocks between the waves, at any distances from $\rho$ on outwards. There a clock slows the light and the waves that pass it, and it changes the rates of the clocks further inside. The waves act back on all of them. The quantum theory of Korotkin and Samtleben has no matter in this region. So a quantum theory with matter is set up here, for waves with one polarization.

**The law.** The waves are inside a mirror at the distance $R$. Let $\psi$ be the height of the wave, zero at the mirror, and $p$ its speed divided by the speed of light $L$. Let $e(r)$ be the density of the weights. Then

$$G(r)=\int_r^R x\,(p^2+\psi'^2)\,dx,\qquad \text{rate}(r)=e^{-G-\psi},\qquad L(0)=e^{-G(0)},\qquad L'=-e\cdot\text{rate},$$

$$\dot\psi=Lp,\qquad r\,\dot p=(r\,L\,\psi')'+\tfrac12\,e\cdot\text{rate}.$$

> **This is general relativity for clocks at rest** ([Shells](Shells.lean) `obeys`, `given`). Let the clocks be held by a stress that is the same around the axis and along it, with no pressure outwards. Then Einstein's equations hold exactly if this law holds. The equation for the flow of energy follows, if the axis stays whole (`silent`).

**The quantum theory.** The space is cut into $n$ rings, with a wave and a weight on each. The energy of the whole is $-L(R)$ times the square of a scale $s$. A classical quantity becomes an operator by a fixed recipe ([Portrait](Portrait.lean), [Answers](Answers.lean)): a quantum state is a function of the classical states, the operator multiplies it by the quantity and goes back to the nearest quantum state. What is positive for all classical states stays positive. The energy is bounded on the rings, also for strong waves, because the rates fall off fast there ([Rings](Rings.lean) `slow_tame`).

> **A weight counts like the energy of a dial** ([Ringed](Ringed.lean) `light_parts`). In the total energy each weight is multiplied by the operator of the rate at its place. The energies of the dials enter in the same way.

> **A quantum state follows the solution** ([Weighty](Weighty.lean) `sails`). Take any regular solution with waves and heavy clocks, any time and any error. With enough rings and a large scale there is a quantum state in which the rates at all distances from $\rho$ to $R$, and the speed of light at the mirror, have the values of the solution until this time.

The proof has two parts. For the quantum state, the mean square distance to a classical path obeys the same inequality as for a classical motion, with no small rest ([Followed](Followed.lean)). And two classical motions with the same clocks go apart at most at a rate that does not depend on the number of rings ([Sturdy](Sturdy.lean) `sturdy`).

> **A state without a time, for any quantum system with sharp rates** ([Restful](Restful.lean) `timeless`, `founded`). Suppose that a quantum system has a history in which the rates of some clocks are sharp. Then the system and the clocks together have a state with a given total energy in which practically nothing changes. In it the clocks show their times for one common moment, and no moment is special. The errors depend on the rates and the clocks only, not on the system.

This no longer needs any property of gravitational waves. Together with `sails` it gives the result.

> **Time from heavy clocks between the waves** ([Weighty](Weighty.lean) `weighty`). For each regular solution as above, any finite number of clocks at distances from $\rho$ to $R$ and any errors there is a state $\Phi$ of the waves and the clocks with these properties. The total energy is zero up to $\kappa$, with a rest mass outside that is within $\eta$ of the value from Einstein's equation, and the motion that it drives changes $\Phi$ by at most $\kappa|t|$ after any $t$. The clocks show their proper times in the solution for one common moment, up to $\delta$ and with a probability of at least $1-\eta$. No moment is special. The rates at further places are those of this moment.

**From any start.** `weighty` takes a regular solution as given. For a fixed number of rings no solution has to be assumed.

> **The rings move forever** ([Forever](Forever.lean) `rolls`, `light_same`, `no_halt`). Whatever the waves are at the start and however heavy the clocks are, there is a motion for all times. The speed of light at the mirror does not change. If it is positive, then on each ring light is at all times at least this fast, and the energy of the waves stays below a fixed bound.

> **Time from any start** ([Roused](Roused.lean) `roused`). If the speed of light at the mirror is positive at the start, the statement of `weighty` holds on these rings, with the clocks showing their times in this motion. Without waves at the start the condition is that the weights add up to less than one (`flat_start`). The waves are then set in motion by the clocks alone (`stirs`).

**How the weight changes what another clock shows.** One family of solutions is known in closed form. Everything is at rest in it, and one number $\mu\ge0$ sets the weight of the clocks. With $s(x)=\mu\max(0,x-\rho)^3$ and $a=s/x$ the metric is given by $\psi'=-a/2$ and $L=L(0)/(1+s)$.

> **It solves Einstein's equations, with ordinary matter** ([Standing](Standing.lean) `solves`, `ordinary`). The density is not negative, there is no pressure outwards, and the stress is not larger than the density as long as $s\le\tfrac65$.

> **The ratio of two clocks** (`ratio`, `heavier`). For clocks at the distances $x<y$
>
> $$\frac{\text{rate}(x)}{\text{rate}(y)}=\exp\Big(-\int_x^y\Big(\frac a2+\frac{z\,a^2}4\Big)dz\Big).$$
>
> Without weight the ratio is one. It falls strictly when the weight $\mu$ grows, for any $y>\rho$.

> **The clocks show it although nothing happens** ([Told](Told.lean) `felt`). There is a quantum state as in `weighty` in which the reading of the inner clock is this ratio times the reading of the outer one, up to $2\delta$ and with a probability of at least $1-\eta$. The outer clock alone shows no special reading: each stretch of readings of a given length has a probability of at most $\eta$.

So here the weight of the clocks can be read from the clocks. What one of them shows, compared with another, depends on how heavy the clocks between them are. And it is found in a state in which nothing changes.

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

The same holds for the events. In this theory a sharp instant of $\tau$ has a meaning, and "the geometry at this distance and this instant" has none. It gets one behind a haze in time that has no ends. So time comes first here, and the events come out of it only roughly. The roughness is far too small to be seen, about $10^{-78}$ seconds for one metre of the axis. At larger scales the events of flat spacetime come out of empty space as sharply as one likes. The same is true on the axis for a curved spacetime, if there are many waves. So here a spacetime with a changing geometry is what many quantum waves look like from far away. The time in it is the same $\tau$ that the questions tell.

The geometry also cannot be cut into a past and a future in this way. No sum of products of the geometry up to now is an observable, and none of the geometry during one day. For waves that do not act on each other there are such observables. So time orders the questions, but what these observables say about the geometry belongs to all of time.

**With clocks in the geometry, their time comes out as well.** The time on a clock is the proper time of the spacetime that the state of the geometry gives. The clocks alone fix this spacetime. And where the state gives no single spacetime, there is no single time on the clock either.

**The time parameter can be left out.** The state $\Phi$ above has a sharp total energy, up to an error that one can make as small as one likes, and so nothing changes in it. All that is left is how the clocks and the geometry go together. And this is what general relativity says about proper times, for a spacetime that solves Einstein's equations. This is as near as this study has come to the claim that time comes from quantum clocks: what is there is one unchanging quantum state of a geometry and of clocks, and time is how the clocks go together with each other and with the geometry. It is proved for two families of spacetimes with one symmetry.

**It also holds for clocks that bend the spacetime.** One could object that light clocks only read a time that is there without them. With `bends` this objection gets weaker, because the clocks belong to what makes the geometry. The equation that the state obeys is Einstein's equation for the waves and the clocks together, and no time occurs in it. The clocks show the proper times of the spacetime that all of them make. General relativity itself is still an input, through the rules of the quantum theory and through this equation. It was not derived from clocks.

**It holds for heavy clocks between the waves as well.** There the weight of the clocks changes how they run compared with each other, and not only all of them together. The state in which nothing changes still has one common moment for all of them. What they show is what general relativity says for clocks of this weight. This part needs very little about gravity: any quantum system with sharp rates has such a state (`timeless`). What gravity adds is which rates the clocks have.

**And time from clocks has limits.** There is a smallest step between moments that can be told apart, and a clock with weight stops next to a single quantum of a wave. Where many waves together make a sharp geometry, the clocks run on.

## Limits

- **The symmetry is put in before the quantum theory.** Waves without symmetry are open.
- **The rules are an input.** They belong to Korotkin and Samtleben. That their classical limit is general relativity is their result. The script [check.py](check.py) tests it to first order. Other quantum theories with the same classical limit are not excluded.
- **Which recipes.** The theorems hold for sums of products of $M$ with weights that can be integrated. For weak waves the geometry at an event has this form. For strong ones it depends on $M$ between $\tau-\rho$ and $\tau+\rho$ in a more complicated way. That each order of an expansion in the strength of the waves has weights of this kind is not shown here. A sum with infinitely many terms is covered only if the weights fall fast enough. Functions of $M$ that are no such sums, for example a logarithm, are not covered. The rate operator $R$ is such a function. Its value at large scales is proved, but not whether it belongs to a stretch of time. Whether one of them belongs to a stretch of time is open.
- **States from empty space.** For products at several instants the positive results behind a haze are about what the recipe and its adjoint make out of empty space. That there is an operator on many states is proved for averages of $M$ only.
- **Which curved spacetimes.** Most theorems are about waves of the kind $T_+^{11}$. They give a spacetime with one polarization, in which $M^{11}$ is at least one. For states with a twist at large scales the geometry is sharp and known in closed form for one family with two parameters. Which other geometries can be reached is open.
- **Which quantities are sharp in it.** This is proved for products whose entries stand between fixed dampings, with any weights that can be integrated, and for averages of $M^{11}$ and $M^{12}$ without damping and with smooth weights. Products without a damping between the entries are open.
- **The limits.** The rate of clocks needs more and more rows, and its value is right only in the limit of large scales. `rate_true` and the theorems in [Chosen](Chosen.lean) have one limit only: the number of rows, the bound and the number of steps are chosen as functions of the scale. This choice may depend on the state, the places of the clocks and the time. That one choice works for all states is not shown.
- **Test clocks.** This is about the sections before the one on clocks that bend the spacetime. The clocks rest at fixed places away from the axis. They have finitely many energies, and these are small in the same measure as the scale is large, so that a clock turns a finite number of times while the wave goes by. The energy of the clocks does not bend the spacetime. That a clock is driven by its energy times the rate is an input from general relativity. That the rate is this operator, and what the clock does then, is proved. In `bends` the same form follows at large scales from Einstein's equation for the whole ([Loaded](Loaded.lean) `held_near`).
- **Where the weight may be.** `total`, `limit` and `shown` hold without quantum theory, for clocks of any weight at any distances, and for one polarization. In `bends` the large rest masses are on the axis and far away only. The clocks at distances in between have energies that are small against the waves. The energies above the rest masses, by which a clock on the axis or far away tells the time, are small in the same sense. Heavy clocks in between are the subject of `weighty` and `roused`.
- **Heavy clocks between the waves.** These theorems have one polarization, a mirror at a finite distance, and no weight nearer to the axis than $\rho$. The clocks stay at their places. The quantum theory has a finite number of rings, and the limits are taken one after the other: first the marks on the dials, then the rings, then the scale. That there is a quantum theory with infinitely many rings is not shown. The recipe for the operators is a choice, and it is not shown that without matter this theory agrees with the one of Korotkin and Samtleben. The energies by which the clocks tell the time are small against the waves. So the weight is a given number and not itself uncertain. What an uncertain weight does to the common time is answered in general, without the waves, in [When does a crowd of quantum clocks have a time?](../accord/README.md)
- **Which solutions there are.** `weighty` holds for each regular solution, but that regular solutions with moving waves and heavy clocks exist for all times is not proved. It is proved for the family at rest, and for any finite number of rings (`rolls`). In `roused` the number of rings is fixed, and the errors are not uniform in it.
- **What holds the clocks.** They rest because a stress around the axis holds them. They do not press outwards. For the heavy clocks between the waves a stress of the same size along the axis is needed too. In the family at rest it stays below the density for a moderate weight. For the other solutions this is not shown. A rest mass on the axis pulls along the axis as strongly as it weighs, like a cosmic string. The time that belongs to such a clock is the area that a piece of the axis of the length one sweeps, not the proper time of a point. The same holds for a clock far away.
- **The order of the operators.** Einstein's equation for the whole has products of operators, and general relativity does not say in which order they stand. For the smallest step the factor $e^{-E}$ is split into two halves. For the whole without a time the equation is written with logarithms. For numbers the two say the same. That they agree at large scales for the operators is not proved.
- **The smallest step.** It is $\pi$ in units of $4G\hbar$ for a unit of length of the axis, and it gets shorter if a longer piece of the axis is taken together. So it is not a smallest time for a clock at a point. The statement is about certainty. Moments that are closer can still be told apart with some probability.
- **The wave that stops a clock.** `stops` and `lasts` are for one quantum with a width of $\tfrac32,2,\tfrac52,\dots$ and a clock on the axis. For other states with few quanta it is open.
- **The same time in two spacetimes.** In the superposition of two spacetimes in `superposed` and `undecided` both parts move until the same $T$. The theory has this $T$ in common for all its states. `relations_same` shows that no other match of the moments would make all clocks agree. In [Untimed](Untimed.lean) and [Stationary](Stationary.lean) no $T$ is given.
- **How far the state without a time goes.** In [Stationary](Stationary.lean) it is unchanged up to $2/\sqrt{q+1}$, and its moments are a finite number, $h$ apart. In [Total](Total.lean) the total energy is sharp up to $\kappa$, and all moments of a long history are there. In both cases the history is finite, and the hands go around less than once in it. A state on which the total energy is exactly a number would have no finite length, as with Page and Wootters.
- **The total energy depends on the errors.** This holds for `rests_all` and for `bends`. The numbers $Q$, $K$, $N$, $\Lambda$ and the scale $c$ are chosen after $\kappa$, $\eta$, $\delta$ and $\tau$. So there is one total energy for any finite number of spacetimes, but not one for all errors. The bound $Q$ is above all rates that occur in the history.
- **The value of the total energy.** The number $e$ is not computed, and it may differ from one spacetime to the other. In general relativity the whole has the energy zero in this sense. For `rests_all` a constant can be added to the energy of the clocks, but not for each spacetime by itself. In `bends` the number is gone, and the rest mass far away takes its place. This rest mass can be different for each spacetime. It is within $\eta$ of the one that Einstein's equation gives, and it is not exactly this one.
- **The state is built from the motion.** $\Psi$ and $\Phi$ are made from the motion that starts at $\Psi_0$. Which other unchanging states there are, and what their clocks show, is open. The number of clocks in `rests_apart` depends on the errors. For the law $D$ two clocks are enough.
- **What is asked about the geometry.** In [Total](Total.lean) it is the rate at any finite number of places. The other parts of the geometry are not in the theorem.
- **Which clocks lose their time.** `undecided` gives one place, time and energy for each pair of spacetimes. Other clocks may keep a part of their time.
- **What the clocks can tell.** `pulses_fix` compares two spacetimes with pulses, `relations_fix` two with both polarizations, and `no_match` one of each family. A spacetime and its mirror image have the same clocks at rest. In the family with both polarizations only one of the two occurs.
- **The number one half belongs to this haze.** Behind a haze with the form of a bell curve every width works. The price is a spread that grows like the exponential of $1/(4\varepsilon^2)$ for thin ones. What does not depend on the form is that sharp ends never work. For recipes with more than one instant the case $\varepsilon=\tfrac12$ is not decided.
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
| Peraza, Paternain and Reisenberger 2020, [arXiv:1906.04856](https://arxiv.org/abs/1906.04856) | The symmetry of the quantum theory. "[I]t has not yet been demonstrated that the inner product is positive definite on the proposed representation space." If it is, and if $M$ is symmetric, then $M$ is real and no length is negative. Without quantum theory, $M$ on the stretch from $\tau-\rho$ to $\tau+\rho$ fixes the geometry at the event. For the quantum theory they assume, "somewhat arbitrarily", that $M$ can be averaged with all smooth weights that fall off fast. | **The nearest work for `shape_real`.** Here both conditions are proved, and lengths are strictly positive. `real_average` shows that the assumption about the averages does not hold in this theory, because a smooth weight may vanish outside of a stretch of time. Large parts were read. |
| Fuchs and Reisenberger 2017, [arXiv:1704.06992](https://arxiv.org/abs/1704.06992) | The same remark: a representation was proposed, "but unitarity was not demonstrated". | Parts were read. |
| Niedermaier and Samtleben 2000, [arXiv:hep-th/9912111](https://arxiv.org/abs/hep-th/9912111) | A conjecture for matrix elements in a related theory. | Parts were read. |
| Runov 2021, [arXiv:2010.09967](https://arxiv.org/abs/2010.09967) | Determinants of these operators. | Parts were read. |
| Ashtekar and Pierri 1996, [arXiv:gr-qc/9606085](https://arxiv.org/abs/gr-qc/9606085) | The quantum theory for one polarization, with the energy between $0$ and $1/4G$. | **`Deficit` extends this to both.** The unit is from there. Parts were read. |
| Weber and Wheeler 1957, [Rev. Mod. Phys. 29, 509](https://doi.org/10.1103/RevModPhys.29.509) | The pulse as a solution of Einstein's equations. | **The spacetime that comes out in `pulse`.** The form on the axis was worked out here and not read there. |
| Angulo and Mena Marugán 2000, [Consensus](https://consensus.app/papers/details/w:eba1b8c7-a2b7-4b6e-96b4-efa681d3fdec/?utm_source=claude_desktop) | One polarization, with states of a free field that are as near to a wave without quantum theory as possible. On the axis the mean of the metric is the classical one. The relative spread is the same in all of these states. It is large if the field is cut off at the natural scale, and small only if the cut is far below. | **The nearest work for `pulse`.** Here both polarizations are there and act on each other, and the field is not free. The spread goes to zero at large scales, in agreement with the case of one polarization. Read up to the summary. |
| Ashtekar and Varadarajan 1994, [Consensus](https://consensus.app/papers/details/w:c899eba9-5b98-49ad-a809-2982d9c0431e/?utm_source=claude_desktop) | Without quantum theory: the energy is not negative, zero only in flat space, and has a limit. | The same statement as in `Deficit`, without quantum theory. Known from the abstract. |
| Barbero, Mena Marugán and Villaseñor 2004, [Consensus](https://consensus.app/papers/details/w:28acd53c-2c6a-4219-a24d-e84dd0a97243/?utm_source=claude_desktop) | The case with both polarizations as an expansion in weak waves. It cannot be made finite in the usual sense. | The theory here does not use such an expansion. Known from the abstract. |
| Barbero, Mena Marugán and Villaseñor 2003, [Consensus](https://consensus.app/papers/details/w:dda81807-34b4-45c7-beb8-96ea7e2251a4/?utm_source=claude_desktop), and 2004, [Consensus](https://consensus.app/papers/details/w:307be58d-d578-40f6-8214-c62c276344e7/?utm_source=claude_desktop) | Light in the case with one polarization: the cone is smeared near the scale of $G\hbar$ and comes back at large distances. | **The nearest work for `Glow`.** Here both polarizations are there, and the geometry is seen behind a haze. Known from the abstracts. |
| Fainberg and Soloviev 1992, [Consensus](https://consensus.app/papers/details/w:c43c4d0a-b1fe-408c-ab4c-e44724f5d0de/?utm_source=claude_desktop); Brüning and Nagamachi 2004, [Consensus](https://consensus.app/papers/details/w:3fab1acd-d414-4b6a-b213-946bb5df03b6/?utm_source=claude_desktop); Soloviev 2009, [Consensus](https://consensus.app/papers/details/w:f8122c3d-f218-41c3-a77c-a19d5e0863a4/?utm_source=claude_desktop) | Quantum fields whose fluctuations grow exponentially with the energy, so that they cannot be averaged over regions with ends, and a smallest length. | The general kind of theory to which $M$ belongs. That this theory of gravity is one of them was not found there. Known from the abstracts. |
| Cafasso and Wu 2015, [Consensus](https://consensus.app/papers/details/w:3cb0f86b-9c94-4079-8963-16c5eedd28de/?utm_source=claude_desktop) | For many equations of this kind a certain function, the tau function, is the limit of determinants of averages on a circle. | The function $e^{2\gamma}$ is of this kind. That its determinants are sharp in the quantum theory of gravity was not found there. Known from the abstract. |
| Câmara and Lopes Cardoso 2026, [Consensus](https://consensus.app/papers/details/w:6ab39caf-44a3-4b77-8faf-ebe793067a43/?utm_source=claude_desktop) | A review: solutions of Einstein's equations with two symmetries from splitting a matrix on a circle. | The classical half of `least`. No quantum theory. Known from the abstract. |
| Smith and Ahmadi 2020, [Consensus](https://consensus.app/papers/details/w:237c6e33-eab5-4ed3-b5cf-9f1f9090f7cd/?utm_source=claude_desktop); Giacomini 2021, [Consensus](https://consensus.app/papers/details/w:ad037131-a3c8-44f6-8457-b6fb827d3a33/?utm_source=claude_desktop) | Quantum clocks that move in a given curved spacetime show the difference in time that general relativity predicts, one compared with the other. Clocks in a superposition of ways have a superposition of proper times. | **The nearest work for `clocks_show`.** There the spacetime is given. Here it comes from a state of a quantum theory of gravity, and the clocks rest. Known from the abstracts. |
| Page and Wootters 1983, [Phys. Rev. D 27, 2885](https://doi.org/10.1103/PhysRevD.27.2885); Höhn, Smith and Lock 2021, [arXiv:1912.00033](https://arxiv.org/abs/1912.00033); Kuypers and Rijavec 2025, [Consensus](https://consensus.app/papers/details/w:473e04c5-7a09-412c-9f27-e996470ab9ad/?utm_source=claude_desktop) | A universe in a state that does not change, in which time is the relation between a clock and the rest. Höhn, Smith and Lock show that three ways to say this agree. Kuypers and Rijavec let the clock be measured. | **The idea behind `timeless`, `rests_all` and `rests_apart` is theirs.** There the energies of the clock and of the rest are given, and the state is built from them. Here the clocks are driven by an operator of a quantum geometry, and their relations are those of a solution of Einstein's equations. Known from the abstracts. |
| Calcinari and Gielen 2025, [Consensus](https://consensus.app/papers/details/w:60cce2a4-8708-4adc-8e5d-023506195828/?utm_source=claude_desktop); Wei 2025, [Consensus](https://consensus.app/papers/details/w:65e7b321-726f-4cff-a1cf-aa3d247864ab/?utm_source=claude_desktop) (a preprint, not peer reviewed) | The same idea in quantum gravity. Calcinari and Gielen use it in a theory in which space is made of many quanta, with a matter field as the clock. Wei uses it in a simple model of a sum over geometries. | **The nearest work for `timeless` and `rests_all` in quantum gravity.** That several quantum clocks at different places show the proper times of a curved spacetime in such a state was not found there. Known from the abstracts. |
| Castro-Ruiz, Giacomini and Brukner 2017, [Consensus](https://consensus.app/papers/details/w:b21028a2-55c5-4d13-82f0-9602b43ef1ff/?utm_source=claude_desktop); Singh and Friedrich 2025, [Consensus](https://consensus.app/papers/details/w:78b8da9d-66eb-47ff-8028-1f487867710d/?utm_source=claude_desktop); Mattei and Castro-Ruiz 2025, [arXiv:2512.11407](https://arxiv.org/abs/2512.11407) (a preprint, not peer reviewed) | Quantum clocks that act on each other through their weight. In weak gravity a clock that is in more than one energy disturbs the clocks near it, and they become entangled. Singh and Friedrich get the time dilation of a weak field from systems that are coupled to one clock for all. Mattei and Castro-Ruiz look for limits of quantum reference systems for space and time. | **The nearest work for the section on clocks that bend the spacetime.** There gravity is weak, or the geometry is not a quantum field. Here the formulas hold for all weights, and the clocks act on quantum waves. A state without a time that solves Einstein's equation for waves and heavy clocks was not found there. Known from the abstracts. |
| Pikovski and others 2015, [Consensus](https://consensus.app/papers/details/w:04ec7aab-72ca-460c-ad2a-6dedb8e34cf7/?utm_source=claude_desktop) | Time dilation entangles the place of a body with its inner motion, so that a superposition of places is lost. | The same kind of effect as in `stops`. There the inner motion of the body finds out about its place, and here a quantum of a gravitational wave finds out about the energy of the clock. Known from the abstract. |
| Barbero, Mena Marugán and Villaseñor 2004, [Consensus](https://consensus.app/papers/details/w:633e737a-0657-40af-bf93-b049dccb5bfb/?utm_source=claude_desktop); Galán and Mena Marugán 2004, [Consensus](https://consensus.app/papers/details/w:f883131b-8363-4412-916c-279939f17cc2/?utm_source=claude_desktop) | A smallest uncertainty of time, because the energy has an upper limit. The first paper has it for waves with one polarization and without clocks. | **The nearest work for `finest`.** Here clocks with weight are there as well, and the waves have both polarizations. Known from the abstracts. |
| Sinha and Samuel 2014, [Consensus](https://consensus.app/papers/details/w:7a657a4b-87ac-443a-b423-d410173a6dd2/?utm_source=claude_desktop); Arderucio Costa and Sanchez Sanchez 2026, [Consensus](https://consensus.app/papers/details/w:a0c491a8-5e74-497b-a85c-127e5feef211/?utm_source=claude_desktop) | Limits for the accuracy and the mass of single clocks from quantum theory and gravity. | Limits of the same kind as `limit` and `finest`, from other arguments. Known from the abstracts. |
| Corichi and Rubalcava-García 2015, [Consensus](https://consensus.app/papers/details/w:b5dcba3b-5e21-4a66-a603-2051805281f0/?utm_source=claude_desktop); Lukeš and Krtouš 2026, [Consensus](https://consensus.app/papers/details/w:833a7e36-e417-46a5-94a2-5ce3e843b817/?utm_source=claude_desktop) (a preprint, not peer reviewed); Andrianov, Starodubtsev and Elmahalawy 2020, [Consensus](https://consensus.app/papers/details/w:42b6aee4-143d-4153-8e38-419238920c93/?utm_source=claude_desktop) | Gravity in two dimensions of space: the energy as a missing angle, with an upper limit, for point particles and for thin shells, partly with quantum theory. | The case without waves of `total` and `bent_empty`. That a mass makes a cone is known for a long time. Known from the abstracts. |
| De la Hamette and others 2023, [Consensus](https://consensus.app/papers/details/w:bbe29fc7-59b8-4b34-b519-490ab192fce3/?utm_source=claude_desktop); Foo and others 2026, [Consensus](https://consensus.app/papers/details/w:d1b30e4b-44b8-4526-84c5-6f2703f0cbab/?utm_source=claude_desktop) | Clocks near a mass in a superposition, where the parts of the superposition are known spacetimes. Foo and others show that a superposition of spacetimes that differ only by coordinates can be described on one spacetime, so that it need not be an effect of quantum gravity. | **The nearest work for `superposed`.** That clocks lose their coherence in a superposition of proper times is a known effect. Here the spacetimes and their orthogonality come out of a quantum theory of gravity. `pulses_fix` and `relations_fix` show that they differ by more than the choice of the time. Known from the abstracts. |
| Piran and Safier 1985, [Consensus](https://consensus.app/papers/details/w:096cda69-d4db-40c5-b6d7-b8d7fdd4c678/?utm_source=claude_desktop); Tomimatsu 1989, [Consensus](https://consensus.app/papers/details/w:6986db3a-ed7b-4094-a8e3-8382cd479e78/?utm_source=claude_desktop); Tomizawa and Mishima 2015, [Consensus](https://consensus.app/papers/details/w:511dd0f7-ffb8-42ca-87c6-37ceca695422/?utm_source=claude_desktop); Penna 2022, [Consensus](https://consensus.app/papers/details/w:05d9edb9-b87c-4b0e-96e1-00219ac873f1/?utm_source=claude_desktop) (a preprint, not peer reviewed) | Without quantum theory: waves around an axis with both polarizations turn each other's polarization, and there are exact solutions for pulses. Penna names an exact pulse that comes from the metric of a rotating black hole, and calls the quantum version of the scattering of such pulses a question for the future. | Exact spacetimes of the kind of `spacetime`. The one here has square roots in its metric on the axis. Whether it is among the known ones was not checked. Known from the abstracts, and for some from passages. |
| Smith and Ahmadi 2019, [Consensus](https://consensus.app/papers/details/w:4985faa7-1d71-43a7-a37f-2367f977988c/?utm_source=claude_desktop) | Time from a state in which nothing changes, for a clock that acts on the rest. One example is Newton's gravity between the clock and the rest, to first order. | **The nearest work for `weighty` on the side of the clocks.** Here the clocks act through general relativity with waves, for one symmetry and without an expansion in the weight. Known from the abstract. |
| Boudjerada 2026, [Consensus](https://consensus.app/papers/details/w:53575065-3897-410d-be7b-1e8b4ac2a64c/?utm_source=claude_desktop) (a preprint, not peer reviewed) | A finite model in which a register for the geometry sets the rates of clocks, in a state in which nothing changes. | The rates are put in there. Here they follow from the weights and the waves. Known from the abstract. |
| Bronnikov, Santos and Wang 2020, [Consensus](https://consensus.app/papers/details/w:e36fb108-b665-4a96-9f54-443f6f89e80b/?utm_source=claude_desktop); Fjällborg 2007, [Consensus](https://consensus.app/papers/details/w:faafe427-ed53-4707-9928-0603974a5e11/?utm_source=claude_desktop); Hamity, Cécere and Barraco 2009, [Consensus](https://consensus.app/papers/details/w:7350286d-fb1c-4c13-afbc-23c9e0eb09c5/?utm_source=claude_desktop) | Without quantum theory: a review of spacetimes with matter around an axis, solutions at rest with particles that move freely, and shells of particles that go around in both directions. | Matter around an axis that is held without pressure outwards is well studied. The family in [Standing](Standing.lean) was not found in these results, but it may be known. Known from the abstracts. |
| Golse and Paul 2017, [arXiv:1510.06681](https://arxiv.org/abs/1510.06681), and 2018, [arXiv:1707.04161](https://arxiv.org/abs/1707.04161) | Quantum states follow classical motions, with a distance between the two and errors that do not depend on the number of particles. | The method of [Followed](Followed.lean) and [Escort](Escort.lean) is of this kind. New here is only its use for this law. Known from the abstracts. |
| Hossenfelder 2013, [Consensus](https://consensus.app/papers/details/w:39762398-a4e1-42dd-9b6d-8e45762b3d7f/?utm_source=claude_desktop) | A review of smallest lengths in quantum gravity. | Most of them are put in or argued for. Here the width follows from the rules. Known from the abstract. |

The tools are standard: the products of tables of overlaps (Schur), and overlaps like those of Bose particles that act on each other at contact (Lieb and Liniger, and the quantum inverse scattering method). That the least average of an analytic function on a circle with a weight comes from splitting the weight is a theorem of Szegő, and Wiener and Masani have it for matrices. The limit of the determinants is his strong limit theorem, and Widom has it for matrices. For matrices whose entries are quotients of polynomials his limit can be computed in closed form, and the formula with two rows above is of this kind. No paper was found that proves that lengths are positive in this theory, or that no sum of products of its geometry belongs to a stretch of time. No priority is claimed.

## What Lean does not cover

- That the rules come from general relativity, and what $M$, $f$, $\chi$ and $\gamma$ are in it. The script [axis.py](axis.py) checks the formulas above for random waves, up to the fourth order around the axis.
- That the rule goes over into the classical one. [check.py](check.py) does this to first order.
- That $\gamma_\infty/2$ is the energy $E$ in every state. `Deficit` is about $1-e^{-rE}$ for any $r>0$. For the pulse at large scales `gamma_far` proves it, and for the state with both polarizations `tempo_far`.
- That the geometry at an event depends on $M$ between $\tau-\rho$ and $\tau+\rho$ only. This is a result about the classical theory (Peraza, Paternain and Reisenberger).
- That the weight $r$ gives the geometry at an event for weak waves. `Wavefield` shows that the averages obey the equation of waves and have the right values on the axis.
- That the symmetric operators in `Averages` have a self-adjoint form. Because they are positive, a theorem of Friedrichs gives one.
- For any metric on the axis with both polarizations: that it splits on the circle, and that the splitting is smooth. The first is a known theorem on positive matrices on a circle (Wiener and Masani). For the state `turned` both are proved. For another example [offaxis.py](offaxis.py) checks the equations.
- For any other metric on the axis with both polarizations: that the determinants go to $e^{2\gamma}$. For the state `turned` this is proved. Widom has a limit for all of them, as a determinant with infinitely many rows.
- That the angle that is left far away is the total energy in general relativity, for waves with both polarizations and matter. `total` proves the formula for one polarization. For both polarizations with a rest mass on the axis only it is `far_away`. For the whole with both polarizations and clocks the equation is an input.
- For heavy clocks between moving waves: that a regular solution exists for all times. `weighty` takes it as given. For a finite number of rings `rolls` proves it.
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
| [Slit.lean](Slit.lean), [Rungs.lean](Rungs.lean), [Crest.lean](Crest.lean), [Nothing.lean](Nothing.lean) | Recipes with the rate of the watch at any number of instants: around the line, waves in a row, products, and that nothing but empty space comes out. Four, fourteen, eighteen, sixteen. |
| [Handing.lean](Handing.lean), [Trains.lean](Trains.lean), [Presses.lean](Presses.lean) | How the metric passes a wave, the rule for several instants and its mirror image, and damped products as operators. Eight, fifteen, eleven. |
| [Carry.lean](Carry.lean), [Twosided.lean](Twosided.lean) | Products of the metric between any two states with waves. Eighteen, eight. |
| [Strip.lean](Strip.lean), [Plans.lean](Plans.lean), [Cluster.lean](Cluster.lean) | Around both lines, recipes with all entries and what waves see of them, and that waves close together are enough. Three, twenty-seven, twelve. |
| [Silent.lean](Silent.lean), [Vacant.lean](Vacant.lean), [Everytime.lean](Everytime.lean) | No recipe with a gap makes a state out of empty space, also not behind a thin haze, and every observable draws on every stretch of time. Eleven, eleven, ten. |
| [Strike.lean](Strike.lean), [Wakes.lean](Wakes.lean), [Reversed.lean](Reversed.lean) | The metric at several instants applied to empty space, its mean values from the rule alone, and the opposite order. Thirty-two, eight, twenty-two. |
| [Upright.lean](Upright.lean), [Behind.lean](Behind.lean), [Bells.lean](Bells.lean) | States with all waves on one line, that every recipe gives a state behind a haze wider than half a unit, and other forms of the haze. Nine, twenty, three. |
| [Scattered.lean](Scattered.lean), [Large.lean](Large.lean) | Waves far apart do not see each other, and empty space is sharp and flat at large scales. Seven, sixteen. |
| [Gathered.lean](Gathered.lean), [Weber.lean](Weber.lean), [Crossed.lean](Crossed.lean) | Many waves together: the exact mean, the pulse at large scales, and that the twist goes to zero. Twenty-nine, eleven, ten. |
| [Lowers.lean](Lowers.lean), [Coherent.lean](Coherent.lean), [Words.lean](Words.lean) | The bounds for products of operators on many waves. Twenty-five, twenty-one, fifteen. |
| [Firm.lean](Firm.lean), [Weighed.lean](Weighed.lean), [Fleet.lean](Fleet.lean) | States with a definite geometry, all observables built from the metric, and the many waves with their energy. Thirty-one, twenty-one, thirty-five. |
| [Least.lean](Least.lean), [Pulses.lean](Pulses.lean), [Offaxis.lean](Offaxis.lean) | The geometry at an event as a least value, the pulse at every event with its equation of waves, and all products of lengths at events. Twenty-one, thirty-seven, seventeen. |
| [Readoff.lean](Readoff.lean), [Determinants.lean](Determinants.lean) | The least mean value in the state, and that determinants of averages are sharp. Fourteen, four. |
| [Minors.lean](Minors.lean), [Pointed.lean](Pointed.lean), [Szego.lean](Szego.lean), [Rising.lean](Rising.lean) | The strong limit theorem for determinants on the circle: one row more, least values at a point of the disc, how a factor changes the determinant, and the limit. Eighteen, sixteen, twenty-two, twenty-four. |
| [Clockrate.lean](Clockrate.lean), [Recovered.lean](Recovered.lean) | The function $\gamma$ of the pulse with Einstein's equations, and that it comes out of the quantum theory. Twenty-eight, nine. |
| [Curvature.lean](Curvature.lean), [Delivered.lean](Delivered.lean) | The Ricci tensor of the metric from its definition, and the results on the many-wave states in one theorem. Fifteen, four. |
| [Circular.lean](Circular.lean), [Evenly.lean](Evenly.lean), [Spin.lean](Spin.lean) | Waves that turn, the exact action on a row of them, and the charge that counts them. Fourteen, sixteen, twenty-six. |
| [Pulled.lean](Pulled.lean), [Held.lean](Held.lean) | A far wave is pulled through a word of operators, and the bound on all words. Eleven, twenty-two. |
| [Roots.lean](Roots.lean), [Swell.lean](Swell.lean) | The numbers of a row far away as square roots, and what a damping does to a row. Fourteen, nineteen. |
| [Turns.lean](Turns.lean), [Twisted.lean](Twisted.lean) | The state with both polarizations, its numbers at large scales, and its metric in closed form. Thirty-four, twenty. |
| [Parted.lean](Parted.lean), [Whirl.lean](Whirl.lean) | Splittings of matrices, and the metric with both polarizations away from the axis in closed form. Seven, thirty-three. |
| [Obeys.lean](Obeys.lean), [Derived.lean](Derived.lean) | A least value obeys Einstein's equations if the splitting is smooth, and the metric with both polarizations is such a case. Twenty-one, twenty-nine. |
| [Swirl.lean](Swirl.lean), [Crosswise.lean](Crosswise.lean) | The Ricci tensor for waves with both polarizations, and what it asks of the metric at first order. Fifty-nine, thirty. |
| [Surds.lean](Surds.lean), [Tempo.lean](Tempo.lean) | The metric with both polarizations as square roots, and its rate of clocks. Sixteen, thirteen. |
| [Entire.lean](Entire.lean) | The spacetime from the state with both polarizations solves Einstein's equations. Twenty-seven. |
| [Priced.lean](Priced.lean), [Brinks.lean](Brinks.lean) | The energy of this state, and its spacetime on the axis and far away. Fifteen, six. |
| [Leftover.lean](Leftover.lean), [Halved.lean](Halved.lean) | Determinants with two blocks and the part of a vector that is left, and the strong limit theorem for weights with square roots. Fifteen, thirteen. |
| [Twofold.lean](Twofold.lean), [Bothways.lean](Bothways.lean) | Determinants with two rows of functions: the functions with poles, the exact formula, and its limit. Forty-nine, eleven. |
| [Lumped.lean](Lumped.lean), [Rated.lean](Rated.lean) | The determinants for the metric with both polarizations go to $e^{2\gamma}$, and they are sharp in the quantum state. Eighteen, four. |
| [Regained.lean](Regained.lean) | The states with both polarizations fix exactly one spacetime. Nine. |
| [Reciprocal.lean](Reciprocal.lean), [Applied.lean](Applied.lean), [Adjoined.lean](Adjoined.lean) | Functions of operators without bounds: a bounded operator from the graph, continuous functions of it, and the adjoints of the determinants. Thirteen, twelve, eleven. |
| [Corner.lean](Corner.lean), [Paced.lean](Paced.lean) | The determinants with one row more go to $e^{H+2\gamma}$, and powers of sharp operators are sharp. Twenty-three, nine. |
| [Clocks.lean](Clocks.lean), [Proper.lean](Proper.lean) | The rate of a clock as an operator of the geometry, and quantum clocks that show the proper time, for every state with a definite geometry. Eleven, nine. |
| [Definite.lean](Definite.lean), [Readings.lean](Readings.lean) | The states with both polarizations and the states with any number of pulses are such states, and the clocks compared with each other fix the spacetime. Seven, eighteen. |
| [Superposed.lean](Superposed.lean), [Chosen.lean](Chosen.lean) | Clocks in a superposition of spacetimes, and the theorems on the clocks with one limit only. Eighteen, ten. |
| [Dials.lean](Dials.lean), [Untimed.lean](Untimed.lean) | Clocks with dials, and the joint readings in a superposition of moments, with no record of the moment. Twenty-five, twelve. |
| [Covariant.lean](Covariant.lean), [Stationary.lean](Stationary.lean) | The law as one map without a time, and a state that it leaves unchanged, whose clocks show the proper times. Nineteen, twenty. |
| [Unlike.lean](Unlike.lean) | A spacetime with pulses is never one of the family with both polarizations, and the clocks show it. Twenty. |
| [Joined.lean](Joined.lean), [Capped.lean](Capped.lean) | The motion for the sum of two energies, and the rate with a bound. Twenty-seven, sixteen. |
| [Sifted.lean](Sifted.lean), [Stilled.lean](Stilled.lean), [Impartial.lean](Impartial.lean) | The tones of a history, the states in it in which nothing changes, and why no moment is special in them. Fourteen, twenty-one, twenty-four. |
| [Total.lean](Total.lean) | One total energy, states with a sharp value of it, and the time of general relativity in them. Nineteen. |
| [Distinct.lean](Distinct.lean), [Resting.lean](Resting.lean) | The clocks of two different spacetimes agree at most at finitely many moments of a finite time, and the states for different spacetimes are told apart by clocks. Sixteen, three. |
| [Lapse.lean](Lapse.lean), [Burden.lean](Burden.lean) | Einstein's tensor for a metric with matter around an axis, and what clocks of any weight do to the light, to the total energy and to each other. Ten, fifteen. |
| [Smallest.lean](Smallest.lean), [Weighing.lean](Weighing.lean) | The angle that is left as an operator, the smallest step of time, and a clock with weight next to one quantum of a wave. Twenty-five, twenty-four. |
| [Damped.lean](Damped.lean), [Loaded.lean](Loaded.lean) | The factor of the waves in a state with a sharp energy, the law of the whole with weights, and clocks that show the times of the bent spacetime. Five, twenty-three. |
| [Borne.lean](Borne.lean), [Coned.lean](Coned.lean) | The state without a time with clocks that bend space, and the bent metric with its curvature, its angles and its rates. Sixteen, sixteen. |
| [Fading.lean](Fading.lean), [Portrait.lean](Portrait.lean), [Answers.lean](Answers.lean) | Quantum states as functions of the classical states, and operators for classical quantities. Twenty-three, twenty-three, ten. |
| [Marked.lean](Marked.lean), [Followed.lean](Followed.lean) | How the distance between a quantum state and a classical path grows. Five, eleven. |
| [Tuning.lean](Tuning.lean), [Escort.lean](Escort.lean) | Normal modes of any finite set of waves, and a quantum theory for any law of such waves with a bounded energy. One, eleven. |
| [Rings.lean](Rings.lean), [Sturdy.lean](Sturdy.lean), [Refined.lean](Refined.lean) | Waves and heavy clocks on rings: the law, how fast two motions go apart, and that smooth solutions nearly obey the law. Twenty-two, twenty-two, twenty-eight. |
| [Restful.lean](Restful.lean) | A state without a time for any quantum system with sharp rates, and with a given total energy. Nineteen. |
| [Ringed.lean](Ringed.lean), [Weighty.lean](Weighty.lean) | The quantum theory of waves with heavy clocks between them, and time in it. Twenty-four, twenty-two. |
| [Shells.lean](Shells.lean) | Einstein's equations for heavy clocks at rest between waves. Nine. |
| [Standing.lean](Standing.lean), [Told.lean](Told.lean) | Heavy clocks at rest in closed form, and two quantum clocks that show the ratio of their rates. Thirty-nine, five. |
| [Forever.lean](Forever.lean), [Roused.lean](Roused.lean) | The rings have a motion for all times from any start, and the clocks show it in a state in which nothing changes. Fifteen, eleven. |
| [Arcs.lean](Arcs.lean), [Glow.lean](Glow.lean) | The average of a pole over a ring, and light at large distances. Nine, fifteen. |
| [check.py](check.py) | The rules and the results for many states in exact arithmetic, and a state of negative squared length for the formula in the 1997 letter preprint. |
| [axis.py](axis.py) | What the matrix means: Einstein's equations around the axis for waves with both polarizations, in exact arithmetic. |
| [numerics.py](numerics.py) | The haze, the ring and light, with floating-point numbers. |
| [offaxis.py](offaxis.py) | The geometry at an event as a least value for one and for both polarizations, the rate of clocks from determinants, Einstein's equations for both, and the closed form for the quantum state, with floating-point numbers. |
