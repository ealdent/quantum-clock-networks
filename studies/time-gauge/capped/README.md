# Does time last for ever with gravitational waves at a fixed wavelength?

27 December 2026 · Research notes · Unreviewed, with Lean checks

**Yes, if the energy of each wave has an upper limit. The limit can be very high, and nothing else is assumed about the kind of wave. Every solution of the constraint then ends with one time, for ever, and the distance to Schrödinger's equation has an explicit bound that goes to zero.** Real gravitational waves have no such limit. A [later study](../unlimited/README.md) covers them.

- **What is new here.** The study of [waves with two levels](../forever/README.md) covered fields like that of electrons. This one covers waves with any number of levels, also infinitely many. That includes gravitational waves and light, as long as each wave can hold only a limited number of quanta.
- **How high the limit may be.** For wavelengths above one light year it is about $10^{33}$ quanta in each wave, with the numbers of our universe. For wavelengths above 1000 km it is about $10^8$. The first gravitational wave that was detected had about $10^{39}$ quanta per cube of its wavelength of some 3000 km, so the theorem does not reach it.
- **Each wave keeps its quiet state for ever, up to a known amount.** A wave that comes in at the size $S$ leaves its quiet state by at most $D/S$ at all later times, and one number $D$ serves for all waves. This includes every effect that the waves have on each other through the expansion, not only the first order.

This holds within a model. See [Limits](#limits).

Part of [Which part of a quantum clock fixes the history?](../README.md)

## The question

Expansion stretches every wave. If waves are counted from a fixed wavelength on, new ones come in as fast as the volume grows. The study of [infinitely many waves](../endless/README.md) could not treat this case for all times, because the sum of all disturbances grows without end. The study of [waves with two levels](../forever/README.md) solved it for one kind of field. Its proof used the rules of a pair of levels in every step.

Here the pair of levels is replaced by one yes-or-no question for each wave: **has it left its quiet state?**

## The input

The constraint is the same as before. $s$ is the square root of the volume.

$$x'=ks\,y,\qquad y'=-ks\,(1+K+bH)\,x,\qquad b=\frac1{(ks)^2},\qquad K=\sum_jw_j.$$

$H$ is the energy of the matter. The operator $w_j$ is the energy of wave $j$ relative to the background, without its mean in the quiet state. The projection $q_j$ is the question above, and it follows Schrödinger's equation ([Guests](Guests.lean) `Holds`, [Wavelength](Wavelength.lean) `Holds`).

| Assumption | Meaning |
|---|---|
| $(1-q_j)\,w_j\,(1-q_j)=0$ | In its quiet state a wave has no energy left after the mean is taken out. |
| Different waves do not disturb each other or the matter | No interaction except through the expansion. |
| $w_j=0$ for $s\lt S_j$ | The wave comes in at the size $S_j$. |
| At most $\nu s^2$ waves have come in at the size $s$ | A fixed shortest wavelength. |
| $\lVert w_j(s)\rVert\le e\,S_j^{-2/3}s^{-4/3}$ | The energy of one wave has a limit. At entry its share is at most $e$ over the volume. Later it falls at least as fast as that of a gravitational wave longer than the horizon. |
| $\lVert w_j'\rVert\le\tfrac rs$ times the same bound | The energy changes no faster than some power of the volume. |
| $\tfrac32e\nu+\lVert H\rVert/(ks_0)^2\le\tfrac12$ | If all waves were filled, the background would still have at least twice their energy. |

The power $-4/3$ is the slow one. While a gravitational wave is shorter than the horizon, its share falls like $s^{-8/3}$. After that it falls like $s^{-4/3}$.

## Result 1. One time for ever

> **One time for ever.** Let the coupling be below one:
> $$g=36\,e\nu\,(ke+2r)\lt1.$$
> Take any solution in which all waves from some number on are quiet at the start. The other waves and the matter may be in any state together. Then there are a size $s_2$ and a number $D$ with the following for all $s\ge s_2$, in the growing part $x+iy$ and in the shrinking part $x-iy$.
>
> 1. The energy of all waves on the state is at most $D/s$.
> 2. Wave $j$ has left its quiet state by at most $D/S_j$.
> 3. Take any quantity of the matter and of finitely many waves that Schrödinger's equation carries along. Its mean goes to a limit and is at most a constant times $s^{-1/3}$ away from it.
>
> ([Wavelength](Wavelength.lean) `for_ever`)

For quantities of the matter alone the error falls like $1/s$ ([Lasting](Lasting.lean) `one_time`, `of_matter_and_waves`). The slower rate $s^{-1/3}$ comes from the waves themselves, whose energy fades more slowly once they are longer than the horizon.

The proof is written for a more general case. It does not need the powers above. It needs three sums over the waves and one bound on what a single wave does over all later sizes ([Closes](Closes.lean) `settles`). The powers above fulfil these conditions (`Holds.host`), and so do the two levels of the earlier study.

## Result 2. The assumptions can hold together

[Sorts](Sorts.lean) builds an explicit universe for any family of waves (`holds`). Take any state as the quiet state $p_j$ and any bounded symmetric operator $X_j$ with $(1-p_j)X_j(1-p_j)=0$ as the energy. The number of levels is free. Each wave comes in when the volume has room for it. The sum of $1/V_j$ over the entries has no bound there. A pair of levels is one example (`pairs`).

## Why it works

1. **A quiet wave disturbs the state only by the spread of its energy.** For many quiet waves these disturbances add like independent errors, as the square root of a sum of squares. Only waves that have left their quiet states add up one by one ([Excited](Excited.lean) `on_state`).
2. **The question costs no more than the energy.** What does not commute with $q_j$ is at most as large as $w_j$ itself, whatever levels the wave has (`br_le`). This replaces the rules of the pair of levels.
3. **Each wave is followed by itself.** Over its whole future it can be driven out of its quiet state by at most a number over $S_j$ ([Closes](Closes.lean) `each`). Later waves are driven less, and this makes the sum over all of them finite.
4. **The bounds improve each other.** The bound on each wave gives one on the energy of all waves, and that gives a better one on each wave. If the coupling is below one, they close.

The earlier study followed the sum of all waves at once. That needs an algebra of the waves. Following one wave at a time does not.

## A test that does not use the proof

[numerics.py](numerics.py) solves the whole constraint for six waves with the energy of gravitational waves, each cut to its three lowest states. One comes in per unit of volume. The first wave and the matter start in a random state. The numbers are for the growing part.

| Volume | $s\lVert Kg\rVert/\lVert g\rVert$ | Wave 2, how far from quiet times $S_2$ | Wave 4, the same with $S_4$ |
|---|---|---|---|
| 3 | 0.0172 | 0.00022 | 0 |
| 5 | 0.0228 | 0.00076 | 0.00004 |
| 7 | 0.0257 | 0.00102 | 0.00027 |
| 8 | 0.0266 | 0.00111 | 0.00038 |

Both columns level off. Six waves show the trend and are far from infinitely many.

## What this says about time

1. **The error bound for all later times exists for these waves.** It holds for every solution and not only for one trial solution, and it is explicit.
2. **The random phase approximation is not needed.** Papers with many waves drop the terms that tie different waves to each other. Here all of them are kept, at every order, and what they do to each wave is bounded for ever.
3. **What is confirmed is conditional, as before.** Schrödinger's equation with one time follows from a constraint without time in this model. That the constraint describes our universe is assumed.

## Limits

- **The energy of each wave has a limit.** This is the main limit of the study. A [later study](../unlimited/README.md) removes it with another proof. A real gravitational wave can hold any number of quanta, and the proof uses that this number is bounded. The limit is a change of the model for very strong waves. The model itself also fails for very strong waves, because it leaves out what gravitational waves do to each other directly, but this does not replace a proof.
- **Weak coupling.** Nothing is shown for a coupling of one or more.
- **Waves come in quietly** and are not entangled with others when they come in.
- **The mean energies are taken out** and counted with the energy of empty space.
- **The waves do not act on each other directly**, and the matter has a bounded energy. The [direct](../direct/README.md) study has the direct action.
- **The background is given.** It is the energy of empty space, and it does not change.
- **The three constraints that say that the total momentum is zero are left out.**

## Prior work

The [map of the literature](../prior/cosmology.md) has the papers that were read for this. The table in the [earlier study](../forever/README.md#prior-work) lists the nearest ones. No paper found has the theorem. The search cannot show that there is none. The proof uses standard tools: the bound for a commutator with a reflection, estimates of Grönwall's kind, and sums of independent errors. No priority is claimed.

## What Lean does not cover

- The step from Einstein's equations to the constraint, and the names: waves, volume, wavelength and cosmic time.
- That solutions exist. The constraint is a linear equation with bounded and continuous coefficients, for which this is a textbook theorem.
- That a gravitational wave with a limit on its energy has the powers in the table. This is a short calculation by hand, and the numerical test uses the energies themselves.
- The numbers for our universe. They are estimates.

## Files

| File | Contents |
|---|---|
| [Excited.lean](Excited.lean) | One question for each wave, and the energy of many waves on a state. Imports `Throng`. Three audited declarations. |
| [Guests.lean](Guests.lean) | The assumptions, and what follows for the energies. Imports `Excited`, `Carries`, `Rooted` and `Radix`. Five. |
| [Abides.lean](Abides.lean) | The constraint, its two parts, and that a wave stays quiet until it comes in. Imports `Guests`. Three. |
| [Closes.lean](Closes.lean) | The bound for each wave and for all waves together. Imports `Abides`. Five. |
| [Lasting.lean](Lasting.lean) | One time, for every kind of wave. Imports `Closes`. Four. |
| [Wavelength.lean](Wavelength.lean) | Result 1, at a fixed shortest wavelength. Imports `Lasting`. Five. |
| [Sorts.lean](Sorts.lean) | Result 2. Imports `Wavelength` and `Possible`. Four. |
| [numerics.py](numerics.py) | Floating point. The whole constraint for six waves, and the numbers for our universe. |
