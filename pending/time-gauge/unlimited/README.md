# Does time last for ever with gravitational waves whose energy has no upper limit?

27 December 2026 · Research notes · Unreviewed, with Lean checks

**Yes, if the waves are weakly coupled to the expansion. A gravitational wave may hold any number of quanta, and new waves may keep coming in for ever at a fixed wavelength. Every regular solution of the constraint in which new waves come in quietly still ends with one time, and the distance to Schrödinger's equation has a bound that goes to zero.** This was the case that the study of [waves with a limited energy](../capped/README.md) left open.

- **Nothing is cut off.** The energy of a wave is $\alpha g^2+\beta f^2$ with a field $f$ and a momentum $g$ that obey $fg-gf=i$. It has no upper limit. The energy of the matter needs no upper limit either. Both only have to be bounded below.
- **What replaces the limit.** A wave in its quiet state has a small energy, and its energy stays small when it acts two or three times. For all other states the proof uses only that the expansion makes the energy smaller.
- **For which waves.** The condition on the coupling holds for all gravitational waves longer than about 2 km, with the energy of empty space of today. This is an estimate.

This holds within a model in which waves do not act on each other directly. See [Limits](#limits).

Part of [Which part of a quantum clock fixes the history?](../README.md)

## The question

Expansion stretches every wave. If waves are counted from a fixed wavelength on, new ones come in as fast as the volume grows. Three earlier studies treated parts of this case. With [finitely many waves](../waves/README.md) the energies may be unbounded, but the number of waves stays the same. With [infinitely many](../endless/README.md) the wavelength had to grow. With a [limit on each energy](../capped/README.md) the wavelength may be fixed, but the proof used the size of the energy in every step, so it did not cover real gravitational waves.

The difficulty is this. The constraint contains the energies of all waves as operators. If they have no bound, then no state is safe from a large effect: a small part of the state with very many quanta could carry a large energy.

## The input

$s$ is the square root of the volume. It stands in place of a time.

$$x'=ks\,y,\qquad y'=-ks\,(1+K+bH)\,x,\qquad b=\frac1{(ks)^2},\qquad K=\sum_jK_j.$$

$H$ is the energy of the matter. $K_j$ is the energy of wave $j$ relative to the background, without its mean $m_j$ in the quiet state:

$$K_j=\alpha_jg_j^2+\beta_jf_j^2-m_j,\qquad\alpha_j\propto s^{-4},\qquad\beta_j\propto s^{-4/3}.$$

These are the two powers that the expansion gives to the kinetic and the potential energy of a gravitational wave.

| Assumption ([Gravitons](Gravitons.lean) `Holds`) | Meaning |
|---|---|
| $f_jg_j-g_jf_j=i$, both symmetric | Quantum theory of one wave. No limit on the number of quanta. |
| The quiet state moves by Schrödinger's equation | It is given by two numbers for each wave, with an ordinary differential equation ([Amplitude](Amplitude.lean) `Mode`). |
| The mean energy $m_j$ is at most $e/S_j^2$ when wave $j$ comes in at the size $S_j$ | The energy of a fresh wave relative to the background is at most $e$ over the volume. |
| At most $\nu s^2$ waves have come in at the size $s$ | A fixed shortest wavelength. |
| Each wave is quiet when it comes in | It is not entangled with others at that moment. |
| Waves do not act on each other or on the matter directly | They act on each other through the expansion, which they share. |
| $H\ge-h$ | The energy of the matter has a lower bound. |
| $72\,e\nu+2h/(kS_0)^2\le\frac1{12}$ | The background is much stronger than the quiet waves and the lowest state of the matter. |

The solutions are regular: the operators may be applied to them, and the product rule holds. For waves this means smooth functions that fall off fast. The space of states need not be complete, so no theory of unbounded operators is needed beyond this.

## Result 1. One time for ever

> **One time for ever.** Let the coupling be below one:
> $$6\,e\nu\,\bigl(612\,(12\,ke+10)+\tfrac32\bigr)<1.$$
> Take any regular solution. The first waves and the matter may be in any state together. Each later wave is quiet when it comes in. Then there is one number $\Lambda$ with the following at all later sizes $s$, in the growing part $g^+=x+iy$ and in the shrinking part $g^-=x-iy$ of the state.
>
> 1. The state keeps its size: $\lVert x\rVert+\lVert y\rVert\le\Lambda$.
> 2. The energy of all waves and the matter on it dies out: $\lVert(K+bH)\,x\rVert\le\Lambda\,s^{-11/12}$.
> 3. Wave $j$ has left its quiet state by at most $\Lambda\,S_j^{-11/24}$, for ever.
> 4. Take any quantity that Schrödinger's equation carries along. Its mean goes to a limit. The distance is at most a constant times $s^{-1/4}$.
>
> ([Relic](Relic.lean) `lasts`)

**The matter.** Take any quantity $C$ of the matter and turn it back by the matter's own Schrödinger equation with the time $\tau=\log s/(2k)$, which is the usual cosmic time divided by $\hbar$. Its mean has a limit in every solution, and one number $\Lambda$ serves for all quantities ([Readout](Readout.lean) `time`). The growing and the shrinking part keep the difference of their sizes for ever, so the state that is left is not empty (`balance`).

**Other kinds of waves.** The main theorem does not use the oscillator. It holds for every kind of wave that has a quiet state with the bounds in [Hush](Hush.lean) `Quiet` and whose energy the expansion makes smaller ([Realm](Realm.lean) `Holds`, [Limitless](Limitless.lean) `one_time`).

## Result 2. Real gravitational waves meet the assumptions

> **In the quiet state the energy is small.** With $q$ for the quiet state and $m$ for its mean energy, $\lVert Kq\rVert\le2m$, $\lVert K^2q\rVert\le13m^2$ and $\lVert K^3q\rVert\le141m^3$ ([Quanta](Quanta.lean) `small`). The mean energy falls at least like $s^{-4/3}$ ([Amplitude](Amplitude.lean) `falls`).

> **The expansion makes the energy of every state smaller, whatever the rest of the universe does.** Let $W=\alpha g^2+\beta f^2+w$ with $w>0$, and let $R\ge0$ be the energy of everything else. For every state $u$ the kinetic energy $\alpha g^2$ satisfies
> $$-\mathrm{Re}\langle(R+W)Wu,\ \alpha g^2u\rangle\le\frac{4\alpha\beta}{w}\,\lVert Wu\rVert_*\,\lVert u\rVert_*,\qquad\lVert v\rVert_*^2=\langle v,(R+W)v\rangle$$
> ([Canonical](Canonical.lean) `thins`).

The kinetic energy falls faster than the rest. If the left side could be large, this would push energy into the wave. The inequality says that it cannot: the possible gain has the small factor $4\alpha\beta/w$, and no bound on $u$ is used.

Together they give all assumptions of the main theorem ([Relic](Relic.lean) `holds`).

## Why it works

1. **The energy enters with the right sign.** In the constraint the energy stands beside the 1, so a large energy makes the state oscillate faster. It does not make it grow. The size of a solution is measured with $\langle y,y\rangle+\langle x,(1+K+bH)x\rangle$, and a large energy only adds to it ([Budget](Budget.lean) `climb`).
2. **Two companion curves.** For the question whether a wave has left its quiet state there are two curves made from the solution that nearly solve the constraint again ([Fields](Fields.lean) `companions`). What is missing has two factors of the energy. So the question can be followed with the same measure.
3. **Only the quiet state needs bounds.** Everything that the question does not share with the energy contains the quiet state as a factor, and there the energy is small ([Hush](Hush.lean) `gap_le`).
4. **The heavy part is measured as well.** The energy of a wave is followed on the part that has left the quiet state too, by applying $W$ to the companions ([Heavier](Heavier.lean) `second`). This is where the inequality of Result 2 is needed.
5. **The bounds improve each other.** They close if the coupling is below one ([Bounded](Bounded.lean) `for_all`).

## A test that does not use the proof

[numerics.py](numerics.py) solves the whole constraint for two waves and matter. A computer can keep only finitely many levels, so the run is repeated with more of them. If a cutoff mattered, the results would change with it.

| Highest level kept in each wave | $s\lVert Kx\rVert/\lVert(x,y)\rVert$ at the volume 32 | Wave 2, how far from quiet |
|---|---|---|
| 18 | 0.0897114 | 0.00985850 |
| 38 | 0.0905747 | 0.00980414 |
| 70 | 0.0905745 | 0.00980414 |

From 38 to 70 no number in the whole table of results changes by more than $3\cdot10^{-7}$.

## How large this is in our universe

These are estimates with half a quantum as the energy of a fresh wave.

| Background | Coupling below one for wavelengths above |
|---|---|
| Energy of empty space today | about 2.2 km |
| Inflation at $10^{13}$ GeV | about 0.12 of the Hubble length |

The coupling falls like the fifth power of the wavelength. For waves longer than 1000 km it is about $5\cdot10^{-14}$. In the study with a limit on the energy, the same wavelength allowed about $10^8$ quanta in each wave. Here the number of quanta is free.

## What this says about time

1. **The error bound for all later times exists for gravitational waves**, with waves at a fixed wavelength and without a limit on their energy. It holds for every regular solution and not for one trial solution.
2. **All terms that tie different waves to each other are kept.** Papers with many waves drop them. Here they are part of the constraint, at every order, and what they do to each wave has a bound for ever.
3. **What is confirmed is conditional, as before.** Schrödinger's equation with one time follows from a constraint without time in this model. That the constraint describes our universe is assumed.

## Limits

- **No direct action between waves.** In general relativity strong gravitational waves act on each other. The model leaves this out. The [direct](../direct/README.md) study puts it in, for finitely many waves without an energy limit and for general relativity with bounded energies.
- **New waves come in quietly.** The first waves may hold any number of quanta in any state. A later wave that is already strong when it comes in, or entangled with others, is not covered. The waves sent out by black holes that merge are of this kind.
- **Weak coupling.** Nothing is shown for a coupling of one or more. The constants in the proof are far from the best ones.
- **The mean energies are taken out** and counted with the energy of empty space.
- **The background is given.** It is the energy of empty space, and it does not change.
- **The three constraints that say that the total momentum is zero are left out.**

## Prior work

The [map of the literature](../prior/cosmology.md) has the papers that were read for this. The table in an [earlier study](../forever/README.md#prior-work) lists the nearest ones. No paper found has the theorem. The search cannot show that there is none. The tools are standard: energy estimates for wave equations, the algebra of the oscillator, and sums of independent errors. No priority is claimed.

## What Lean does not cover

- The step from Einstein's equations to the constraint, and the names: waves, volume, wavelength and cosmic time.
- That regular solutions exist. The constraint is a linear wave equation with smooth coefficients, and for it this is known in the theory of such equations.
- That a space of states exists with all the properties in the table, in particular that the quiet states can be moved by Schrödinger's equation. For an oscillator whose strengths change with time this is the known theory of squeezed states.
- The numbers for our universe. They are estimates.

## Files

| File | Contents |
|---|---|
| [Fields.lean](Fields.lean) | Operators without a bound, the product rule, and the two companion curves. Two audited declarations. |
| [Budget.lean](Budget.lean) | The energy of a curve that nearly solves the constraint. Imports `Fields` and `Wavelength`. Five. |
| [Hush.lean](Hush.lean) | The quiet state of a wave, and what the question about it does not share with the energy. Imports `Budget`. Three. |
| [Realm.lean](Realm.lean) | The assumptions of the main theorem. Imports `Hush`. Three. |
| [Follow.lean](Follow.lean) | How solutions pass from one entry to the next. Imports `Realm`. Five. |
| [Driven.lean](Driven.lean) | How strongly a wave is driven. Imports `Follow`. Four. |
| [Single.lean](Single.lean) | One wave over its whole future. Imports `Driven`. Four. |
| [Heavier.lean](Heavier.lean) | The same with the energy of the wave as a weight. Imports `Single`. Five. |
| [Circle.lean](Circle.lean) | From the single waves back to the energy of all. Imports `Heavier`. Three. |
| [Bounded.lean](Bounded.lean) | The bounds close if the coupling is below one. Imports `Circle`. Four. |
| [Unlimited.lean](Unlimited.lean) | The quantities that Schrödinger's equation carries along. Imports `Bounded`. Five. |
| [Limitless.lean](Limitless.lean) | The main theorem. Imports `Unlimited`. Five. |
| [Quanta.lean](Quanta.lean) | The energy of an oscillator in its quiet state. Imports `Hush`. Three. |
| [Canonical.lean](Canonical.lean) | The expansion makes the energy smaller. Imports `Hush`. Six. |
| [Amplitude.lean](Amplitude.lean) | The mean energy of the quiet state. Imports `Budget`. Four. |
| [Oscillator.lean](Oscillator.lean) | One gravitational wave has a quiet state with the bounds. Imports `Quanta` and `Canonical`. Three. |
| [Gravitons.lean](Gravitons.lean) | The universe with real gravitational waves. Imports `Limitless`, `Oscillator` and `Amplitude`. Three. |
| [Relic.lean](Relic.lean) | Results 1 and 2. Imports `Gravitons`. Two. |
| [Readout.lean](Readout.lean) | The time of the matter. Imports `Relic`. Four. |
| [numerics.py](numerics.py) | Floating point. The whole constraint with more and more levels, and the numbers for our universe. |
