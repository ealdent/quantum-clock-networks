# Does time survive when new waves come in for ever at a fixed wavelength?

27 December 2026 · Research notes · Unreviewed, with Lean checks

**Yes, for waves with two levels each, if they are not too strong. Every solution of the constraint ends with one exact time, for the matter and for the waves themselves, and the error falls like one over the square root of the volume.** The study of [infinitely many waves](../endless/README.md) left this case open. When waves are counted from a fixed wavelength on, new ones come in as fast as the volume grows, and the bounds of that study grow without end.

- **The energy that all waves could have never thins out.** There is always the same number of them in each unit of volume. A bound on single waves is therefore not enough.
- **The energy that they do have thins out.** In every solution it falls at least like one over the square root of the volume, compared with the energy of empty space. This is proved for the whole second-order constraint and not for an approximation to it.
- **The waves then obey the same law as the matter.** Schrödinger's equation holds with one time in the growing part of the state, and with the same time backwards in the shrinking part.
- **This does not cover gravitational waves.** A wave with two levels is what a field like that of electrons or neutrinos has. A gravitational wave can hold any amount of energy, and the proof uses that these waves cannot. Two later studies cover waves with any number of levels, [with a limit](../capped/README.md) on the energy of each and [without one](../unlimited/README.md).

This holds within a model. See [Limits](#limits).

Part of [Which part of a quantum clock fixes the history?](../README.md)

## Why this case is different

Expansion stretches every wave. If waves are counted from a fixed wavelength on, about $\nu V$ of them have come in when the volume is $V$, with a fixed number $\nu$. The share of one wave, which is its energy compared with that of the background, is of the size $1/V$ when it comes in. Added up over all entries this gives a sum like $\sum_j1/j$, which has no bound.

The last study needed that sum to be finite. The papers read for this study do not settle the case either. In 2020 Chataignier and Krämer wrote about leaving out the terms that tie different waves together: "To the best of our knowledge, a thorough treatment of the random phase approximation for the master WDW equation (65) is lacking in the literature" ([arXiv:2011.06426](https://arxiv.org/abs/2011.06426)). Here those terms are kept, in a simpler model.

## The input

The constraint is the one of the earlier studies with the energy of empty space as the background. $s$ is the square root of the volume and stands in place of a time.

$$x'=ks\,y,\qquad y'=-ks\,(1+K+bH)\,x,\qquad b=\frac1{(ks)^2}.$$

$H$ is the energy of the matter, any bounded symmetric operator. $K$ is the energy of all waves relative to the background, with the mean energy of each quiet wave taken out. The state has the two parts $g^\pm=x\pm iy$, one that grows and one that shrinks ([Holding](Holding.lean) `Solves`).

**Each wave has two levels.** For a field of spin one half, a pair of opposite momenta is filled or empty. The operator $d_j$ takes wave $j$ to its quiet state. Then

$$K=\sum_j\bigl(\delta_jd_j+\bar\delta_jd_j^\dagger+z_jd_j^\dagger d_j\bigr).$$

The number $\delta_j$ says how fast the expansion drives the wave out of its quiet state, and $z_j$ is the energy it has when it is out. The assumptions are these ([Onward](Onward.lean) `Holds`).

| Assumption | Meaning |
|---|---|
| $\lvert\delta_j\rvert\le e_1/s^2$, $\lvert z_j\rvert\le e_2/s^2$ | The share of one wave falls like one over the volume. |
| Both are zero as long as $\nu s^2\le j$ | At most about $\nu V$ waves have come in at the volume $V$. |
| $\sum_j\lvert\delta_j\rvert\le\varepsilon_1$, $\sum_j\lvert z_j\rvert\le\varepsilon_2$ | The energy of all waves together has a bound that does not fall. |
| The rates of change are at most $r/s$ times these bounds | The energies change no faster than some power of the volume. |
| $d_j$ follows Schrödinger's equation | The quiet state is the one that a field has in this expansion. |
| Different waves do not disturb each other or the matter | No interaction except through the expansion. |
| $2\varepsilon_1+\varepsilon_2+\lVert H\rVert/(ks_0)^2\le\tfrac12$ | Even if all waves were filled, the background has at least twice their energy. |

## Result 1. The energy of all waves dies out

The **coupling** says how strongly the waves act back on themselves through the expansion:

$$g=2k\,(e_1\varepsilon_1+e_1\varepsilon_2+e_2\varepsilon_1)+6r\nu\,(2e_1+e_2).$$

> **The bound.** Let the coupling be below one. Take any solution in which all waves from some number on are quiet at the start. All other waves and the matter may be in any state together, and both parts of the state may have any size. Then there are a size $s_2$ and a number $R$ with
> $$\lVert g^\pm(s)\rVert\le R,\qquad\lVert K(s)\,g^\pm(s)\rVert\le\frac Rs\qquad\text{for all }s\ge s_2$$
> ([Settles](Settles.lean) `settles`, [Shares](Shares.lean) `one_time`).

## Result 2. One time for everything

> **One time for ever.** Under the same conditions there are $s_2$ and $D$ such that the following holds for every quantity $A$ that Schrödinger's equation carries along in one part. The mean $\langle g^\pm,A\,g^\pm\rangle$ has a limit as $s\to\infty$, and for $s\ge s_2$ it is at most $D\,c/s$ away from it. The number $c$ measures $A$. The numbers $s_2$ and $D$ do not depend on $A$ ([Shares](Shares.lean) `one_time`).

Which quantities are meant is also proved ([Covers](Covers.lean)).

- **Each wave**, through its operator $d_j$ (`wave`).
- **Every quantity $C$ of the matter**, turned by its own Schrödinger equation: $A=e^{\mp i\tau H}\,C\,e^{\pm i\tau H}$ with $\tau=\log s/(2k)$. The bound depends on $C$ only through its size (`matter`). This $\tau$ is the usual cosmic time divided by $\hbar$.
- **Sums, products and adjoints of these** (`added`, `product`, `scaled`, `adjoint`). So the statement covers all that can be said about the matter and any finite number of waves together.
- **The size of each part**, with $A=1$ (`size`).

The larger part cannot fade away, because $\lVert g^+\rVert^2-\lVert g^-\rVert^2$ is the same at all sizes ([Covers](Covers.lean) `balance`).

## Result 3. The assumptions can hold together

[Possible](Possible.lean) builds an explicit universe that satisfies all of them. It needs a space with infinitely many pairs of levels that do not disturb each other, and any matter that leaves them alone. Wave $j$ comes in when $\nu s^2=j+1$ and is then turned by an explicit angle (`holds`). Its coupling is $8ke^2\nu+72e\nu$, which is small if the waves are weak (`coupling_is`). The sum of $1/V_j$ has no bound there.

## Why it works

1. **The other part is the danger.** Each part alone moves with the square root $B$ of $1+K+bH$. The change of $B$ mixes the two parts. The size of this push is set by how much $K'$ does to the state.
2. **A wave that has not come in feels nothing.** So at the size $s$ at most $\nu s^2+1$ waves feel the push, and their contributions add like independent errors ([Sums](Sums.lean) `few`).
3. **The bounds improve each other.** Suppose that the energy of the waves on the state is at most $R/s$. Then the push is at most of the size $1/s^2$, the waves that it excites are few, and the energy is again at most $R'/s$ with $R'\le\theta R+$ a constant. If the coupling is below one, then $\theta<1$ from some size on, and the bounds close (`settles`).
4. **The square root does no harm.** What does not commute with $B$ is bounded by what does not commute with $K$ ([Bracket](Bracket.lean) `first`, `second`).

The weight of each wave in the sums is kept at its value at the last size that is looked at. Otherwise the change of the weights would add a term that does not fall.

## A test that does not use the proof

[numerics.py](numerics.py) solves the whole constraint for eight waves, one per unit of volume, with a growing and a shrinking part. The first wave and the matter start in a random state. The energy of the waves on the state, times $s$, settles, while what the waves could hold keeps growing. The numbers are for the stronger of two cases.

| Volume | $s\lVert Kg^+\rVert/\lVert g^+\rVert$ | $s$ times the energy if all waves were filled |
|---|---|---|
| 1.44 | 0.011 | 0.013 |
| 3.00 | 0.032 | 0.047 |
| 4.33 | 0.034 | 0.068 |
| 9.00 | 0.030 | 0.118 |

Eight waves show the trend and are far from infinitely many.

## How large this is in our universe

For a field like that of electrons, the script puts the numbers of our universe into the coupling. These are estimates.

| Background | Hubble length | Coupling below one for wavelengths above | The same, if the waves follow the expansion slowly |
|---|---|---|---|
| Energy of empty space today | $1.7\cdot10^{26}$ m | about 640 m | about 0.6 mm |
| Inflation at $10^{13}$ GeV | $2.0\cdot10^{-29}$ m | $7\cdot10^{-31}$ m | $2\cdot10^{-31}$ m |

So the theorem covers waves far shorter than the visible universe. It does not reach the wavelengths of particle physics. The reason is the number of waves: their energies are counted as if all could be filled.

## What this says about time

1. **The open case of the last study is settled for one kind of field.** There, the condition on the sum of $1/V_j$ belonged to the proof. For waves with two levels the time does not need it.
2. **The waves take part.** In the last study only the matter was shown to end with one time. Here the waves have it too, although new ones never stop coming in.
3. **What is confirmed is conditional, as before.** In this model Schrödinger's equation with one time follows from a constraint without time, for every solution. That the constraint describes our universe is assumed, and which of the two parts we live in is put in by hand.

## Limits

- **Two levels.** Gravitational waves, light and all other fields without this limit are not covered here for a fixed shortest wavelength. The [capped](../capped/README.md) study covers them if each wave has a limit on its energy, and the [unlimited](../unlimited/README.md) study without such a limit.
- **Weak waves.** The coupling must be below one, and all waves filled together must have at most half the energy of the background. Nothing is shown about what happens otherwise.
- **Waves come in quietly.** Each new wave is in the state that a field has in this expansion, and is not entangled with other waves. For waves of fixed momentum that act on nothing else this is the usual state of a field. [Cotler and Strominger](https://arxiv.org/abs/2201.11658) describe the growth of space by "new entangled degrees of freedom". If new waves were entangled with old ones, the theorem would not apply.
- **The mean energies are taken out.** For a fixed shortest wavelength they add up to a constant energy density, which is counted with that of empty space.
- **The waves do not act on each other or on the matter**, and matter has a bounded energy.
- **The background is given.** It is the energy of empty space, and it does not change.
- **The three constraints that say that the total momentum is zero are left out.**

## Prior work

The [map of the literature](../prior/cosmology.md) has the papers that were read for this and what each one leaves open. The nearest ones are these.

| Source | What it has | Relation |
|---|---|---|
| Chakraborty, Chakravarty, Godet, Paul and Raju, [arXiv:2303.16315](https://arxiv.org/abs/2303.16315) | For large volumes, solutions of the full constraint are a universal phase times a functional of the shape of space. "Therefore we conjecture that the form of the solution (3.57) is valid to all orders in the κ-expansion." | Treats all of the geometry with its interactions, as an expansion without error bounds. |
| Chataignier and Krämer, [arXiv:2011.06426](https://arxiv.org/abs/2011.06426) | The constraint with waves, to first order beyond Schrödinger's equation. The terms between different waves are left out. | Those terms are what the proof here has to control. |
| Massar and Parentani, [gr-qc/9706008](https://arxiv.org/abs/gr-qc/9706008) | Transitions of matter without a time. "Because of these corrections, there will be a maximum time" after which the constraint and Schrödinger's equation differ, for a universe with matter. | The effect that has to add up to a finite amount here. |
| Kempf, [astro-ph/0009209](https://arxiv.org/abs/astro-ph/0009209) | In a field with a shortest wavelength, a wave takes part only after its "'creation' time", when expansion has made it long enough. | The picture of waves that come in. |

No paper found has the theorem or a statement about all later times at a fixed shortest wavelength. The search cannot show that there is none. The proof uses standard tools. No priority is claimed.

## What Lean does not cover

- The step from Einstein's equations to the constraint, and the names: waves, volume, wavelength and cosmic time.
- That solutions exist. The constraint is a linear equation with bounded and continuous coefficients, for which this is a textbook theorem.
- That there is a space with infinitely many pairs of levels. That is the textbook space of a field of spin one half.
- That a field of spin one half has waves of this form, that their number is proportional to the volume, and the numbers for our universe.

## Files

| File | Contents |
|---|---|
| [Bracket.lean](Bracket.lean) | What does not commute with a square root. Imports Mathlib only. Five audited declarations. |
| [Comoving.lean](Comoving.lean) | One part of the state, and quantities that Schrödinger's equation carries along. Imports `Bracket`. Four. |
| [Carries.lean](Carries.lean) | Sums, products and adjoints of such quantities. Imports `Comoving`. Three. |
| [Pairs.lean](Pairs.lean) | Waves with two levels. Imports `Bracket`. Seven. |
| [Throng.lean](Throng.lean) | Sums over many waves. Imports `Pairs`. Three. |
| [Rooted.lean](Rooted.lean) | How the square root changes. Imports `Bracket`. Four. |
| [Radix.lean](Radix.lean) | That the square root exists. Imports `Bracket`. One. |
| [Onward.lean](Onward.lean) | The assumptions. Imports `Throng`, `Carries`, `Rooted` and `Radix`. Four. |
| [Holding.lean](Holding.lean) | The constraint, its two parts, and that a wave stays quiet until it comes in. Imports `Onward`. Four. |
| [Sums.lean](Sums.lean) | The bounds for all waves together. Imports `Holding`. Four. |
| [Settles.lean](Settles.lean) | Result 1. Imports `Sums`. Two. |
| [Shares.lean](Shares.lean) | Result 2. Imports `Settles`. Three. |
| [Covers.lean](Covers.lean) | Which quantities Result 2 covers. Imports `Shares` and `Shared`. Four. |
| [Possible.lean](Possible.lean) | Result 3. Imports `Covers`. Three. |
| [numerics.py](numerics.py) | Floating point. The whole constraint for eight waves, and the numbers for our universe. |
