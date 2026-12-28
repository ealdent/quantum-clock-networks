# Does time survive when infinitely many gravitational waves are counted?

27 December 2026 · Research notes · Unreviewed, with Lean checks

**Yes, if the waves come in slowly enough, and the condition is simple. Add up one over the volume that the universe has when each wave comes in. If the sum is finite, the matter of every solution ends with one exact time, the same as without waves.** The study of [gravitational waves](../waves/README.md) had finitely many, and its error bounds grew with their number. A real gravitational field has infinitely many.

- **The waves cancel out of the law for the matter.** This holds exactly, for waves of any kind and strength and also for waves that act on each other, as long as they do not act on the matter. What is left over is the energy of the waves compared with the energy of empty space.
- **For infinitely many small waves this leftover adds up to a finite amount.** It does so for every solution, whatever its waves do.
- **Every solution has a growing and a shrinking part.** In the growing part the matter turns with the time $\tau$. In the shrinking part it turns with the same time backwards.
- **One case is not covered here.** If waves are counted from a fixed wavelength on, new ones come in as fast as the volume grows, and the sum grows like a logarithm. The proof then covers a very long time but not all of it. If the shortest wavelength that is counted grows at all, by any power of the volume, the sum is finite. The [next study](../forever/README.md) settles the case for waves with two levels each, like those of electrons, and the [unlimited](../unlimited/README.md) study for gravitational waves with a weak coupling.

This holds within a model. See [Limits](#limits).

Part of [Which part of a quantum clock fixes the history?](../README.md)

## Why infinitely many waves are a different question

Each wave has a lowest energy that is not zero. For infinitely many waves these energies add up to infinity. So the mean energy of each wave is taken out of the constraint here and counted with the energy of empty space and the matter, as is usual. After that, single waves still have energies that vary around the mean, and at any one size of the universe the variations of infinitely many short waves are again infinite.

The way out is known from quantum fields in an expanding universe. Waves are counted only from some wavelength on. Expansion stretches every wave, so new waves keep **coming in**. A wave that has not come in stays in its quiet state, the one a quantum field has in this expansion. At any size finitely many waves have come in, and infinitely many are still to come.

This changes the old picture in one point. The waves as a whole never come to rest, because there are always new ones.

## The input

The constraint is the one of the last study. $s$ is the square root of the volume and stands in place of a time. $\Psi(s)$ is a state of the waves and the matter. With $x=\sqrt{\omega}\,\Psi$, the pace $\omega=ks^q$ and a rate $y$ it reads

$$x'=\omega\,y,\qquad y'=-\omega\,(x+Kx+b\,Hx).$$

$H$ is the energy of the matter and $b=s^{-2q}/k^2$. $K$ is the energy of everything else, compared with the energy that drives the expansion. For our universe in the end $q=1$, with the energy of empty space as the background.

## Result 1. An exact law with any other contents

Let $C$ be a quantity of the matter that changes its energy by $\nu$, so $HC-CH=\nu C$. Every quantity of a system with finitely many levels is a sum of such ones. Take two numbers from the state,

$$E_C=\langle y,Cy\rangle+\langle x,C(1+K+bH)x\rangle,\qquad W_C=\langle x,Cy\rangle-\langle y,Cx\rangle .$$

For $C=1$ the first is the energy and the second is the weight that the constraint conserves. The combinations $E_C\pm iW_C$ belong to the growing part $(x+iy)/2$ and the shrinking part $(x-iy)/2$ of the state ([Regardless](Regardless.lean) `split`).

> **The law.** Let $K(s)$ be symmetric and commute with the matter, and nothing else. Then
> $$\bigl(E_C\pm iW_C\bigr)'=\pm\,i\nu\tau'\,\bigl(E_C\pm iW_C\bigr)+\text{leftover},\qquad \tau'=\tfrac12\,\omega b,$$
> up to a small shift of both numbers that goes to zero with $b$. The leftover is written out in full. It contains $\langle x,CKx\rangle$, the same with the change $K'$ in place of $K$, and terms that go to zero with $b$ ([Regardless](Regardless.lean) `law`).

$\tau'$ contains neither the state nor $K$. For $q=1$ the time is $\tau=\log s/(2k)$, the usual cosmic time divided by $\hbar$. So the other contents can disturb this time only through their energy relative to the background. That is the only way, however many they are and whatever they do to each other.

## Result 2. Every solution with infinitely many waves

Now let $K$ be the energy of infinitely many small waves. Wave $j$ comes in at the size $S_j$, and $S_j\to\infty$. Its **share** $e_j$ is its mean energy at that moment, compared with the energy of the background.

> **Every solution has the one time.** Let $q\ge1$, let $\sum_j e_j$ be finite, and let it be at most one half together with the matter's $b\|H\|$ at the start. Then for every solution of the constraint and every $C$ as above, the two numbers
> $$e^{-i\nu\tau(s)}\bigl(E_C+iW_C\bigr)\quad\text{and}\quad e^{+i\nu\tau(s)}\bigl(E_C-iW_C\bigr)$$
> have limits as $s\to\infty$ ([Exactly](Exactly.lean) `exactly`).

> **The same for the state itself.** The energy of all waves together, relative to the background, becomes as small as one likes at sizes beyond any given one ([Dwindle](Dwindle.lean) `fade`). At such sizes the mean of $C$ in the growing part $(x+iy)/2$, turned back by $\tau$, is as close as one likes to one fixed number ([Dwindle](Dwindle.lean) `state`).

The solution need not start near any special state. Any finite number of waves may be there at the start, in any state together with the matter, and the shrinking part may be large. The sum of the $e_j$ includes these waves. Only the waves that come in later must come in quietly. In Lean the waves $0$ to $o$ are the ones at the start, and $o$ is arbitrary ([Endless](Endless.lean) `Solves`).

**Why it works.** The expansion uses up the energy of the waves. At each size it takes away at least a fixed fraction of it per doubling of the volume, and what it can give back is at most the mean energy ([Spent](Spent.lean) `fades_down`). The total energy cannot become negative, so the waves' share, added up over the whole expansion, is bounded by the energy at the start and $\sum_je_j$. The leftover in Result 1 is bounded by the same sum.

## Result 3. How many waves may come in

In our universe a wave that comes in with the wavelength $\ell$ has the share

$$e_j=\frac{1+2X^2}{3kX}\cdot\frac1{V_j},\qquad X=\frac{2\pi\,\ell_H}{\ell},$$

where $V_j=S_j^2$ is the volume at that moment and $\ell_H$ the Hubble length ([Explicit](Explicit.lean) `first_is`). The quiet state is known exactly, and Lean has the whole sequence of waves as one explicit universe (`sky`). Result 2 for it is `ours`. So the condition is about volumes only:

> **The sum of $1/V_j$ over all waves must be finite.**

| Which waves are counted | Number of waves | Sum of $1/V_j$ |
|---|---|---|
| Longer than a fixed length | grows like the volume | grows like the logarithm of the volume, without end ([Arrivals](Arrivals.lean) `fixed`, `fixed_not`) |
| Longer than a length that grows by any power of the volume, however small | grows like $V^{1/(1+\varepsilon)}$ | at most $(1+1/\varepsilon)/v$, where $v$ is the volume when the first wave comes in ([Arrivals](Arrivals.lean) `slowly`) |
| Longer than a fixed fraction of the universe | finite | finite, the case of the last study |

## Result 4. One bound for all waves together

There is also a statement about the state as a whole and not only about the matter. The trial solution gives each wave its quiet state and the matter the time $\tau$.

> **One bound for ever.** The distance between a solution and the trial solution, relative to the size of the state, stays below one number at all sizes. It is made of the distance at the start, the sum of the **costs** $\tfrac{27}{2}k\,e_j^2V_j+3e_j$ of the waves, and terms for the matter that are small if the start is late, all times a factor that depends on $\sum_je_j$ ([Sea](Sea.lean) `forever`). The number of waves does not appear. No solution grows without limit (`bounded`), and the matter of a solution that starts as the trial solution keeps to $\tau$ within this bound for ever (`clock`).

For this the sum of $1/V_j$ must be finite too, if the waves come in at one wavelength ([Explicit](Explicit.lean) `sums`). The number of waves drops out because the energies of different waves vary independently. Their squares add, like independent errors do ([Crowd](Crowd.lean) `spread`, `twice`).

## How large this is in our universe

For waves counted from a fixed wavelength on, each growth of the volume by the factor $e$ adds the following ([numbers](numerics.py)).

| Shortest wavelength | Shares | Costs | Growths by $e$ until the costs reach 1% |
|---|---|---|---|
| 1 km | $2\cdot10^{-27}$ | $10^{-2}$ | about one |
| 1000 km | $2\cdot10^{-39}$ | $10^{-17}$ | $7\cdot10^{14}$ |
| 1 light year | $2\cdot10^{-79}$ | $2\cdot10^{-67}$ | $5\cdot10^{64}$ |
| 2π Hubble lengths | $2\cdot10^{-123}$ | $3\cdot10^{-122}$ | $3\cdot10^{119}$ |

In the last row the shares are close to one over the entropy of the horizon, $3\cdot10^{-123}$. Others have argued that the entropy of the horizon limits how often an inflating universe can grow by such a factor (see [Prior work](#prior-work)). Whether the two are connected is not shown here.

For wavelengths well below a kilometre the bound of Result 4 says nothing. The costs contain the square of the energy of a wave. This may come from the model, in which the constraint sees only the total energy of all waves. Result 2 needs only the shares.

## What this says about time

1. **The number of waves is not what decides.** The time of the last study was not a product of keeping finitely many.
2. **The waves need not come to rest.** The last study explained the one time by waves that stop. That reason fails here, because new waves always move. The better reason is Result 1: the waves drop out of the law for the matter, and expansion dilutes what is left.
3. **Both directions are there.** The constraint has no preferred direction of $s$. The matter has the same time in the growing and in the shrinking part, with opposite signs. Which part we live in is still put in by hand.
4. **What is confirmed is conditional.** In this model Schrödinger's equation with one time follows from a constraint without time, for every solution with infinitely many waves that come in slowly enough. That the constraint describes our universe is assumed.

## Limits

- **A fixed shortest wavelength is not covered for all times.** The bounds grow with the logarithm of the volume. That is a limit of the proof. It does not show that the time fails. An estimate suggests that the time holds here too. For a solution near the trial solution, the energies of the waves vary independently, and their sum relative to the background varies by about $1/\sqrt V$. With that the leftover of Result 1 would add up to a finite amount. A proof needs a bound for all times on how many waves the constraint excites. The [next study](../forever/README.md) has it for waves with two levels each, the [capped](../capped/README.md) study for waves of any kind with a limit on their energy, and the [unlimited](../unlimited/README.md) study for gravitational waves without one.
- **Waves come in quietly.** Apart from the finitely many at the start, each new wave is in the state that a quantum field has in this expansion. That is the usual assumption, and nothing here explains it.
- **The mean energies are taken out.** For a fixed shortest wavelength they add a constant energy density, which is counted with that of empty space. Why the total is so small is not touched.
- **Results 2 to 4 are for small waves that do not act on each other or on the matter.** Result 1 allows waves that act on each other, but the bound on the leftover is proved for small waves only. The three constraints that say that the total momentum is zero are left out.
- **The matter has a bounded energy and is the same everywhere.** A field with finitely many momenta is included. Matter with infinitely many momenta is not.
- **The background is given**, and Result 2 needs $q\ge1$.
- **Limits can be zero.** Result 2 does not say how much of $C$ is left in the end. For solutions near the trial solution `clock` does.
- **`fade` and `state` speak of some sizes beyond every given one.** The limits of $E_C\pm iW_C$ in Result 2 hold for all large sizes.
- **Existence is not proved in Lean.** Between two entries finitely many waves take part and the constraint is a linear wave equation, for which solutions with smooth starts exist. A new wave multiplies the state by its quiet state. Lean has the explicit quiet states and the whole sequence of waves, but not the space of states with infinitely many amplitudes.

## Prior work

*Abstract* means that only the abstract was read, *search* that the statement is taken from a search result, and *memory* that nothing was fetched.

| Source | What it has | Relation |
|---|---|---|
| Chakraborty, Chakravarty, Godet, Paul and Raju, [arXiv:2303.16315](https://arxiv.org/abs/2303.16315) (read in full for the [map of the literature](../prior/cosmology.md)) | For positive energy of empty space and large volumes, the solutions of the full constraint are a universal phase times a functional of the shape of space. | **The nearest work.** It treats all of the geometry with its interactions. Here there are error bounds and matter with rest mass, in a much simpler model. |
| Kempf, [astro-ph/0009209](https://arxiv.org/abs/astro-ph/0009209) (full), and Brandenberger and Kamali, [arXiv:2203.11548](https://arxiv.org/abs/2203.11548) (in part) | With a fixed shortest wavelength, a wave takes part only once space has expanded enough. In the second work the space of states grows, and that breaks unitarity. | **The picture of waves that come in is Kempf's.** The waves to come are part of the space of states from the start in Kempf's work, as they are here. |
| Massar and Parentani, [gr-qc/9706008](https://arxiv.org/abs/gr-qc/9706008) (full) | The errors of Schrödinger's equation add up along the expansion. With ordinary matter this gives "a maximum time". | The same sum. Here it stays finite, with infinitely many waves. |
| Cortez, Mena Marugán, Velhinho and others, [arXiv:1004.5320](https://arxiv.org/abs/1004.5320), [arXiv:1106.5000](https://arxiv.org/abs/1106.5000) (search) | When the change of a field with infinitely many waves in an expanding space can be described in one space of states. | The difficulty described above for all waves at one size. |
| Kiefer and Singh 1991, with Kiefer's review [gr-qc/9312015](https://arxiv.org/abs/gr-qc/9312015) (text in part) | Schrödinger's equation from the constraint and its first corrections. A later text by Kiefer calls this formal, because the infinities of the field are not treated (search). | The leftover of Result 1 contains their correction. |
| Arkani-Hamed, Dubovsky, Nicolis, Trincherini and Villadoro, [arXiv:0704.1814](https://arxiv.org/abs/0704.1814), and Dubovsky, Senatore and Villadoro, [arXiv:0812.2246](https://arxiv.org/abs/0812.2246) (search) | A limit on the growth of an inflating universe set by the entropy of its horizon. | A similar number appears in the last row of the table above. |
| Bunch and Davies 1978 (memory) | The quiet state of a field in this expansion. | The explicit state of [Explicit](Explicit.lean). |

Seven searches were made for this part. None found the law of Result 1 with its two directions, a proof for every solution with infinitely many waves, or the condition on $\sum1/V_j$. That is weak evidence. The law is short, and someone who works on quantum cosmology could derive it. No priority is claimed.

## What Lean does not cover

- The step from Einstein's equations to the constraint, and the names: waves, matter, volume, wavelength, Hubble length and cosmic time.
- That solutions exist, and the space of states, as said above.
- That $\langle x,CKx\rangle$ changes as the product rule says, for the general $K$ of Result 1. For the waves of Result 2 this is proved ([Spent](Spent.lean) `moves`).
- That the number of waves longer than a fixed length is proportional to the volume.
- The numbers for our universe. The script computes them from measured constants.

## Files

| File | Contents |
|---|---|
| [Quiet.lean](Quiet.lean) | One wave in a bell-shaped state, by algebra alone. Imports Mathlib only. Six audited declarations. |
| [Crowd.lean](Crowd.lean) | Any number of waves, whose variations add like independent errors. Imports `Quiet`. Three. |
| [Joint.lean](Joint.lean) | How an error grows between two entries, and when a wave comes in. Imports `Stays`. Two. |
| [Entry.lean](Entry.lean) | A sequence of waves that come in, and how their shares fall. Imports `Crowd` and `Exact`. Three. |
| [Ahead.lean](Ahead.lean) | The trial solution and what it misses. Imports `Entry` and `Runs`. Four. |
| [Matter.lean](Matter.lean) | The matter of the trial solution turns with one time. Imports `Ahead`. Four. |
| [Toll.lean](Toll.lean) | What each wave costs. Imports `Matter`. Seven. |
| [Endless.lean](Endless.lean) | A solution stays near the trial solution, however many waves come in. Imports `Joint` and `Toll`. Six. |
| [Sea.lean](Sea.lean) | Result 4. Imports `Endless`. Four. |
| [Regardless.lean](Regardless.lean) | Result 1. Imports Mathlib only. Five. |
| [Spent.lean](Spent.lean) | The expansion uses up the energy of the waves. Imports `Sea` and `Regardless`. Five. |
| [Exactly.lean](Exactly.lean) | Result 2 for the two numbers. Imports `Spent`. Four. |
| [Dwindle.lean](Dwindle.lean) | Result 2 for the state. Imports `Exactly`. Two. |
| [Explicit.lean](Explicit.lean) | Our universe with infinitely many waves, explicitly. Imports `Exactly`. Four. |
| [Arrivals.lean](Arrivals.lean) | The two counting laws of Result 3. Imports `Regardless` and `Exact`. Three. |
| [numerics.py](numerics.py) | Floating point. The law with random contents that do not commute with each other, one strongly excited wave with a shrinking part, and the numbers for our universe. |
