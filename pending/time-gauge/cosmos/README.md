# Does time come out of every state of a universe like ours?

31 December 2026 · Research notes · Unreviewed, with Lean checks

**Yes, if gravity is only the size of space. Take general relativity for a universe that is the same at every place, filled with light, matter at rest and the energy of empty space, as ours is on large scales. Its quantum equation has no time in it. Every solution is exactly the sum of two parts. In one the universe expands, in the other it contracts. In each part the content changes by Schrödinger's equation, and a body at rest ages by the time that relativity gives it. Nothing is asked of the solution. The error is proved to be tiny for a universe of the size that we can see: below $10^{-44}$ for a hydrogen atom from the time of the first atoms until today.**

- **What is new compared with the earlier pages.** The size of the universe was a clock there too ([Anyuniverse](../light/Anyuniverse.lean)), but the bound was useless for a universe as large as ours. Here it is not. For the inside of a black hole there is a similar theorem ([Askedbody](../holes/Askedbody.lean)), but it needs a question about the sizes of space and leaves slow waves out. Here neither is needed.
- **With one condition at the size zero there is only one history.** If the state is zero where space has the size zero, the contracting and the expanding part are the two halves of one history. The body's time runs through from before to after without a jump.
- **The amount of matter need not be known.** A state can be spread over universes with very different amounts of matter. Then each amount has a universe of its own and a time of its own, and questions that do not ask for the amount find a mixture of these.
- **What is put in.** That a body at rest has the energy that relativity says. So how fast each clock runs is not derived. What comes out is that a state without time contains the clock at all its ages, one for each size, in the right order and with the right distances.

Part of [Which part of a quantum clock fixes the history?](../README.md)

## The equation

Space has a size $a$, with $a=1$ today. The state $\Psi(a)$ gives the state of the content at each size. There is no time in it. The equation of Wheeler and DeWitt is

$$\Psi''+\bigl(K^2p(a)^2+2K\,h(a)\bigr)\Psi=0 .$$

- $p^2=\Omega_r+\Omega_m a+\Omega_k a^2+\Omega_\Lambda a^4$ is the right side of Friedmann's equation times $a^4$, for light, matter, curvature and the energy of empty space.
- $h$ is the energy of the content for conformal time, in units of $\hbar H_0$. Only the difference from the mean stands here, because the mean is in $p^2$. A body at rest with the inner energy $H$ has $h=aH$. Light has a constant $h=L$.
- $K=3Vc^2H_0/(4\pi G\hbar)$ is the action of the universe in units of $\hbar$. For the volume that we can see (a ball with the radius $c/H_0$) it is the square of the Planck energy divided by $\hbar H_0$, about $7\cdot10^{121}$.

## What is proved

All statements hold between two sizes $0\le\alpha<\beta$ between which the universe does not stop, so $p>0$. If there is light, $\alpha$ may be zero. They hold for every solution $\Psi$. The start can be any state with any slope, and for each there is a solution ([Everyuniverse](Everyuniverse.lean) `there_are`).

> **Two parts.** The state is exactly the sum of an expanding and a contracting part ([Onesize](Onesize.lean) `sum_is`). The difference of their weights is the same at every size, exactly ([Everysize](Everysize.lean) `kept_amount`).

> **Schrödinger's equation.** In the expanding part the content at every size is what Schrödinger's equation makes of the content at the first size. In the contracting part the same holds with the sizes in the opposite order. The error is at most a number times $1/K$, and the number does not depend on the state ([Everysize](Everysize.lean) `expands`, `contracts`, [Everyage](Everyage.lean) `every_state`).

> **The time is the one of relativity.** A body at rest has the age $\tau(a)=\int a\,da/p$ at the size $a$ ([Everyage](Everyage.lean) `body_ages`). Put the other way round, the size as a function of this age obeys Friedmann's equation ([Everyuniverse](Everyuniverse.lean) `relativity`). Light goes on by conformal time, so against the bodies it slows down like $1/a$, which is the redshift (`time_comes_out`, `redshift`).

> **A mixture.** Ask any question about the content and see the size through a smooth window. The answer is the sum of the answers of the expanding and of the contracting universe, up to a number times $1/K$ ([Twohistories](Twohistories.lean) `mixture`).

> **Any amount of matter.** Let the state be spread over finitely many amounts of matter and light that never change. The part with each amount is exactly a state without time of a universe with this amount. Questions that do not ask for the amount find no superposition, exactly. So their answers are those of a mixture over amounts and directions, and in each part the universe expands or contracts as Friedmann's equation says for its amount ([Amounts](Amounts.lean) `own_universe`, `any_amount`). At the same size a body is older in the universe that contains less (`older`).

> **A universe that only expands goes on doing so.** If the contracting part is zero at one size, it is at most of the order $1/K$ at all others ([Everysize](Everysize.lean) `goes_on`).

> **One state, one history.** Let the sizes reach down to zero, in a universe with some light. Let the state meet a condition $c\,\Psi(0)=d\,\Psi'(0)$ with real numbers $c$ and $d$. For $d=0$ the state is zero there, as DeWitt proposed in 1967. Then there is one solution $\varphi(t)$ of Schrödinger's equation for all times $t$ before and after zero, and the state contains nothing else. The expanding part has the content $\varphi(\tau(a))$ and the contracting part $\varphi(-\tau(a))$, up to a phase and an error of the order $1/K$. Here $\tau(a)$ is the time of relativity since the size zero. For every content there is such a state ([Onestory](Onestory.lean) `one_history`, `for_every`).

Without the condition the two parts of a state can have different contents that have nothing to do with each other. With it, a question about the content at one size finds the same body at two times, $\tau$ and $-\tau$. If a clock is part of the content, it tells the two apart.

Two things that could have mattered do not. The size and its momentum do not commute, so the equation can be written in several orders. Other orders change the energy of the content only by a number that is the same for all its states and is of the order $1/K$ ([Everyuniverse](Everyuniverse.lean) `any_order`). And an energy that is the same for all states of the content can be counted in $p^2$ or in $h$ (`regroup`).

## In numbers

[everysize.py](everysize.py) solves the equation for a body with two levels and a wave of light, for a strongly mixed start, and compares both parts with Schrödinger's equation.

| $K$ | cosmic time | no ageing | conformal time |
|---|---|---|---|
| 100 | 0.225 | 0.95 | 1.56 |
| 200 | 0.122 | 1.00 | 1.50 |
| 400 | 0.064 | 1.02 | 1.47 |
| 800 | 0.033 | 1.04 | 1.45 |

These are the largest errors of the expanding part if the body is given this age. Only the time of relativity fits better and better. The error times $K$ stays about the same for every start.

For our universe no wave can be computed, but the error has a simple leading term. It is about $(E/E_P)^2$, where $E$ is how far apart the energies of the body are and $E_P$ is the Planck energy.

| Body, from $a=1/1100$ to today | Leading term | Proved bound |
|---|---|---|
| Hydrogen atom, 13.6 eV | $1.3\cdot10^{-54}$ | $4.4\cdot10^{-45}$ |
| A gram of matter with an energy known to 1 joule | $2.8\cdot10^{-19}$ | $9.4\cdot10^{-10}$ |
| Energy at which the error is one percent | 0.1 Planck energies, two micrograms | $3\cdot10^{3}$ joules |

[onestory.py](onestory.py) puts a clock with fifteen levels beside a body with two levels and lets the state be zero at the size zero. It asks the state without time what the body does when the clock shows a given time ($K=12000$). The size is not asked.

| The clock shows | How often | Body, in the state without time | Body, by Schrödinger's equation at this time | Body, if the two parts have different contents |
|---|---|---|---|---|
| −0.712 | 0.03 | 0.958 | 0.979 | 0.314 |
| −0.356 | 0.15 | 0.787 | 0.799 | 0.098 |
| 0 | 0.13 | 0.500 | 0.500 | 0.218 |
| 0.356 | 0.15 | 0.213 | 0.201 | 0.211 |
| 0.712 | 0.03 | 0.042 | 0.021 | 0.041 |

The numbers are the chance of one answer of the body. The third and the fourth column differ by at most 0.021, because such a clock is not perfectly sharp. The last column belongs to a state that does not meet the condition. For our universe from the size zero until today the proved bound for a hydrogen atom is $2\cdot10^{-43}$.

The square of the energy is a real effect. More energy makes the universe expand faster, so it has another age at the same size. This is why the amount of matter has to be treated by itself. For everything whose amount never changes this is done, and then the spread of the amount has no limit.

## Why it works

1. The two parts are defined by $\Psi$ and its slope. Each passes a little into the other, and what passes over carries the phase $2K\sigma$ with $\sigma'=p$.
2. This phase turns very quickly, so what passes over averages out. Integration by parts makes this exact and gives the error $1/K$ ([Branchtime](Branchtime.lean) `near`).
3. For this the weight of both parts has to stay bounded. The simple bound contains the exponential of the energy. For one atom over the age of the universe that would be $e^{10^{34}}$, which no $K$ can make up for. But the energy of the state in the direction of the size changes only by the slopes of $p$ and $h$. The bound that follows from this does not contain the energy of the content ([Sizeweight](Sizeweight.lean) `weight_le`).

## What this does not show

- **Gravity is only the size of space.** There are no waves of gravity, no clumps, no places. General relativity has an equation for each place. Here there is one for all.
- **The condition at the size zero is put in.** The equation does not ask for it. A condition that acts on the content would change the content there. And all this holds for the order of the factors in which the equation has no term with $\Psi'$. Most other orders have such a term, and it is singular at the size zero. Whether general relativity can be used at all at such small sizes is not known.
- **A universe that stops and turns around is left out at the turn.**
- **Not everything is spread freely.** The energy of what is watched has to be known to better than the Planck energy. Only amounts that never change can be spread without limit, and only finitely many of them are treated. That matter turns into light, as in stars, is not covered for the universe as a whole.
- **If one of the two parts is very weak, the bound says little about it,** because the error is compared with both together.
- **The volume matters.** The error goes like one over the volume of space. For a universe the size of a room nothing would follow.
- **No arrow.** Nothing prefers the expanding part, and the theorem treats both alike. Also in the one history of `one_history` nothing says which end is the earlier one. Questions that see the size as sharply as $1/K$ could find both together. In our universe this is far below the Planck length.
- **The clock rate is put in** with the energy of the content.
- The content has bounded energies.

## Prior work

That time comes out of this equation in some limit is old. What was not found in print is a proof with a bound for every state, or a bound that is small for a universe like ours. No priority is claimed.

| Source | What it has | Relation |
|---|---|---|
| Banks 1985; Halliwell and Hawking 1985, [Phys. Rev. D 31, 1777](https://doi.org/10.1103/PhysRevD.31.1777) | Schrödinger's equation for matter from the equation without time, if the state is one quick wave. | The idea behind all of this. The quick wave is chosen there. |
| Vilenkin 1989, [Phys. Rev. D 39, 1116](https://doi.org/10.1103/PhysRevD.39.1116) | The expanding and the contracting part, and the kept current between them. | `kept_amount` is this current, with the content in it. Known from its abstract and from later papers. |
| Massar and Parentani 1999, [arXiv:gr-qc/9812045](https://arxiv.org/abs/gr-qc/9812045) | The same equation with matter, written exactly as a pair of equations for an expanding and a contracting part, for every level of the matter with its own momentum. So each energy has its own expansion. Schrödinger's equation in a time follows for states with a narrow spread of the energy. The passing between the parts is estimated. | The nearest work. The split and the idea of `Amounts` are there. New here are a proved bound for every state, the number in it, the mixture for questions, and states that are spread over many amounts of matter, each with its time. |
| [Mostafazadeh 1998](https://consensus.app/papers/details/w:cb99e16e-bf43-4b5f-8709-cebf3f04d7d1/?utm_source=claude_desktop) | The equation for one size and a massive field as an exact equation for two parts. Read in the abstract only. | Near `Onesize`. |
| Halliwell 1989, [Phys. Rev. D 39, 2912](https://doi.org/10.1103/PhysRevD.39.2912); Kiefer, [arXiv:gr-qc/9312015](https://arxiv.org/abs/gr-qc/9312015) | The two parts become a mixture if many small waves keep a record and are not asked. | Near `mixture`. Here no record is needed, because the question does not see the size as sharply as $1/K$. For sharper questions a record is needed there and here. |
| [Gielen and Menéndez-Pidal 2020](https://consensus.app/papers/details/w:743e71ed-c700-4439-b49d-b3a18d4645da/?utm_source=claude_desktop), [2022](https://consensus.app/papers/details/w:a4315ede-c069-498d-af65-ba8b5b64912a/?utm_source=claude_desktop) | Different clocks in one universe give different quantum theories, above all near the beginning. | Here the size is used. At the size zero a condition is put in. |
| [Rotondo and Nambu 2019](https://consensus.app/papers/details/w:9f3d9680-8514-44ee-a7b7-f195d1287abb/?utm_source=claude_desktop) | The time of a clock made of matter in such a universe is cosmic time, if the two parts do not disturb each other. | Near `body_ages`. They ask how the size changes in the time of the clock. |
| DeWitt 1967, *Phys. Rev.* 160, 1113 | The condition that the state is zero at the size zero. Cited from memory. | The condition of `one_history`. |
| Gielen and Turok 2016, [arXiv:1510.00699](https://arxiv.org/abs/1510.00699) | A universe with light passes through the size zero. The equation is solved exactly and goes on around zero through complex sizes. They reject the condition that the state is zero. Small waves on top are treated step by step. | Another way through the size zero. There is no content with a clock whose history is followed. |
| Piazza and Vareilles 2025, [arXiv:2505.08703](https://arxiv.org/abs/2505.08703) | A universe with light turns around near the size zero, in the time of a test clock. The later sections were read in a summary. | The same physical picture. It is computed for wave packets, without a bound. |
| [arXiv:1504.08156](https://arxiv.org/abs/1504.08156) | Bounds for the error of approximate solutions for a universe with one size. | The same kind of bound, without a content that changes. |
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
| [onestory.py](onestory.py) | A clock and a body in such a state, computed and compared with one history. Floating point |
| [everysize.py](everysize.py) | The equation solved on a computer, and the numbers for our universe. Floating point |
