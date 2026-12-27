# Can a pair whose own energy curves the spacetime still change?

26 December 2026 · Research notes · Unreviewed, with Lean checks

**Yes, on one condition: the energy of everything together must not be negative in either state of the pair.** In the study of [a universe with matter](../matter/README.md) a pair of quantum systems kept changing in a timeless universe, but it was a guest there. Other matter curved the spacetime, and the energy of the pair was left out. Here the pair counts.

- **The energy of the pair fits Einstein's equations.** It is conserved in every curved spacetime, as a source of gravity has to be.
- **Energy and change compete.** The more of the pair's weight is energy, the less can pass between its two parts. A pair with the largest possible energy does not change at all.
- **The pair can carry a universe by itself.** There is an explicit expanding universe that contains only clocks and the pair. Its energy alone makes the universe expand, and time passes for it.
- **That universe treats gravity as classical, and this turns out to matter.** With classical gravity, two allowed states cannot be added, which contradicts quantum theory. If the size of the universe is a quantum quantity too, states can be added again, and the size becomes the clock. Then the pair changes for ever exactly if the energy of everything together is not negative in either of its two states. Otherwise the change dies out while the universe is still tiny.
- **The pair feels its own gravity.** With the size of the universe as the clock, it swings faster than a pair whose energy does not count, by a factor of at most $\sqrt2$.

The size of the universe as a clock for its contents is an idea of DeWitt from 1967, and most of the physics here is known. See [Prior work](#prior-work). The results are for a pair at rest in a flat universe that expands evenly, except where a theorem says otherwise.

Part of [Which part of a quantum clock fixes the history?](../README.md)

## The input

The universe is timeless. Its state obeys constraints, and time can only be a relation between what clocks read and what the rest does. The clocks read ten numbers, four for the event and six for how they are turned and how fast they move. The **pair** consists of two two-level systems that share one excitation. The amplitudes $\omega$ belong to the first part and $\pi$ to the second.

The pair obeys seven constraints. In six of them its parts do not interact. The seventh is Dirac's equation, which the matter study derived from the other six:

$$\sum_k\eta_k\,\tilde\sigma_kP_k\,\omega=\mu\,\pi,\qquad\sum_k\eta_k\,\sigma_kP_k\,\pi=\nu\,\omega .$$

Here $P_k$ are the four shifts of the clocks and $\eta_k=\pm1$ their signs. For $\mu=m$ and $\nu=-m$ the number $m$ is the mass. The interaction with strength $m$ moves the excitation between the parts.

## Result 1. The energy of the pair is conserved in every spacetime

The energy and the momentum of the pair are the ten numbers

$$T_{ab}=\tfrac i4\bigl[\alpha(\omega^\dagger\tilde\sigma_bP_a\omega+\omega^\dagger\tilde\sigma_aP_b\omega)+\beta(\pi^\dagger\sigma_bP_a\pi+\pi^\dagger\sigma_aP_b\pi)\bigr]+\text{conjugate},$$

where $\alpha$ and $\beta$ are the weights of the two parts, and $\alpha\mu+\beta\nu^*=0$. For $\mu=m$ and $\nu=-m$ both weights are one.

> **Conserved.** If the pair obeys its seven constraints, then $\sum_b\eta_bP_bT_{ab}=0$ in every curved spacetime ([Both](Both.lean) `conserved`).
>
> **Gravity from light.** If light is focused in proportion to the energy of the pair that it meets, then Einstein's equations hold in full with the pair as the source, up to a cosmological constant (`source`).

Two steps carry the proof. The curvature acts on each part only through Ricci's numbers, the part of the curvature that Einstein's equations contain ([Pull](Pull.lean) `meets`). And each part by itself obeys an equation of second order, in which the curvature adds a quarter of its total to the square of the mass (`second`).

> **All ten constraints give no matter.** In the special spacetimes where the pair can obey all ten constraints, its $T_{ab}$ is a fixed number times the interval, as for a cosmological constant (`empty`).

## Result 2. What bends spacetime and what changes compete

Let $\mathrm{tr}\,T$ be the trace of $T_{ab}$, and let $X$ be the weight that passes from one part to the other for each unit of volume and time.

> At every reading, in every spacetime,
>
> $$(\mathrm{tr}\,T)^2+(\alpha X)^2=\alpha^2|\mu|^2\,\ell^2,$$
>
> where $\ell$ is the length of the whole flow of the excitation, measured by the interval (`compete`).
>
> If Einstein's equations hold with the pair as the source, $\mathrm{tr}\,T$ is the total curvature beyond that of empty space, up to a constant (`budget`).

So for a given flow, the pair can put its weight into the total curvature or into change, and more of one means less of the other. Both come from the overlap $\omega^\dagger\pi$ of the two parts. One is its imaginary part and the other its real part.

The statement holds at each moment. In a state that swings, $X$ changes its sign again and again, and it is zero at the turning points.

## Result 3. A universe with nothing but clocks and the pair

Take a flat universe that expands like one filled with dust. Let the pair be at rest in it, with

$$\omega=H(A\cos\theta+iB\sin\theta)\,\chi,\qquad\pi=H(A\sin\theta-iB\cos\theta)\,\chi .$$

Here $H$ is the rate of expansion, $\theta$ grows at the rate $m$ in cosmic time, and $A$ and $B$ are real numbers.

> 1. The pair obeys its seven constraints ([Alone](Alone.lean) `seven`). Its energy density is $2mAB\,|\chi|^2H^2$. It has no pressure and no flow of energy (`energy`).
> 2. Einstein's equations hold at a reading, with no other matter, exactly if $16\pi G\,m\,AB\,|\chi|^2=3$ (`alone`). This stays true at every reading that the clocks can reach from there (`everywhere`). So $A$ and $B$ need the same sign.
> 3. The state of the pair changes along every direction slower than light exactly if $A^2\neq B^2$ (`passes`).
> 4. For every mass and every strength of gravity there is such a universe in which time passes (`lives`).

The share of the first part is $\tfrac12(1+s\cos2\theta)$ with $s=\frac{A^2-B^2}{A^2+B^2}$, and the energy is the fraction $e=\frac{2AB}{A^2+B^2}$ of the largest value possible. Then $e^2+s^2=1$ (`most`). At $e=1$ nothing changes. At $e=0$ the swing is complete and the energy is zero. The state that swings in the [matter](../matter/README.md) study has $B=0$. It would not curve anything.

> **The spacetime does not show whether time passes for the pair.** Two states with the same product $AB$ curve the spacetime in the same way. One of them can stand still while the other swings (`hidden`).

So a clock that only measures the geometry cannot tell. One has to look at the pair.

## Why this universe is not the last word

Einstein's equations fix the strength of the state. So a state cannot be multiplied by a number, and

> **two allowed states cannot be added.** If $(A,B)$ and $(A',B')$ solve Einstein's equations, then $(A+A',B+B')$ does not (`no_sum`).

Quantum theory needs sums of states. Results 1 to 3 therefore treat the pair as a classical wave whose average energy bends a classical spacetime. The remedy is to give up the classical spacetime.

## Result 4. The size of the universe as a quantum clock

For this universe Einstein's equations reduce to one number, the square root $s$ of the volume that contains the pair. Its speed obeys

$$\Bigl(\frac{ds}{dt}\Bigr)^2=6\pi G\,E,$$

where $E$ is the energy in this volume, which stays the same (`speed`). In quantum theory the speed becomes a derivative and $E$ becomes an operator. The result is a constraint without time, in which the energy of the geometry and that of the contents add up to zero:

$$\tfrac{3\pi}{2}G\hbar^2\,\frac{\partial^2\Psi}{\partial s^2}+\hat E\,\Psi=0 .$$

This is DeWitt's equation for a universe of dust, with the masses as an operator, for flat space. The operator of the pair has the energies $+m$ and $-m$, and the average of it is the energy of Result 3 ([Grow](Grow.lean) `mean`). Other matter at rest adds a mass $M$. So the two states of the pair belong to the total energies $M+m$ and $M-m$. The equation is linear, and its solutions can be added. Now the size $s$ is the clock.

> **When time goes on.** Take a universe that grows, and a state in which both energies occur. If $M\ge m$, the share of the first part swings for ever. If $M<m$, it settles at one half ([Grow](Grow.lean) `goes_on`, `swings`).

The reason is short. A part of the state with a positive energy is a wave in $s$. A part with a negative energy has no wave, because no universe can expand with it. It dies out if it is to stay bounded (`dies`). Then only one energy is left, and one energy alone shows no change. The theorem holds for any two different energies, since $M$ and $m$ can be chosen to match them.

**What this means for a pair by itself depends on where energy is counted from.** Gravity feels the total, so the zero matters here, unlike in the rest of quantum theory.

- If the energies are $+m$ and $-m$, as in Dirac's equation for one particle, then $M=0$. The change dies out when the volume is about $\tfrac{3\pi}2G\hbar^2/m$, with the speed of light as one. For the mass of an electron this is about $5\cdot10^{-82}$ cubic metres, far less than an atomic nucleus. Result 3 said that the swing goes on for ever. So the classical treatment of gravity gives a different answer to the main question.
- If empty space is counted as zero, as is usual in particle physics, the two states are empty space and a particle with its antiparticle, with the energies $0$ and $2m$. Then $M=m$, and the change goes on.

> **The time of the pair.** Between two parts with energies $E_1$ and $E_2$ the phase grows as $(E_1-E_2)\,t$, with one time $t=s/(\sqrt{E_1}+\sqrt{E_2})$ in units where the constant is one (`clock`).
>
> **Its own energy makes the pair swing faster.** Let $\Omega$ be the rate of the swing for each unit of $s$, and $\Omega_0=m/\sqrt M$ the rate if the energy of the pair is not counted. For $M\ge m$ it is
>
> $$\Omega_0<\Omega=\sqrt{M+m}-\sqrt{M-m}\le\sqrt2\,\Omega_0,$$
>
> with equality on the right exactly for $M=m$ (`faster`).

For $M=2m$ the pair is 3.5 % faster, and for $M=25m$ 0.02 % ([numerics](numerics.py)). So the usual Schrödinger equation comes back when other matter dominates, and the pair is then a small system that reads the universe as its clock.

## What this says about emergence

1. **A system can be read against a clock that it moves itself.** In Result 4 the clock is the size of the universe. The pair takes part in driving it, and still changes relative to it. Nothing outside the constraint keeps the time.
2. **There is a price, and it is exact.** The total energy must not be negative in either state. The share of a pair that fails this settles for good, although the universe keeps growing.
3. **Whether time passes can depend on whether gravity is quantum.** For the same pair, classical gravity says for ever and quantum gravity in this simple form says no.
4. **Time comes out close to the usual one only for small systems.** The heavier the rest of the universe, the closer the pair is to Schrödinger's equation. The corrections are the pair's own gravity.

For the main question of this folder: time as a relation between a clock and a system survives when the system bends the spacetime that the clock measures. That is shown by examples and not for spacetimes in general. It does not show that time in our universe arises in this way.

## Limits

- **Only evenly expanding, flat universes are solved.** Results 1 and 2 hold in every spacetime. Results 3 and 4 have a pair at rest that is the same everywhere in space.
- **Result 4 quantizes one number.** The shape of space and all waves are left out. Such a cut is common, but it is not known to be a good approximation to a full theory of quantum gravity.
- **The order of the factors is a choice.** The constraint is taken in the form that is simplest in $s$, with the time at rest as the unit. DeWitt made the same choice. The sign of the energy and with it the condition of Result 4 come from the classical law. The rates for small universes could change with another choice.
- **"Bounded" and "growing" are conditions.** The parts of the state that grow without limit or that describe a contracting universe are left out by hand.
- **One pair is not a quantum field.** Mixing positive and negative energies is allowed for one particle. In a quantum field it means that pairs of particles appear, and the second reading of the energies above is then the better one. The study of [a field](../many/README.md) confirms this and shows when all its parts share one time.
- **The volume has to be finite** for the energy in it to make sense. In a flat universe one has to choose a region, or let space close on itself.
- **Light is still an input.** That light is focused in proportion to energy is assumed in Result 1.
- **The six constraints without interaction, Dirac's equation for the pair, quantum theory and the clocks** are inputs, as in the matter study.

## Prior work

*Text* means that the relevant parts of the text were read, *abstract* that only the abstract was read, *search* that the statement is taken from a search result, and *memory* that nothing was fetched.

| Source | What it has | Relation |
|---|---|---|
| DeWitt 1967, [Physical Review 160, 1113](https://doi.org/10.1103/PhysRev.160.1113) (text of sections 7 and 8 in part) | The quantized Friedmann universe with dust. The particles have inner clocks, so that their mass is an operator. The wave equation in the power 3/2 of the radius. The geometry can be read as the clock for the matter, and the matter as the clock for the geometry. | **The equation and the idea of Result 4.** His universe is closed, and he requires that the masses fit the allowed sizes. The condition on the sign of the energy and the factor $\sqrt2$ were not found in the parts read. |
| Finster and Hainzl, [arXiv:0809.1693](https://arxiv.org/abs/0809.1693) (text) and [arXiv:1101.1872](https://arxiv.org/abs/1101.1872) (text in part) | Dirac particles as the only matter in an evenly expanding universe with classical gravity. The states turn like a vector of fixed length, dust is the limit of zero momentum, and the oscillations can prevent the big bang. | **The nearest work for Result 3**, and more general. That $e^2+s^2=1$ follows from their fixed length. |
| Isham and Nelson 1974 (search) and Christodoulakis and Zanelli, [Physical Review D 29, 2738](https://doi.org/10.1103/PhysRevD.29.2738) (abstract) | A Dirac field and an evenly expanding universe, both quantized. | The full version of the model of Result 4. It may contain the condition on the energy. |
| Rotondo and Nambu, [arXiv:1901.02767](https://arxiv.org/abs/1901.02767) (text in part) | A flat quantum universe with a cosmological constant. A clock of two energy states of a field is read in it, and its time agrees with cosmic time for large volumes. | The same question with another clock. No condition on the sign of the energy was found. |
| Vishal and Nandy, [arXiv:2605.06093](https://arxiv.org/abs/2605.06093) and [arXiv:2610.21528](https://arxiv.org/abs/2610.21528) (text in part) | Page and Wootters' relation between clock and system in an empty universe that expands unevenly. The clock is the unevenness. | The same view of time, and the same step of taking a square root of the constraint, without matter. |
| Lawrie, [arXiv:1108.1672](https://arxiv.org/abs/1108.1672) (search) | A flat universe with dust, where two choices of the clock disagree about the big bang. | A warning. Result 4 uses one choice of clock. |
| Finster, Smoller and Yau 1999 (memory) | Pairs of Dirac particles held together by their own gravity. | The static counterpart. |
| Schrödinger 1932, Lichnerowicz 1963 (memory) | The equation of second order with a quarter of the total curvature. | The second step of Result 1. |
| Belinfante 1940, Rosenfeld 1940, Tetrode 1928 (memory) | The energy and momentum of a Dirac field. | The $T_{ab}$ of Result 1. That it is conserved is a textbook fact. |
| Recent papers on classical gravity with quantum matter, such as [arXiv:2511.07753](https://arxiv.org/abs/2511.07753) and [arXiv:2605.24103](https://arxiv.org/abs/2605.24103) (search) | That averages of the energy are a poor source when the energy is spread widely. | Agrees with the difference between Results 3 and 4. |

Six searches were made. None found the condition of Result 4 stated in this form. That is weak evidence, and someone who works on quantum cosmology would find it easy to derive. No priority is claimed.

## What Lean does not cover

- The names: energy, momentum, pressure, dust, mass and the size of the universe. Lean proves the equations between the functions.
- The step from the classical law for $s$ to the constraint of Result 4, with the choices listed under Limits. Lean has the law on one side (`speed`) and the solutions of the constraint on the other. The constant $3\pi G\hbar^2/2$ was compared with DeWitt's equation (7.14).
- The formula for the share in Result 3. Lean has the amplitudes, the weights and the identity `most`.
- That a universe with a pair at rest is the only kind possible. Pairs that move, or closed universes, are not treated.

## Files

| File | Contents |
|---|---|
| [Pull.lean](Pull.lean) | What the curvature does to one part of the pair, and its equation of second order. Imports [Flow](../matter/Flow.lean) and [Source](../broken/Source.lean). Four audited declarations. |
| [Load.lean](Load.lean) | What one part carries, and how much of it leaves a point. Imports `Pull`. Two. |
| [Both.lean](Both.lean) | The energy and momentum of the pair: conserved, in competition with change, the source of Einstein's equations. Imports `Load` and [Swing](../matter/Swing.lean). Six. |
| [Alone.lean](Alone.lean) | The universe with only clocks and the pair. Imports `Both` and [Filled](../matter/Filled.lean). Fourteen. |
| [Grow.lean](Grow.lean) | The size of the universe as a quantum clock. Imports Mathlib only. Eleven. |
| [check.py](check.py) | Exact arithmetic, with no Lean result used. The curvature identities with random curvatures, the energy of the pair from the frame at rest, Einstein's equation for the expansion, and the rates of Result 4. |
| [numerics.py](numerics.py) | Floating point. Solves the constraint of Result 4 step by step and finds the share that settles or swings. |
