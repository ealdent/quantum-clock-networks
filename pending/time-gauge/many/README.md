# Does a quantum field that drives the expansion still have a time?

26 December 2026 · Research notes · Unreviewed, with Lean checks

**For a field at rest, all its parts share one exact time if and only if the expansion of the universe speeds up. With ordinary matter the expansion slows down. Then the field keeps changing, but no time is exact. If the energy of empty space is negative, nothing lasts.** This is proved in a model with one number for the size of the universe. The study of [a pair whose own energy curves the spacetime](../own/README.md) had a single pair of quantum systems, and its answer depended on where energy is counted from. Here a quantum field takes the place of the pair.

- **A field settles where energy is counted from, up to one number.** That number is the energy density of empty space. The choice that stopped all change in the last study is not allowed for a field with finitely many momenta.
- **If the energy density of empty space is negative, nothing lasts.** Every state that stays bounded dies out while the universe grows, whatever it contains.
- **If it is zero and the universe is filled with ordinary matter or radiation, there is no exact time.** No function of the size of the universe can serve as the time $t$ in Schrödinger's equation for all parts of the field at once. The misfit does not die out. It grows without limit. With matter at rest the field still changes for ever.
- **If it is positive, there is one exact time.** All parts of the field then follow Schrödinger's equation in the same time, with an error that goes to zero. This time is the usual cosmic time, and it never ends.
- **The dividing line is the acceleration.** Take any background whose energy thins out like a fixed power of the volume and whose pressure is less than its energy density. A field at rest has an exact time if and only if that background makes the expansion speed up. This holds in three dimensions, with the volume as the clock. Light can have an exact time without it: [Blommaert and Chen](https://arxiv.org/abs/2602.22153) have an example in two dimensions, and the [next study](../waves/README.md) has the general law.

Schrödinger's equation is not assumed here. It follows from a constraint that contains no time, and what fills the universe decides whether it follows exactly.

The misfit is far too small to measure. For two protons in a region as large as the observed universe it adds up to a phase of about $10^{-40}$. So it matters for the question of principle only. The field in the model has finitely many momenta. See [Limits](#limits) and [Prior work](#prior-work).

Part of [Which part of a quantum clock fixes the history?](../README.md)

## The input

The universe is timeless. Its state $\Psi$ depends on the size of the universe and on the field, and it obeys one constraint in which the energy of the expansion and that of the contents add up to zero. With $s$ for the square root of the volume and units in which the constant $3\pi G\hbar^2/2$ is one, this is

$$\frac{\partial^2\Psi}{\partial s^2}+\bigl(k^2s^{2q}+\hat E(s)\bigr)\Psi=0 .$$

This is the constraint of the [last study](../own/README.md), with two changes.

**The field.** The operator $\hat E(s)$ is the energy of a field of particles with spin one half and mass $m$. For finitely many momenta it is a sum with one term for each momentum and spin, and each term is a pair like the one before: an excitation in one of two parts,

$$\hat E(s)=\sum_j\Bigl[mX_j+\kappa_js^{-2/3}Z_j+\sqrt{m^2+\kappa_j^2s^{-4/3}}\Bigr].$$

$X_j$ moves the excitation between the two parts, $Z_j$ is $+1$ in the first and $-1$ in the second, and $\kappa_js^{-2/3}$ is the momentum, which shrinks as lengths grow like $s^{2/3}$. The last term sets the lowest energy to zero. The parts interact with the size and through it with each other. In the last study there was one term, and the zero of its energy was left open.

**The background.** The term $k^2s^{2q}$ is the energy of everything else that drives the expansion. The number $q$ says how it changes with the size.

| What drives the expansion | $q$ | Pressure divided by energy density | Expansion |
|---|---|---|---|
| Radiation | $-1/3$ | $1/3$ | slows down |
| Matter at rest | $0$ | $0$ | slows down |
| The dividing line | $1/3$ | $-1/3$ | constant speed |
| Empty space with positive energy | $1$ | $-1$ | speeds up |

## Result 1. A field fixes the zero of energy, up to one number

Gravity feels the total energy, so it matters where energy is counted from. Empty space must look the same to every observer who moves at a constant speed.

> **Pressure.** One moving observer sees the same energy density as one at rest exactly if the pressure of empty space is minus its energy density ([Zero](Zero.lean) `same`).
>
> **One number.** Then the energy of empty space is a fixed number $\rho$ times the volume (`volume`).
>
> **Finitely many momenta.** If the lowest energy stays bounded as the universe grows, as it does for finitely many momenta, then $\rho=0$ and the lowest energy is zero at every size (`lowest`). Counting from the middle, with $\pm m$ for the two states of a pair, is excluded (`middle`).

The last study left open whether the two energies of a pair are $\pm m$ or $0$ and $2m$. For a field it is the second. An empty state with the energy zero exists at every size, no state has less, and at rest each pair adds $2m$ ([Modes](Modes.lean) `empty`, `least`, `levels`).

A field with infinitely many momenta can have any $\rho$. Nobody has been able to derive its value, and this study does not either. In the rest of this study $\rho$ is part of the background, as $k^2s^2$ if it is positive.

## Result 2. With negative energy of empty space, nothing lasts

> If the mean energy of a state is at most $-c/s^2$ at all large sizes, for some $c>0$, then a state that stays bounded goes to zero ([Fade](Fade.lean) `fades`).
>
> So for $\rho<0$ every bounded state dies out if all other energy stays bounded, whatever it is (`below`). This holds for the field with any mass and any momenta ([Whole](Whole.lean) `dies`).

No universe of this kind can grow for ever. The quantum state says so by vanishing at large sizes. The theorem covers any contents with any interactions.

## Result 3. If the expansion speeds up, the field has one exact time

> Let $q>1/3$. Then every solution of the constraint has the form
>
> $$\Psi(s)\approx\frac1{\sqrt{k\,s^q}}\Bigl[e^{-i\theta(s)}\,e^{-iH\tau(s)}\,u+e^{i\theta(s)}\,e^{iH\tau(s)}\,v\Bigr],\qquad H=\sum_jm\,(X_j+1),\quad\frac{d\tau}{ds}=\frac1{2k\,s^q},$$
>
> where $\theta$ is a common phase, and the error of the bracket goes to zero as the universe grows ([Whole](Whole.lean) `follows`).

The first term is a universe that grows, the second one that contracts. In the first, the state of the whole field obeys Schrödinger's equation $i\,\partial_\tau\psi=H\psi$. The time $\tau$ is the same for all pairs and all states. It is the cosmic time divided by $\hbar$. In the second term the same time runs backwards.

The proof is general. It holds for any system with bounded energies in place of the field, with any interactions between its parts, as long as the energy differs from a fixed $H$ by no more than a multiple of $s^{-2/3}$ ([Exact](Exact.lean) `exact`). The difference $\|u\|^2-\|v\|^2$ is a conserved quantity of the constraint.

> **A mixture as in our universe.** The same holds if the background consists of empty space with positive energy, matter at rest and radiation together. The matter adds only a common phase ([Whole](Whole.lean) `mixture`).
>
> **The field keeps changing.** For $q\le1$ the time $\tau$ grows without limit, and for $q>1$ it does not ([Clock](Clock.lean) `for_ever`). In a universe that grows with $1/3<q\le1$, the share of pair $j$ in its first part swings for ever as $a\cos2m\tau+b\sin2m\tau$. It settles only if $a$ and $b$ are both zero ([Whole](Whole.lean) `lasts`).
>
> **A fixed number of pairs shows nothing.** In empty space, or with one pair that is certainly there, $a$ and $b$ are zero (`still`). Change needs a state in which different numbers of pairs occur together.

As momenta shrink, the creation of pairs by the expansion dies out too. It is contained in the error that goes to zero.

## Result 4. The time is exact only if the expansion speeds up

In a universe whose expansion slows down, each state of the field still turns for ever. The question is whether they turn with one time.

> Let $q>-1$, and let the field be at rest in a universe that grows. Take a state in which no pair, one pair and two pairs all occur. **There are a function $T$ of the size and a common factor $h$ such that their amplitudes turn as $e^{-iET}$ with their energies $E=0$, $2m$ and $4m$, up to an error that dies out, if and only if $q>1/3$** ([Whole](Whole.lean) `exactly`, [Edge](Edge.lean) `exactly`).

The condition $q>-1$ means that the pressure of the background is less than its energy density. It includes matter, radiation and empty space with positive energy.

The reason for the "only if" can be put in one number. Let $\varphi_n$ be the phase of the state with $n$ pairs. In Schrödinger's equation phases are proportional to energies, so with any time and any common phase the **tie**

$$\varphi_0+\varphi_2-2\varphi_1$$

is zero. It measures whether two pairs turn independently of each other. In the constraint the phase grows with the square root of the total energy, and a square root bends. So the tie does not vanish.

> For $q\le1/3$ the tie grows without limit ([Never](Never.lean) `tie_grows`). For $q>1/3$ the phase of each energy $E$ approaches $E\tau$ plus a common phase and a constant ([Edge](Edge.lean) `fixed`).

So for $q>1/3$ the tie settles at a finite value, which the constants $u$ and $v$ of Result 3 absorb. For matter and for radiation it grows like the size $s$, and at the dividing line like its logarithm ([numerics](numerics.py)).

In physical terms the pairs disturb the clock that they all share. The energy of one pair makes the universe expand slightly faster, and so the other pair reads a slightly different time. To first order the tie grows at the rate $-E_AE_B/(2M\hbar)$, where $M$ is the energy of the background in the region. This acts like an attraction between the two that does not depend on their distance.

**So the time of Schrödinger's equation is approximate in such a universe, and remains so for ever.** This does not mean that time stops. The share of a pair at rest still swings, as the last study showed ([Grow](../own/Grow.lean) `goes_on`).

## Result 5. The dividing line is the acceleration

> In the time $\tau$, the speed of a length grows with the size exactly if $q>1/3$ ([Clock](Clock.lean) `speeds_up`).

This is the number of Result 4. So the parts of the field get one common exact time exactly in those universes, among the ones treated here, whose expansion speeds up.

Two separate corrections have to die out, and both do so from the same number on.

- **The bending of the square root.** Its effect adds up as $\int s^{-3q}\,ds$, which is finite for $q>1/3$.
- **The momenta.** Their effect adds up as $\int s^{-q-2/3}\,ds$, which is also finite for $q>1/3$. This integral is the distance that light can still travel. It is finite exactly if there are regions from which no signal will ever arrive.

A possible reading is that the parts of the field become independent when the expansion carries them out of each other's reach. **I do not know whether that is the reason.** With $d$ dimensions of space, the speeding up starts at $q=1-2/d$, but the first correction still needs $q>1/3$. The two agree only for $d=3$ ([check](check.py)). This may be a coincidence of the model. The [next study](../waves/README.md) settles the point for this model. For gravitational waves the link to the speeding up holds in every number of dimensions, and for matter at rest it is a coincidence of three dimensions.

## What this says about emergence

1. **Schrödinger's equation with one time follows from a constraint without time.** The constraint contains no time and does not single one out. In a universe that speeds up, a time appears that all parts of the field share, and the usual law holds in it with an error that goes to zero.
2. **It is not guaranteed.** The same constraint with matter at rest gives change without an exact common time. With negative energy of empty space it gives nothing that lasts.
3. **Which case holds is a property of the contents of the universe.** The expansion of our universe is observed to speed up. If this goes on, our universe belongs to the case with the exact time, and the model covers its mixture of empty space, matter and radiation. In this model its time would be an approximation that gets better for ever.
4. **The direction is not explained.** Every solution consists of a growing and a contracting part, with opposite directions of time. That we see one of them is put in by hand.

For the main question of this folder: this is a proof, within a model, that the time of a quantum field can emerge from a quantum clock, and of the condition for it. The clock is the size of the universe. It does not show that time in our universe arises in this way, because the model leaves out most of gravity.

## Limits

- **One number of the geometry.** Space is flat, finite and the same everywhere. The shape of space and gravitational waves are left out here and added in the [next study](../waves/README.md). It is not known whether such a cut is a good approximation to a full quantum theory of gravity.
- **Finitely many momenta.** All theorems have a finite number of pairs, as large as one likes. The bounds on the errors grow with that number, so a field with infinitely many momenta does not follow.
- **The background is given.** Its energy is a fixed function of the size. Only the field and the size are quantum quantities.
- **Spin one half.** Fields without spin and with a very small mass behave differently when the expansion speeds up. They stop swinging. They are not covered.
- **Pairs do not interact** except through the size of the universe. `exact` allows other interactions. `follows` and `exactly` do not contain them.
- **Result 4 has the field at rest.** For moving momenta the "if" is proved in Result 3 and the "only if" is not. That change goes on for ever when the expansion slows down is proved for matter at rest only.
- **Mixed backgrounds** are covered in Result 3 for empty space with matter at rest and radiation, and not in Result 4. Curvature of space is not covered here. The [next study](../waves/README.md) has it.
- **The order of the factors in the constraint is a choice**, as in the last study. So is the condition that states are bounded in Result 2.
- **"Up to an error that dies out" is a statement about late times.** At any finite size there is an error. The theorems do not bound it, but [numerics](numerics.py) shows its size in examples.

## Prior work

*Text* means that the relevant parts of the text were read, *abstract* that only the abstract was read, *search* that the statement is taken from a search result, and *memory* that nothing was fetched.

| Source | What it has | Relation |
|---|---|---|
| Nambu 2022, [arXiv:2201.02770](https://arxiv.org/abs/2201.02770) (text in part) | A two-level clock at rest in a flat quantum universe with a cosmological constant, solved exactly. Its phase is the energy times the logarithm of the volume, with a growing and a contracting wave. | **The nearest work.** It is the case $q=1$ of Result 3 for one pair at rest. |
| Kiefer and Singh 1991, and Kiefer's review [gr-qc/9312015](https://arxiv.org/abs/gr-qc/9312015) (text in part) | Schrödinger's equation from the constraint of quantum gravity, step by step, and the first corrections to it. | **The mechanism of Results 3 and 4.** Their correction $-2\pi GE^2/(3a^3H^2)$ agrees exactly with the one here ([check](check.py)). Whether the corrections add up to something finite was not found in the parts read. |
| DeWitt 1967, [Physical Review 160, 1113](https://doi.org/10.1103/PhysRev.160.1113) (text in part) | The constraint for an evenly expanding universe, with the size as the clock. | The equation and the idea. |
| Chakraborty, Chakravarty, Godet, Paul and Raju, [arXiv:2303.16315](https://arxiv.org/abs/2303.16315) (read in full for the [map of the literature](../prior/cosmology.md)) | For a positive cosmological constant and large volumes, all solutions of the full constraint are a universal phase times a functional with simple properties. | **More general for $q=1$**, since it treats all of the geometry. It suggests that Result 3 is not an artefact of keeping one number. |
| D'Eath and Halliwell 1987, Physical Review D 35, 1100 (search) | A field of spin one half in a closed quantum universe, with one Schrödinger equation for each momentum. | The field of this study, to first order. |
| Rotondo and Nambu, [arXiv:1901.02767](https://arxiv.org/abs/1901.02767) (text in part) | A clock in a quantum universe with a cosmological constant agrees with cosmic time for large volumes. | The same limit. |
| Ayala Oña, Kislyakova and Shestakova, [arXiv:2302.12551](https://arxiv.org/abs/2302.12551) (abstract) | The corrections to Schrödinger's equation differ between approaches. | A warning about the size of the misfit. |
| Höhn, Smith and Lock, [arXiv:2007.00580](https://arxiv.org/abs/2007.00580), and Smith and Ahmadi, [arXiv:1712.00081](https://arxiv.org/abs/1712.00081) (search) | Clocks in constraints with squares of energies, and clocks that interact with the system. | The general setting. |
| Parker 1969 (memory) | Pairs created by an expanding universe. | Contained in the error of Result 3. |
| Kneser, Levinson, Liouville and Green (memory) | Solutions of such equations at large $s$. | The methods of the proofs. |

About ten searches were made. None found the link between an exact common time and an expansion that speeds up. That is weak evidence, and someone who works on quantum cosmology could derive it from Kiefer and Singh's correction. No priority is claimed.

## What Lean does not cover

- That the energy of a field with finitely many momenta is a sum of pairs, and that the zero of each is minus the root. The script checks it with matrices for the fermions. Lean starts from the sum.
- The names: energy, pressure, momentum, cosmic time and empty space, and the step from Einstein's equations to the constraint.
- That a moving observer sees the energy density in `seen`. This is the textbook formula and an input.
- The size of the misfit in our universe, the rate $-E_AE_B/(2M\hbar)$ and the agreement with Kiefer and Singh. The script has the second and the third.
- That solutions without a contracting part exist. They do, since the two solutions of each equation and the two waves correspond to each other. In Result 4 this is a condition on the state.
- The remark about other numbers of dimensions, and about the distance that light can travel.

## Files

| File | Contents |
|---|---|
| [Settle.lean](Settle.lean) | A quantity settles if its changes add up to something finite. Imports Mathlib only. Two audited declarations. |
| [Shared.lean](Shared.lean) | All parts of any system share one time if the corrections add up to something finite. Imports `Settle`. Seven. |
| [Exact.lean](Exact.lean) | The constraint with a background $k^2s^{2q}$ and $q>1/3$. Imports `Shared`. Five. |
| [Never.lean](Never.lean) | Solutions as growing and contracting waves for $q>-1$, the tie, and that no time is exact for $q\le1/3$. Imports `Exact`. Nine. |
| [Fade.lean](Fade.lean) | States with negative energy die out. Imports Mathlib only. Three. |
| [Zero.lean](Zero.lean) | Where energy is counted from. Imports Mathlib only. Four. |
| [Clock.lean](Clock.lean) | When the time goes on for ever, and when the expansion speeds up. Imports `Exact`. Four. |
| [Edge.lean](Edge.lean) | That there is an exact time if and only if $q>1/3$. Imports `Clock` and `Never`. Five. |
| [Modes.lean](Modes.lean) | The field with finitely many momenta. Imports `Clock` and `Never`. Nine. |
| [Whole.lean](Whole.lean) | The results for the field. Imports `Modes`, `Fade` and `Edge`. Seven. |
| [check.py](check.py) | Exact arithmetic, with no Lean result used. The field as a sum of pairs, its lowest state, the moving observer, the constants with Kiefer and Singh's correction, the tie, and the number of dimensions. |
| [numerics.py](numerics.py) | Floating point. Solves the constraint step by step, takes Schrödinger's equation out and shows that what is left settles, that the tie grows or stops, and that states with negative energy die out. |
