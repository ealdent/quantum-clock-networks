# Does time still emerge when the universe contains gravitational waves?

26 December 2026 · Research notes · Unreviewed, with Lean checks

**Yes, if empty space has positive energy, as it seems to have in our universe. The matter still gets one exact time, and it is the same time for every amplitude of the waves.** This is proved for a finite number of waves, together with a quantum field, matter at rest and radiation. The study of [a quantum field that drives the expansion](../many/README.md) described the geometry by one number, the size of the universe. Here the shape of space can change too. That is what a gravitational wave is.

- **The waves stop, and the matter goes on.** At large sizes each wave keeps a fixed amplitude. The matter obeys Schrödinger's equation, in the same time whatever this amplitude is. A state in which different amplitudes occur together therefore has one time and not many.
- **The link to acceleration is real for waves.** The last study found that matter at rest has an exact time only if the expansion speeds up, and could not say why. In any number of dimensions, a gravitational wave stops swinging if the expansion speeds up. If it does not, the amplitude of the wave dies down to zero.
- **For matter at rest the link is special to three dimensions.** The condition for matter comes from a different rule, which does not contain the number of dimensions. It agrees with acceleration in three dimensions only.
- **That rule holds for any two kinds of contents.** Let their energies thin out like $s^{-a}$ and $s^{-b}$, where $s^2$ is the volume, and let the background be $k^2s^{2q}$. They share one exact time if and only if $3q+a+b>1$.
- **An exact time for matter and waves that never stop exclude each other in three dimensions.** In a universe like ours, everything that goes on changing in the end has rest mass.

All of this holds within a model. It keeps finitely many waves, and for waves that differ from place to place it keeps the lowest order in their amplitude. See [Limits](#limits).

Part of [Which part of a quantum clock fixes the history?](../README.md)

## The input

The state $\Psi(s,h)$ depends on the size $s$ of the universe and on the amplitudes $h=(h_1,\dots,h_n)$ of the waves. For each $s$ and $h$ it is a state of the matter. It contains no time. General relativity gives one constraint, in which the energies of the expansion, the waves and the matter add up to zero. In three dimensions, and in units in which the constant $3\pi G\hbar^2/2$ is one, this is

$$\frac{\partial^2\Psi}{\partial s^2}-\frac{4}{9\,s^2}\,\Delta_h\Psi+\Bigl(k^2s^{2q}+s^{2/3}\,U(h)+\hat E(s)\Bigr)\Psi=0 .$$

The new parts are the second term and $U$. The rest is the constraint of the last study.

- **The energy of motion.** $\Delta_h$ is the sum of the second derivatives in the amplitudes. The factor $4/(9s^2)$ follows from Einstein's equations ([check](check.py)).
- **The energy of the shape.** $U$ comes from the curvature of space. For a small wave with the wave number $\kappa$ it is a positive multiple of $\kappa^2h^2$, so the wave is an oscillator. Its frequency falls as the universe grows.

There are also waves that look the same from every point of space. For them the constraint holds without the restriction to small amplitudes. Homogeneous spaces come in several kinds, and $U$ is a sum of exponentials of the two amplitudes. For all six kinds treated here $U$ is smooth and bounded from below ([Shapes](Shapes.lean) `above`), the closed universe included. These are the only properties of $U$ that the proofs use.

The number $q$ says what drives the expansion. It is minus the pressure divided by the energy density: $0$ for matter at rest, $-1/3$ for radiation and $1$ for empty space with positive energy. In three dimensions the expansion speeds up if $q>1/3$.

## Result 1. A universe like ours

Let the background be empty space with positive energy, $q=1$. Add matter at rest with the energy $M$, radiation, a quantum field with the mass $m$ and any finite number of momenta, and any finite number of waves. The waves may also act on the matter, if the energy of this effect falls at least like $s^{-2/3}$, as momenta do.

Compare the solutions with the **trial solution**

$$W(s,h)=e^{-i\left(ks^2/2\,+\,3s^{2/3}U(h)/(4k)\right)}\;e^{-iH\tau(s)}\,\varphi(h),\qquad \tau(s)=\frac{\log s}{2k}.$$

Here $H$ is the energy of the matter once its momenta have died out, and $\varphi(h)$ is any smooth state of the matter for each $h$, zero outside a bounded range of $h$. In $W$ the weight $\|\varphi(h)\|^2$ of each amplitude never changes. The matter turns with the time $\tau$, which is the same for all $h$. It is the usual cosmic time divided by $\hbar$. The first factor is only a phase.

> **It stays.** Take a solution of the constraint that agrees with $W$, together with its derivative, at a large size $a$. Then $\sqrt{ks}\,\Psi$ differs from $W$ by at most $B\,a^{-2/3}$ at all larger sizes, for ever. The number $B$ does not depend on $a$ ([Ours](Ours.lean) `follows`).
>
> **Every solution settles.** For any solution, the overlap of its growing part with $W$ has a limit, for every $\varphi$. These limits together form one final state ([Ours](Ours.lean) `final`). For the solutions of the first statement this final state is not empty. The share of $\varphi$ in it is its full weight up to $B\,a^{-2/3}$ ([Lasts](Lasts.lean) `kept`).
>
> **One clock for all amplitudes.** In $W$ the share of each pair of the field swings as $x\cos2m\tau+y\sin2m\tau$ at every $h$, with the same $\tau$. The numbers $x$ and $y$ may depend on $h$ ([Ours](Ours.lean) `one_clock`).

The distance is measured over all amplitudes at once. The error falls at least like one over the length of the universe, which grows like $s^{2/3}$.

This is more than was known from the last study. There, energies had to be bounded. Here $U(h)$ and $\Delta_h$ are not, and the influence of the waves on the clock grows with the size, like $s^{2/3}$. The proof compares two solutions and shows that the unbounded energies cannot drive them apart ([Holds](Holds.lean) `bound`).

The general version ([Lasts](Lasts.lean) `stays`, `final`) has $s^r$ in place of $s^{2/3}$ and any $q$ with $3q>2r+1$ and $q<r+1$. The matter can be any system with bounded energies. A [numerical solution](numerics.py) with one wave agrees: between the sizes 16 and 32 the matter turns by a time between 0.3425 and 0.3462 at twelve amplitudes and two energies, and $\tau$ gives 0.3466.

## Result 2. Waves stop if the expansion speeds up

With $d$ dimensions of space a length grows like $s^{2/d}$, and the expansion speeds up exactly if $q>1-2/d$ ([Stretch](Stretch.lean) `speeds_up`). Take the classical equation of one wave.

> If $q>1-2/d$, the amplitude settles at some value, and from the size $s$ on it changes at most by a multiple of $s^{1-2/d-q}$ (`freezes`).
>
> If $q\le1-2/d$, the amplitude goes to zero (`dies_down`).

That a wave stops once it is longer than the distance light can still travel is standard cosmology. The point here is the comparison with matter. For waves the edge moves with the number of dimensions, together with the acceleration. For matter at rest the edge is $q=1/3$ in every dimension.

## Result 3. When two kinds of contents share a time

The energy of each kind of contents changes with the size in its own way.

| Contents, in three dimensions | Energy | $a$ |
|---|---|---|
| Matter at rest | constant | $0$ |
| Light, and gravitational waves that swing many times while the universe doubles | $s^{-2/3}$ | $2/3$ |
| Waves that have stopped, and the curvature of space | $s^{2/3}$ | $-2/3$ |
| Waves of infinite length | $s^{-2}$ | $2$ |

> **The law.** Let the background energy be $k^2s^{2q}$. Take two kinds of contents with the energies $As^{-a}$ and $Bs^{-b}$ and the four cases in which none, one or both are there. Let $a\le b$ and $2q>-a$. There is a time $T(s)$ in which each kind turns by its own energy and both together by the sum, up to an error that dies out, **if and only if $3q+a+b>1$** ([Mixed](Mixed.lean) `exactly`).
>
> If $3q+a+b\le1$ there are not even two separate phases, one for each kind (`apart`).

The reason is the one found in the last study. Each content makes the universe expand a little faster and so disturbs the clock that the other one reads. The disturbances add up as $\int s^{-(3q+a+b)}\,ds$. This is finite exactly if $3q+a+b>1$.

| Two kinds that share a time | From $q$ above | Pressure divided by energy density below |
|---|---|---|
| Matter with waves of infinite length | $-1/3$ | $1/3$ |
| Light with light | $-1/9$ | $1/9$ |
| Matter with light | $1/9$ | $-1/9$ |
| **Matter with matter** | $1/3$ | $-1/3$ |
| **Matter with stopped waves or curvature** | $5/9$ | $-5/9$ |
| **Stopped waves with each other** | $7/9$ | $-7/9$ |

Empty space with positive energy has $q=1$ and satisfies all of them. Three consequences:

1. **In a universe full of matter, light alone has an exact time, and matter does not.** With $q=0$ the law holds for light with light and fails as soon as rest mass is involved.
2. **Speeding up is not quite enough.** For $1/3<q\le5/9$ the same estimate gives matter an exact time at each fixed curvature of space, but no function of the size alone is that time for all curvatures. The second part is proved for a curvature that is held fixed, and not for waves that can still move.
3. **The number of dimensions matters for the waves.** With $q=1$, the condition for stopped waves with each other holds in two and three dimensions of space and fails from four on ([check](check.py)).

## Result 4. What can keep changing in an exact time

An exact time is of little use if nothing changes in it. Contents with the exponent $a$ turn for ever exactly if $q+a\le1$ ([Ticks](Ticks.lean) `goes_on`).

> **The window.** Contents of one kind have an exact time that never ends exactly if $(1-2a)/3<q\le1-a$ (`window`). For matter at rest this is $1/3<q\le1$. For light and waves in three dimensions it is $-1/9<q\le1/3$. The two do not overlap (`apart`).

So in three dimensions matter at rest has an exact time in just those universes in which waves and light come to a stop (`either`). That is because two numbers agree there. In four or more dimensions of space there are backgrounds with an exact time for matter in which light never stops ([check](check.py)).

What follows for gravity without matter depends on what drives the expansion.

| What drives the expansion | What happens to the waves |
|---|---|
| Empty space with positive energy, $q=1$ | They have an exact time, and in the end nothing changes in it. |
| Negative curvature of space, $q=1/3$ | They have an exact time and keep turning in it for ever (`curved`). This is the last case in which they do. |
| The waves themselves, $q=-1/3$ | They keep turning for ever and share no exact time (`waves_alone`). |

If the energy of the whole is negative at all large sizes, every state that stays bounded dies out ([Fade](../many/Fade.lean) `fades`).

**So gravity alone can give an exact time that goes on, but not in a universe like ours.** With positive energy of empty space, contents keep turning only if their energy does not thin out. That is what rest mass provides.

## What this says about emergence

1. **The result of the last study was not an artefact of keeping one number.** Schrödinger's equation, with one time, still follows from a constraint without time when space can bend and carry waves.
2. **Time does not split up.** In general relativity each geometry has its own time, so one might expect a superposition of geometries to have many. At late times it has one. The reason is that the waves have stopped, and all that depends on their amplitude is a phase and the state of the matter.
3. **The conditions are sharper than acceleration alone.** Matter with matter needs $q>1/3$, matter with stopped waves $q>5/9$, everything together $q>7/9$. Our universe satisfies them in the end if the energy of empty space stays constant.
4. **The direction of time is still put in by hand**, as the choice of the growing part.

## Limits

- **Finitely many waves.** The bounds grow with their number and with the range of amplitudes. All waves of a real field together are infinitely many, and nothing follows for them.
- **Small amplitudes for waves that differ from place to place.** For them the constraint is the lowest order of Einstein's equations. Their effect on each other and on the smooth changes of the density is dropped, and so are the other three constraints of relativity, which say that the total momentum is zero. For the homogeneous waves the constraint is exact within the class of homogeneous universes.
- **Matter is the same everywhere.** The field has finitely many momenta and does not clump. Its reaction to the waves is allowed only if it is bounded and thins out.
- **Existence is not proved here.** The theorems are about solutions that are smooth and vanish outside a bounded range of amplitudes at each size. That such solutions exist for any smooth start is standard for wave equations, and not in Lean.
- **"Every solution settles" is a statement about overlaps.** That the whole growing part comes close to a trial solution is proved for solutions that start near one at a large size, and not for all.
- **The law of Result 3 has no moving waves in it.** It takes the energies as given functions of the size. That short waves count as light is the textbook argument and not proved.
- **The background is given**, and in Result 1 the energy of empty space is a constant.
- **The order of factors in the constraint is a choice.** Other common orders add a term like $1/s^2$ after a rescaling of the state, and Result 1 allows such a term.

## Prior work

*Abstract* means that only the abstract was read, *search* that the statement is taken from a search result, and *memory* that nothing was fetched.

| Source | What it has | Relation |
|---|---|---|
| Chakraborty, Chakravarty, Godet, Paul and Raju, [arXiv:2303.16315](https://arxiv.org/abs/2303.16315) (abstract) | For positive energy of empty space and large volumes, all solutions of the full constraint are a universal phase times a functional of the shape of space. | **The nearest work, and more general in the geometry.** The first factor of $W$ is their phase and $\varphi(h)$ their functional, reduced to finitely many waves. Here there is a proof with error bounds and matter with rest mass, which goes on changing. |
| Hartle, Hawking and Hertog, [arXiv:1205.3807](https://arxiv.org/abs/1205.3807) (abstract) | For a wide class of models with a cosmological constant the solutions have the same semiclassical form at large volumes. | The same structure. |
| Starobinsky 1983, JETP Letters 37, 66, and Boucher and Gibbons, [arXiv:1109.3535](https://arxiv.org/abs/1109.3535) (search) | With positive energy of empty space, the shape of space and the waves in it freeze. | **Result 2 for $q=1$ is theirs.** |
| Wald 1983, [Physical Review D 28, 2118](https://doi.org/10.1103/PhysRevD.28.2118) (search) | Homogeneous universes with positive energy of empty space approach the evenly expanding one. | The classical counterpart for the homogeneous waves. |
| Halliwell and Hawking 1985, [Physical Review D 31, 1777](https://doi.org/10.1103/PhysRevD.31.1777) (search) | The constraint for the waves of a closed universe, and one Schrödinger equation for each. | The equation used here, to lowest order. |
| Brizuela, Kiefer and Krämer, [arXiv:1511.05545](https://arxiv.org/abs/1511.05545) and [arXiv:1611.02932](https://arxiv.org/abs/1611.02932) (abstract) | Corrections from the constraint to the gravitational waves made in the early universe. | The first correction, for waves. |
| Maniccia, Montani and Antonini, [arXiv:2302.10832](https://arxiv.org/abs/2302.10832) (abstract) | Schrödinger's equation for matter after an average over two gravitational waves in a homogeneous universe. | The same question. In this model no average is needed at late times. |
| Bortolotti and Montani, [arXiv:2212.08640](https://arxiv.org/abs/2212.08640), and Berkowitz, [arXiv:2011.05972](https://arxiv.org/abs/2011.05972) (abstract) | Quantum universes of the kinds treated here. | Related models. |
| Kiefer and Singh 1991, as in the last study | The first correction to Schrödinger's equation. | The mechanism of Result 3. |
| Milnor 1976 and Lukash 1974 (memory) | The curvature of homogeneous spaces, and standing waves in one of them. | The energies $U$. |

Ten searches were made. None found the law $3q+a+b>1$, the numbers $5/9$ and $7/9$, or the statement that exact time and moving waves exclude each other in three dimensions. That is weak evidence. The law is a short step from the known correction, and someone who works on quantum cosmology could derive it. No priority is claimed.

## What Lean does not cover

- The step from Einstein's equations to the constraint, the factor $4/9$, and that $U$ is the curvature. The script computes the curvature of the six kinds of space from its definition, and that of a plane wave, and compares.
- The names: waves, light, matter, curvature, dimensions and cosmic time.
- That solutions exist, as said above.
- That the classical equation of Result 2 describes the mean of the quantum wave. For small waves it does.
- The remark about four and more dimensions, which is arithmetic in the script.
- That waves which swing many times have the exponent $2/3$.
- That matter has an exact time at each fixed curvature for $1/3<q\le5/9$.

## Files

| File | Contents |
|---|---|
| [Thin.lean](Thin.lean) | Solutions as growing and contracting waves, with two kinds of contents. Imports `Never` of the last study. Two audited declarations. |
| [Mixed.lean](Mixed.lean) | The law $3q+a+b>1$. Imports `Thin`. Six. |
| [Ticks.lean](Ticks.lean) | What can keep changing in an exact time. Imports `Mixed` and `Clock`. Six. |
| [Stretch.lean](Stretch.lean) | When a wave stops and when it dies down, in any dimension. Imports `Exact`. Six. |
| [Shapes.lean](Shapes.lean) | The energy of the homogeneous waves is smooth and bounded from below. Imports `Packet`. Four. |
| [Packet.lean](Packet.lean) | States that depend on the amplitudes, with their size as an integral. Imports Mathlib only. Four. |
| [Paths.lean](Paths.lean) | How such states change, and the energy of motion $-\Delta_h$. Imports `Packet`. Five. |
| [Stays.lean](Stays.lean) | An error cannot grow by more than the disturbances add up to. Imports `Settle`. Three. |
| [Fixed.lean](Fixed.lean) | States with a phase that depends on the amplitude. Imports `Paths` and `Shared`. Four. |
| [Runs.lean](Runs.lean) | The constraint as two equations of first order for states. Imports `Paths`, `Stays` and `Exact`. Four. |
| [Holds.lean](Holds.lean) | Solutions that are close stay close, although the energies are not bounded. Imports `Runs`. Five. |
| [Trial.lean](Trial.lean) | The trial solution and what it misses. Imports `Runs`, `Fixed` and `Clock`. Four. |
| [Equation.lean](Equation.lean) | The constraint, and its solutions as states. Imports `Runs`. Five. |
| [Lasts.lean](Lasts.lean) | The general theorems of Result 1. Imports `Trial`, `Equation` and `Holds`. Six. |
| [Ours.lean](Ours.lean) | A universe like ours. Imports `Lasts`, `Shapes` and `Whole` of the last study. Seven. |
| [check.py](check.py) | Exact arithmetic, with no Lean result used. The constants of the constraint, the curvatures from their definition, the law, and the number of dimensions. |
| [numerics.py](numerics.py) | Floating point. Solves the constraint with one wave and three energies of matter, and shows that the solution stays near the trial solution, that the weights settle, that one time serves all amplitudes, and where the law has its edges. |
