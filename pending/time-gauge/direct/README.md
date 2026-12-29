# Does one time survive if the waves act on each other directly?

29 December 2026 · Research notes · Unreviewed, with Lean checks

**Yes, for an expanding universe with a positive cosmological constant. In general relativity the waves act on each other in every way that Einstein's equations contain. With the volume as clock, the constraint still turns into Schrödinger's equation, and the difference goes to zero for ever as the volume grows. Three is the largest number of space dimensions in which this works with energies that add up.**

- **What was open.** The other studies let waves meet only through the expansion they share. In general relativity they also act on each other directly.
- **What is used.** Two properties of the energy of all waves and all matter together: it has a lower bound, and it thins out when the volume grows. Both hold for the whole of general relativity with this choice of slices. No list of interactions is needed.
- **One to one.** Every solution of the constraint belongs to exactly one pair of histories that obey Schrödinger's equation, one for the expanding universe and one for the contracting one, and every pair occurs.
- **No energy limit.** For finitely many waves the result also holds if their energies have no upper limit.

See [Limits](#limits).

Part of [Which part of a quantum clock fixes the history?](../README.md) The study [Can time come out of yes/no questions alone?](../questions/README.md) uses the result for a clock that reads the volume.

## The constraint

Cut an expanding spacetime into slices that expand equally fast at every place. Let $V$ be the volume of a slice. The constraints of general relativity then leave one equation for each state of the waves and the matter. It says how fast the slice expands. Let $t$ be the square of the expansion rate, without the part that empty space causes, and let $\Lambda$ be the cosmological constant. The energy of everything in the universe, as a share of the energy of empty space, is

$$K(V)=\frac{t(V)}{2\Lambda}.$$

All direct action of the waves on each other is contained in $t$, at every order. With the volume as a quantum variable, the constraint is

$$x''=-\kappa^2\,(1+K(V))\,x .$$

No time occurs in it. Its solutions have an expanding part $g=x+iy$ and a contracting part $f=x-iy$, with $x'=\kappa y$. Schrödinger's equation in the time $V$ is

$$i\psi'=\kappa\bigl(\psi+\tfrac12K(V)\,\psi\bigr).$$

## The results

> **The energy is never negative** if space has no metric of positive scalar curvature, for instance a torus ([York](York.lean) `never_negative`). That such spaces exist is a theorem by Schoen and Yau and by Gromov and Lawson, and it is taken as known.

> **The energy thins out** at least like $V^{-2/3}$, with every direct action between the waves: $\dfrac{dt}{dV}\le-\dfrac{2}{3V}\,t$ (`thins`).

> **From one universe to a quantum state.** Any translation of energies into operators that turns "never negative" into "never negative" keeps both properties ([Positive](Positive.lean) `carries_over`). Coherent states give such a translation (`coherent`).

> **One time out of general relativity.** The solutions of the constraint and the pairs of histories in one time belong to each other one to one, and the distance has an explicit bound that goes to zero ([Einstein](Einstein.lean) `one_time`, [Paired](Paired.lean) `to_one_time`, `from_one_time`). The mean of any bounded quantity comes close too (`readings`).

> **Without an open assumption on the classical side** for universes that are the same everywhere in space and have no positive curvature ([Alike](Alike.lean)).

> **Spheres.** The energy may be below zero, as on a sphere, if the universe is large enough at the start and has no long necks (`thins_closed`, [Sinks](Sinks.lean) `Holds`).

> **Waves without an energy limit.** Let $K(V)=V^{-n}\sum_ip_i^2+V^{-q}U$ with $q>\tfrac12$, where $U$ contains the tension of the waves and all that they do to each other. Let $U$ be steep and bend at most in proportion to its own size. If a regular solution of the constraint and a regular solution of Schrödinger's equation agree at one volume, they stay as close as an explicit bound for ever, and the bound goes to zero for later agreement ([Together](Together.lean) `stay`, `gap_fades`, `for_ever`).

> **The number of dimensions.** In $d$ dimensions the energy falls at least like $V^{-2/d}$ ([Dimensions](Dimensions.lean) `thins`). The result needs a power above $\tfrac12$, so $d<4$ (`fewer_than_four`). For an energy that falls with a power of at most $\tfrac12$, no history that obeys this Schrödinger equation comes close to a solution of the constraint, except zero ([Threshold](Threshold.lean) `never`, `four_or_more`).

> **With the root of the energy** there is one time in any number of dimensions. Replace $1+\tfrac12K$ by $\sqrt{1+K}$, the momentum of the volume. Then it is enough that all changes of the root add up to something finite ([Root](Root.lean) `stay`, `any_power`). The energies of the parts then no longer add up in Schrödinger's equation. For $d<4$ they do.

## Numbers

[numerics.py](numerics.py) solves the constraint of general relativity for 40 universes with waves in one direction. The smallest $t$ is 2.1·10⁻⁴, so none is negative. The steepness $d\log t/d\log V$ is at most −0.668, below the limit −2/3.

Cutting off the direct action after the lowest order gives a wrong picture for strong waves:

| Strength of the wave | Whole energy $t$ | Cut off |
|---|---|---|
| 1 | 0.931 | 0.891 |
| 2 | 3.464 | 2.250 |
| 4 | 13.171 | −12.000 |

The largest distance at all later volumes, for a solution and a history that agree at the volume $S$:

| $S$ | Distance | Distance times $S^{2/3}$ | Bound from the proof, times $S^{2/3}$ |
|---|---|---|---|
| 20 | 0.0408 | 0.300 | 1.85 |
| 80 | 0.0107 | 0.199 | 1.46 |
| 320 | 0.0039 | 0.182 | 1.16 |
| 1280 | 0.0023 | 0.265 | 0.92 |

## What this says about time

The clock here is the volume of the universe. Schrödinger's equation in the volume is an approximation that gets better for ever. It holds in the limit of large volume, and at a finite volume there is an error with a known bound.

In more than three dimensions, one could still have one time, but the energies of independent parts would not add up in it. That the parts of a system have energies that add up is a part of what is usually meant by time in quantum mechanics.

## Limits

- **Slices first, quantum theory second.** The slices of equal expansion are chosen before the quantum theory. Another choice of slices could give another quantum theory. This is the many-choices problem of time, and it is not solved here.
- **The classical family** of solutions, with its smooth dependence on the volume, is assumed. For small waves its existence is known from work on such slices. For universes that are the same everywhere it is proved.
- **A positive cosmological constant.** Without it the expansion slows down, and the argument fails.
- **Bounded energies in `one_time`.** The energy at the start is a bounded operator there. `Together` has no energy limit, but only finitely many waves, and it assumes regular solutions of both equations. That regular solutions exist is not proved.
- **Which energies are covered without a limit.** The assumption on $U$ excludes walls with narrow channels, as in the homogeneous universes of the Bianchi types VII₀, VIII and IX.
- **Which translation into operators is right** is open. The results hold for all translations of the kind above.
- **The proved bound** falls like $V^{-1/6}$. The numbers fall like $V^{-2/3}$.
- **The volume as a sharp clock** has the ambiguity of ideal clocks. The [study of questions](../questions/README.md) removes it by reading the volume with a blur.

## Prior work

| Source | What it has | Relation |
|---|---|---|
| York 1972 | Slices of equal expansion, and the constraints solved for the local scale of space. | The method. |
| Fischer and Moncrief 2002 | The volume in units of the expansion rate never grows in expanding vacuum universes. | The classical fact nearest to `thins`. |
| Fajman and Kröncke 2018, [arXiv:1805.01405](https://arxiv.org/abs/1805.01405) | Stability of expanding universes with a positive cosmological constant in such slices. | The existence of the classical family for small waves. |
| Schoen and Yau 1979; Gromov and Lawson 1980 | Some spaces have no metric of positive scalar curvature. | Taken as known in `never_negative`. |
| Roser 2015, [arXiv:1507.01556](https://arxiv.org/abs/1507.01556), 2016, [arXiv:1609.03942](https://arxiv.org/abs/1609.03942), and with Valentini 2014, [arXiv:1406.2036](https://arxiv.org/abs/1406.2036) | The expansion rate as the time of quantum cosmology, chosen before the quantum theory. | The same choice of slices. |
| Chakraborty, Chakravarty, Godet, Paul and Raju 2023, [arXiv:2303.16315](https://arxiv.org/abs/2303.16315) | All solutions of the constraint of quantum gravity at large volume with a positive cosmological constant. | More general in the constraint, at the lowest order at large volume, and without a statement about one history for ever. |
| Witten 2022, [arXiv:2212.08270](https://arxiv.org/abs/2212.08270) | The canonical formalism with such slices. | Background. |

The equation of second order with a small slowly changing energy is standard (WKB with error bounds). The search cannot show that the statements are new. No priority is claimed.

## What Lean does not cover

- The step from Einstein's equations to the equation for the local scale, and that $K=t/(2\Lambda)$. Both are standard.
- The theorem by Schoen and Yau and by Gromov and Lawson, and the existence of the classical family.
- That the solutions in `Together` are regular.
- The names: volume, wave, time.

## Files

| File | Contents |
|---|---|
| [Sinks.lean](Sinks.lean) | The two properties of the energy and what they say about its size. Imports Mathlib only. Six audited declarations. |
| [Beside.lean](Beside.lean), [Upheld.lean](Upheld.lean) | A solution of the constraint next to a history in one time. Five, four. |
| [Linear.lean](Linear.lean), [Paired.lean](Paired.lean) | Solutions exist, and the relation is one to one. Three, eight. |
| [York.lean](York.lean), [Positive.lean](Positive.lean), [Einstein.lean](Einstein.lean) | The classical energy, the step to operators, and the theorem. Five, three, three. |
| [Alike.lean](Alike.lean) | Universes that are the same everywhere. Two. |
| [Threshold.lean](Threshold.lean), [Dimensions.lean](Dimensions.lean) | The power one half and the number of dimensions. One, five. |
| [Root.lean](Root.lean) | One time with the root of the energy. Four. |
| [Steep.lean](Steep.lean), [Falling.lean](Falling.lean), [Abating.lean](Abating.lean), [Together.lean](Together.lean) | Waves without an energy limit. Four, three, four, four. `Steep` uses [unlimited/Fields.lean](../unlimited/Fields.lean), and `Root` uses [unlimited/Budget.lean](../unlimited/Budget.lean). |
| [numerics.py](numerics.py) | The tables above. |
