# Localization at zero from Fock occupations

Import `TorusOccupation` and use the namespace
`ADM.Quantum.AntiWick.Infinite.Occupation`. Every localization theorem takes
`ψ : ℝ → ↥neutral` with `hu : ∀ h > 0, ‖ψ h‖ = 1` and gives
`Packet.Localized (0 : Packet.Labels) ψ`. All limits below are along `𝓝[>] 0`.

## Criteria

Write $x_h=(\psi(h)).\mathrm{val}$. For a configuration $\mu$, let
$n_i(\mu)=\mu.\mathrm{count}\ i$ and $n(\mu)=\mu.\mathrm{card}$.
`ModeBound x i B` means
$\sum_{\mu\in E} n_i(\mu)|x_\mu|^2\le B$ for every finite set $E$
of configurations. `TotalBound x B` uses $n$ in place of $n_i$.
Nonnegativity makes these genuine finite upper bounds on the corresponding
series. The `HasSum` variants supply its exact value.

| Theorem | Occupation hypothesis | Limit |
|---|---|---|
| `localized_of_eventually_mode_bound` | For each fixed $i$, eventually `ModeBound (ψ h).val i (N i h)` | $h N_i(h)\to0$ for each $i$ |
| `localized_of_mode_bound` | The same bound for all $h>0$ and all $i$ | Same |
| `localized_of_mode_mean` | `HasSum` for each mode with value $N_i(h)$ for all $h>0$ | Same |
| `localized_of_total_bound` | `TotalBound (ψ h).val (M h)` for all $h>0$ | $hM(h)\to0$ |
| `localized_of_total_mean` | `HasSum` for total occupation with value $M(h)$ for all $h>0$ | $hM(h)\to0$ |
| `localized_of_particle_cap` | `ParticleCap (ψ h).val (K h)` for all $h>0$ | $hK(h)\to0$ |

Here `N : AllMode → ℝ → ℝ`, `M : ℝ → ℝ` and `K : ℝ → ℕ`. Each theorem
takes the unit proof, the occupation proof and the limit proof in that order.
`ParticleCap x k` requires `x μ ≠ 0 → μ.card ≤ k` for each configuration.
Infinitely many configurations may contribute.

## Why the estimate works

Let $A=\mathrm{analyze}$ and let $\gamma$ denote the product Gaussian
`law`. For a countable set of modes and a finite mode mean $m_i$,
`mode_moment` proves integrability and the exact identity

$$
  \int |z_i|^2 |Ax(z)|^2\,d\gamma(z)=\|x\|^2+m_i .
$$

Multiplication by $\overline{z_i}$ raises each monomial by one particle
with coefficient $\sqrt{n_i(\mu)+1}$. The new occupations remain mutually
orthogonal. The resulting square-summable series defines a vector in the
ambient Fock space. Both series converge in $L^2$. A common
subsequence converges almost everywhere, identifying the new transform
with $\overline{z_i}Ax$. The raised vector need not be neutral. The original physical
vector stays in the exact zero-momentum sector.

A neighborhood $U$ of zero contains a box given by
$|y_i|<r_i$ for $i$ in a finite set $s$, with $r_i>0$.
For a unit vector, `controls` bounds the mass of any invariant miss test by

$$
  \sum_{i\in s}\frac{h(1+N_i(h))}{r_i^2}.
$$

In fact `test_bound` applies to any measurable real test with
$|f|\le1$ and $f(z)=0$ whenever $\sqrt h\,z\in U$. If the scaled
label misses the box, at least one term $h|z_i|^2/r_i^2$ is at least
one. Integrating their sum proves the bound uniformly over all such tests.
Only the finitely many modes in the box require bounds at the same $h$.

## Scope and a strict separation

The conclusion concerns product-topology localization. It requires no
total number estimate in the mode versions, and gives no energy or
evolution estimate.

The `TorusOccupationEscape` module exhibits a normalized neutral
ket with $n=\lfloor1/h\rfloor$ particles of **each** sign at wave vector
$(n+1,n+1,n+1)$ in a fixed polarization. Every fixed mode eventually
empties. `Escape.localized` proves localization at zero. `Escape.actual_mean`
gives total mean $2n$, and `Escape.scaled_total_stays_large` gives
$2hn\ge1$ eventually. `Escape.no_subcritical_total_bound` thus rules out
any total bound with vanishing scaled limit for the very same states.

## Module order

Build `TorusOccupationRaise`, `TorusOccupationMoment`, `TorusOccupationBounds`,
`TorusOccupationControl` and `TorusOccupation` in that order. The first
imports `TorusAntiWickPhysical` and the fourth also imports
`TorusPacketObservables`. The example imports `TorusOccupation`.
All six modules were checked with `lean -j2 --trust=0 -DwarningAsError=true`
with project dependencies. An independent import applied the total mean
criterion to `Packet.Localized.husimi_limit` and the hard cap to the vacuum.
All 29 public theorems reported only `propext`, `Classical.choice` and `Quot.sound`.
