# Charge tightness and the exact torus vacuum constraint

Import `TorusChargeTight` in `ADM.Quantum.AntiWick.Infinite.Packet`.
For any `hp : Localized α ψ`, Lean proves

$$
  \texttt{Balanced}\ \alpha \quad\Longleftrightarrow\quad
  \texttt{ChargeTight}\ \psi.
$$

The implication from tightness is `hp.balanced_of_charge_tight`.
The equivalence is `hp.balanced_iff_charge_tight`. The family may have infinite
occupation support. Neither a particle cap nor a bound on occupation moments
is needed for this equivalence.

## What tightness means

Write $x_h=(\psi(h)).\mathrm{val}$, $P_h(\mu)=|x_h(\mu)|^2$ and
$n_i(\mu)=\mu.\mathrm{count}\ i$. The filter `Charge.occupationLaw ψ` expresses
convergence in occupation probability as $h\downarrow0$.
An event $A(h,\mu)$ holds eventually in this filter if, for every $\eta>0$
and all sufficiently small positive $h$, every finite set $E$ of configurations
failing $A$ satisfies $\sum_{\mu\in E}P_h(\mu)\le\eta$.
The total mass is one by `hp.unit` and `Occupation.fock_mass`.
`Charge.eventually_probability` unfolds the quantifiers.
An event holds frequently when its probability does not tend to zero.

Let $S$ be a finite set of polarized sites, including both signs at every
retained site. With $k_a$ the integer wavevector, define

$$
  Q_{S,j}(h,\mu)
    =h\sum_{a\notin S} (n_{a,+}(\mu)-n_{a,-}(\mu)) k_{a,j}.
$$

The Lean function `Charge.outside S j (h,μ)` computes this finite sum on
the occupation multiset. The five homogeneous modes contribute zero.
`ChargeTight ψ` means that for each component $j$ and each $r>0$, every
sufficiently large $S$ satisfies
$P_h\{|Q_{S,j}|\ge r\}\to0$ as $h\downarrow0$.
The threshold in $h$ may depend on $S$. The sections are ordered by
inclusion over **all** finite sets. No uniform bound over a moving
cutoff $S(h)$ is claimed.

In fact `hp.balanced_of_frequent` only requires that for each $j,r$ and
all sufficiently large $S$, the probability of $|Q_{S,j}|\le r$ does
not tend to zero. A different subsequence may work for each section.

## Testable sufficient conditions

`Charge.budget w (h,μ)` equals $h\sum_i n_i(\mu)w_i$ by `Charge.budget_eq`.
`Charge.MeanBound w x h B` requires
$\sum_{\mu\in E} |x(\mu)|^2 h\sum_i n_i(\mu)w_i\le B$ for every finite
$E$. For nonnegative weights this controls the entire expectation and rules
out divergent series. `Charge.MeanBound.of_cap` accepts a cap on all
configurations with nonzero amplitude. `Charge.MeanBound.of_hasSum`
accepts an exact sum.

* `hp.balanced_of_first_moment_tight` uses `Charge.tailWeight S`, equal
  to $|k|$ outside $S$ and zero elsewhere. For each $\varepsilon>0$ and
  every sufficiently large $S$, a mean bound $\varepsilon$ at arbitrarily
  small positive $h$ suffices. `hp.drift_le_of_tail_bound` directly bounds
  the absolute classical drift on $S$ by that mean bound.
* `hp.balanced_of_moment_bound hδ hm` takes $0<\delta$ and an eventual
  uniform mean bound with `Charge.powerWeight δ`, equal to
  $|k|^{1+\delta}$ on waves and zero on homogeneous modes.
  `hp.balanced_of_frequent_moment_bound` only needs the bound at
  arbitrarily small positive $h$.
* `hp.balanced_of_superlinear_mean` works for any nonnegative weight
  dominating $M|k|$ on both signs outside a finite set for every $M>0$.
  `hp.balanced_of_frequent_budget` only needs a fixed finite cap with
  probability that does not tend to zero. Thus `hp.budget_diverges`
  gives divergence in probability of every such budget for an unbalanced
  localized label.
* `hp.classical_moment` transfers any nonnegative weight with bounded
  expectation at arbitrarily small $h$ to a genuine classical sum
  $\sum_i w_i|\alpha_i|^2\le B$. Convergence of the expectations is
  unnecessary.

For $\delta\ge0$ and $R>0$, let $S$ contain `Charge.ball R`, the finite
set of sites with Euclidean wavevector length at most $R$.
`Charge.outside_power` and `hp.drift_le_of_moment_bound` prove

$$
  R^\delta |Q_{S,j}(h,\mu)|\le h\sum_i |k_i|^{1+\delta} n_i(\mu),
  \qquad R^\delta |\mathrm{drift}(\alpha,S,j)|\le B.
$$

The first inequality holds for each configuration and $h\ge0$.
The second uses the frequent mean bound. At $\delta=0$ the estimate
has no decay with $R$. A bound on the expected first moment alone
therefore gives no decay by this argument.

## Why bounded tests can read the occupations

Independent coordinate rotations remove all off-diagonal terms of a
bounded radial test by `Infinite.selection`. `Charge.radial_mixture`
gives its expectation as a convergent sum over configurations with
weights $P_h(\mu)$. For the basis density $\rho_\mu=|\mathrm{coeff}_\mu|^2$
relative to product Gaussian law $\gamma$, the coefficient raising
identity twice gives, with $m=n_i(\mu)+1$,

$$
 \int \frac{(|z_i|^2-m)^2}{m}\,\rho_\mu(z)\,d\gamma(z)=1.
$$

Consequently the mean squared distance from $\sqrt h\,|z_i|$ to
$\sqrt{hm}$ is at most $h$, uniformly in $\mu$. For any $r>0$ and any
finite set $E$ where $|\sqrt{hm}-a|\ge2r$, `Charge.occupation_miss` gives

$$
 (r^2-h)\sum_{\mu\in E}P_h(\mu)
 \le r^2\,P^{\mathrm{Husimi}}_h\{|\sqrt h\,|z_i|-a|\ge r\}.
$$

Taking $a=|\alpha_i|$ and $h<r^2/2$ proves `hp.occupation_radius`.
Squaring and subtracting $h$ proves `hp.occupation_limit`, namely
$h n_i\to|\alpha_i|^2$ in probability. This avoids exchanging a limit
with an unbounded occupation observable.

On each fixed section, exact neutrality identifies $Q_{S,j}$ with the
negative retained charge. By `hp.outside_limit` it converges in probability
to $-\mathrm{drift}(\alpha,S,j)$. Taking the directed limit in $S$ gives
the equivalence with `Balanced`, whose definition pairs signs before
summing.

## Exact chart data

For `hd : TorusAtlas.Ball s u.t d` and
`α = Chart.canonical b ρ d.2.1 d.2.2`, `Chart.outside_recovers_charge`
shows that for each $j$ and $r>0$, every sufficiently large section has
$P_h\{|Q_{S,j}-u.\mathrm{charge}(d)_j|<r\}\to1$.
The sign follows from `Chart.sum`.

`Chart.vacuum_iff_charge_tight` applies `Chart.balanced_iff` to any
given localized family. `Chart.vacuum_of_moment_bound` accepts the
frequent power moment hypothesis directly.
`Chart.vacuum_iff_exists_charge_tight` characterizes the exact vacuum
condition by existence of a charge-tight localized family, using
`Balanced.initialize` for preparation. This is a statement about initial
data and the translation constraint. It gives no evolution estimate.

## Verification

Build the following stems in order with
`lean -j2 --trust=0 -DwarningAsError=true -o Stem.olean Stem.lean`.

1. `TorusChargeTightRadial`
2. `TorusChargeTightEstimate`
3. `TorusChargeTightProbability`
4. `TorusChargeTightCriterion`
5. `TorusChargeTightWeight`
6. `TorusChargeTightMoment`
7. `TorusChargeTight`

The external project imports are `TorusOccupationMoment`,
`TorusPacketObservables` and `TorusPacketCharge`.
The main results print only `propext`, `Classical.choice` and `Quot.sound`.
