# The switched TT cubic on occupied states

Import `DeSitterWick` and open `ADM.Quantum.HJ.Flow.DeSitter.Torus.Wick`.
The construction lives on the translation-fixed paired Fock space. It uses
a single arbitrary catalog `e`, background parameter `c` and reference time
`t`. Every result below concerns the nonzero tensor modes of that model.

## The operator measured at a finite cutoff

The dense space `core e c t` is the complex span of prepared balanced
occupation vectors. An occupation has finite support and two circular
counts per polarization site. Its spatial momentum is the sum of each
ray momentum times the difference of those counts. `prepared_orthonormal`
and `dense` use the full balanced basis.

`local_strong` differentiates the real Weyl group in Hilbert norm on
every circular level. It computes the coherent matrix elements first,
then integrates the candidate derivative along the orbit. Totality of
coherent states gives the vector identity. `read_graph` inserts this
one-site identity into the prepared tensor product. `realized` proves all
three successive position-operator graph memberships on each core
input, with the intermediate vectors in the ambient space.

Write αᵢ for `Triad.amp c (siteK i) r`. For a circular charge increment
q = ±1, the sine and cosine factors are 1/√2 and iq/√2. Creation in
oscillator q contributes αᵢ√(n_q+1). Annihilation in oscillator −q
contributes conjugate(αᵢ)√n_{−q}. A zero count kills the term. For the
Einstein combination CCC − SSC + SCS + CSS, `angular_value` leaves just
the charge patterns (+,+,−) and (−,−,+). They have opposite signs. For a
triad g with p₁ + p₂ = p₃ and a creation mask j the positive coefficient
before the occupation square roots is

    instant(c,r,g,j) = V(g) · 4i (1/√2)³ · ∏ᵢ αᵢ^(jᵢ).

Here the superscript means α for creation and its conjugate for
annihilation. V is the real Einstein coefficient in `TensorCubic`.
`vertex_on_basis`, `local_instantaneous` and `cutoff_instantaneous`
derive this rule from the eight real quadrature coefficients for
each allowed triad. `momentum_target` proves exact momentum conservation.
The inherited `EinsteinVertex.Collinear` lemmas omit repeated rays by
their zero coefficients and remove equal-ray contractions. The sum
uses `cutoff e s` with one ordering of the first two sites.

For a finite site set s let Xₛ(r) be that cubic at time r and let U be
the free evolution. `interaction_vertex` identifies the integrand

    interaction(r,s) = U(r→t) Xₛ(r) U(t→r)

on the reference core. `smear e a b c f` integrates f(r) times the signed
coefficients over a..b. `smear_cutoff` and `finite_integral` give the
equality of the integrated operator on this domain with the finite
matrix rule. Use the actual time-dependent prefactor in f, for example
`Window.raise c f` for the corresponding Einstein window. A perturbative
factor i belongs outside the Hermitian operator.

## Removing the cutoff

Let K be the sum of the three positive site frequencies and L the sum
over the annihilations. The abstract integrated array B satisfies
`Decay` when, for each M ≥ 0, the entries with L ≤ M are bounded in
modulus by C(M) K⁻⁴. An actually nonzero transition from occupation w
requires L ≤ 3 E(w), with E(w) the sum of occupied frequencies counted
with multiplicity. `loss_bound`, `energy_target` and `ladder_le` give

    E(out) = E(w) + K − 2L,
    product of the three occupation factors ≤ (1 + E(w))³.

For fixed orientation and creation choices different contributing
triads lead to orthogonal output occupations. The lattice sum of K⁻⁸
converges. This proves `action_sum` and `truncate_limit` in norm for all
core inputs. `switched` applies the result to continuous f provided
its integrated array satisfies `Decay`. It takes the time integral
at finite cutoff before sending the cutoff to infinity. On the
vacuum, `vacuum_act` recovers the previous `Burst.synth` exactly.

Reversing a transition flips every creation choice and the circular
orientation. Thus `Hermitian` requires B(g,flip j) = −conjugate(B(g,j)).
The minus sign compensates the orientation. `formal` proves that
`operator` is its own formal adjoint on the dense core under this
condition. `closure_graph`, `closure_dense`, `closure_symmetric` and
`closure_closed` give a closed symmetric operator with precisely the
closed graph of the core operator. `parity` acts by (−1) to the total
occupation number on the prepared basis. `invol`, `odd` and `closure_odd`
give a unitary involution which reverses this operator on both domains.
Self-adjoint extension theory is a separate step.

## Products and a common invariant domain

`Rapid` matches an estimate with polynomial dependence on the incoming
energy. For every natural m there is Cₘ ≥ 0 such that for M ≥ L

    |B(g,j)| Kᵐ ≤ Cₘ (2 + 4 M)^(m+5).

`Rapid.decay` implies the previous hypothesis. The dense domain `fast`
requires absolute summability of the occupation coefficients times
(1 + E)ⁿ for every natural n. `majorant` uses m = n+8 to leave a
summable K⁻⁸ and a polynomial in the incoming energy. `weighted_paths`
sums this bound over all incoming occupations and channels. The
argument allows multiple paths with the same destination.
`action_graph` and `powers_graph` prove that the closure acts on
this domain and every finite power is defined there. `fast_evolution`
and `series_evolution` transport the domain and operator with the
free evolution.

`finiteOp` is the same integrated finite site cutoff on the core.
`core_powers_limit` proves strong convergence of each fixed power.
`words_limit` allows a finite ordered product of different such
interactions, all with the same increasing site set. Its proof
keeps an absolutely summable expansion with a common bound through
each multiplication. Every fixed occupation path stabilizes once
the cutoff contains its finitely many sites. `powers_limit` also
covers the rapid domain using the corresponding masked matrix.

These are finite products of separately integrated vertices. No
convergence of the perturbation series, time-ordered simplex integrals,
instantaneous uncut cubic, or nonlinear constraint quantization is
claimed.
