# Signal Information & Fidelity Bounds (Lean 4.24.0)

Self-contained, zero-`sorry`, zero-custom-axiom Lean 4 formalization of the pure-state Holevo
optimization and fidelity counterexamples from [`studies/frontiers/SIGNAL_PRIORITY.md`](../../studies/frontiers/SIGNAL_PRIORITY.md)
and [`processed/curve-information/Fidelity.md`](../../processed/curve-information/Fidelity.md).

## Formalized Results

1. **Matrix Gibbs Variational Inequality & Semigroup Domination** (`VonNeumann.lean`):
   - `SignalInfo.matrix_gibbs_variational`: `S(Γ) + Re Tr(Γ T) ≤ log Re Tr(exp T)` for every
     finite-dimensional complex density matrix `Γ` and Hermitian `T`.
   - `SignalInfo.trace_exp_domination` & `SignalInfo.dual_certificate`: Entrywise walk domination
     giving the general dual upper bound on `S(Γ)` for arbitrary graphs.
   - `SignalInfo.negative_offdiag_min_entropy`: Any real symmetric PSD density matrix `G` with
     nonpositive off-diagonal entries minimizes von Neumann entropy over all complex density
     matrices `H` with identical diagonal and `‖H i j‖ ≤ -G i j`.

2. **Exact Graph Holevo Optimization for Pure States — Jozsa & Schlienz (1999, §5, p. 11)** (`JozsaSchlienzOpt.lean`):
   - `SignalInfo.jozsa_schlienz_exact`: For any finite alphabet `Fin n`, positive prior `p`, and
     symmetric overlap lower bounds `0 ≤ c i j = c j i < 1`, there exists a unique maximizer `G_*`
     of `S(G)` over the real PSD feasible polytope (`G ⪰ 0`, `G i i = p i`, `G i j ≥ √(p i p j) c i j`).
     `G_*` is strictly positive definite and entrywise nonnegative, its entropy equals the exact
     supremum of Holevo information over ALL pure ensembles in ANY finite Hilbert-space dimension `d`,
     and it is attained by `n` real unit vectors in `ℂⁿ`.

3. **Refutation of Jozsa & Schlienz (1999, p. 10) Conjecture & §5 Capacity Increase** (`JozsaSchlienzCounterexamples.lean`):
   - `SignalInfo.jozsa_schlienz_D1_impossible`: Explicit 3-state uniform ensemble with overlaps `+1/4`
     (spectrum `(1/2, 1/4, 1/4)`) where no overlap-increasing deformation can increase entropy.
   - `SignalInfo.jozsa_schlienz_D2_impossible`: Explicit 3-state uniform ensemble with overlaps `-1/4`
     (spectrum `(1/6, 5/12, 5/12)`) where no overlap-decreasing deformation can decrease entropy.
   - `SignalInfo.jozsa_schlienz_capacity_increase` & `SignalInfo.defStates_capacity_exact`:
     Deforming the three Mercedes-Benz states (overlaps `-1/2`, exact capacity `log 2`) to three
     states with overlaps `+5/8` strictly increases every pairwise overlap AND strictly increases
     the classical Holevo capacity over all priors by `(1/4) log(32/27) > 0` nats.

4. **Refutation of Fannes–de Melo–Roga–Życzkowski (2012, arXiv:1104.2271) Conjecture 1** (`FannesCounterexample.lean`):
   - `SignalInfo.fannes_conjecture1_counterexample`: Explicit 4-state family `H(t) = (1/4)(I + t A)`
     (signed 4-cycle) vs `|H(t)| = (1/4)(I + t |A|)` proving both are positive-definite density
     matrices with identical entrywise moduli and `S(|H(t)|) < S(H(t))` for every `0 < t < 1/2`.

## Verification

```bash
python3 -B pending/signal-information/verify.py
```
