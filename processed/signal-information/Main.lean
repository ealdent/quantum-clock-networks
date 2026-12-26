import VonNeumann
import JozsaSchlienzOpt
import JozsaSchlienzCounterexamples
import FannesCounterexample

/-!
# Signal Information & Fidelity Bounds — Flagship Theorems & Axiom Audit

Re-exports and axiom-audits all flagship results in `pending/signal-information`:
1. `SignalInfo.jozsa_schlienz_exact`: Exact finite-dimensional convex optimization for the
   pure-state Holevo supremum under pairwise overlap lower bounds (Jozsa & Schlienz 1999, §5, p. 11).
2. `SignalInfo.jozsa_schlienz_D1_impossible` & `SignalInfo.jozsa_schlienz_D2_impossible`:
   Explicit refutation of the Jozsa & Schlienz (1999, p. 10) conjecture for both D1 and D2.
3. `SignalInfo.jozsa_schlienz_capacity_increase` & `SignalInfo.defStates_capacity_exact`:
   Strict increase in classical Holevo capacity (even after optimizing over all input priors)
   when all pairwise overlaps increase strictly from `1/2` to `5/8` (`+ (1/4) log(32/27)` nats).
4. `SignalInfo.negative_offdiag_min_entropy`: General `n`-state minimum-entropy theorem for
   negative-off-diagonal real PSD density matrices via closed-walk power series.
5. `SignalInfo.fannes_conjecture1_counterexample`: Refutation of Fannes–de Melo–Roga–Życzkowski
   (2012, arXiv:1104.2271) Conjecture 1 for all `0 < t < 1/2` on four positive-definite states.
-/

#print axioms SignalInfo.matrix_gibbs_variational
#print axioms SignalInfo.trace_exp_domination
#print axioms SignalInfo.dual_certificate
#print axioms SignalInfo.negative_offdiag_min_entropy
#print axioms SignalInfo.jozsa_schlienz_exact
#print axioms SignalInfo.jozsa_schlienz_D1_impossible
#print axioms SignalInfo.jozsa_schlienz_D2_impossible
#print axioms SignalInfo.defStates_capacity_exact
#print axioms SignalInfo.jozsa_schlienz_capacity_increase
#print axioms SignalInfo.fannes_conjecture1_counterexample
