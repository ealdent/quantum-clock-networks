# From a clock orbit to gravitational observables

Research plan, started 29 December 2026 at `4268c9a`. Local, unreviewed work. See the [31 December checkpoint](CHECKPOINT.md) for results and verification limits.

## What would count as success?

For unrestricted Lorentzian gravity in three spatial dimensions, construct the quantum constraints for arbitrary local advances of a slice (lapses) and motions within it (shifts). They must act on a common domain and give the correct change of slicing even **before** imposing the constraints. The inverse spatial metric in the bracket must respond to the other operators. Then construct nonzero joint solutions with a positive physical inner product. Find a clock and at least two physical readings that an observer can distinguish in the same state, without using the arbitrary slicing as the reading. Check whether the predictions agree in overlapping gauges and recover gravitational physics in an appropriate classical limit.

Each step can fail separately. A solution in a symmetric sector, an algebra on test functions, and unitary quantum dynamics answer different parts of this question.

## Order of work

1. **Check what the existing clock sees.** In [Lengths](../questions/Lengths.lean), test which operations descend through the solution map. Compare the full orbit, transported tests and probabilities. Check the effect of recurrence and the precise domain of the almost-everywhere claim. Try the full translation group for a single lapse and look for a counterexample to automatic extension.
2. **Put local gravity back into the calculation.** In spherical Einstein gravity derive the constraint brackets from the densities, retaining all derivatives and surface terms. Test whether a proposed modification survives a local matter clock. Check the mass reduction independently. Identify where any change of variables is singular.
3. **Quantize a curved Lorentzian sector.** Start with the two-ended spherical vacuum reduction. Construct the joint kernel on embeddings, retain mass superpositions, and separate refoliation, asymptotic time and a relational reading. Check the metric-dependent bracket on states outside the kernel. Record exactly which part comes from the classical reduction.
4. **Remove the spatial symmetry in a controlled model.** For the three Abelian connections of the Euclidean weak-coupling model, use the electric fields as configuration variables. Derive all local deformation brackets on a common domain of functionals, test a noncentral structure function, and seek explicit joint states and observables. Check whether the representation permits the continuity required by the prior clock theorem.
5. **Test the missing pieces in Lorentzian gravity.** Pursue a route that retains local gravitational modes. Attempt the transition to non-Abelian curvature or a direct metric calculation. A precise obstruction, its hypotheses and an example outside them are valuable. A theorem that posits the desired algebra, physical states or dynamics as inputs leaves the corresponding step open.
6. **Audit and report.** Check the source equations and conventions, verify each new proof incrementally, then replay the study from a clean export. Distinguish formal identities, quantization choices, external results and unanswered questions. Do not claim a solution of unrestricted gravity by combining assumptions from different models.

## Decisions about scope

Priority goes to a missing implication, an explicit case where it holds, or a counterexample that changes the next experiment. Drop extensions that only add labels or parameters. If a limit is used, specify the topology and show convergence before passing a claim through it. Prefer an explicit physical test to counting additional theorems.
