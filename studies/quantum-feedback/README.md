# Can quantum control support feedback without a clock?

Private research draft, 18 December 2026. Prepared with substantial AI assistance. No claim of independent peer review, experimental validation or priority.

Start with Quantum_Feedback.pdf. The opening result concerns a family of stationary Hamiltonians with local fields. The later order tests make additional assumptions about which local channels can be combined. These assumptions matter. An intervention by an internal observer on a single pre-existing state has not been derived.

## Reading map

- Pages 3–10. The obstruction on visible systems, a coherent construction with local programs, the cyclic three-lab example, and a witness for entanglement.
- Pages 11–14. The construction for arbitrary instruments, its failure under unrestricted reuse in an example, the locality test and the noncommuting control requirement for fixed targets.
- Pages 15–17. Independent reuse, exchangeable components, a sharp number of trials and a general finite energy estimate.
- Pages 18–22. The Bell diagnostic. Acyclicity, independent ties, a two-link operator classification and a physical energy bound. The probability of full resolution counts trials with every pair decided directly. It excludes orders inferred by completing partial information.
- Pages 23–25. A symmetric energy selecting all orders, its pure realization, and the matching gap scale. This part uses edge degrees of freedom and favors alignment. The hidden count dimension grows with the number of trials.
- Pages 26–27. Interpretation, limits, related work and verification.
- Pages 28–62. Additional proofs and variants on classical models, unrestricted controls, resource lower bounds, process structure, implementation and temperature.

## Reproduce

Extract into a clean directory and run the following there before changing any files.

```bash
sha256sum -c SHA256SUMS
bash verify.sh
```

On macOS use `shasum -a 256 -c SHA256SUMS`. The supplied lean-toolchain pins Lean 4.24.0. Each Lean file uses only the standard distribution. Set LEAN to the path to the executable if necessary. Numerical scripts were tested with Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0. Keep assertions enabled. No external datasets or network access are needed with these dependencies installed. Results are in verification.txt. Floating point output may vary across machines.

The script checks 17 Lean files with warnings treated as errors, scans for proof placeholders, checks for an axiom audit on every named theorem and runs 13 Python scripts. The 160 declarations include helper lemmas. They do not constitute 160 independent research findings. The transcript uses only standard Lean axioms or empty dependencies. No external axioms were added. Mathematical arguments in the text go beyond the formalized reductions.

## What Lean verifies

| Source | Formal coverage |
| --- | --- |
| Phases.lean | Blocked substitutions, slice estimates and limit implications for the visible-state obstruction |
| Comparator.lean | The linear kernel of the comparison, the product pinning reduction and scalar gap steps |
| Triangle.lean | Finite support, symmetries, ratios, deterministic boundary and the heralded sector |
| Process.lean | Selected operator identities and normalization algebra |
| Commuting.lean | Incomparability and counting against a support enumeration |
| Branches.lean | Finite doubled moments, covariance and the telescoping estimate |
| Ports.lean | Parts of the reduction to removal of laboratories and repeated tests |
| Orientation.lean | Pair law, cyclic indicators, transitivity, abstract two-map identity and cut estimates |
| Masks.lean | Independence from vanishing mixed moments, including arbitrary affine factors |
| Alignment.lean | Triangle identity, strict ranking from convex integer scores, no cycles, adjacent swaps and scalar variance bounds |
| Ancillary.lean | Tables, cylinders, substitutions and finite counting |
| Response.lean and Slots.lean | Energy and response estimates, component budgets and independent directions |
| Gadgets.lean and Histogram.lean | Selected projection, energy and program-copy estimates |
| Gibbs.lean and ThermalSupport.lean | Thermal identities, support arguments and reduced inequalities |

The formalizations do not cover the entire theory of complex Hilbert spaces, channels, convergence, continuous mixtures, spectral gaps or the physical interpretations. In particular, deriving the moment constraints from channels, the Bell compression and stability proof, and the spectral proof of the matched rate remain written mathematics. The numerical scripts are examples and consistency tests. In alignment_checks.py only the invariant legal block is diagonalized. The lower bound outside that block is analytic.

## Rebuild the note

The two figure PDFs are included. With a standard TeX Live installation including Latin Modern, microtype, booktabs and hyperref, run the following twice for cross-references and PDF bookmarks.

```bash
pdflatex -no-shell-escape -halt-on-error Quantum_Feedback.tex
pdflatex -no-shell-escape -halt-on-error Quantum_Feedback.tex
```

To regenerate the figures first, run `python3 figures.py` with Matplotlib 3.10.8 and the other dependencies installed. The manifest verifies the distributed files, not the byte identity of regenerated PDF metadata.
