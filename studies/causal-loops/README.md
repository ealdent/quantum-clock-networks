# Clocks and causal loops

Private research draft for Jason Adams, 18 December 2026. Mathematical development, writing, code and checks by OpenAI ChatGPT. The PDF contains the arguments and clickable prior work. Independent peer review and a full formalization remain open. No priority claim is made.

## Scope

A conditional history is different from a process that assigns probabilities to freely varied laboratory actions. The comparison theorem assumes a positive tensor, declared input and output wires, tensor independence, and local joint access across repetitions. It says nothing about the availability of a second copy of the universe. The clock-reading bounds assume a specified, finite clock, a tensor decomposition into readers and an explicit Hamiltonian class. High simultaneous accuracy is a stronger objective than high mean accuracy.

Start with pages 1–3 for the question and earlier results. The process argument and correlated trials occupy pages 4–9. Exact and approximate records are on pages 10–12. The constructions and rate proofs occupy pages 13–18. The operational distinction between shared timing, entanglement and causal order is on pages 19–20. Page 21 describes the verification boundary.

## Reproduce

Use Lean 4.24.0, Python 3.12 and NumPy. The saved run used Python 3.12.16 and NumPy 2.3.5. No Mathlib, package downloads or network access are required once these tools are installed. Run from this directory.

```sh
python3 verify.py
```

If Lean is outside PATH, set LEAN to the executable path. The script compiles copies of each source in a temporary directory with warnings treated as errors and appends axiom audits before closing the namespace. It rejects unfinished proofs and dependencies beyond propext, Classical.choice and Quot.sound. It then runs all four check scripts with assertions enabled. The bundled audit.log records one run with all 103 Lean theorem declarations including helper lemmas. A count of declarations is not a count of original results.

To rebuild the manuscript, use a standard TeX Live installation with pdfLaTeX. The two plots are provided. Their optional regeneration requires Matplotlib.

```sh
python3 figures.py
pdflatex -interaction=nonstopmode -halt-on-error Clocks_and_Causal_Loops.tex
pdflatex -interaction=nonstopmode -halt-on-error Clocks_and_Causal_Loops.tex
```

## Formal scope

| File | Checked core | Analytic inputs left outside Lean |
| --- | --- | --- |
| Loop.lean | Every binary gate triple and the two cross-wirings | Physical realization and generalizations to quantum operations |
| Cover.lean | Existence of a total rank order, blocking, short witnesses and doubling | Operator word expansion and the fixed-order process interpretation |
| Swap.lean | Diagonal local kernel, finite positive sum and equivalence to absence of an order | Choi contraction, orthogonality, complete positivity and covariance |
| GapRing.lean | Arbitrary positive integer gaps and resonant multiport charge equations | Identification of the operator support and physical charge constraints |
| Memory.lean | Sharp finite mixture lower bound on edge-vector variance | Infinite de Finetti representation and projection onto edges |
| Record.lean | Exact-tick compression from reader projectors, a stationary equation and scalar laws | Coset argument, general partitions and spectral optimization |
| Majority.lean | Integer vote saturation and loss bounds | Operator commutators and trace estimates |
| Phase.lean | Number shell, phase separation and interval containment | Probability densities, Fourier estimates and all-reader probability bounds |
| Projection.lean | Projection-path losses and interpolation consequences from explicit geometric assumptions | Concrete Hilbert realization, interpolation, sampling estimates and exponential-polynomial bounds |
| Scores.lean | Finite averaging of individual and conditional score bounds | Quantum rotations, compactness, limits and attaining construction |

The numerical scripts check representative cases, not theorems. In particular an upper bound on failure can exceed one in small examples and then has no predictive force. The Choi normalization exceeding one is a failed consistency check on a proposed model, never a physical frequency.
